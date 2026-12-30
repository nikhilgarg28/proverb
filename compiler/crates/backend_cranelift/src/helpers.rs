//! The functions for programs with several threads that a native program
//! carries itself: Cranelift has no runtime library, and the C library knows
//! neither the slot stack nor how a function of the program takes its values.
use super::{Decl, Helper, Shared, System};
use cranelift_codegen::ir::{
    self, AbiParam, InstBuilder, MemFlagsData, StackSlotData, StackSlotKind, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use proverb_codegen::Result;

struct Body<'a> {
    b: FunctionBuilder<'a>,
    system: &'a System,
}

pub(super) fn define(func: &mut ir::Function, shared: &Shared<'_>, helper: Helper) -> Result<()> {
    let helpers = shared.helpers.as_ref().expect("declared helpers");
    let system = helpers.system.as_ref().expect("the defining object");
    let mut context = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut context);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    let params = b.block_params(entry).to_vec();
    let mut body = Body { b, system };
    match helper {
        Helper::Scratch => body.scratch(params[0], &shared.abort),
        Helper::Start => body.start(params[0], params[1], helpers.get(Helper::Enter)),
        Helper::Enter => body.enter(params[0]),
        Helper::Join => body.join(params[0], &shared.abort),
    }
    body.b.seal_all_blocks();
    body.b.finalize(shared.target);
    Ok(())
}

impl Body<'_> {
    fn reference(&mut self, decl: &Decl) -> ir::FuncRef {
        let signature = self.b.func.import_signature(decl.abi.sig.clone());
        let name = ir::UserExternalName {
            namespace: 0,
            index: decl.id.as_u32(),
        };
        let name = self.b.func.declare_imported_user_function(name);
        self.b.import_function(ir::ExtFuncData {
            name: ir::ExternalName::user(name),
            signature,
            colocated: decl.local,
            patchable: false,
        })
    }
    fn call(&mut self, decl: &Decl, args: &[ir::Value]) -> Option<ir::Value> {
        let f = self.reference(decl);
        let call = self.b.ins().call(f, args);
        self.b.inst_results(call).first().copied()
    }
    fn word(&mut self, n: i64) -> ir::Value {
        self.b.ins().iconst(types::I64, n)
    }
    fn load(&mut self, at: ir::Value, offset: i32) -> ir::Value {
        (self.b.ins()).load(types::I64, MemFlagsData::new(), at, offset)
    }
    fn store(&mut self, value: ir::Value, at: ir::Value, offset: i32) {
        (self.b.ins()).store(MemFlagsData::new(), value, at, offset);
    }
    fn stack(&mut self) -> ir::Value {
        let data = StackSlotData::new(StackSlotKind::ExplicitSlot, 8, 3);
        let slot = self.b.create_sized_stack_slot(data);
        self.b.ins().stack_addr(types::I64, slot, 0)
    }
    /// The calling thread's `[base, top]`.
    fn state(&mut self) -> ir::Value {
        let name = ir::UserExternalName {
            namespace: 1,
            index: self.system.state.as_u32(),
        };
        let name = self.b.func.declare_imported_user_function(name);
        let global = (self.b.func).create_global_value(ir::GlobalValueData::Symbol {
            name: ir::ExternalName::user(name),
            offset: 0.into(),
            colocated: true,
            tls: true,
        });
        self.b.ins().tls_value(types::I64, global)
    }
    /// Go on in the first block if the value is not zero, else in the second.
    fn branch(&mut self, value: ir::Value) -> [ir::Block; 2] {
        let blocks = [self.b.create_block(), self.b.create_block()];
        (self.b.ins()).brif(value, blocks[0], &[], blocks[1], &[]);
        blocks
    }
    fn fail(&mut self, abort: &Decl) {
        self.call(abort, &[]);
        (self.b.ins()).trap(ir::TrapCode::user(1).expect("a trap code"));
    }

    fn scratch(&mut self, bytes: ir::Value, abort: &Decl) {
        let state = self.state();
        let base = self.load(state, 0);
        let [have, make] = self.branch(base);
        self.b.switch_to_block(make);
        let system = self.system;
        let made = self.call(&system.malloc, &[bytes]).expect("an address");
        let [keep, fail] = self.branch(made);
        self.b.switch_to_block(fail);
        self.fail(abort);
        self.b.switch_to_block(keep);
        self.store(made, state, 0);
        self.b.ins().jump(have, &[]);
        self.b.switch_to_block(have);
        self.b.ins().return_(&[state]);
    }

    fn start(&mut self, run: ir::Value, arg: ir::Value, enter: &Decl) {
        let system = self.system;
        let size = self.word(16);
        let job = self.call(&system.malloc, &[size]).expect("an address");
        let [create, none] = self.branch(job);
        self.b.switch_to_block(create);
        self.store(run, job, 0);
        self.store(arg, job, 8);
        let thread = self.stack();
        let enter = self.reference(enter);
        let enter = self.b.ins().func_addr(types::I64, enter);
        let default = self.word(0);
        let args = [thread, default, enter, job];
        let error = self.call(&system.create, &args).expect("a status");
        let [refused, started] = self.branch(error);
        self.b.switch_to_block(started);
        let handle = self.load(thread, 0);
        self.b.ins().return_(&[handle]);
        self.b.switch_to_block(refused);
        self.call(&system.free, &[job]);
        self.b.ins().jump(none, &[]);
        self.b.switch_to_block(none);
        let zero = self.word(0);
        self.b.ins().return_(&[zero]);
    }

    /// The function takes and gives a struct of one pointer, and structs
    /// travel by address (`Abi::signature`).
    fn enter(&mut self, job: ir::Value) {
        let system = self.system;
        let run = self.load(job, 0);
        let arg = self.load(job, 8);
        self.call(&system.free, &[job]);
        let (given, taken) = (self.stack(), self.stack());
        self.store(arg, taken, 0);
        let mut sig = ir::Signature::new(CallConv::SystemV);
        sig.params = vec![AbiParam::new(types::I64); 2];
        let sig = self.b.func.import_signature(sig);
        (self.b.ins()).call_indirect(sig, run, &[given, taken]);
        let state = self.state();
        let base = self.load(state, 0);
        self.call(&system.free, &[base]);
        let result = self.load(given, 0);
        self.b.ins().return_(&[result]);
    }

    fn join(&mut self, thread: ir::Value, abort: &Decl) {
        let result = self.stack();
        let system = self.system;
        let error = (self.call(&system.join, &[thread, result])).expect("a status");
        let [fail, joined] = self.branch(error);
        self.b.switch_to_block(fail);
        self.fail(abort);
        self.b.switch_to_block(joined);
        let given = self.load(result, 0);
        self.b.ins().return_(&[given]);
    }
}
