import Reference.Validity.AliasChild

/-! A whole input and an execution up to an ordinary lexical boundary suffice for the corresponding alias return. The proof is independent of the remaining statements, even when they would conflict inside the block. -/
namespace Reference.Validity.AliasNormal
open AliasBind AliasCall AliasExecute AliasProgram AliasStore BundleExtent BundleExit

variable {S T V : Type} (c : Context T V) (a : Arg T) (pre post : List (Item V))

-- spec: values.alias values.alias.meaning
def block (c : Context T V) (pre post : List (Item V)) :=
  pre ++ .control (.endOf (.block c.block)) :: post

-- spec: values.alias values.alias.meaning
def output (b : AliasBody.Output T V) (v : V) : Output T V :=
  ⟨bind c.env c.key c.block c.mode a.actual a.type,b,
    ⟨⟨⟨pre.map stamp,some (.endOf (.block c.block)),post.map stamp⟩,.release⟩,.whole .plain v⟩,post⟩

-- spec: values.alias values.alias.meaning
theorem done (s : T) (b : AliasBody.Output T V)
    (start : Opens c.solver c.prior c.env c.key c.block c.mode a
      ⟨bind c.env c.key c.block c.mode a.actual a.type,s⟩)
    (filled : ScopeReturn.Whole (c.tree s)) (live : Stays (.block c.block) (pre.map stamp))
    (run : AliasBody.Runs c.solver (⟨a.actual,YieldBase.mode c.mode⟩ :: c.prior)
      c.key c.mode c.layout s (pre.filterMap code) b)
    (full : c.tree b.state = .whole .plain v) :
    argument c ⟨a,block c pre post⟩ (output c a pre post b v) := by
  have part := separate c.key c.block pre live (.endOf (.block c.block)) rfl post
  refine ⟨start.1,start.2.1,start.2.2.1,start.2.2.2.1,⟨s,start.2.2.2.2.1,filled,?_⟩,
    ⟨?_,?_⟩,?_,rfl⟩
  · dsimp only [block,actual,output]; rw [part]; exact run
  · exact ((unique ..).mp part).1
  · change ImplicitPack.Closes ⟨.borrow,c.tree b.state⟩ (.borrow,.whole .plain v)
    rw [full]; exact ⟨_,.intact,rfl⟩
  · dsimp only [block,output]; rw [part]

-- spec: values.alias values.alias.fixed values.alias.meaning core.check.hold
theorem writeback (site : Site S T) (s : S) (b : AliasBody.Output T V) (v : V)
    (a : Arg T) (arg : a = (input c site (block c pre post) s).arg)
    (ok : argument c ⟨a,block c pre post⟩ (output c a pre post b v)) :
    (AliasStore.stage c site (block c pre post)).check s =
      .ok ⟨(place c site).put s (some b.state),output c a pre post b v⟩ := by
  subst a
  rw [Stage.accepts]
  exact ⟨ok,rfl,rfl⟩

end Reference.Validity.AliasNormal
