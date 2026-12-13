//! The kinds of token and of tree node.

macro_rules! kinds {
    (
        tokens { $($tok:ident $tok_text:literal,)* }
        keywords { $($kw:ident $kw_text:literal,)* }
        nodes { $($node:ident,)* }
    ) => {
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        // two bytes: the kinds outgrew one (an `Elem` is 16 bytes either way)
        #[repr(u16)]
        pub enum Kind {
            $($tok,)*
            $($kw,)*
            $($node,)*
        }

        impl Kind {
    /// `mod m`, `spec mod m` or `impl mod m`: a declaration the loader
    /// handles before name resolution.
    pub fn is_module_declaration(self) -> bool {
        matches!(self, Self::ModItem | Self::SpecModItem | Self::ImplModItem)
    }

            pub(crate) fn from_tag(tag: u16) -> Option<Self> {
                const ALL: &[Kind] = &[$(Kind::$tok,)* $(Kind::$kw,)* $(Kind::$node,)*];
                ALL.get(usize::from(tag)).copied()
            }

            /// The keyword a word is, if it is one.
            pub fn keyword(word: &str) -> Option<Kind> {
                match word {
                    $($kw_text => Some(Kind::$kw),)*
                    _ => None,
                }
            }

            pub fn is_keyword(self) -> bool {
                matches!(self, $(Kind::$kw)|*)
            }

            pub fn is_token(self) -> bool {
                matches!(self, $(Kind::$tok)|* | $(Kind::$kw)|*)
            }

            /// How a token of this kind is named in a message: its text in
            /// backquotes if it has one text, else what it is.
            pub fn describe(self) -> &'static str {
                match self {
                    $(Kind::$tok => $tok_text,)*
                    $(Kind::$kw => concat!("`", $kw_text, "`"),)*
                    _ => "syntax",
                }
            }

            /// The name of the kind, as trees are printed.
            pub fn name(self) -> &'static str {
                match self {
                    $(Kind::$tok => stringify!($tok),)*
                    $(Kind::$kw => stringify!($kw),)*
                    $(Kind::$node => stringify!($node),)*
                }
            }
        }
    };
}

kinds! {
    tokens {
        Ident "a name",
        Int "a number",
        Float "a number",
        Str "a string",
        Shebang "a `#!` line",
        Frontmatter "an embedded manifest",
        FormatStart "a formatting literal",
        FormatText "text in a formatting literal",
        FormatSpec "a format",
        FormatEnd "the end of a formatting literal",
        Char "a character",
        Underscore "`_`",
        LParen "`(`",
        RParen "`)`",
        LBrace "`{`",
        RBrace "`}`",
        LBracket "`[`",
        RBracket "`]`",
        Comma "`,`",
        Semi "`;`",
        Colon "`:`",
        ColonColon "`::`",
        Dot "`.`",
        DotDot "`..`",
        DotDotEq "`..=`",
        Arrow "`->`",
        FatArrow "`=>`",
        Eq "`=`",
        EqEq "`==`",
        EqEqEq "`===`",
        Implies "`==>`",
        Ne "`!=`",
        NeEq "`!==`",
        // `<`, `>`, `&` and `|` are always tokens of one character. The
        // parser reads two that touch as `<<`, `>=`, `&&`, `||` and so on
        // where an operator can stand, and one at a time where a list of
        // generic arguments or of closure parameters opens or closes.
        Lt "`<`",
        Gt "`>`",
        Amp "`&`",
        Pipe "`|`",
        Plus "`+`",
        Minus "`-`",
        Star "`*`",
        Slash "`/`",
        Percent "`%`",
        Caret "`^`",
        Bang "`!`",
        PlusEq "`+=`",
        MinusEq "`-=`",
        StarEq "`*=`",
        SlashEq "`/=`",
        PercentEq "`%=`",
        CaretEq "`^=`",
        Question "`?`",
        At "`@`",
        Hash "`#`",
        // the backquotes around a template (`macro.template`)
        TemplateOpen "a backquote",
        TemplateClose "a closing backquote",
        // before a splice in a template (`macro.template.splice`)
        Dollar "`$`",
        // text the lexer could make nothing of; it has been reported
        Unknown "text that is not Proverb",
        Eof "the end of the file",
    }
    keywords {
        As "as",
        Break "break",
        Const "const",
        Continue "continue",
        Else "else",
        Enum "enum",
        Exists "exists",
        Export "export",
        Extern "extern",
        False "false",
        Fn "fn",
        For "for",
        Forall "forall",
        If "if",
        Impl "impl",
        OldImport "import",
        Use "use",
        In "in",
        OldInterface "interface",
        Trait "trait",
        Let "let",
        Logic "logic",
        Loop "loop",
        Match "match",
        Move "move",
        Mut "mut",
        Prop "prop",
        Prove "prove",
        Pub "pub",
        Return "return",
        Rewrite "rewrite",
        Unfold "unfold",
        SelfLower "self",
        SelfUpper "Self",
        Static "static",
        Struct "struct",
        True "true",
        Trusted "trusted",
        Type "type",
        Union "union",
        Using "using",
        Where "where",
        While "while",
    }
    nodes {
        File,
        // tokens that fit nowhere; they have been reported
        Error,

        // items
        Attr,
        CfgExpr,
        AttributedForm,
        AbortExpr,
        HeldExpr,
        DebugExpr,
        AssertExpr,
        AssertEqExpr,
        MatchesExpr,
        BangExpr,
        FormatLit,
        FormatHole,
        ModItem,
        SpecModItem,
        ImplModItem,
        Vis,
        UseItem,
        UseTree,
        ImportList,
        ForeignBlock,
        FnItem,
        TrustedNote,
        StructItem,
        EnumItem,
        UnionItem,
        TraitItem,
        ImplItem,
        TypeItem,
        ConstItem,
        StaticItem,
        PropItem,
        PermItem,
        // the word `perm` at the start of a permission record, which is a `StructItem`
        PermWord,
        Generics,
        GenericParam,
        ConstParam,
        Bounds,
        Bound,
        DeriveArgs,
        DeriveArg,
        WhereClause,
        WherePred,
        Params,
        Param,
        SelfParam,
        Ret,
        NamedRet,
        Needs,
        Gives,
        ContractItem,
        Elided,
        FieldList,
        Field,
        TupleFieldList,
        TupleField,
        VariantList,
        Variant,
        ItemList,
        PropCtor,

        // types
        PathType,
        NeverType,
        RefType,
        ProofType,
        ArrayType,
        SliceType,
        TupleType,
        FnType,
        ClosureType,
        ArrowType,
        QualifiedType,
        GenericArgs,
        TypeBinding,
        ValueArgs,

        // patterns
        WildPat,
        IdentPat,
        LitPat,
        RefPat,
        TuplePat,
        PathPat,
        TupleStructPat,
        // `<S, _>` after `::` in a pattern (`syntax.any.pattern`)
        AnyNames,
        StructPat,
        FieldPat,
        RestPat,
        WitnessPat,
        // `x @ p`, and in a slice `rest @ ..` (`ops.pat.bind`)
        BindPat,
        // `p | q`
        OrPat,
        // `a..=b`, `a..b`, `a..`, `..=b`, `..b`
        RangePat,
        // `[p, .., q]`
        SlicePat,
        // `(p)`
        ParenPat,
        PermBinds,

        // statements
        LetStmt,
        RewriteStmt,
        ExprStmt,

        // expressions
        Lit,
        PathExpr,
        QualifiedExpr,
        PathSeg,
        Hole,
        ParenExpr,
        // `(h: c)`: an operand of `&&`, `||` or `==>` with a name for its
        // fact (`logic.facts.flow.named`)
        NamedCond,
        TupleExpr,
        ArrayExpr,
        RepeatExpr,
        StructExpr,
        FieldInit,
        Block,
        IfExpr,
        MatchExpr,
        MatchArm,
        WhileExpr,
        LoopExpr,
        ForExpr,
        UsingExpr,
        // `<k>` or `<(j, k)>` after `using`: the key's names
        UsingKey,
        ReturnExpr,
        BreakExpr,
        ContinueExpr,
        ClosureExpr,
        ClosureParam,
        QuantExpr,
        ProveExpr,
        UnfoldExpr,
        AssumeExpr,
        ModelExpr,
        SnapExpr,
        FinalExpr,
        TakeExpr,
        PrefixExpr,
        RefExpr,
        BinExpr,
        ChainExpr,
        // `e by p`: the proof of `e`'s outermost operation
        ByExpr,
        // `let p = e`, a link of the condition of `if` or `while`
        LetExpr,
        AssignExpr,
        RangeExpr,
        CastExpr,
        CallExpr,
        MethodCall,
        FieldExpr,
        IndexExpr,
        TryExpr,
        WithPerms,
        WitnessExpr,
        Args,
        ComputeProof,
        NamedPerms,
        PermEntry,
        // `macro fn name(..) -> R { .. }` (`macro.fn`): a `MacroWord`, then
        // the children of a `FnItem`
        MacroItem,
        // the word `macro` before `fn`
        MacroWord,
        // `derive X using m;` (`macro.derive`): a `DeriveWord`, the trait's
        // `PathType`, `using`, the macro's `PathType`
        DeriveItem,
        // the word `derive` of a `DeriveItem`
        DeriveWord,
        // code between backquotes (`macro.template`)
        TemplateExpr,
        // `$name` or `$( e )` in a template (`macro.template.splice`)
        Splice,
        // `$for p in e { .. }`, `$if c { .. } else { .. }` or
        // `$match v { .. }` in a template (`macro.template.fill`); the
        // keyword after `$` says which
        Fill,
    }
}

impl Kind {
    pub fn is_type_node(self) -> bool {
        matches!(
            self,
            Self::PathType
                | Self::RefType
                | Self::ProofType
                | Self::ArrayType
                | Self::SliceType
                | Self::TupleType
                | Self::FnType
                | Self::ClosureType
                | Self::NeverType
                | Self::ArrowType
                | Self::QualifiedType
        )
    }
}
