module

public import EigeniusTheory.TypeTheory.Environment

/-!
# Typing

Chapter 2, Sections 2.1–2.5 and 2.7 (`def:mltt-judgements`, `def:mltt-context`,
`def:mltt-subsumption`, and the rules of `fig:mltt-structural`, `fig:mltt-pi-sigma`,
`fig:mltt-universes`, `fig:mltt-subsumption`, `fig:mltt-identity`, and
`fig:mltt-environment`).

The three judgment forms of `def:mltt-judgements`, context well-formedness `Γ ctx`, typing
`Γ ⊢ a : A`, and subsumption `Γ ⊢ A ⊑ B`, are defined together. They are one inductive family
`Derivable` over the judgment shapes `Judgment`, so that an induction over derivations is the
induction of one family; `WfCtx`, `HasType`, and `Sub` name the three forms. The judgments are
relative to a global environment `E`, which Rule `Const` consults; a rule set `S` of computation
rules, which Rules `Conv` and `S-Conv` consult through definitional equality, and which is
`E.rules` for an environment; and the number `U` of level parameters
in scope, which Rule `Sort` consults. Contexts are lists of types, innermost first, so the type
of the variable `i` is the `i`-th entry lifted over the entries up to it.

Rules `Class-Ent` and `Class-Sub` of Chapter 5 (Sections 5.5 and 5.6) are base cases of
subsumption between the classes and `Entity` of a class system of the environment. The rules of
the joins and singletons of Chapter 5 (Section 5.7) are Rule `Sing-I`, a typing rule, and Rules
`Join-I`, `Join-L`, and `Sing-Sub`, subsumption rules. `Sing-Sub` leads into graph types: types
definitionally equal to a constant of a class system applied to arguments or to a record type.
`Join-L` leads into join targets, the graph types that are graph data (`Env.IsJoinTarget`): a
class, `Entity`, a join, a refinement, a singleton over graph data, or a record type whose field
types are, hereditarily, graph data. Into a record type with a field that is not graph data (a
proposition, a `Π`-type, a universe) it is not formalized, because proof agreement
(`lem:mltt-k0-sorts`, `KProofs.lean`) is open for a term of a join projected at such a field.

Rule `Π-Prop` is the instance of `Π-F` at a proposition and is derived. Rule `PI` of
`fig:mltt-prop` is derived from the axiom `irrel` of the environment (`Irrel.lean`). Rule `Const`
requires the levels at which a constant is instantiated to be well formed in scope, as Rule
`Sort` requires of the level of a universe.
-/

@[expose] public section

namespace Eigenius

open Term

/-- A context (`def:mltt-context`): the types of the variables in scope, innermost first. -/
abbrev Ctx : Type := List Term

namespace Ctx

/-- `(x:A) ∈ Γ` with de Bruijn indices: the variable `i` has the `i`-th entry of `Γ` as its type,
lifted over the `i + 1` entries up to and including its own. -/
inductive Lookup : Ctx → Nat → Term → Prop
  | zero {Γ : Ctx} {A : Term} : Lookup (A :: Γ) 0 A.lift
  | succ {Γ : Ctx} {i : Nat} {A B : Term} : Lookup Γ i A → Lookup (B :: Γ) (i + 1) A.lift

end Ctx

/-- The shapes of the three judgment forms (`def:mltt-judgements`): `Γ ctx`, `Γ ⊢ a : A`, and
`Γ ⊢ A ⊑ B`. -/
inductive Judgment where
  | ctx (Γ : Ctx)
  | typ (Γ : Ctx) (a A : Term)
  | sub (Γ : Ctx) (A B : Term)

/-- The context of a judgment. -/
def Judgment.ctxOf : Judgment → Ctx
  | .ctx Γ => Γ
  | .typ Γ _ _ => Γ
  | .sub Γ _ _ => Γ

/-- The derivable judgments: the rules of `fig:mltt-structural`, `fig:mltt-pi-sigma`,
`fig:mltt-universes`, `fig:mltt-subsumption`, `fig:mltt-identity`, and `fig:mltt-environment`,
as one inductive family over `Judgment`. -/
inductive Derivable (E : Env) (S : RuleSet) (U : Nat) : Judgment → Prop
  /-- Rule `C-Empty`. -/
  | empty : Derivable E S U (.ctx [])
  /-- Rule `C-Ext`. -/
  | ext {Γ : Ctx} {A : Term} {ℓ : Level} :
      Derivable E S U (.typ Γ A (sort ℓ)) → Derivable E S U (.ctx (A :: Γ))
  /-- Rule `Var`. -/
  | var {Γ : Ctx} {i : Nat} {A : Term} :
      Derivable E S U (.ctx Γ) → Γ.Lookup i A → Derivable E S U (.typ Γ (bvar i) A)
  /-- Rule `Conv`. -/
  | conv {Γ : Ctx} {a A B : Term} {ℓ : Level} :
      Derivable E S U (.typ Γ a A) → S.DefEq A B → Derivable E S U (.typ Γ B (sort ℓ)) →
      Derivable E S U (.typ Γ a B)
  /-- Rule `Sub`. -/
  | sub {Γ : Ctx} {a A B : Term} {ℓ : Level} :
      Derivable E S U (.typ Γ a A) → Derivable E S U (.sub Γ A B) →
      Derivable E S U (.typ Γ B (sort ℓ)) → Derivable E S U (.typ Γ a B)
  /-- Rule `Sort`. -/
  | sort {Γ : Ctx} {ℓ : Level} :
      Derivable E S U (.ctx Γ) → ℓ.WF U → Derivable E S U (.typ Γ (sort ℓ) (sort (.succ ℓ)))
  /-- Rule `Const`: a constant at levels of the declared number, well formed in scope, has the
  declared type under the level substitution. -/
  | const {Γ : Ctx} {c : Name} {ls : List Level} {n : Nat} {A : Term} :
      Derivable E S U (.ctx Γ) → E.type? c = some (n, A) → ls.length = n →
      (∀ l ∈ ls, l.WF U) → Derivable E S U (.typ Γ (const c ls) (A.instL ls))
  /-- Rule `Π-F`. -/
  | piF {Γ : Ctx} {A B : Term} {ℓ₁ ℓ₂ : Level} :
      Derivable E S U (.typ Γ A (sort ℓ₁)) → Derivable E S U (.typ (A :: Γ) B (sort ℓ₂)) →
      Derivable E S U (.typ Γ (pi A B) (sort (.imax ℓ₁ ℓ₂)))
  /-- Rule `Π-I`. -/
  | piI {Γ : Ctx} {A b B : Term} :
      Derivable E S U (.typ (A :: Γ) b B) → Derivable E S U (.typ Γ (lam A b) (pi A B))
  /-- Rule `Π-E`. -/
  | piE {Γ : Ctx} {f a A B : Term} :
      Derivable E S U (.typ Γ f (pi A B)) → Derivable E S U (.typ Γ a A) →
      Derivable E S U (.typ Γ (app f a) (B.inst a))
  /-- Rule `Σ-F`. -/
  | sigmaF {Γ : Ctx} {A B : Term} {ℓ₁ ℓ₂ : Level} :
      Derivable E S U (.typ Γ A (sort ℓ₁)) → Derivable E S U (.typ (A :: Γ) B (sort ℓ₂)) →
      Derivable E S U (.typ Γ (sigma A B) (sort (.max ℓ₁ ℓ₂)))
  /-- Rule `Σ-I`. -/
  | sigmaI {Γ : Ctx} {a b A B : Term} {ℓ : Level} :
      Derivable E S U (.typ Γ a A) → Derivable E S U (.typ Γ b (B.inst a)) →
      Derivable E S U (.typ (A :: Γ) B (sort ℓ)) →
      Derivable E S U (.typ Γ (pair a b) (sigma A B))
  /-- Rule `Σ-E₁`. -/
  | sigmaE₁ {Γ : Ctx} {p A B : Term} :
      Derivable E S U (.typ Γ p (sigma A B)) → Derivable E S U (.typ Γ (fst p) A)
  /-- Rule `Σ-E₂`. -/
  | sigmaE₂ {Γ : Ctx} {p A B : Term} :
      Derivable E S U (.typ Γ p (sigma A B)) →
      Derivable E S U (.typ Γ (snd p) (B.inst (fst p)))
  /-- Rule `Ann`. -/
  | ann {Γ : Ctx} {a A : Term} {ℓ : Level} :
      Derivable E S U (.typ Γ A (sort ℓ)) → Derivable E S U (.typ Γ a A) →
      Derivable E S U (.typ Γ (ann a A) A)
  /-- Rule `Id-F`. -/
  | idF {Γ : Ctx} {A a b : Term} {ℓ : Level} :
      Derivable E S U (.typ Γ A (sort ℓ)) → Derivable E S U (.typ Γ a A) →
      Derivable E S U (.typ Γ b A) → Derivable E S U (.typ Γ (ident A a b) (sort .zero))
  /-- Rule `Id-I`. -/
  | idI {Γ : Ctx} {a A : Term} :
      Derivable E S U (.typ Γ a A) → Derivable E S U (.typ Γ (refl a) (ident A a a))
  /-- Rule `Id-E`. The motive has the type `Π y:A. Id A a y → Sort v` for the base point `a`
  of the term. -/
  | idE {Γ : Ctx} {a C d b p A : Term} {v : Level} :
      Derivable E S U (.typ Γ C (pi A (pi (ident A.lift a.lift (bvar 0)) (sort v)))) →
      Derivable E S U (.typ Γ d (app (app C a) (refl a))) →
      Derivable E S U (.typ Γ b A) → Derivable E S U (.typ Γ p (ident A a b)) →
      Derivable E S U (.typ Γ (jelim a C d b p) (app (app C b) p))
  /-- Rule `S-Conv`. -/
  | subConv {Γ : Ctx} {A B : Term} {ℓ ℓ' : Level} :
      S.DefEq A B → Derivable E S U (.typ Γ A (sort ℓ)) → Derivable E S U (.typ Γ B (sort ℓ')) →
      Derivable E S U (.sub Γ A B)
  /-- Rule `S-Cum`, between universes at well-formed levels in the order of cumulativity, so
  that `Prop` lies below no type universe. -/
  | subCum {Γ : Ctx} {m n : Level} :
      Derivable E S U (.ctx Γ) → m.CumLe n → m.WF U → n.WF U →
      Derivable E S U (.sub Γ (sort m) (sort n))
  /-- Rule `S-Trans`, through a type. -/
  | subTrans {Γ : Ctx} {A B C : Term} {ℓ : Level} :
      Derivable E S U (.sub Γ A B) → Derivable E S U (.typ Γ B (sort ℓ)) →
      Derivable E S U (.sub Γ B C) → Derivable E S U (.sub Γ A C)
  /-- Rule `S-Π`, between types: the domains convertible, covariant in the codomain, with the
  codomains compared under the domain of the right side. -/
  | subPi {Γ : Ctx} {A A' B B' : Term} {ℓ ℓ' : Level} :
      S.DefEq A A' → Derivable E S U (.sub (A' :: Γ) B B') →
      Derivable E S U (.typ Γ (pi A B) (sort ℓ)) → Derivable E S U (.typ Γ (pi A' B') (sort ℓ')) →
      Derivable E S U (.sub Γ (pi A B) (pi A' B'))
  /-- Rule `Class-Ent` (Chapter 5, Section 5.5): every class lies below `Entity`. -/
  | subClassEnt {Γ : Ctx} {C e : Name} :
      Derivable E S U (.ctx Γ) → E.KGClass S C e →
      Derivable E S U (.sub Γ (const C []) (const e []))
  /-- Rule `Class-Sub` (Chapter 5, Section 5.5): declared subclassing, along `⊑*`. -/
  | subClassSub {Γ : Ctx} {C D : Name} :
      Derivable E S U (.ctx Γ) → E.KGAnc S C D →
      Derivable E S U (.sub Γ (const C []) (const D []))
  /-- Rule `Sing-I` (Chapter 5, Section 5.7): an element of a type is an element of its singleton
  formed over the type. -/
  | singI {Γ : Ctx} {a T : Term} {s : Name} {l : Level} :
      E.KGSing S s → Derivable E S U (.typ Γ a T) → Derivable E S U (.typ Γ T (sort (.succ l))) →
      Derivable E S U (.typ Γ a (mkSing s l T a))
  /-- Rule `Join-I` (Chapter 5, Section 5.7): each of two types lies below their join. -/
  | subJoinI {Γ : Ctx} {T T₁ T₂ : Term} {j : Name} {l : Level} :
      E.KGJoin S j → Derivable E S U (.typ Γ T₁ (sort (.succ l))) →
      Derivable E S U (.typ Γ T₂ (sort (.succ l))) → (T = T₁ ∨ T = T₂) →
      Derivable E S U (.sub Γ T (mkJoin j l T₁ T₂))
  /-- Rule `Join-L` (Chapter 5, Section 5.7), into a join target: a join lies below a type above
  both of its types that is graph data (`IsJoinTarget`): a class, `Entity`, a join, a
  refinement, a singleton over graph data, or a record type whose field types are graph data. -/
  | subJoinL {Γ : Ctx} {T₁ T₂ B : Term} {j : Name} {l : Level} :
      E.KGJoin S j → Derivable E S U (.typ Γ T₁ (sort (.succ l))) →
      Derivable E S U (.typ Γ T₂ (sort (.succ l))) → E.IsJoinTarget S B →
      Derivable E S U (.sub Γ T₁ B) → Derivable E S U (.sub Γ T₂ B) →
      Derivable E S U (.sub Γ (mkJoin j l T₁ T₂) B)
  /-- Rule `Sing-Sub` (Chapter 5, Section 5.7), into a graph type: a singleton lies below a graph
  type above the type it is formed over. -/
  | subSing {Γ : Ctx} {T a B : Term} {s : Name} {l : Level} :
      E.KGSing S s → Derivable E S U (.typ Γ a T) → Derivable E S U (.typ Γ T (sort (.succ l))) →
      E.IsGraphType S B → Derivable E S U (.sub Γ T B) →
      Derivable E S U (.sub Γ (mkSing s l T a) B)
  /-- Rule `Rec-F` (empty record type, Chapter 5, Section 5.4): `⟨⟩_w : Sort (w+2)`. -/
  | recEmptyF {Γ : Ctx} {w : Level} :
      Derivable E S U (.ctx Γ) → w.WF U →
      Derivable E S U (.typ Γ (recEmpty w) (sort (.succ (.succ w))))
  /-- Rule `Rec-F` (field extension, Chapter 5, Section 5.4): `⟨l : A, R⟩_w : Sort (w+2)` when
  `A : Sort u` with `u ≤ w+1`, `R : Sort (w+2)` under `A`, and `l` is fresh in `R`. -/
  | recConsF {Γ : Ctx} {l : Name} {A R : Term} {u w : Level} :
      Derivable E S U (.typ Γ A (sort u)) → u ≤ .succ w →
      Derivable E S U (.typ (A :: Γ) R (sort (.succ (.succ w)))) → R.IsRecTy w →
      l ∉ R.recLabels → Derivable E S U (.typ Γ (recCons l A R) (sort (.succ (.succ w))))
  /-- Rule `Rec-I` (empty record literal): `⟨⟩ : ⟨⟩_w`. -/
  | rvalEmpty {Γ : Ctx} {w : Level} :
      Derivable E S U (.ctx Γ) → w.WF U → Derivable E S U (.typ Γ rvalEmpty (recEmpty w))
  /-- Rule `Rec-I` (head field match): `⟨l = a, r⟩ : ⟨l : A, R⟩_w`. -/
  | rvalConsHit {Γ : Ctx} {l : Name} {a r A R : Term} {w : Level} :
      Derivable E S U (.typ Γ a A) → Derivable E S U (.typ Γ r (R.inst a)) →
      Derivable E S U (.typ Γ (recCons l A R) (sort (.succ (.succ w)))) →
      Derivable E S U (.typ Γ (rvalCons l a r) (recCons l A R))
  /-- Rule `Rec-I` (width-inclusive extra field): `⟨l = a, r⟩ : R` when `l ∉ labels(R)` and `a`
  inhabits a type of `Sort u` with `u ≤ w+1`. -/
  | rvalConsExtra {Γ : Ctx} {l : Name} {a r T R : Term} {u w : Level} :
      Derivable E S U (.typ Γ a T) → Derivable E S U (.typ Γ T (sort u)) → u ≤ .succ w →
      Derivable E S U (.typ Γ r R) → R.IsRecTy w → l ∉ R.recLabels →
      Derivable E S U (.typ Γ (rvalCons l a r) R)
  /-- Rule `Rec-E` (record projection, Chapter 5, Section 5.4): `r.l : A_l[r.k/k]`. -/
  | recE {Γ : Ctx} {r R A : Term} {l : Name} {w : Level} :
      Derivable E S U (.typ Γ r R) → R.IsRecTy w → recFieldType? r l R = some A →
      Derivable E S U (.typ Γ (proj r l) A)
  /-- Rule `Rec-Sub` (dependent width, depth, and reordering record subsumption, Chapter 5,
  Section 5.4). -/
  | subRec {Γ : Ctx} {w w' : Level} {fs fs' : List (Name × Term)} :
      Derivable E S U (.typ Γ (mkRecTy w fs) (sort (.succ (.succ w)))) →
      Derivable E S U (.typ Γ (mkRecTy w' fs') (sort (.succ (.succ w')))) → w ≤ w' →
      (∀ (j : Nat) (l : Name) (A' : Term), fs'[j]? = some (l, A') → l ∈ fs.map Prod.fst) →
      (∀ (j : Nat) (l : Name) (A' : Term) (i : Nat) (A : Term),
        fs'[j]? = some (l, A') → fs[i]? = some (l, A) →
        Derivable E S U (.sub (recTel fs ++ Γ) (A.liftN (fs.length - i))
          (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)))) →
      Derivable E S U (.sub Γ (mkRecTy w fs) (mkRecTy w' fs'))
  /-- `def:kg-class-type`: every declared class is an inhabitant of `Class`. -/
  | classMem {Γ : Ctx} {C cls : Name} :
      Derivable E S U (.ctx Γ) → E.KGClassCls S C cls →
      Derivable E S U (.typ Γ (const C []) (const cls []))
  /-- `def:kg-class-type`: `Class ⊑ Set`, so every `X : Class` is a type in `Set`. -/
  | subClassSet {Γ : Ctx} {cls : Name} :
      Derivable E S U (.ctx Γ) → E.KGCls S cls →
      Derivable E S U (.sub Γ (const cls []) (sort (.succ .zero)))
  /-- `def:kg-class-type`: every `X : Class` lies below `Entity`. -/
  | subClassVar {Γ : Ctx} {X : Term} {cls e : Name} :
      E.KGClassEnt S cls e → Derivable E S U (.typ Γ X (const cls [])) →
      Derivable E S U (.sub Γ X (const e []))
  /-- Rule `Ref-Sub` (Chapter 5, Section 5.6): refinement subsumption on `R ∧ ⋀ cs`. -/
  | subRef {Γ : Ctx} {r : Name} {l l' w w' : Level} {R R' : Term} {cs cs' : List Name} :
      E.KGRef S r → l.WF U → l'.WF U → R.IsRecTy w → R'.IsRecTy w' → cs ≠ [] → cs' ≠ [] →
      (∀ C ∈ cs, E.KGClassIn S C r) → (∀ C ∈ cs', E.KGClassIn S C r) →
      Derivable E S U (.typ Γ R (sort (.succ l))) →
      Derivable E S U (.typ Γ R' (sort (.succ l'))) →
      Derivable E S U (.sub Γ R R') → (∀ D' ∈ cs', ∃ D ∈ cs, E.KGAnc S D D') →
      Derivable E S U (.sub Γ (mkRefs r l R cs) (mkRefs r l' R' cs'))

/-- `Γ ctx` (`def:mltt-judgements`). -/
abbrev WfCtx (E : Env) (S : RuleSet) (U : Nat) (Γ : Ctx) : Prop :=
  Derivable E S U (.ctx Γ)

/-- `Γ ⊢ a : A` (`def:mltt-judgements`); `Γ ⊢ A : Sort ℓ` is the case `a := A`,
`A := Sort ℓ`. -/
abbrev HasType (E : Env) (S : RuleSet) (U : Nat) (Γ : Ctx) (a A : Term) : Prop :=
  Derivable E S U (.typ Γ a A)

/-- `Γ ⊢ A ⊑ B` (`def:mltt-subsumption`). -/
abbrev Sub (E : Env) (S : RuleSet) (U : Nat) (Γ : Ctx) (A B : Term) : Prop :=
  Derivable E S U (.sub Γ A B)

variable {E : Env} {S : RuleSet} {U : Nat}

/-! ### Every judgment has a well-formed context -/

/-- The context of a derivable judgment is well formed, together with all its suffixes: the
statement for the induction over derivations. -/
theorem Derivable.wfCtx_drop {j : Judgment} (h : Derivable E S U j) :
    ∀ n, WfCtx E S U (j.ctxOf.drop n) := by
  induction h with
  | empty => intro n; simp only [Judgment.ctxOf, List.drop_nil]; exact .empty
  | ext hA ih =>
    intro n
    cases n with
    | zero => exact .ext hA
    | succ n => exact ih n
  | var hΓ _ ih => exact ih
  | conv _ _ _ ih _ => exact ih
  | sub _ _ _ ih _ _ => exact ih
  | sort _ _ ih => exact ih
  | const _ _ _ _ ih => exact ih
  | piF _ _ ih _ => exact ih
  | piI _ ih => exact fun n ↦ ih (n + 1)
  | piE _ _ ih _ => exact ih
  | sigmaF _ _ ih _ => exact ih
  | sigmaI _ _ _ ih _ _ => exact ih
  | sigmaE₁ _ ih => exact ih
  | sigmaE₂ _ ih => exact ih
  | ann _ _ ih _ => exact ih
  | idF _ _ _ ih _ _ => exact ih
  | idI _ ih => exact ih
  | idE _ _ _ _ ih _ _ _ => exact ih
  | subConv _ _ _ ih _ => exact ih
  | subCum _ _ _ _ ih => exact ih
  | subTrans _ _ _ ih _ _ => exact ih
  | subPi _ _ _ _ _ ih _ => exact ih
  | subClassEnt _ _ ih => exact ih
  | subClassSub _ _ ih => exact ih
  | singI _ _ _ ih _ => exact ih
  | subJoinI _ _ _ _ ih _ => exact ih
  | subJoinL _ _ _ _ _ _ ih _ _ _ => exact ih
  | subSing _ _ _ _ _ ih _ _ => exact ih
  | recEmptyF _ _ ih => exact ih
  | recConsF _ _ _ _ _ ih _ => exact ih
  | rvalEmpty _ _ ih => exact ih
  | rvalConsHit _ _ _ ih _ _ => exact ih
  | rvalConsExtra _ _ _ _ _ _ ih _ _ => exact ih
  | recE _ _ _ ih => exact ih
  | subRec _ _ _ _ _ ih _ _ => exact ih
  | classMem _ _ ih => exact ih
  | subClassSet _ _ ih => exact ih
  | subClassVar _ _ ih => exact ih
  | subRef _ _ _ _ _ _ _ _ _ _ _ _ _ ih _ _ => exact ih

theorem HasType.wfCtx {Γ : Ctx} {a A : Term} (h : HasType E S U Γ a A) : WfCtx E S U Γ :=
  h.wfCtx_drop 0

theorem Sub.wfCtx {Γ : Ctx} {A B : Term} (h : Sub E S U Γ A B) : WfCtx E S U Γ :=
  h.wfCtx_drop 0

theorem WfCtx.tail {Γ : Ctx} {A : Term} (h : WfCtx E S U (A :: Γ)) : WfCtx E S U Γ :=
  h.wfCtx_drop 1

/-! ### Derived rules -/

/-- Rule `Π-Prop` (`fig:mltt-universes`): the instance of `Π-F` at a proposition, with
`imax ℓ 0 ∼ 0` read through `Conv`. -/
theorem HasType.piProp {Γ : Ctx} {A P : Term} {ℓ : Level}
    (hA : HasType E S U Γ A (Term.sort ℓ)) (hP : HasType E S U (A :: Γ) P (Term.sort .zero)) :
    HasType E S U Γ (Term.pi A P) (Term.sort .zero) :=
  (hA.piF hP).conv (RuleSet.DefEq.sort (Level.imax_zero ℓ)) (Derivable.sort hA.wfCtx trivial)

/-! ### Generation -/

/-- A derivation of `Γ ⊢ Π x:A. B : T` contains derivations of `Γ ⊢ A : Sort ℓ₁` and
`Γ, x:A ⊢ B : Sort ℓ₂`: the rules that conclude a `Π`-type are `Π-F`, `Conv`, and `Sub`. -/
theorem Derivable.pi_inv {j : Judgment} (h : Derivable E S U j) : ∀ {Γ : Ctx} {A B T : Term},
    j = .typ Γ (Term.pi A B) T →
    ∃ ℓ₁ ℓ₂, HasType E S U Γ A (Term.sort ℓ₁) ∧ HasType E S U (A :: Γ) B (Term.sort ℓ₂) := by
  induction h with
  | piF hA hB => intro Γ' A' B' T' heq; cases heq; exact ⟨_, _, hA, hB⟩
  | conv _ _ _ ih _ => intro Γ' A' B' T' heq; cases heq; exact ih rfl
  | sub _ _ _ ih _ _ => intro Γ' A' B' T' heq; cases heq; exact ih rfl
  | singI _ _ _ ih _ => intro Γ' A' B' T' heq; cases heq; exact ih rfl
  | _ => intro Γ' A' B' T' heq; cases heq

theorem HasType.pi_inv {Γ : Ctx} {A B T : Term} (h : HasType E S U Γ (Term.pi A B) T) :
    ∃ ℓ₁ ℓ₂, HasType E S U Γ A (Term.sort ℓ₁) ∧ HasType E S U (A :: Γ) B (Term.sort ℓ₂) :=
  Derivable.pi_inv h rfl

/-- Generation for `Σ`-types. -/
theorem Derivable.sigma_inv {j : Judgment} (h : Derivable E S U j) :
    ∀ {Γ : Ctx} {A B T : Term}, j = .typ Γ (Term.sigma A B) T →
    ∃ ℓ₁ ℓ₂, HasType E S U Γ A (Term.sort ℓ₁) ∧ HasType E S U (A :: Γ) B (Term.sort ℓ₂) := by
  induction h with
  | sigmaF hA hB => intro Γ' A' B' T' heq; cases heq; exact ⟨_, _, hA, hB⟩
  | conv _ _ _ ih _ => intro Γ' A' B' T' heq; cases heq; exact ih rfl
  | sub _ _ _ ih _ _ => intro Γ' A' B' T' heq; cases heq; exact ih rfl
  | singI _ _ _ ih _ => intro Γ' A' B' T' heq; cases heq; exact ih rfl
  | _ => intro Γ' A' B' T' heq; cases heq

theorem HasType.sigma_inv {Γ : Ctx} {A B T : Term} (h : HasType E S U Γ (Term.sigma A B) T) :
    ∃ ℓ₁ ℓ₂, HasType E S U Γ A (Term.sort ℓ₁) ∧ HasType E S U (A :: Γ) B (Term.sort ℓ₂) :=
  Derivable.sigma_inv h rfl

/-- Generation for identity types. -/
theorem Derivable.ident_inv {j : Judgment} (h : Derivable E S U j) :
    ∀ {Γ : Ctx} {A a b T : Term}, j = .typ Γ (Term.ident A a b) T →
    ∃ ℓ, HasType E S U Γ A (Term.sort ℓ) ∧ HasType E S U Γ a A ∧ HasType E S U Γ b A := by
  induction h with
  | idF hA ha hb => intro Γ' A' a' b' T' heq; cases heq; exact ⟨_, hA, ha, hb⟩
  | conv _ _ _ ih _ => intro Γ' A' a' b' T' heq; cases heq; exact ih rfl
  | sub _ _ _ ih _ _ => intro Γ' A' a' b' T' heq; cases heq; exact ih rfl
  | singI _ _ _ ih _ => intro Γ' A' a' b' T' heq; cases heq; exact ih rfl
  | _ => intro Γ' A' a' b' T' heq; cases heq

theorem HasType.ident_inv {Γ : Ctx} {A a b T : Term}
    (h : HasType E S U Γ (Term.ident A a b) T) :
    ∃ ℓ, HasType E S U Γ A (Term.sort ℓ) ∧ HasType E S U Γ a A ∧ HasType E S U Γ b A :=
  Derivable.ident_inv h rfl

/-- Generation for record type extensions. -/
theorem Derivable.recCons_inv {j : Judgment} (h : Derivable E S U j) :
    ∀ {Γ : Ctx} {l : Name} {A R T : Term}, j = .typ Γ (Term.recCons l A R) T →
    ∃ u w, HasType E S U Γ A (Term.sort u) ∧ u ≤ .succ w ∧
      HasType E S U (A :: Γ) R (Term.sort (.succ (.succ w))) ∧ R.IsRecTy w ∧ l ∉ R.recLabels := by
  induction h with
  | recConsF hA hu hR hrec hmem =>
    intro _ _ _ _ _ heq; cases heq; exact ⟨_, _, hA, hu, hR, hrec, hmem⟩
  | conv _ _ _ ih _ => intro _ _ _ _ _ heq; cases heq; exact ih rfl
  | sub _ _ _ ih _ _ => intro _ _ _ _ _ heq; cases heq; exact ih rfl
  | singI _ _ _ ih _ => intro _ _ _ _ _ heq; cases heq; exact ih rfl
  | _ => intro _ _ _ _ _ heq; cases heq

theorem HasType.recCons_inv {Γ : Ctx} {l : Name} {A R T : Term}
    (h : HasType E S U Γ (Term.recCons l A R) T) :
    ∃ u w, HasType E S U Γ A (Term.sort u) ∧ u ≤ .succ w ∧
      HasType E S U (A :: Γ) R (Term.sort (.succ (.succ w))) ∧ R.IsRecTy w ∧ l ∉ R.recLabels :=
  Derivable.recCons_inv h rfl

/-- Generation for empty record types. -/
theorem Derivable.recEmpty_inv {j : Judgment} (h : Derivable E S U j) :
    ∀ {Γ : Ctx} {w : Level} {T : Term}, j = .typ Γ (Term.recEmpty w) T → w.WF U := by
  induction h with
  | recEmptyF _ hw => intro _ _ _ heq; cases heq; exact hw
  | conv _ _ _ ih _ => intro _ _ _ heq; cases heq; exact ih rfl
  | sub _ _ _ ih _ _ => intro _ _ _ heq; cases heq; exact ih rfl
  | singI _ _ _ ih _ => intro _ _ _ heq; cases heq; exact ih rfl
  | _ => intro _ _ _ heq; cases heq

theorem HasType.recEmpty_inv {Γ : Ctx} {w : Level} {T : Term}
    (h : HasType E S U Γ (Term.recEmpty w) T) : w.WF U :=
  Derivable.recEmpty_inv h rfl

/-! ### Monotonicity in the rule set -/

namespace RuleSet

variable {S' : RuleSet}

theorem Red.mono (hS : ∀ {t u}, S.R t u → S'.R t u) {a b : Term} (h : S.Red a b) :
    S'.Red a b := by
  induction h with
  | beta A b a => exact .beta A b a
  | fstPair a b => exact .fstPair a b
  | sndPair a b => exact .sndPair a b
  | annE a A => exact .annE a A
  | jRefl a C d b a' => exact .jRefl a C d b a'
  | rule hR => exact .rule (hS hR)
  | pi₁ _ ih => exact .pi₁ ih
  | pi₂ _ ih => exact .pi₂ ih
  | lam₁ _ ih => exact .lam₁ ih
  | lam₂ _ ih => exact .lam₂ ih
  | app₁ _ ih => exact .app₁ ih
  | app₂ _ ih => exact .app₂ ih
  | sigma₁ _ ih => exact .sigma₁ ih
  | sigma₂ _ ih => exact .sigma₂ ih
  | pair₁ _ ih => exact .pair₁ ih
  | pair₂ _ ih => exact .pair₂ ih
  | fst₁ _ ih => exact .fst₁ ih
  | snd₁ _ ih => exact .snd₁ ih
  | ident₁ _ ih => exact .ident₁ ih
  | ident₂ _ ih => exact .ident₂ ih
  | ident₃ _ ih => exact .ident₃ ih
  | refl₁ _ ih => exact .refl₁ ih
  | jelim₀ _ ih => exact .jelim₀ ih
  | jelim₁ _ ih => exact .jelim₁ ih
  | jelim₂ _ ih => exact .jelim₂ ih
  | jelim₃ _ ih => exact .jelim₃ ih
  | jelim₄ _ ih => exact .jelim₄ ih
  | ann₁ _ ih => exact .ann₁ ih
  | ann₂ _ ih => exact .ann₂ ih
  | projHit l a r => exact .projHit l a r
  | projMiss hne a r => exact .projMiss hne a r
  | recCons₁ _ ih => exact .recCons₁ ih
  | recCons₂ _ ih => exact .recCons₂ ih
  | rvalCons₁ _ ih => exact .rvalCons₁ ih
  | rvalCons₂ _ ih => exact .rvalCons₂ ih
  | proj₁ _ ih => exact .proj₁ ih

theorem RedStar.mono (hS : ∀ {t u}, S.R t u → S'.R t u) {a b : Term} (h : S.RedStar a b) :
    S'.RedStar a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.tail (Red.mono hS h)

/-- Definitional equality is monotone in the rule set. -/
theorem DefEq.mono (hS : ∀ {t u}, S.R t u → S'.R t u) {a b : Term} (h : S.DefEq a b) :
    S'.DefEq a b := by
  obtain ⟨a', b', ha, hb, h⟩ := h
  exact ⟨a', b', RedStar.mono hS ha, RedStar.mono hS hb, h⟩

end RuleSet

/-! ### Environment weakening -/

/-- An environment extended at the end keeps every declaration in force. -/
theorem Env.find?_append {E E' : Env} {c : Name} {d : Decl} (h : E.find? c = some d) :
    (E ++ E').find? c = some d := by
  unfold Env.find? at h ⊢
  rw [List.find?_append, h, Option.some_or]

theorem Env.type?_append {E E' : Env} {c : Name} {x : Nat × Term} (h : E.type? c = some x) :
    (E ++ E').type? c = some x := by
  unfold Env.type? at h ⊢
  obtain ⟨d, hd, hdx⟩ := Option.bind_eq_some_iff.mp h
  rw [Env.find?_append hd]
  exact hdx

/-- A constant declared at the type `Set` with no level parameters, as a class and `Entity`
are, is a type of `Set`. -/
theorem HasType.const_set {Γ : Ctx} {C : Name} (hΓ : WfCtx E S U Γ)
    (h : E.type? C = some (0, Term.sort (.succ .zero))) :
    HasType E S U Γ (Term.const C []) (Term.sort (.succ .zero)) :=
  .const hΓ h rfl (by simp)

/-- A type whose reduct is a constant applied to arguments keeps such a reduct under lifting. -/
theorem RuleSet.DefEq.liftN_mkApp_const {B : Term} {c : Name} {ls : List Level}
    {as : List Term} (h : S.DefEq B (Term.mkApp (Term.const c ls) as)) (n k : Nat) :
    S.DefEq (B.liftN n k) (Term.mkApp (Term.const c ls) (as.map fun a ↦ a.liftN n k)) := by
  have := RuleSet.DefEq.liftN h n k
  rwa [Term.mkApp_liftN] at this

/-- A type whose reduct is a constant applied to arguments keeps such a reduct under
substitution. -/
theorem RuleSet.DefEq.inst_mkApp_const {B : Term} {c : Name} {ls : List Level}
    {as : List Term} (h : S.DefEq B (Term.mkApp (Term.const c ls) as)) (e : Term) (k : Nat) :
    S.DefEq (B.inst e k) (Term.mkApp (Term.const c ls) (as.map fun a ↦ a.inst e k)) := by
  have := RuleSet.DefEq.inst h (RuleSet.DefEq.refl e) k
  rwa [Term.mkApp_inst] at this

/-- A join of two types of `Sort (l+1)` is a type of `Sort (l+1)`. -/
theorem HasType.mkJoin_sort {Γ : Ctx} {j : Name} {l : Level} {T₁ T₂ : Term}
    (hj : E.KGJoin S j) (hl : l.WF U) (hT₁ : HasType E S U Γ T₁ (Term.sort (.succ l)))
    (hT₂ : HasType E S U Γ T₂ (Term.sort (.succ l))) :
    HasType E S U Γ (Term.mkJoin j l T₁ T₂) (Term.sort (.succ l)) := by
  have hc := Derivable.const (ls := [l]) hT₁.wfCtx hj.type? rfl (by simpa using hl)
  have h₁ := Derivable.piE hc hT₁
  exact Derivable.piE h₁ hT₂

/-- A singleton formed over a type of `Sort (l+1)` is a type of `Sort (l+1)`. -/
theorem HasType.mkSing_sort {Γ : Ctx} {s : Name} {l : Level} {T a : Term}
    (hs : E.KGSing S s) (hl : l.WF U) (hT : HasType E S U Γ T (Term.sort (.succ l)))
    (ha : HasType E S U Γ a T) :
    HasType E S U Γ (Term.mkSing s l T a) (Term.sort (.succ l)) := by
  have hc := Derivable.const (ls := [l]) hT.wfCtx hs.type? rfl (by simpa using hl)
  have h₁ : HasType E S U Γ (app (const s [l]) T) (pi T (Term.sort (.succ l))) := by
    simpa [KGDecl.singType, instL, Level.inst, inst] using Derivable.piE hc hT
  exact Derivable.piE h₁ ha

/-- A refinement `ref A C` of `A : Sort (l+1)` by `C : Set` is a type of `Sort (l+1)`. -/
theorem HasType.mkRef_sort {Γ : Ctx} {r : Name} {l : Level} {A C : Term}
    (hr : E.KGRef S r) (hl : l.WF U) (hA : HasType E S U Γ A (Term.sort (.succ l)))
    (hC : HasType E S U Γ C (Term.sort (.succ .zero))) :
    HasType E S U Γ (Term.mkRef r l A C) (Term.sort (.succ l)) := by
  have hc := Derivable.const (ls := [l]) hA.wfCtx hr.type? rfl (by simpa using hl)
  have h₁ : HasType E S U Γ (app (const r [l]) A)
      (pi (Term.sort (.succ .zero)) (Term.sort (.succ l))) := by
    simpa [KGDecl.refType, instL, Level.inst, inst] using Derivable.piE hc hA
  exact Derivable.piE h₁ hC

/-- An iterated refinement `R ∧ ⋀ cs` is a type of `Sort (l+1)`. -/
theorem HasType.mkRefs_sort {Γ : Ctx} {r : Name} {l : Level} {R : Term}
    (hr : E.KGRef S r) (hl : l.WF U) (hR : HasType E S U Γ R (Term.sort (.succ l))) :
    ∀ {cs : List Name}, (∀ C ∈ cs, E.KGClassIn S C r) →
      HasType E S U Γ (Term.mkRefs r l R cs) (Term.sort (.succ l))
  | [], _ => hR
  | C :: cs, hcs =>
    HasType.mkRef_sort hr hl
      (HasType.mkRefs_sort hr hl hR (cs := cs) fun D hD ↦ hcs D (List.mem_cons_of_mem _ hD))
      (HasType.const_set hR.wfCtx (hcs C (List.mem_cons_self ..)).type?_class)

/-- `def:kg-class-type`: every term of type `Class` is a type in `Set`. -/
theorem HasType.classSet {Γ : Ctx} {X : Term} {cls : Name}
    (hcls : E.KGCls S cls) (hX : HasType E S U Γ X (Term.const cls [])) :
    HasType E S U Γ X (Term.sort (.succ .zero)) :=
  hX.sub (.subClassSet hX.wfCtx hcls) (.sort hX.wfCtx trivial)

theorem Env.IsGraphType.mono {E' : Env} {S' : RuleSet}
    (hS : ∀ {t u}, S.R t u → S'.R t u) (hK : E.KGLe E' S') {B : Term}
    (h : E.IsGraphType S B) : E'.IsGraphType S' B := by
  cases h with
  | kgConst hB hc => exact .kgConst (RuleSet.DefEq.mono hS hB) (hc.mono hK)
  | recTy hB hR => exact .recTy (RuleSet.DefEq.mono hS hB) hR

theorem Env.IsJoinTarget.mono {E' : Env} {S' : RuleSet}
    (hS : ∀ {t u}, S.R t u → S'.R t u) (hK : E.KGLe E' S') {B : Term}
    (h : E.IsJoinTarget S B) : E'.IsJoinTarget S' B := by
  cases h with
  | mk hB hD => exact .mk (RuleSet.DefEq.mono hS hB) (hD.mono hK)

theorem Env.TypeSort.mono {E' : Env} {S' : RuleSet}
    (hS : ∀ {t u}, S.R t u → S'.R t u) (hK : E.KGLe E' S') {k1 : Bool} {D : Term} {ℓ : Level}
    (h : E.TypeSort S U k1 D ℓ) : E'.TypeSort S' U k1 D ℓ := by
  rcases h with ⟨hD, hℓ⟩ | ⟨hk, rfl, cls, hc, hD⟩
  · exact Or.inl ⟨RuleSet.DefEq.mono hS hD, hℓ⟩
  · exact Or.inr ⟨hk, rfl, cls, hc.mono hK, RuleSet.DefEq.mono hS hD⟩

/-- A constant of a class system in force has no rules. -/
theorem Env.arity_kg {E : Env} {c : Name} {k : KGDecl} (h : E.find? c = some (.kg k)) :
    E.arity c = none := by
  simp [Env.arity, h]

/-- An environment extended at the end keeps its class systems, whose constants have no rules
there. -/
theorem Env.KGLe.append {E E' : Env} : E.KGLe (E ++ E') (E ++ E').rules :=
  fun _ _ h ↦ ⟨Env.find?_append h, Env.arity_kg (Env.find?_append h)⟩

/-- The class systems of an environment are in force in it, with no rules. -/
theorem Env.KGLe.refl {E : Env} : E.KGLe E E.rules :=
  fun _ _ h ↦ ⟨h, Env.arity_kg h⟩

theorem Env.body?_append {E E' : Env} {c : Name} {t : Term} (h : E.body? c = some t) :
    (E ++ E').body? c = some t := by
  unfold Env.body? at h ⊢
  obtain ⟨d, hd, hdt⟩ := Option.bind_eq_some_iff.mp h
  rw [Env.find?_append hd]
  exact hdt

/-- Environment weakening (`lem:mltt-env-weakening`), in the form that covers the declarations
and the rule set: a judgment holds in every environment whose lookups and class systems extend
the given one, under every rule set that contains the given one. The rules that consult the
environment are `Const`, through `type?`, `Conv` and `S-Conv`, through definitional equality,
and the rules of the class system (Chapter 5), through its declarations. -/
theorem Derivable.mono {E' : Env} {S' : RuleSet}
    (hE : ∀ c x, E.type? c = some x → E'.type? c = some x) (hS : ∀ {t u}, S.R t u → S'.R t u)
    (hK : E.KGLe E' S') {j : Judgment} (h : Derivable E S U j) : Derivable E' S' U j := by
  induction h with
  | empty => exact .empty
  | ext _ ih => exact .ext ih
  | var _ hi ih => exact .var ih hi
  | conv _ hAB _ ih₁ ih₂ => exact .conv ih₁ (RuleSet.DefEq.mono hS hAB) ih₂
  | sub _ _ _ ih₁ ih₂ ih₃ => exact .sub ih₁ ih₂ ih₃
  | sort _ hℓ ih => exact .sort ih hℓ
  | const _ hc hlen hls ih => exact .const ih (hE _ _ hc) hlen hls
  | piF _ _ ih₁ ih₂ => exact .piF ih₁ ih₂
  | piI _ ih => exact .piI ih
  | piE _ _ ih₁ ih₂ => exact .piE ih₁ ih₂
  | sigmaF _ _ ih₁ ih₂ => exact .sigmaF ih₁ ih₂
  | sigmaI _ _ _ ih₁ ih₂ ih₃ => exact .sigmaI ih₁ ih₂ ih₃
  | sigmaE₁ _ ih => exact .sigmaE₁ ih
  | sigmaE₂ _ ih => exact .sigmaE₂ ih
  | ann _ _ ih₁ ih₂ => exact .ann ih₁ ih₂
  | idF _ _ _ ih₁ ih₂ ih₃ => exact .idF ih₁ ih₂ ih₃
  | idI _ ih => exact .idI ih
  | idE _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact .idE ih₁ ih₂ ih₃ ih₄
  | subConv hAB _ _ ih₁ ih₂ => exact .subConv (RuleSet.DefEq.mono hS hAB) ih₁ ih₂
  | subCum _ hmn hm hn ih => exact .subCum ih hmn hm hn
  | subTrans _ _ _ ih₁ ih₂ ih₃ => exact .subTrans ih₁ ih₂ ih₃
  | subPi hAA _ _ _ ih₁ ih₂ ih₃ => exact .subPi (RuleSet.DefEq.mono hS hAA) ih₁ ih₂ ih₃
  | subClassEnt _ hC ih => exact .subClassEnt ih (hC.mono hK)
  | subClassSub _ hC ih => exact .subClassSub ih (hC.mono hK)
  | singI hs _ _ ih₁ ih₂ => exact .singI (hs.mono hK) ih₁ ih₂
  | subJoinI hj _ _ hT ih₁ ih₂ => exact .subJoinI (hj.mono hK) ih₁ ih₂ hT
  | subJoinL hj _ _ hB _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact .subJoinL (hj.mono hK) ih₁ ih₂ (hB.mono hS hK) ih₃ ih₄
  | subSing hs _ _ hB _ ih₁ ih₂ ih₃ =>
    exact .subSing (hs.mono hK) ih₁ ih₂ (hB.mono hS hK) ih₃
  | recEmptyF _ hw ih => exact .recEmptyF ih hw
  | recConsF _ hu _ hR hmem ih₁ ih₂ => exact .recConsF ih₁ hu ih₂ hR hmem
  | rvalEmpty _ hw ih => exact .rvalEmpty ih hw
  | rvalConsHit _ _ _ ih₁ ih₂ ih₃ => exact .rvalConsHit ih₁ ih₂ ih₃
  | rvalConsExtra _ _ hu _ hR hmem ih₁ ih₂ ih₃ => exact .rvalConsExtra ih₁ ih₂ hu ih₃ hR hmem
  | recE _ hR hf ih => exact .recE ih hR hf
  | subRec _ _ hw hsub _ ih₁ ih₂ ih₃ => exact .subRec ih₁ ih₂ hw hsub ih₃
  | classMem _ hc ih => exact .classMem ih (hc.mono hK)
  | subClassSet _ hc ih => exact .subClassSet ih (hc.mono hK)
  | subClassVar hc _ ih => exact .subClassVar (hc.mono hK) ih
  | subRef hr hl hl' hR hR' hcs hcs' hC hC' _ _ _ hanc ih₁ ih₂ ih₃ =>
    exact .subRef (hr.mono hK) hl hl' hR hR' hcs hcs' (fun C h ↦ (hC C h).mono hK)
      (fun C h ↦ (hC' C h).mono hK) ih₁ ih₂ ih₃ fun D' hD' ↦
        let ⟨D, hD, h⟩ := hanc D' hD'; ⟨D, hD, h.mono hK⟩

/-- A declaration in force stays in force under extension at the end. -/
theorem Env.InForce.append {E E' : Env} {d : IndDecl} (h : E.InForce d) : (E ++ E').InForce d :=
  ⟨Env.find?_append h.1, Env.find?_append h.2.1, fun c hc ↦ Env.find?_append (h.2.2 c hc)⟩

/-- The rules of an environment are rules of every extension at the end. -/
theorem Env.rules_append {E E' : Env} {t u : Term} (h : E.rules.R t u) : (E ++ E').rules.R t u := by
  rcases h with ⟨c, ls, body, hb, hcl, ht, hu⟩ | ⟨d, hin, hcl, hdist, hι⟩
  · exact Or.inl ⟨c, ls, body, Env.body?_append hb, hcl, ht, hu⟩
  · exact Or.inr ⟨d, hin.append, hcl, hdist, hι⟩

/-- Environment weakening (`lem:mltt-env-weakening`) for an environment extended at the end:
every judgment over `E` holds over `E ++ E'`, with the rules of the extension added. -/
theorem Derivable.env_weakening {E' : Env} {j : Judgment} (h : Derivable E E.rules U j) :
    Derivable (E ++ E') (E ++ E').rules U j :=
  h.mono (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append

end Eigenius
