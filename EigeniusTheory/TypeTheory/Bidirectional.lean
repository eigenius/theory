module

public import EigeniusTheory.TypeTheory.Narrowing
public import EigeniusTheory.TypeTheory.Erasure

/-!
# The bidirectional fragments K₀ and K₁

Chapter 2, Section 2.9.3 (`def:mltt-k0`, with the rules of `fig:mltt-bidir`).

`Bidir` is the bidirectional system: inference `Γ ⊢ a ⇒ A`, checking `Γ ⊢ a ⇐ A`, and the
subsumption relation `A ⊑_K B` of `def:mltt-k0` (2), as one inductive family over the judgment
shapes `KJudgment`. The flag `k1` selects the fragment: with `false` the family is K₀, with
`true` it is K₁, whose additional rules are the `Π`-case of subsumption, with joinable domains,
Rules `Class-Ent` and `Class-Sub` of Chapter 5, at types definitionally equal to classes and
`Entity` of a class system of the environment, and the rules of the joins and singletons of
Chapter 5 (Section 5.7): `Sing-I` and `Join-I` in checking, and `Join-I`, `Join-L`, and
`Sing-Sub` in subsumption. `Sing-Sub` leads into graph types, whose reducts are constants of a
class system applied to arguments or record types, and `Join-L` into join targets, the graph
types whose reduct is graph data (`Env.IsJoinTarget`: a class, `Entity`, a join, a refinement, a
singleton over graph data, or a record type whose field types are graph data), so that no join
or singleton lies below a universe, a `Π`-type, or a `Σ`-type. A reduct of a join or a singleton
named in a premise comes with the typings of its components.
K₁ has further the rules of the primitive records of Chapter 5 (Section 5.4): `Rec-F` in
inference (`recEmptyF`, `recConsF`), `Rec-E` (`infProj`), `Rec-I` in checking, at the head field
of the record type and at a field the type does not name (`chkRvalEmpty`, `chkRvalConsHit`,
`chkRvalConsExtra`), and `Rec-Sub` in subsumption, with width, depth, and reordering (`subRec`);
the rules of `Class` (`def:kg-class-type`: `chkClassMem`, `subClassSet`, `subClassVar`); and
`Ref-Sub` of Section 5.6 (`subRef`).
The rules are those of `fig:mltt-bidir` together with the inferring rules for the remaining
formers, with premises in checking mode where the declarative rule has a premise of known type,
and Rule `Chk-Refl` of `def:mltt-k0` (3) in its two cases. The conventions of `def:mltt-k0`
enter as premises: a reduct named in a premise `C ≡ Π x:A. B`, and likewise for `Σ`, `Id`, and
universes, comes with a derivation that it is a type; the expected type of a checking judgment
comes with one; and the substitution in the type of an application is `B[(a : A)/x]`. The
conventions that fix which derivation the model interprets, among the derivations of one
judgment, are not imposed. Rule `Inf-Var` has no context premise; the soundness theorem assumes
a well-formed context, as a kernel does for the context it builds.

Every derivation of K₀ or K₁ is a derivation of the declarative system (`Inf.sound`,
`Chk.sound`, `SubK.sound`): the bidirectional rules erase to declarative ones, with `Conv` at the
named reducts, the annotated substitution of `Inf-App` read through `Ann-→`, and the `Π`-case
of subsumption read through `S-Π`, whose codomain premise is reached by narrowing along
`S-Conv`.
-/

@[expose] public section

namespace Eigenius

open Term

/-- The judgment shapes of the bidirectional systems: `Γ ⊢ a ⇒ A`, `Γ ⊢ a ⇐ A`, and `A ⊑_K B`
in `Γ`. -/
inductive KJudgment where
  | inf (Γ : Ctx) (a A : Term)
  | chk (Γ : Ctx) (a A : Term)
  | sub (Γ : Ctx) (A B : Term)

/-- The derivable judgments of K₀ (`k1 = false`) and K₁ (`k1 = true`) (`def:mltt-k0`). -/
inductive Bidir (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  /-- Rule `Inf-Var`. -/
  | var {Γ : Ctx} {i : Nat} {A : Term} :
      Γ.Lookup i A → Bidir E S U k1 (.inf Γ (bvar i) A)
  /-- Rule `Sort`, inferring. -/
  | sort {Γ : Ctx} {ℓ : Level} :
      ℓ.WF U → Bidir E S U k1 (.inf Γ (sort ℓ) (sort (.succ ℓ)))
  /-- Rule `Const`, inferring. -/
  | const {Γ : Ctx} {c : Name} {ls : List Level} {m : Nat} {A : Term} :
      E.type? c = some (m, A) → ls.length = m → (∀ l ∈ ls, l.WF U) →
      Bidir E S U k1 (.inf Γ (const c ls) (A.instL ls))
  /-- Rule `Π-F`, inferring: the types inferred for the domain and the codomain reduce to
  universes (or `Class` in `K₁`), which are well formed. -/
  | piF {Γ : Ctx} {A B C₁ C₂ : Term} {ℓ₁ ℓ₂ : Level} :
      Bidir E S U k1 (.inf Γ A C₁) → E.TypeSort S U k1 C₁ ℓ₁ →
      Bidir E S U k1 (.inf (A :: Γ) B C₂) → E.TypeSort S U k1 C₂ ℓ₂ →
      Bidir E S U k1 (.inf Γ (pi A B) (sort (.imax ℓ₁ ℓ₂)))
  /-- Rule `Inf-Lam`. -/
  | infLam {Γ : Ctx} {A b B C : Term} {ℓ : Level} :
      Bidir E S U k1 (.inf Γ A C) → E.TypeSort S U k1 C ℓ →
      Bidir E S U k1 (.inf (A :: Γ) b B) → Bidir E S U k1 (.inf Γ (lam A b) (pi A B))
  /-- Rule `Inf-App`: the named reduct `Π x:A. B` is a type, and the type of the application
  is `B[(a : A)/x]`. -/
  | infApp {Γ : Ctx} {f a C A B : Term} {ℓ : Level} :
      Bidir E S U k1 (.inf Γ f C) → S.DefEq C (pi A B) →
      Bidir E S U k1 (.inf Γ (pi A B) (sort ℓ)) → Bidir E S U k1 (.chk Γ a A) →
      Bidir E S U k1 (.inf Γ (app f a) (B.inst (ann a A)))
  /-- Rule `Σ-F`, inferring. -/
  | sigmaF {Γ : Ctx} {A B C₁ C₂ : Term} {ℓ₁ ℓ₂ : Level} :
      Bidir E S U k1 (.inf Γ A C₁) → E.TypeSort S U k1 C₁ ℓ₁ →
      Bidir E S U k1 (.inf (A :: Γ) B C₂) → E.TypeSort S U k1 C₂ ℓ₂ →
      Bidir E S U k1 (.inf Γ (sigma A B) (sort (.max ℓ₁ ℓ₂)))
  /-- Rule `Σ-E₁`, inferring, with the named reduct a type. -/
  | infFst {Γ : Ctx} {p C A B : Term} {ℓ : Level} :
      Bidir E S U k1 (.inf Γ p C) → S.DefEq C (sigma A B) →
      Bidir E S U k1 (.inf Γ (sigma A B) (sort ℓ)) → Bidir E S U k1 (.inf Γ (fst p) A)
  /-- Rule `Σ-E₂`, inferring. -/
  | infSnd {Γ : Ctx} {p C A B : Term} {ℓ : Level} :
      Bidir E S U k1 (.inf Γ p C) → S.DefEq C (sigma A B) →
      Bidir E S U k1 (.inf Γ (sigma A B) (sort ℓ)) →
      Bidir E S U k1 (.inf Γ (snd p) (B.inst (fst p)))
  /-- Rule `Id-F`, inferring, with the endpoints checked. -/
  | idF {Γ : Ctx} {A a b C : Term} {ℓ : Level} :
      Bidir E S U k1 (.inf Γ A C) → E.TypeSort S U k1 C ℓ →
      Bidir E S U k1 (.chk Γ a A) → Bidir E S U k1 (.chk Γ b A) →
      Bidir E S U k1 (.inf Γ (ident A a b) (sort .zero))
  /-- Rule `Id-E`, inferring: the type of the motive reduces to `Π y:A. Id A a y → Sort v`, a
  type, for the base point `a` of the term, which checks against `A`; the remaining premises
  check. -/
  | infJ {Γ : Ctx} {a C d b p T A : Term} {v ℓ : Level} :
      Bidir E S U k1 (.inf Γ C T) →
      S.DefEq T (pi A (pi (ident A.lift a.lift (bvar 0)) (sort v))) →
      Bidir E S U k1 (.inf Γ (pi A (pi (ident A.lift a.lift (bvar 0)) (sort v))) (sort ℓ)) →
      Bidir E S U k1 (.chk Γ a A) →
      Bidir E S U k1 (.chk Γ d (app (app C a) (refl a))) → Bidir E S U k1 (.chk Γ b A) →
      Bidir E S U k1 (.chk Γ p (ident A a b)) →
      Bidir E S U k1 (.inf Γ (jelim a C d b p) (app (app C b) p))
  /-- Rule `Inf-Ann`. -/
  | infAnn {Γ : Ctx} {a A C : Term} {ℓ : Level} :
      Bidir E S U k1 (.inf Γ A C) → E.TypeSort S U k1 C ℓ →
      Bidir E S U k1 (.chk Γ a A) → Bidir E S U k1 (.inf Γ (ann a A) A)
  /-- Rule `Chk-Lam`: the expected type is a type and reduces to `Π x:A'. B`, a type; the
  domain of the abstraction is a type equal to `A'`; the body checks under the abstraction's
  own domain. -/
  | chkLam {Γ : Ctx} {A b C D A' B C' : Term} {ℓ₀ ℓ ℓ' : Level} :
      Bidir E S U k1 (.inf Γ C D) → E.TypeSort S U k1 D ℓ₀ →
      S.DefEq C (pi A' B) → Bidir E S U k1 (.inf Γ (pi A' B) (sort ℓ)) →
      Bidir E S U k1 (.inf Γ A C') → E.TypeSort S U k1 C' ℓ' → S.DefEq A A' →
      Bidir E S U k1 (.chk (A :: Γ) b B) → Bidir E S U k1 (.chk Γ (lam A b) C)
  /-- Rule `Chk-Pair`, with the annotated substitution in the type of the second component. -/
  | chkPair {Γ : Ctx} {a b C D A B : Term} {ℓ₀ ℓ : Level} :
      Bidir E S U k1 (.inf Γ C D) → E.TypeSort S U k1 D ℓ₀ →
      S.DefEq C (sigma A B) → Bidir E S U k1 (.inf Γ (sigma A B) (sort ℓ)) →
      Bidir E S U k1 (.chk Γ a A) → Bidir E S U k1 (.chk Γ b (B.inst (ann a A))) →
      Bidir E S U k1 (.chk Γ (pair a b) C)
  /-- Rule `Chk-Refl` (`def:mltt-k0` (3)): the endpoints are joinable with the argument. -/
  | chkRefl {Γ : Ctx} {a C D A x y : Term} {ℓ₀ ℓ : Level} :
      Bidir E S U k1 (.inf Γ C D) → E.TypeSort S U k1 D ℓ₀ →
      S.DefEq C (ident A x y) → Bidir E S U k1 (.inf Γ (ident A x y) (sort ℓ)) →
      Bidir E S U k1 (.chk Γ a A) → S.DefEq x a → S.DefEq a y →
      Bidir E S U k1 (.chk Γ (refl a) C)
  /-- Rule `Chk-Sub`: the expected type is a type. -/
  | chkSub {Γ : Ctx} {a A B D : Term} {ℓ₀ : Level} :
      Bidir E S U k1 (.inf Γ B D) → E.TypeSort S U k1 D ℓ₀ →
      Bidir E S U k1 (.inf Γ a A) → Bidir E S U k1 (.sub Γ A B) →
      Bidir E S U k1 (.chk Γ a B)
  /-- Subsumption by joinability (`def:mltt-k0` (2)). -/
  | subConv {Γ : Ctx} {A B : Term} : S.DefEq A B → Bidir E S U k1 (.sub Γ A B)
  /-- Subsumption by cumulativity (`def:mltt-k0` (2)), with the named universes well
  formed and in the order of cumulativity. -/
  | subCum {Γ : Ctx} {A B : Term} {l₁ l₂ : Level} :
      S.DefEq A (sort l₁) → S.DefEq B (sort l₂) → l₁.CumLe l₂ → l₁.WF U → l₂.WF U →
      Bidir E S U k1 (.sub Γ A B)
  /-- Subsumption at `Π`-types, the `Π`-case of K₁ (`def:mltt-k0`, after the definition): the
  domains joinable, covariant in the codomain under the domain of the right side, with the
  named reducts types. -/
  | subPi {Γ : Ctx} {A B A₁ B₁ A₂ B₂ : Term} {ℓ ℓ' : Level} :
      k1 = true → S.DefEq A (pi A₁ B₁) → S.DefEq B (pi A₂ B₂) →
      Bidir E S U k1 (.inf Γ (pi A₁ B₁) (sort ℓ)) →
      Bidir E S U k1 (.inf Γ (pi A₂ B₂) (sort ℓ')) →
      S.DefEq A₁ A₂ → Bidir E S U k1 (.sub (A₂ :: Γ) B₁ B₂) →
      Bidir E S U k1 (.sub Γ A B)
  /-- Rule `Class-Ent` (Chapter 5, Section 5.5), with the types read through reducts. -/
  | subClassEnt {Γ : Ctx} {A B : Term} {C e : Name} :
      k1 = true → S.DefEq A (const C []) → S.DefEq B (const e []) → E.KGClass S C e →
      Bidir E S U k1 (.sub Γ A B)
  /-- Rule `Class-Sub` (Chapter 5, Section 5.5), along `⊑*`, with the types read through
  reducts. -/
  | subClassSub {Γ : Ctx} {A B : Term} {C D : Name} :
      k1 = true → S.DefEq A (const C []) → S.DefEq B (const D []) → E.KGAnc S C D →
      Bidir E S U k1 (.sub Γ A B)
  /-- Rule `Sing-I` (Chapter 5, Section 5.7): a term checked against a type checks against its
  singleton formed over the type. The expected type is a type and reduces to the singleton, whose
  components are typed. -/
  | chkSing {Γ : Ctx} {a C D T : Term} {s : Name} {l ℓ₀ : Level} :
      k1 = true → Bidir E S U k1 (.inf Γ C D) → E.TypeSort S U k1 D ℓ₀ →
      S.DefEq C (mkSing s l T a) → E.KGSing S s → l.WF U →
      Bidir E S U k1 (.chk Γ T (sort (.succ l))) → Bidir E S U k1 (.chk Γ a T) →
      Bidir E S U k1 (.chk Γ a C)
  /-- Rule `Join-I` in checking (Chapter 5, Section 5.7): a term checked against one of two types
  checks against their join. The expected type is a type and reduces to the join, whose
  components are types. -/
  | chkJoin {Γ : Ctx} {a C D T T₁ T₂ : Term} {j : Name} {l ℓ₀ : Level} :
      k1 = true → Bidir E S U k1 (.inf Γ C D) → E.TypeSort S U k1 D ℓ₀ →
      S.DefEq C (mkJoin j l T₁ T₂) → E.KGJoin S j → l.WF U →
      Bidir E S U k1 (.chk Γ T₁ (sort (.succ l))) → Bidir E S U k1 (.chk Γ T₂ (sort (.succ l))) →
      (T = T₁ ∨ T = T₂) → Bidir E S U k1 (.chk Γ a T) → Bidir E S U k1 (.chk Γ a C)
  /-- Rule `Join-I` (Chapter 5, Section 5.7), with the types read through reducts: a type below
  one of two types is below their join, whose components are types. -/
  | subJoinI {Γ : Ctx} {A B T T₁ T₂ : Term} {j : Name} {l : Level} :
      k1 = true → S.DefEq B (mkJoin j l T₁ T₂) → E.KGJoin S j → l.WF U →
      Bidir E S U k1 (.chk Γ T₁ (sort (.succ l))) → Bidir E S U k1 (.chk Γ T₂ (sort (.succ l))) →
      (T = T₁ ∨ T = T₂) → Bidir E S U k1 (.sub Γ A T) → Bidir E S U k1 (.sub Γ A B)
  /-- Rule `Join-L` (Chapter 5, Section 5.7), into a join target, with the types read through
  reducts: a join lies below graph data (a class, `Entity`, a join, a refinement, a singleton
  or a record type of graph data) above both of its components. -/
  | subJoinL {Γ : Ctx} {A B T₁ T₂ : Term} {j : Name} {l : Level} :
      k1 = true → S.DefEq A (mkJoin j l T₁ T₂) → E.KGJoin S j → l.WF U →
      Bidir E S U k1 (.chk Γ T₁ (sort (.succ l))) → Bidir E S U k1 (.chk Γ T₂ (sort (.succ l))) →
      E.IsJoinTarget S B → Bidir E S U k1 (.sub Γ T₁ B) →
      Bidir E S U k1 (.sub Γ T₂ B) → Bidir E S U k1 (.sub Γ A B)
  /-- Rule `Sing-Sub` (Chapter 5, Section 5.7), into a graph type, with the types read through
  reducts: a singleton lies below a graph type above the type it is formed over. -/
  | subSing {Γ : Ctx} {A B T b : Term} {s : Name} {l : Level} :
      k1 = true → S.DefEq A (mkSing s l T b) → E.KGSing S s → l.WF U →
      Bidir E S U k1 (.chk Γ T (sort (.succ l))) → Bidir E S U k1 (.chk Γ b T) →
      E.IsGraphType S B → Bidir E S U k1 (.sub Γ T B) →
      Bidir E S U k1 (.sub Γ A B)
  /-- Rule `Rec-F` (empty record type, Chapter 5, Section 5.4), inferring in `K₁`. -/
  | recEmptyF {Γ : Ctx} {w : Level} :
      k1 = true → w.WF U → Bidir E S U k1 (.inf Γ (recEmpty w) (sort (.succ (.succ w))))
  /-- Rule `Rec-F` (field extension, Chapter 5, Section 5.4), inferring in `K₁`. -/
  | recConsF {Γ : Ctx} {l : Name} {A R C₁ : Term} {u w : Level} :
      k1 = true → Bidir E S U k1 (.inf Γ A C₁) → E.TypeSort S U k1 C₁ u → u ≤ .succ w →
      Bidir E S U k1 (.inf (A :: Γ) R (sort (.succ (.succ w)))) → R.IsRecTy w →
      l ∉ R.recLabels → Bidir E S U k1 (.inf Γ (recCons l A R) (sort (.succ (.succ w))))
  /-- Rule `Rec-E` (record projection, Chapter 5, Section 5.4), inferring in `K₁`. -/
  | infProj {Γ : Ctx} {r C R A : Term} {l : Name} {w : Level} :
      k1 = true → Bidir E S U k1 (.inf Γ r C) → S.DefEq C R →
      Bidir E S U k1 (.inf Γ R (sort (.succ (.succ w)))) → R.IsRecTy w →
      recFieldType? r l R = some A → Bidir E S U k1 (.inf Γ (proj r l) A)
  /-- Rule `Rec-I` (empty record literal), checking in `K₁`. -/
  | chkRvalEmpty {Γ : Ctx} {C D : Term} {ℓ₀ w : Level} :
      k1 = true → Bidir E S U k1 (.inf Γ C D) → E.TypeSort S U k1 D ℓ₀ →
      S.DefEq C (recEmpty w) → w.WF U → Bidir E S U k1 (.chk Γ rvalEmpty C)
  /-- Rule `Rec-I` (head field match), checking in `K₁`. -/
  | chkRvalConsHit {Γ : Ctx} {l : Name} {a r C D A R : Term} {ℓ₀ w : Level} :
      k1 = true → Bidir E S U k1 (.inf Γ C D) → E.TypeSort S U k1 D ℓ₀ →
      S.DefEq C (recCons l A R) →
      Bidir E S U k1 (.inf Γ (recCons l A R) (sort (.succ (.succ w)))) →
      Bidir E S U k1 (.chk Γ a A) → Bidir E S U k1 (.chk Γ r (R.inst (ann a A))) →
      Bidir E S U k1 (.chk Γ (rvalCons l a r) C)
  /-- Rule `Rec-I` (width-inclusive extra field), checking in `K₁`. -/
  | chkRvalConsExtra {Γ : Ctx} {l : Name} {a r C D T T₀ UT R : Term} {ℓ₀ u w : Level} :
      k1 = true → Bidir E S U k1 (.inf Γ C D) → E.TypeSort S U k1 D ℓ₀ →
      S.DefEq C R → Bidir E S U k1 (.inf Γ R (sort (.succ (.succ w)))) →
      R.IsRecTy w → l ∉ R.recLabels →
      Bidir E S U k1 (.inf Γ a T) → S.DefEq T T₀ → Bidir E S U k1 (.inf Γ T₀ UT) →
      E.TypeSort S U k1 UT u → u ≤ .succ w → Bidir E S U k1 (.chk Γ r R) →
      Bidir E S U k1 (.chk Γ (rvalCons l a r) C)
  /-- Rule `Rec-Sub` (dependent width, depth, and reordering record subsumption) in `K₁`. -/
  | subRec {Γ : Ctx} {A B : Term} {w w' : Level} {fs fs' : List (Name × Term)} :
      k1 = true → S.DefEq A (mkRecTy w fs) → S.DefEq B (mkRecTy w' fs') →
      Bidir E S U k1 (.inf Γ (mkRecTy w fs) (sort (.succ (.succ w)))) →
      Bidir E S U k1 (.inf Γ (mkRecTy w' fs') (sort (.succ (.succ w')))) → w ≤ w' →
      (∀ (j : Nat) (l : Name) (A' : Term), fs'[j]? = some (l, A') → l ∈ fs.map Prod.fst) →
      (∀ (j : Nat) (l : Name) (A' : Term) (i : Nat) (A : Term),
        fs'[j]? = some (l, A') → fs[i]? = some (l, A) →
        Bidir E S U k1 (.sub (recTel fs ++ Γ) (A.liftN (fs.length - i))
          (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)))) →
      Bidir E S U k1 (.sub Γ A B)
  /-- `def:kg-class-type`: a declared class checks against `Class`. -/
  | chkClassMem {Γ : Ctx} {C cls : Name} {T D : Term} {ℓ₀ : Level} :
      k1 = true → Bidir E S U k1 (.inf Γ T D) → E.TypeSort S U k1 D ℓ₀ →
      S.DefEq T (const cls []) → E.KGClassCls S C cls →
      Bidir E S U k1 (.chk Γ (const C []) T)
  /-- `def:kg-class-type`: `Class ⊑ Set ⊑ Sort ℓ` (for `1 ≤_cum ℓ`). -/
  | subClassSet {Γ : Ctx} {A B : Term} {cls : Name} {ℓ : Level} :
      k1 = true → S.DefEq A (const cls []) → S.DefEq B (sort ℓ) →
      E.KGCls S cls → (Level.succ .zero).CumLe ℓ → ℓ.WF U →
      Bidir E S U k1 (.sub Γ A B)
  /-- `def:kg-class-type`: every type below an `X : Class` lies below `Entity`. -/
  | subClassVar {Γ : Ctx} {A B X D : Term} {cls e : Name} :
      k1 = true → E.KGClassEnt S cls e → Bidir E S U k1 (.sub Γ A X) →
      Bidir E S U k1 (.inf Γ X D) → S.DefEq D (const cls []) → S.DefEq B (const e []) →
      Bidir E S U k1 (.sub Γ A B)
  /-- Rule `Ref-Sub` (Chapter 5, Section 5.6): refinement subsumption in `K₁`. -/
  | subRef {Γ : Ctx} {A B R R' : Term} {r : Name} {l l' w w' : Level} {cs cs' : List Name} :
      k1 = true → E.KGRef S r → l.WF U → l'.WF U →
      S.DefEq A (mkRefs r l R cs) → S.DefEq B (mkRefs r l' R' cs') →
      R.IsRecTy w → R'.IsRecTy w' → cs ≠ [] → cs' ≠ [] →
      (∀ C ∈ cs, E.KGClassIn S C r) → (∀ C ∈ cs', E.KGClassIn S C r) →
      Bidir E S U k1 (.chk Γ R (sort (.succ l))) →
      Bidir E S U k1 (.chk Γ R' (sort (.succ l'))) →
      Bidir E S U k1 (.sub Γ R R') → (∀ D' ∈ cs', ∃ D ∈ cs, E.KGAnc S D D') →
      Bidir E S U k1 (.sub Γ A B)

/-- `Γ ⊢ a ⇒ A` in K₀ (`k1 = false`) or K₁ (`k1 = true`). -/
abbrev Inf (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (a A : Term) : Prop :=
  Bidir E S U k1 (.inf Γ a A)

/-- `Γ ⊢ a ⇐ A` in K₀ or K₁. -/
abbrev Chk (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (a A : Term) : Prop :=
  Bidir E S U k1 (.chk Γ a A)

/-- `A ⊑_K B` in K₀ or K₁ (`def:mltt-k0` (2)). -/
abbrev SubK (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (A B : Term) : Prop :=
  Bidir E S U k1 (.sub Γ A B)

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-! ### Soundness: K₀ and K₁ erase to the declarative system -/

/-- A term whose inferred type satisfies `TypeSort` has declarative type `Sort ℓ`. -/
theorem Env.TypeSort.hasType {Γ : Ctx} {A D : Term} {ℓ : Level}
    (hΓ : WfCtx E S U Γ) (hA : HasType E S U Γ A D) (hD : E.TypeSort S U k1 D ℓ) :
    HasType E S U Γ A (Term.sort ℓ) := by
  rcases hD with ⟨hDs, hℓ⟩ | ⟨_, rfl, cls, hc, hDc⟩
  · exact hA.conv hDs (.sort hΓ hℓ)
  · exact HasType.classSet hc (hA.conv hDc (.const hΓ hc.type? rfl (by simp)))

/-- Instantiating with `bvar m` at depth `k` is renaming by `upRN`. -/
theorem Term.inst_bvar_eq_rename (t : Term) (m : Nat) :
    ∀ k, t.inst (bvar m) k = t.rename (upRN k (fun v ↦ if v = 0 then m else v - 1)) := by
  induction t with
  | bvar i =>
    intro k
    simp only [inst, instVar, rename, upRN_apply]
    by_cases h1 : i < k
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : i = k
      · subst h2
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, liftN, liftVar, Nat.not_lt_zero,
          Nat.add_comm]
      · have h3 : ¬ (i - k = 0) := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        congr 1; omega
  | sort _ | const _ _ | recEmpty _ | rvalEmpty => intro _; rfl
  | pi A B ihA ihB | lam A B ihA ihB | sigma A B ihA ihB | recCons _ A B ihA ihB =>
    intro k; simp only [inst, rename, ihA k, ihB (k + 1), upRN]
  | app f a ihf iha | pair f a ihf iha | ann f a ihf iha | rvalCons _ f a ihf iha =>
    intro k; simp only [inst, rename, ihf k, iha k]
  | fst p ih | snd p ih | refl p ih | proj p _ ih =>
    intro k; simp only [inst, rename, ih k]
  | ident A a b ihA iha ihb =>
    intro k; simp only [inst, rename, ihA k, iha k, ihb k]
  | jelim a C d b p iha ihC ihd ihb ihp =>
    intro k; simp only [inst, rename, iha k, ihC k, ihd k, ihb k, ihp k]

/-- Simultaneous list instantiation with variables is renaming. -/
theorem Term.instList_bvar_eq_rename : ∀ (es : List Nat) (t : Term),
    t.instList (es.map bvar) =
      t.rename (fun v ↦ if h : v < es.length then es[es.length - 1 - v] else v - es.length)
  | [], t => by
    simp only [instList, List.map_nil, List.length_nil, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
    exact (rename_id t).symm
  | e :: es, t => by
    simp only [instList, List.map_cons, List.length_map, inst_bvar_eq_rename,
      instList_bvar_eq_rename es, rename_rename]
    apply rename_ext
    intro v
    simp only [Function.comp_apply, upRN_apply, List.length_cons]
    by_cases hv : v < es.length
    · have hv' : v < es.length + 1 := Nat.lt_succ_of_lt hv
      have hidx : es.length - v = (es.length - 1 - v) + 1 := by omega
      simp only [hv, hv', ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, hidx, List.getElem_cons_succ]
    · by_cases heq : v = es.length
      · subst heq
        have hlt : es.length < es.length + 1 := Nat.lt_succ_self _
        have hnot : ¬ (e + es.length < es.length) := by omega
        simp only [Nat.lt_irrefl, hlt, hnot, ↓reduceIte, ↓reduceDIte, Nat.sub_self,
          Nat.add_sub_cancel, List.getElem_cons_zero]
      · have hnot1 : ¬ (v < es.length + 1) := by omega
        have hne : ¬ (v - es.length = 0) := by omega
        have hnot2 : ¬ (v - es.length - 1 + es.length < es.length) := by omega
        simp only [hv, hnot1, hne, hnot2, ↓reduceIte, ↓reduceDIte]
        omega

/-- Simultaneous list instantiation of a lifted term with the index-embedding variables equals
`Term.rename (embedRen ls ls' j)`. -/
theorem Term.instList_liftN_eq_rename_embedRen {ls ls' : List Name} {j : Nat}
    (hsub : ∀ m < j, ∃ l, ls'[m]? = some l ∧ l ∈ ls) (t : Term) :
    (t.liftN ls.length j).instList
      ((List.range j).map fun m ↦
        bvar (ls.length - 1 - ((ls'[m]?.bind fun l ↦ ls.idxOf? l).getD 0))) =
      t.rename (embedRen ls ls' j) := by
  let idxs : List Nat := (List.range j).map fun m ↦
    ls.length - 1 - ((ls'[m]?.bind fun l ↦ ls.idxOf? l).getD 0)
  have hmap : ((List.range j).map fun m ↦
      bvar (ls.length - 1 - ((ls'[m]?.bind fun l ↦ ls.idxOf? l).getD 0))) = idxs.map bvar := by
    simp only [idxs, List.map_map]; rfl
  rw [hmap, instList_bvar_eq_rename, liftN_eq_rename, rename_rename]
  apply rename_ext
  intro v
  have hlen : idxs.length = j := by simp [idxs]
  simp only [Function.comp_apply, liftVar, hlen]
  by_cases hv : v < j
  · obtain ⟨l, hl, hmem⟩ := hsub (j - 1 - v) (by omega)
    obtain ⟨i, hi, -, -⟩ := listIdxOf?_of_mem hmem
    rw [embedRen_lt hv hl hi]
    simp only [hv, ↓reduceIte, ↓reduceDIte, idxs, List.getElem_map, List.getElem_range, hl,
      Option.bind_some, hi, Option.getD_some]
  · have hge : j ≤ v := Nat.not_lt.1 hv
    have hnot : ¬ (ls.length + v < j) := by omega
    simp only [hv, hnot, ↓reduceIte, ↓reduceDIte, embedRen_ge hge]
    omega

/-- A typed record type yields a well-formed field telescope `recTel fs ++ Γ`, and every field
type lifted into `recTel fs ++ Γ` is a type. -/
theorem HasType.recTel_wf (hE : E.ClosedTypes) {Γ : Ctx} :
    ∀ {fs : List (Name × Term)} {w ℓ : Level},
      HasType E S U Γ (mkRecTy w fs) (Term.sort ℓ) →
      WfCtx E S U (recTel fs ++ Γ) ∧
      (∀ (i : Nat) (l : Name) (A : Term), fs[i]? = some (l, A) →
        ∃ u, HasType E S U (recTel fs ++ Γ) (A.liftN (fs.length - i)) (Term.sort u))
  | [], _, _, h => ⟨h.wfCtx, fun _ _ _ hi ↦ by cases hi⟩
  | (k, B) :: fs, w, ℓ, h => by
    obtain ⟨u, w₀, hB, -, hTail, -, -⟩ := h.recCons_inv
    obtain ⟨hΓ', hfields⟩ := HasType.recTel_wf hE hTail
    have hΓ'' : WfCtx E S U (recTel ((k, B) :: fs) ++ Γ) := by
      simpa only [recTel, List.append_assoc, List.singleton_append] using hΓ'
    refine ⟨hΓ'', fun i l A hi ↦ ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have hB' := HasType.weakenMany hE (recTel fs ++ [B]) hΓ'' hB
      simp only [List.length_append, recTel_length, List.length_singleton, List.append_assoc,
        List.singleton_append, Term.liftN] at hB'
      simpa only [List.length_cons, Nat.sub_zero, recTel, List.append_assoc,
        List.singleton_append] using ⟨u, hB'⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨u', hA⟩ := hfields i l A hi
      simpa only [List.length_cons, Nat.succ_sub_succ_eq_sub, recTel, List.append_assoc,
        List.singleton_append] using ⟨u', hA⟩

/-- Lifting the prefix telescope of `mkRecTy w fs` into `recTel fs ++ Γ`: for each `i`, the
`i`-th field variable `bvar (fs.length - 1 - i)` has type `A.liftN (fs.length - i)`. -/
theorem HasType.recTel_var (hE : E.ClosedTypes) {Γ : Ctx} {fs : List (Name × Term)} {w ℓ : Level}
    (h : HasType E S U Γ (mkRecTy w fs) (Term.sort ℓ)) {i : Nat} {l : Name} {A : Term}
    (hi : fs[i]? = some (l, A)) :
    HasType E S U (recTel fs ++ Γ) (bvar (fs.length - 1 - i)) (A.liftN (fs.length - i)) := by
  have hΓ := (HasType.recTel_wf hE h).1
  have hlook : Ctx.Lookup (recTel fs ++ Γ) (fs.length - 1 - i) (A.liftN (fs.length - i)) := by
    have haux : ∀ (fs : List (Name × Term)) (Γ₀ : Ctx) (i : Nat) (l : Name) (A : Term),
        fs[i]? = some (l, A) →
        Ctx.Lookup (recTel fs ++ Γ₀) (fs.length - 1 - i) (A.liftN (fs.length - i)) := by
      intro fs
      induction fs with
      | nil => intro _ _ _ _ h; cases h
      | cons p fs ih =>
        rcases p with ⟨k, B⟩
        intro Γ₀ i l A hi
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          have h0 : Ctx.Lookup (recTel fs ++ B :: Γ₀) fs.length (B.liftN (fs.length + 1)) := by
            have hgen : ∀ (Δ : Ctx),
                Ctx.Lookup (Δ ++ B :: Γ₀) Δ.length (B.liftN (Δ.length + 1)) := by
              intro Δ
              induction Δ with
              | nil => simpa [Term.lift] using Ctx.Lookup.zero
              | cons D Δ ihD =>
                simpa [Term.liftN_succ] using Ctx.Lookup.succ ihD
            simpa [recTel_length] using hgen (recTel fs)
          simpa [recTel, List.append_assoc, List.singleton_append] using h0
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          simp only [recTel, List.append_assoc, List.singleton_append, List.length_cons,
            Nat.succ_sub_succ_eq_sub]
          rw [show fs.length - 0 - (i + 1) = fs.length - 1 - i by omega]
          exact ih (B :: Γ₀) i l A hi
    exact haux fs Γ i l A hi
  exact .var hΓ hlook

/-- Iterative declarative substitution of a list of terms into a telescope `recTel fs' ++ Γ`. -/
theorem HasType.substRecTel (hE : E.ClosedTypes) {Γ : Ctx} :
    ∀ {fs' : List (Name × Term)} {t T : Term} {es : List Term},
      es.length = fs'.length →
      HasType E S U (recTel fs' ++ Γ) t T →
      (∀ (m : Nat) (l : Name) (A' : Term) (e : Term),
        fs'[m]? = some (l, A') → es[m]? = some e →
        HasType E S U Γ e (A'.instList (es.take m))) →
      HasType E S U Γ (t.instList es) (T.instList es)
  | [], t, T, [], _, ht, _ => ht
  | (l₀, A₀) :: fs', t, T, e :: es, hlen, ht, hes => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have he₀ : HasType E S U Γ e A₀ :=
      hes 0 l₀ A₀ e rfl rfl
    have ht' : HasType E S U (recTel (Term.instRec e fs' 0) ++ Γ)
        (t.inst e fs'.length) (T.inst e fs'.length) := by
      have hS := Ctx.SubstAt.recTel fs' (Ctx.SubstAt.zero (A := A₀) (a := e) (Γ₁ := Γ))
      simp only [Nat.zero_add] at hS
      have ht0 : HasType E S U (recTel fs' ++ A₀ :: Γ) t T := by
        simpa only [recTel, List.append_assoc, List.singleton_append] using ht
      exact ht0.substAt hE hS he₀
    have hrec := HasType.substRecTel hE (fs' := Term.instRec e fs' 0) (es := es)
      (by rw [Term.instRec_length]; exact hlen) ht' (fun m l A' e' hm he' ↦ ?_)
    · simpa only [Term.instList, hlen] using hrec
    · rw [Term.instRec_getElem?, Option.map_eq_some_iff] at hm
      obtain ⟨⟨l₁, A₁⟩, hm₁, heq⟩ := hm
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hmlt : m < es.length := (List.getElem?_eq_some_iff.1 he').1
      have hstep := hes (m + 1) l₁ A₁ e' hm₁ he'
      have htake : (e :: es).take (m + 1) = e :: es.take m := rfl
      have htake_len : (es.take m).length = m := by simp [Nat.min_eq_left (Nat.le_of_lt hmlt)]
      rw [htake, Term.instList, htake_len] at hstep
      simpa only [Nat.zero_add] using hstep

/-- Prefix of a typed record type has a typed telescope for `fs.take k`. -/
theorem HasType.recTel_prefix (hE : E.ClosedTypes) {Γ : Ctx} :
    ∀ {fs : List (Name × Term)} {w ℓ : Level} {j : Nat},
      HasType E S U Γ (mkRecTy w fs) (Term.sort ℓ) →
      ∀ {l : Name} {A : Term}, fs[j]? = some (l, A) →
      ∃ u, HasType E S U (recTel (fs.take j) ++ Γ) A (Term.sort u)
  | [], _, _, _, _, _, _, hj => by cases hj
  | (k, B) :: fs, w, ℓ, 0, h, l, A, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    obtain ⟨u, _, hB, _⟩ := h.recCons_inv
    exact ⟨u, hB⟩
  | (k, B) :: fs, w, ℓ, j + 1, h, l, A, hj => by
    simp only [List.getElem?_cons_succ] at hj
    obtain ⟨_, _, _, _, hTail, _, _⟩ := h.recCons_inv
    obtain ⟨u, hA⟩ := HasType.recTel_prefix hE hTail hj
    simpa only [List.take_succ_cons, recTel, List.append_assoc, List.singleton_append] using ⟨u, hA⟩

/-- The statement of soundness by judgment shape: in a well-formed context, inference and
checking give declarative typing; subsumption carries a term from the inferred to the expected
type when the expected type is a type, which is what `Chk-Sub` needs, and it is a declarative
subsumption when both sides are types, which is what the `Π`-case needs. -/
def KJudgment.SoundMotive (E : Env) (S : RuleSet) (U : Nat) : KJudgment → Prop
  | .inf Γ a A => WfCtx E S U Γ → HasType E S U Γ a A
  | .chk Γ a A => WfCtx E S U Γ → HasType E S U Γ a A
  | .sub Γ A B => WfCtx E S U Γ →
      (∀ {ℓ : Level}, HasType E S U Γ B (Term.sort ℓ) →
        ∀ {a : Term}, HasType E S U Γ a A → HasType E S U Γ a B) ∧
      (∀ {ℓ ℓ' : Level}, HasType E S U Γ A (Term.sort ℓ) → HasType E S U Γ B (Term.sort ℓ') →
        Sub E S U Γ A B)

theorem Bidir.soundMotive (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {j : KJudgment} (h : Bidir E S U k1 j) : j.SoundMotive E S U := by
  induction h with
  | var hi => intro hΓ; exact .var hΓ hi
  | sort hℓ => intro hΓ; exact .sort hΓ hℓ
  | const hc hlen hls => intro hΓ; exact .const hΓ hc hlen hls
  | piF _ hC₁ _ hC₂ ih₁ ih₂ =>
    intro hΓ
    have hA := hC₁.hasType hΓ (ih₁ hΓ)
    exact .piF hA (hC₂.hasType (.ext hA) (ih₂ (.ext hA)))
  | infLam _ hC _ ihA ihb =>
    intro hΓ
    have hA := hC.hasType hΓ (ihA hΓ)
    exact .piI (ihb (.ext hA))
  | infApp _ hC _ _ ihf ihPi iha =>
    intro hΓ
    have hPi := ihPi hΓ
    obtain ⟨ℓ₁, ℓ₂, hA, hB⟩ := hPi.pi_inv
    have ha := iha hΓ
    have hfa := Derivable.piE ((ihf hΓ).conv hC hPi) ha
    exact hfa.conv
      (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.of_red (.annE _ _)).symm 0)
      (hB.subst₀ hE (Derivable.ann hA ha))
  | sigmaF _ hC₁ _ hC₂ ih₁ ih₂ =>
    intro hΓ
    have hA := hC₁.hasType hΓ (ih₁ hΓ)
    exact .sigmaF hA (hC₂.hasType (.ext hA) (ih₂ (.ext hA)))
  | infFst _ hC _ ihp ihSig =>
    intro hΓ
    exact .sigmaE₁ ((ihp hΓ).conv hC (ihSig hΓ))
  | infSnd _ hC _ ihp ihSig =>
    intro hΓ
    exact .sigmaE₂ ((ihp hΓ).conv hC (ihSig hΓ))
  | idF _ hC _ _ ihA iha ihb =>
    intro hΓ
    exact .idF (hC.hasType hΓ (ihA hΓ)) (iha hΓ) (ihb hΓ)
  | infJ _ hT _ _ _ _ _ ihC ihPi _ ihd ihb ihp =>
    intro hΓ
    exact .idE ((ihC hΓ).conv hT (ihPi hΓ)) (ihd hΓ) (ihb hΓ) (ihp hΓ)
  | infAnn _ hC _ ihA iha =>
    intro hΓ
    exact .ann (hC.hasType hΓ (ihA hΓ)) (iha hΓ)
  | chkLam _ hD hC _ _ hC' hAA' _ ihC ihPi ihA ihb =>
    intro hΓ
    have hCwf := hD.hasType hΓ (ihC hΓ)
    have hA := hC'.hasType hΓ (ihA hΓ)
    have hb := ihb (.ext hA)
    exact (Derivable.piI hb).conv
      ((RuleSet.DefEq.pi hAA' (RuleSet.DefEq.refl _)).trans hS hL hC.symm) hCwf
  | chkPair _ hD hC _ _ _ ihC ihSig iha ihb =>
    intro hΓ
    have hCwf := hD.hasType hΓ (ihC hΓ)
    obtain ⟨ℓ₁, ℓ₂, hA, hB⟩ := (ihSig hΓ).sigma_inv
    have ha := iha hΓ
    have hb := (ihb hΓ).conv
      (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.of_red (.annE _ _)) 0)
      (hB.subst₀ hE ha)
    exact (Derivable.sigmaI ha hb hB).conv hC.symm hCwf
  | chkRefl _ hD hC _ _ hxa hay ihC ihId iha =>
    intro hΓ
    have hCwf := hD.hasType hΓ (ihC hΓ)
    have hId := ihId hΓ
    exact ((Derivable.idI (iha hΓ)).conv
      (RuleSet.DefEq.ident (RuleSet.DefEq.refl _) hxa.symm hay) hId).conv hC.symm hCwf
  | chkSub _ hD _ _ ihB iha ihsub =>
    intro hΓ
    exact (ihsub hΓ).1 (hD.hasType hΓ (ihB hΓ)) (iha hΓ)
  | subConv hAB =>
    intro hΓ
    refine ⟨?_, ?_⟩
    · intro ℓ hB a ha
      exact ha.conv hAB hB
    · intro ℓ ℓ' hA hB
      exact .subConv hAB hA hB
  | subCum hAm hBn hmn hm hn =>
    intro hΓ
    refine ⟨?_, ?_⟩
    · intro ℓ hB a ha
      exact ((ha.conv hAm (.sort hΓ hm)).sub (.subCum hΓ hmn hm hn) (.sort hΓ hn)).conv
        hBn.symm hB
    · intro ℓ ℓ' hA hB
      exact (Derivable.subConv hAm hA (.sort hΓ hm)).subTrans (.sort hΓ hm)
        ((Derivable.subCum hΓ hmn hm hn).subTrans (.sort hΓ hn)
          (Derivable.subConv hBn.symm (.sort hΓ hn) hB))
  | subPi _ hA hB _ _ hAA _ ihP₁ ihP₂ ihB =>
    intro hΓ
    have hP₁ := ihP₁ hΓ
    have hP₂ := ihP₂ hΓ
    obtain ⟨ℓ₁, ℓ₂, hA₁, hB₁⟩ := hP₁.pi_inv
    obtain ⟨ℓ₃, ℓ₄, hA₂, hB₂⟩ := hP₂.pi_inv
    have hsub₁ := Derivable.subConv hAA.symm hA₂ hA₁
    have hsub₂ := (ihB (.ext hA₂)).2 (hB₁.narrow₀ hE hsub₁ hA₂) hB₂
    have hPi := Derivable.subPi hAA hsub₂ hP₁ hP₂
    refine ⟨?_, ?_⟩
    · intro ℓ hB' a ha
      exact (((ha.conv hA hP₁).sub hPi hP₂)).conv hB.symm hB'
    · intro ℓ ℓ' hA' hB'
      exact (Derivable.subConv hA hA' hP₁).subTrans hP₁
        (hPi.subTrans hP₂ (Derivable.subConv hB.symm hP₂ hB'))
  | subClassEnt _ hA hB hC =>
    intro hΓ
    have hCt := HasType.const_set (S := S) (U := U) hΓ hC.type?_class
    have het := HasType.const_set (S := S) (U := U) hΓ hC.type?_entity
    refine ⟨?_, ?_⟩
    · intro ℓ hB' a ha
      exact ((ha.conv hA hCt).sub (.subClassEnt hΓ hC) het).conv hB.symm hB'
    · intro ℓ ℓ' hA' hB'
      exact (Derivable.subConv hA hA' hCt).subTrans hCt
        ((Derivable.subClassEnt hΓ hC).subTrans het (Derivable.subConv hB.symm het hB'))
  | subClassSub _ hA hB hC =>
    intro hΓ
    have hCt := HasType.const_set (S := S) (U := U) hΓ hC.type?_left
    have hDt := HasType.const_set (S := S) (U := U) hΓ hC.type?_right
    refine ⟨?_, ?_⟩
    · intro ℓ hB' a ha
      exact ((ha.conv hA hCt).sub (.subClassSub hΓ hC) hDt).conv hB.symm hB'
    · intro ℓ ℓ' hA' hB'
      exact (Derivable.subConv hA hA' hCt).subTrans hCt
        ((Derivable.subClassSub hΓ hC).subTrans hDt (Derivable.subConv hB.symm hDt hB'))
  | chkSing _ _ hD hC hs _ _ _ ihC ihT iha =>
    intro hΓ
    have hCwf := hD.hasType hΓ (ihC hΓ)
    exact (Derivable.singI hs (iha hΓ) (ihT hΓ)).conv hC.symm hCwf
  | chkJoin _ _ hD hC hj hl _ _ hT _ ihC ihT₁ ihT₂ iha =>
    intro hΓ
    have hCwf := hD.hasType hΓ (ihC hΓ)
    have hT₁ := ihT₁ hΓ
    have hT₂ := ihT₂ hΓ
    exact ((iha hΓ).sub (.subJoinI hj hT₁ hT₂ hT) (HasType.mkJoin_sort hj hl hT₁ hT₂)).conv hC.symm
      hCwf
  | subJoinI _ hB hj hl _ _ hT _ ihT₁ ihT₂ ih =>
    intro hΓ
    have hT₁ := ihT₁ hΓ
    have hT₂ := ihT₂ hΓ
    have hJ := HasType.mkJoin_sort hj hl hT₁ hT₂
    have hsub := Derivable.subJoinI hj hT₁ hT₂ hT
    have hTt := Term.of_eq_or (P := fun X ↦ HasType E S U _ X _) hT hT₁ hT₂
    refine ⟨?_, ?_⟩
    · intro ℓ hB' a ha
      exact (((ih hΓ).1 hTt ha).sub hsub hJ).conv hB.symm hB'
    · intro ℓ ℓ' hA hB'
      exact ((ih hΓ).2 hA hTt).subTrans hTt (hsub.subTrans hJ (Derivable.subConv hB.symm hJ hB'))
  | subJoinL _ hA hj hl _ _ hB _ _ ihT₁ ihT₂ ih₁ ih₂ =>
    intro hΓ
    have hT₁ := ihT₁ hΓ
    have hT₂ := ihT₂ hΓ
    have hJ := HasType.mkJoin_sort hj hl hT₁ hT₂
    refine ⟨?_, ?_⟩
    · intro ℓ hB' a ha
      exact (ha.conv hA hJ).sub
        (.subJoinL hj hT₁ hT₂ hB ((ih₁ hΓ).2 hT₁ hB') ((ih₂ hΓ).2 hT₂ hB')) hB'
    · intro ℓ ℓ' hA' hB'
      exact (Derivable.subConv hA hA' hJ).subTrans hJ
        (.subJoinL hj hT₁ hT₂ hB ((ih₁ hΓ).2 hT₁ hB') ((ih₂ hΓ).2 hT₂ hB'))
  | subSing _ hA hs hl _ _ hB _ ihT ihb ih =>
    intro hΓ
    have hT := ihT hΓ
    have hb := ihb hΓ
    have hSg := HasType.mkSing_sort hs hl hT hb
    refine ⟨?_, ?_⟩
    · intro ℓ hB' a ha
      exact (ha.conv hA hSg).sub (.subSing hs hb hT hB ((ih hΓ).2 hT hB')) hB'
    · intro ℓ ℓ' hA' hB'
      exact (Derivable.subConv hA hA' hSg).subTrans hSg
        (.subSing hs hb hT hB ((ih hΓ).2 hT hB'))
  | recEmptyF _ hw => intro hΓ; exact .recEmptyF hΓ hw
  | recConsF _ _ hC₁ hu _ hR hfresh ihA ihR =>
    intro hΓ
    have hA := hC₁.hasType hΓ (ihA hΓ)
    exact .recConsF hA hu (ihR (.ext hA)) hR hfresh
  | infProj _ _ hCR _ hR hft ihr ihR =>
    intro hΓ
    exact .recE ((ihr hΓ).conv hCR (ihR hΓ)) hR hft
  | chkRvalEmpty _ _ hD hCR hw ihC =>
    intro hΓ
    exact (Derivable.rvalEmpty hΓ hw).conv hCR.symm (hD.hasType hΓ (ihC hΓ))
  | chkRvalConsHit _ _ hD hCR _ _ _ ihC ihR iha ihr =>
    intro hΓ
    have hCwf := hD.hasType hΓ (ihC hΓ)
    have hR := ihR hΓ
    obtain ⟨_, _, hA, _, hTail, _, _⟩ := hR.recCons_inv
    have ha := iha hΓ
    have hr := (ihr hΓ).conv
      (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.of_red (.annE _ _)) 0)
      (hTail.subst₀ hE ha)
    exact (Derivable.rvalConsHit ha hr hR).conv hCR.symm hCwf
  | chkRvalConsExtra _ _ hD hCR _ hR hfresh _ hTT₀ _ hUT hu _ ihC _ iha ihT ihr =>
    intro hΓ
    have hT₀ := hUT.hasType hΓ (ihT hΓ)
    exact (Derivable.rvalConsExtra ((iha hΓ).conv hTT₀ hT₀) hT₀ hu (ihr hΓ) hR hfresh).conv
      hCR.symm (hD.hasType hΓ (ihC hΓ))
  | @subRec Γ A B w w' fs fs' _ hA hB _ _ hw hsub _ ihR ihR' ihf =>
    intro hΓ
    have hR := ihR hΓ
    have hR' := ihR' hΓ
    obtain ⟨hΓfs, hfields⟩ := HasType.recTel_wf hE hR
    have hsubm : ∀ j, (∀ m < j, ∃ l, (fs'.map Prod.fst)[m]? = some l ∧ l ∈ fs.map Prod.fst) →
        ∀ (l : Name) (A' : Term), fs'[j]? = some (l, A') →
          (∃ u', HasType E S U (recTel fs ++ Γ)
            (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)) (Term.sort u')) ∧
          (∀ (i : Nat) (A₁ : Term), fs[i]? = some (l, A₁) →
            Sub E S U (recTel fs ++ Γ) (A₁.liftN (fs.length - i))
              (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j))) := by
      intro j
      refine Nat.strongRecOn j fun j ihj ↦ ?_
      · intro hsub_lt l A' hj
        have hltj : j < fs'.length := (List.getElem?_eq_some_iff.1 hj).1
        obtain ⟨u', hA'⟩ := HasType.recTel_prefix hE hR' hj
        -- Lift `hA'` across `recTel fs` by weakening `fs.length` times, then instantiate
        -- `recTel (fs'.take j)` with the embedding variables in `recTel fs ++ Γ`.
        let es : List Term := (List.range j).map fun m ↦
          bvar (fs.length - 1 -
            (((fs'.map Prod.fst)[m]?.bind fun l ↦ (fs.map Prod.fst).idxOf? l).getD 0))
        have htake_len : (fs'.take j).length = j := by
          simp [Nat.min_eq_left (Nat.le_of_lt hltj)]
        have hA'w : HasType E S U
            (recTel (Term.liftRec fs.length (fs'.take j) 0) ++ (recTel fs ++ Γ))
            (A'.liftN fs.length j) (Term.sort u') := by
          -- Weaken `hA'` by inserting `recTel fs` right above `Γ` (at index `j`)
          have hgen : ∀ (Δ : Ctx) {t T : Term}, WfCtx E S U (Δ ++ Γ) →
              HasType E S U (recTel (fs'.take j) ++ Γ) t T →
              HasType E S U (recTel (Term.liftRec Δ.length (fs'.take j) 0) ++ (Δ ++ Γ))
                (t.liftN Δ.length j) (T.liftN Δ.length j) := by
            intro Δ
            induction Δ with
            | nil =>
              intro t T _ ht
              have hlr0 : ∀ (xs : List (Name × Term)) (k : Nat), Term.liftRec 0 xs k = xs := by
                intro xs
                induction xs with
                | nil => intro _; rfl
                | cons p xs ihxs =>
                  intro k; simp only [Term.liftRec, Term.liftN_zero, ihxs (k + 1)]
              simpa [hlr0, Term.liftN_zero] using ht
            | cons D Δ ihΔ =>
              intro t T hΔ ht
              cases hΔ with
              | ext hD =>
                have hstep := ihΔ (HasType.wfCtx hD) ht
                have hIns := Ctx.InsertAt.recTel (Term.liftRec Δ.length (fs'.take j) 0)
                  (Ctx.InsertAt.zero (B := D) (Γ₁ := Δ ++ Γ))
                simp only [Nat.zero_add, Term.liftRec_length, htake_len] at hIns
                have h1 := hstep.weakenAt hE hIns hD
                have h2 : Term.liftRec 1 (Term.liftRec Δ.length (fs'.take j) 0) 0 =
                    Term.liftRec (Δ.length + 1) (fs'.take j) 0 := by
                  have hlr : ∀ (xs : List (Name × Term)) (k : Nat),
                      Term.liftRec 1 (Term.liftRec Δ.length xs k) k =
                        Term.liftRec (Δ.length + 1) xs k := by
                    intro xs
                    induction xs with
                    | nil => intro _; rfl
                    | cons p xs ihxs =>
                      intro k
                      simp only [Term.liftRec, List.cons.injEq, Prod.mk.injEq, true_and]
                      exact ⟨Term.liftN'_liftN_hi p.2 Δ.length 1 k, ihxs (k + 1)⟩
                  exact hlr (fs'.take j) 0
                dsimp only [Judgment.weakenTo] at h1
                rw [h2, Term.liftN'_liftN_hi, Term.liftN'_liftN_hi] at h1
                simpa [List.length_cons] using h1
          simpa [recTel_length, Term.liftN] using hgen (recTel fs) hΓfs hA'
        have hA'ren : HasType E S U (recTel fs ++ Γ)
            (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)) (Term.sort u') := by
          have hsub_es := HasType.substRecTel hE (fs' := Term.liftRec fs.length (fs'.take j) 0)
            (es := es) (by simp [es, Term.liftRec_length, htake_len]) hA'w
            (fun m l_m A_m e_m hm hem ↦ ?_)
          · have hren := Term.instList_liftN_eq_rename_embedRen (ls := fs.map Prod.fst)
              (ls' := fs'.map Prod.fst) (j := j) hsub_lt A'
            simp only [List.length_map] at hren
            rw [hren] at hsub_es
            have hsort : (Term.sort u').instList es = Term.sort u' := by
              clear hsub_es
              induction es with
              | nil => rfl
              | cons _ _ ih => exact ih
            rwa [hsort] at hsub_es
          · rw [Term.liftRec_getElem?, Option.map_eq_some_iff] at hm
            obtain ⟨⟨l₁, A₁⟩, hm₁, heq⟩ := hm
            simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            have hmlt : m < j := by
              have h := (List.getElem?_eq_some_iff.1 hm₁).1
              omega
            have hm_fs' : fs'[m]? = some (l₁, A₁) := by
              rw [List.getElem?_take_of_lt hmlt] at hm₁; exact hm₁
            have hmem₁ : l₁ ∈ fs.map Prod.fst := hsub m l₁ A₁ hm_fs'
            obtain ⟨i₁, hi₁, hlt₁, hget₁⟩ := listIdxOf?_of_mem hmem₁
            have hget_fs : ∃ A_f, fs[i₁]? = some (l₁, A_f) := by
              rw [List.getElem?_map, Option.map_eq_some_iff] at hget₁
              obtain ⟨⟨l₂, A_f⟩, hfi, rfl⟩ := hget₁
              exact ⟨A_f, hfi⟩
            obtain ⟨A_f, hfi⟩ := hget_fs
            have hvar := HasType.recTel_var hE hR hfi
            have hem_eq : e_m = bvar (fs.length - 1 - i₁) := by
              simp only [es, List.getElem?_map, List.getElem?_range hmlt, Option.map_some,
                Option.some.injEq, hm_fs', Option.bind_some, hi₁, Option.getD_some] at hem
              exact hem.symm
            subst hem_eq
            have hsub_lt_m : ∀ k < m, ∃ l, (fs'.map Prod.fst)[k]? = some l ∧ l ∈ fs.map Prod.fst :=
              fun k hk ↦ hsub_lt k (Nat.lt_trans hk hmlt)
            obtain ⟨⟨u_m, hAm_ty⟩, hAm_sub⟩ := ihj m hmlt hsub_lt_m l₁ A₁ hm_fs'
            have htake_eq : es.take m = (List.range m).map fun k ↦
                bvar (fs.length - 1 -
                  (((fs'.map Prod.fst)[k]?.bind fun l ↦ (fs.map Prod.fst).idxOf? l).getD 0)) := by
              simp only [es, ← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt hmlt)]
            have hren_m := Term.instList_liftN_eq_rename_embedRen (ls := fs.map Prod.fst)
              (ls' := fs'.map Prod.fst) (j := m) hsub_lt_m A₁
            simp only [List.length_map] at hren_m
            rw [htake_eq, Nat.zero_add, hren_m]
            exact hvar.sub (hAm_sub i₁ A_f hfi) hAm_ty
        refine ⟨⟨u', hA'ren⟩, fun i A₁ hi ↦ ?_⟩
        obtain ⟨u₁, hA₁⟩ := hfields i l A₁ hi
        exact (ihf j l A' i A₁ hj hi hΓfs).2 hA₁ hA'ren
    have hrecSub : Sub E S U Γ (mkRecTy w fs) (mkRecTy w' fs') := by
      refine .subRec hR hR' hw hsub fun j l A' i A₁ hj hi ↦ ?_
      have hsub_lt : ∀ m < j, ∃ l, (fs'.map Prod.fst)[m]? = some l ∧ l ∈ fs.map Prod.fst := by
        intro m hm
        have hlt : m < fs'.length := Nat.lt_trans hm (List.getElem?_eq_some_iff.1 hj).1
        exact ⟨(fs'[m]).1, by simp [hlt], hsub m _ _ (List.getElem?_eq_getElem hlt)⟩
      exact (hsubm j hsub_lt l A' hj).2 i A₁ hi
    refine ⟨?_, ?_⟩
    · intro ℓ hB' a ha
      exact ((ha.conv hA hR).sub hrecSub hR').conv hB.symm hB'
    · intro ℓ ℓ' hA' hB'
      exact (Derivable.subConv hA hA' hR).subTrans hR
        (hrecSub.subTrans hR' (Derivable.subConv hB.symm hR' hB'))
  | chkClassMem _ _ hD hT hc ihT =>
    intro hΓ
    exact (Derivable.classMem hΓ hc).conv hT.symm (hD.hasType hΓ (ihT hΓ))
  | subClassSet _ hA hB hc hcum hℓ =>
    intro hΓ
    have hCls := Derivable.const (S := S) (U := U) (ls := []) hΓ hc.type? rfl (by simp)
    have hSet := Derivable.sort (E := E) (S := S) (U := U) hΓ (ℓ := .succ .zero) trivial
    have hSℓ := Derivable.sort (E := E) (S := S) (U := U) hΓ hℓ
    have hsub := (Derivable.subClassSet hΓ hc).subTrans hSet (.subCum hΓ hcum trivial hℓ)
    refine ⟨?_, ?_⟩
    · intro ℓ' hB' a ha
      exact ((ha.conv hA hCls).sub hsub hSℓ).conv hB.symm hB'
    · intro ℓ₁ ℓ₂ hA' hB'
      exact (Derivable.subConv hA hA' hCls).subTrans hCls
        (hsub.subTrans hSℓ (Derivable.subConv hB.symm hSℓ hB'))
  | subClassVar _ hc _ _ hDc hBe ihAX ihX =>
    intro hΓ
    have hCls := Derivable.const (S := S) (U := U) (ls := []) hΓ hc.kgCls.type? rfl (by simp)
    have hX := (ihX hΓ).conv hDc hCls
    have hXset := HasType.classSet hc.kgCls hX
    have het := HasType.const_set (S := S) (U := U) hΓ hc.type?_entity
    have hsub := Derivable.subClassVar hc hX
    refine ⟨?_, ?_⟩
    · intro ℓ hB' a ha
      exact (((ihAX hΓ).1 hXset ha).sub hsub het).conv hBe.symm hB'
    · intro ℓ ℓ' hA' hB'
      exact ((ihAX hΓ).2 hA' hXset).subTrans hXset
        (hsub.subTrans het (Derivable.subConv hBe.symm het hB'))
  | subRef _ hr hl hl' hA hB hR hR' hcs hcs' hin hin' _ _ _ hanc ihR ihR' ihsub =>
    intro hΓ
    have hRt := ihR hΓ
    have hR't := ihR' hΓ
    have hsubR := (ihsub hΓ).2 hRt hR't
    have hL := HasType.mkRefs_sort hr hl hRt hin
    have hRt' := HasType.mkRefs_sort hr hl' hR't hin'
    have hsub := Derivable.subRef hr hl hl' hR hR' hcs hcs' hin hin' hRt hR't hsubR hanc
    refine ⟨?_, ?_⟩
    · intro ℓ hB' a ha
      exact ((ha.conv hA hL).sub hsub hRt').conv hB.symm hB'
    · intro ℓ ℓ' hA' hB'
      exact (Derivable.subConv hA hA' hL).subTrans hL
        (hsub.subTrans hRt' (Derivable.subConv hB.symm hRt' hB'))

/-- Soundness of inference: every inferring derivation of K₀ or K₁ in a well-formed context is
a declarative derivation. -/
theorem Inf.sound (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {a A : Term} (hΓ : WfCtx E S U Γ) (h : Inf E S U k1 Γ a A) : HasType E S U Γ a A :=
  h.soundMotive hE hS hL hΓ

/-- Soundness of checking. -/
theorem Chk.sound (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {a A : Term} (hΓ : WfCtx E S U Γ) (h : Chk E S U k1 Γ a A) : HasType E S U Γ a A :=
  h.soundMotive hE hS hL hΓ

/-- Soundness of subsumption, in the form `Chk-Sub` uses: a term of the inferred type is a term
of the expected type, when the latter is a type. -/
theorem SubK.sound (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Γ : Ctx} {A B : Term} {ℓ : Level} (hΓ : WfCtx E S U Γ) (h : SubK E S U k1 Γ A B)
    (hB : HasType E S U Γ B (Term.sort ℓ)) {a : Term} (ha : HasType E S U Γ a A) :
    HasType E S U Γ a B :=
  (h.soundMotive hE hS hL hΓ).1 hB ha

/-- Soundness of subsumption as a declarative subsumption, when both sides are types. -/
theorem SubK.sound_sub (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Γ : Ctx} {A B : Term} {ℓ ℓ' : Level} (hΓ : WfCtx E S U Γ) (h : SubK E S U k1 Γ A B)
    (hA : HasType E S U Γ A (Term.sort ℓ)) (hB : HasType E S U Γ B (Term.sort ℓ')) :
    Sub E S U Γ A B :=
  (h.soundMotive hE hS hL hΓ).2 hA hB

/-! ### Subsumption and conversion -/

/-- The statement that `⊑_K` respects definitional equality on both sides, by judgment
shape. -/
def KJudgment.DefEqMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .sub Γ A B => ∀ {A' B' : Term}, S.DefEq A A' → S.DefEq B B' → SubK E S U k1 Γ A' B'
  | _ => True

theorem Bidir.defEqMotive (hS : S.Stable) (hL : S.LevelCompat) {j : KJudgment}
    (h : Bidir E S U k1 j) : j.DefEqMotive E S U k1 := by
  induction h with
  | subConv hAB =>
    intro A' B' hA hB
    exact .subConv ((hA.symm.trans hS hL hAB).trans hS hL hB)
  | subCum hAm hBn hmn hm hn =>
    intro A' B' hA hB
    exact .subCum (hA.symm.trans hS hL hAm) (hB.symm.trans hS hL hBn) hmn hm hn
  | subPi hk hA₁ hB₂ hP₁ hP₂ hAA hs₂ _ _ _ =>
    intro A' B' hA hB
    exact .subPi hk (hA.symm.trans hS hL hA₁) (hB.symm.trans hS hL hB₂) hP₁ hP₂ hAA hs₂
  | subClassEnt hk hAC hBe hC =>
    intro A' B' hA hB
    exact .subClassEnt hk (hA.symm.trans hS hL hAC) (hB.symm.trans hS hL hBe) hC
  | subClassSub hk hAC hBD hC =>
    intro A' B' hA hB
    exact .subClassSub hk (hA.symm.trans hS hL hAC) (hB.symm.trans hS hL hBD) hC
  | subJoinI hk hBj hj hl hT₁ hT₂ hT _ _ _ ih =>
    intro A' B' hA hB
    exact .subJoinI hk (hB.symm.trans hS hL hBj) hj hl hT₁ hT₂ hT (ih hA (RuleSet.DefEq.refl _))
  | subJoinL hk hAj hj hl hT₁ hT₂ hB _ _ _ _ ih₁ ih₂ =>
    intro A' B' hA hB'
    exact .subJoinL hk (hA.symm.trans hS hL hAj) hj hl hT₁ hT₂ (hB.defEq_left hS hL hB'.symm)
      (ih₁ (RuleSet.DefEq.refl _) hB') (ih₂ (RuleSet.DefEq.refl _) hB')
  | subSing hk hAs hs hl hT hb hB _ _ _ ih =>
    intro A' B' hA hB'
    exact .subSing hk (hA.symm.trans hS hL hAs) hs hl hT hb (hB.defEq_left hS hL hB'.symm)
      (ih (RuleSet.DefEq.refl _) hB')
  | subRec hk hAR hBR' hR hR' hw hsub hf _ _ _ =>
    intro A' B' hA hB
    exact .subRec hk (hA.symm.trans hS hL hAR) (hB.symm.trans hS hL hBR') hR hR' hw hsub hf
  | subClassSet hk hAc hBℓ hc hcum hℓ =>
    intro A' B' hA hB
    exact .subClassSet hk (hA.symm.trans hS hL hAc) (hB.symm.trans hS hL hBℓ) hc hcum hℓ
  | subClassVar hk hc _ hX hDc hBe ihAX _ =>
    intro A' B' hA hB
    exact .subClassVar hk hc (ihAX hA (RuleSet.DefEq.refl _)) hX hDc (hB.symm.trans hS hL hBe)
  | subRef hk hr hl hl' hAR hBR' hR hR' hcs hcs' hin hin' hRt hR't hsub hanc _ _ _ =>
    intro A' B' hA hB
    exact .subRef hk hr hl hl' (hA.symm.trans hS hL hAR) (hB.symm.trans hS hL hBR') hR hR' hcs hcs'
      hin hin' hRt hR't hsub hanc
  | _ => trivial

/-- `⊑_K` respects definitional equality on both sides. -/
theorem SubK.defEq (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A A' B B' : Term}
    (h : SubK E S U k1 Γ A B) (hA : S.DefEq A A') (hB : S.DefEq B B') :
    SubK E S U k1 Γ A' B' :=
  h.defEqMotive hS hL hA hB

/-- `⊑_K` respects definitional equality on the left. -/
theorem SubK.defEq_left (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A A' B : Term}
    (h : SubK E S U k1 Γ A B) (hA : S.DefEq A A') : SubK E S U k1 Γ A' B :=
  h.defEq hS hL hA (RuleSet.DefEq.refl _)

/-- `⊑_K` respects definitional equality on the right. -/
theorem SubK.defEq_right (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B B' : Term}
    (h : SubK E S U k1 Γ A B) (hB : S.DefEq B B') : SubK E S U k1 Γ A B' :=
  h.defEq hS hL (RuleSet.DefEq.refl _) hB

/-- The expected type of a checking judgment is a type, by the convention of `def:mltt-k0`. -/
theorem Chk.expected_wf {Γ : Ctx} {a A : Term} (h : Chk E S U k1 Γ a A) :
    ∃ D ℓ, Inf E S U k1 Γ A D ∧ E.TypeSort S U k1 D ℓ := by
  cases h with
  | chkLam hD hDℓ _ _ _ _ _ _ => exact ⟨_, _, hD, hDℓ⟩
  | chkPair hD hDℓ _ _ _ _ => exact ⟨_, _, hD, hDℓ⟩
  | chkRefl hD hDℓ _ _ _ _ _ => exact ⟨_, _, hD, hDℓ⟩
  | chkSub hD hDℓ _ _ => exact ⟨_, _, hD, hDℓ⟩
  | chkSing _ hD hDℓ _ _ _ _ _ => exact ⟨_, _, hD, hDℓ⟩
  | chkJoin _ hD hDℓ _ _ _ _ _ _ _ => exact ⟨_, _, hD, hDℓ⟩
  | chkRvalEmpty _ hD hDℓ _ _ => exact ⟨_, _, hD, hDℓ⟩
  | chkRvalConsHit _ hD hDℓ _ _ _ _ => exact ⟨_, _, hD, hDℓ⟩
  | chkRvalConsExtra _ hD hDℓ _ _ _ _ _ _ _ _ _ _ => exact ⟨_, _, hD, hDℓ⟩
  | chkClassMem _ hD hDℓ _ _ => exact ⟨_, _, hD, hDℓ⟩

/-- Checking is closed under definitional equality of the expected type, for an expected type
that is a type (`lem:mltt-k0-annotated` (1)). -/
theorem Chk.conv (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {a A A' D : Term}
    {ℓ : Level} (h : Chk E S U k1 Γ a A) (hAA' : S.DefEq A A')
    (hD : Inf E S U k1 Γ A' D) (hDℓ : E.TypeSort S U k1 D ℓ) :
    Chk E S U k1 Γ a A' := by
  cases h with
  | chkLam _ _ hC hP hA hC' hAA hb =>
    exact .chkLam hD hDℓ (hAA'.symm.trans hS hL hC) hP hA hC' hAA hb
  | chkPair _ _ hC hP ha hb => exact .chkPair hD hDℓ (hAA'.symm.trans hS hL hC) hP ha hb
  | chkRefl _ _ hC hId ha hxa hay =>
    exact .chkRefl hD hDℓ (hAA'.symm.trans hS hL hC) hId ha hxa hay
  | chkSub _ _ ha hsub => exact .chkSub hD hDℓ ha (SubK.defEq_right hS hL hsub hAA')
  | chkSing hk _ _ hC hs hl hT ha =>
    exact .chkSing hk hD hDℓ (hAA'.symm.trans hS hL hC) hs hl hT ha
  | chkJoin hk _ _ hC hj hl hT₁ hT₂ hT ha =>
    exact .chkJoin hk hD hDℓ (hAA'.symm.trans hS hL hC) hj hl hT₁ hT₂ hT ha
  | chkRvalEmpty hk _ _ hC hw =>
    exact .chkRvalEmpty hk hD hDℓ (hAA'.symm.trans hS hL hC) hw
  | chkRvalConsHit hk _ _ hC hR ha hr =>
    exact .chkRvalConsHit hk hD hDℓ (hAA'.symm.trans hS hL hC) hR ha hr
  | chkRvalConsExtra hk _ _ hC hR hRt hfresh ha hTT₀ hT hUT hu hr =>
    exact .chkRvalConsExtra hk hD hDℓ (hAA'.symm.trans hS hL hC) hR hRt hfresh ha hTT₀ hT hUT hu hr
  | chkClassMem hk _ _ hC hc =>
    exact .chkClassMem hk hD hDℓ (hAA'.symm.trans hS hL hC) hc

/-- Checking is closed under `⊑_K` up to annotation (the closure step of
`prop:mltt-k1-complete`): a term checked against `A` checks against `B` when `A ⊑_K B` and
`B` is a type, after annotation with `A`, which is a type as the expected type of a checking
judgment. -/
theorem Chk.sub_ann {Γ : Ctx} {a A B D : Term} {ℓ : Level} (h : Chk E S U k1 Γ a A)
    (hsub : SubK E S U k1 Γ A B) (hD : Inf E S U k1 Γ B D) (hDℓ : E.TypeSort S U k1 D ℓ) :
    Chk E S U k1 Γ (ann a A) B := by
  obtain ⟨D', ℓ', hD', hD'ℓ⟩ := h.expected_wf
  exact .chkSub hD hDℓ (.infAnn hD' hD'ℓ h) hsub

end Eigenius
