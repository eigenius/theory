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
`Sing-Sub` in subsumption. `Join-L` and `Sing-Sub` lead into graph types, whose reducts are
constants of a class system applied to arguments, so that no join or singleton lies below a
universe, a `Π`-type, or a `Σ`-type. A reduct of a join or a singleton named in a premise comes
with the typings of its components.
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
  universes, which are well formed. -/
  | piF {Γ : Ctx} {A B C₁ C₂ : Term} {ℓ₁ ℓ₂ : Level} :
      Bidir E S U k1 (.inf Γ A C₁) → S.DefEq C₁ (sort ℓ₁) → ℓ₁.WF U →
      Bidir E S U k1 (.inf (A :: Γ) B C₂) → S.DefEq C₂ (sort ℓ₂) → ℓ₂.WF U →
      Bidir E S U k1 (.inf Γ (pi A B) (sort (.imax ℓ₁ ℓ₂)))
  /-- Rule `Inf-Lam`. -/
  | infLam {Γ : Ctx} {A b B C : Term} {ℓ : Level} :
      Bidir E S U k1 (.inf Γ A C) → S.DefEq C (sort ℓ) → ℓ.WF U →
      Bidir E S U k1 (.inf (A :: Γ) b B) → Bidir E S U k1 (.inf Γ (lam A b) (pi A B))
  /-- Rule `Inf-App`: the named reduct `Π x:A. B` is a type, and the type of the application
  is `B[(a : A)/x]`. -/
  | infApp {Γ : Ctx} {f a C A B : Term} {ℓ : Level} :
      Bidir E S U k1 (.inf Γ f C) → S.DefEq C (pi A B) →
      Bidir E S U k1 (.inf Γ (pi A B) (sort ℓ)) → Bidir E S U k1 (.chk Γ a A) →
      Bidir E S U k1 (.inf Γ (app f a) (B.inst (ann a A)))
  /-- Rule `Σ-F`, inferring. -/
  | sigmaF {Γ : Ctx} {A B C₁ C₂ : Term} {ℓ₁ ℓ₂ : Level} :
      Bidir E S U k1 (.inf Γ A C₁) → S.DefEq C₁ (sort ℓ₁) → ℓ₁.WF U →
      Bidir E S U k1 (.inf (A :: Γ) B C₂) → S.DefEq C₂ (sort ℓ₂) → ℓ₂.WF U →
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
      Bidir E S U k1 (.inf Γ A C) → S.DefEq C (sort ℓ) → ℓ.WF U →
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
      Bidir E S U k1 (.inf Γ A C) → S.DefEq C (sort ℓ) → ℓ.WF U →
      Bidir E S U k1 (.chk Γ a A) → Bidir E S U k1 (.inf Γ (ann a A) A)
  /-- Rule `Chk-Lam`: the expected type is a type and reduces to `Π x:A'. B`, a type; the
  domain of the abstraction is a type equal to `A'`; the body checks under the abstraction's
  own domain. -/
  | chkLam {Γ : Ctx} {A b C D A' B C' : Term} {ℓ₀ ℓ ℓ' : Level} :
      Bidir E S U k1 (.inf Γ C D) → S.DefEq D (sort ℓ₀) → ℓ₀.WF U →
      S.DefEq C (pi A' B) → Bidir E S U k1 (.inf Γ (pi A' B) (sort ℓ)) →
      Bidir E S U k1 (.inf Γ A C') → S.DefEq C' (sort ℓ') → ℓ'.WF U → S.DefEq A A' →
      Bidir E S U k1 (.chk (A :: Γ) b B) → Bidir E S U k1 (.chk Γ (lam A b) C)
  /-- Rule `Chk-Pair`, with the annotated substitution in the type of the second component. -/
  | chkPair {Γ : Ctx} {a b C D A B : Term} {ℓ₀ ℓ : Level} :
      Bidir E S U k1 (.inf Γ C D) → S.DefEq D (sort ℓ₀) → ℓ₀.WF U →
      S.DefEq C (sigma A B) → Bidir E S U k1 (.inf Γ (sigma A B) (sort ℓ)) →
      Bidir E S U k1 (.chk Γ a A) → Bidir E S U k1 (.chk Γ b (B.inst (ann a A))) →
      Bidir E S U k1 (.chk Γ (pair a b) C)
  /-- Rule `Chk-Refl` (`def:mltt-k0` (3)): the endpoints are joinable with the argument. -/
  | chkRefl {Γ : Ctx} {a C D A x y : Term} {ℓ₀ ℓ : Level} :
      Bidir E S U k1 (.inf Γ C D) → S.DefEq D (sort ℓ₀) → ℓ₀.WF U →
      S.DefEq C (ident A x y) → Bidir E S U k1 (.inf Γ (ident A x y) (sort ℓ)) →
      Bidir E S U k1 (.chk Γ a A) → S.DefEq x a → S.DefEq a y →
      Bidir E S U k1 (.chk Γ (refl a) C)
  /-- Rule `Chk-Sub`: the expected type is a type. -/
  | chkSub {Γ : Ctx} {a A B D : Term} {ℓ₀ : Level} :
      Bidir E S U k1 (.inf Γ B D) → S.DefEq D (sort ℓ₀) → ℓ₀.WF U →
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
      k1 = true → Bidir E S U k1 (.inf Γ C D) → S.DefEq D (sort ℓ₀) → ℓ₀.WF U →
      S.DefEq C (mkSing s l T a) → E.KGSing S s → l.WF U →
      Bidir E S U k1 (.chk Γ T (sort (.succ l))) → Bidir E S U k1 (.chk Γ a T) →
      Bidir E S U k1 (.chk Γ a C)
  /-- Rule `Join-I` in checking (Chapter 5, Section 5.7): a term checked against one of two types
  checks against their join. The expected type is a type and reduces to the join, whose
  components are types. -/
  | chkJoin {Γ : Ctx} {a C D T T₁ T₂ : Term} {j : Name} {l ℓ₀ : Level} :
      k1 = true → Bidir E S U k1 (.inf Γ C D) → S.DefEq D (sort ℓ₀) → ℓ₀.WF U →
      S.DefEq C (mkJoin j l T₁ T₂) → E.KGJoin S j → l.WF U →
      Bidir E S U k1 (.chk Γ T₁ (sort (.succ l))) → Bidir E S U k1 (.chk Γ T₂ (sort (.succ l))) →
      (T = T₁ ∨ T = T₂) → Bidir E S U k1 (.chk Γ a T) → Bidir E S U k1 (.chk Γ a C)
  /-- Rule `Join-I` (Chapter 5, Section 5.7), with the types read through reducts: a type below
  one of two types is below their join, whose components are types. -/
  | subJoinI {Γ : Ctx} {A B T T₁ T₂ : Term} {j : Name} {l : Level} :
      k1 = true → S.DefEq B (mkJoin j l T₁ T₂) → E.KGJoin S j → l.WF U →
      Bidir E S U k1 (.chk Γ T₁ (sort (.succ l))) → Bidir E S U k1 (.chk Γ T₂ (sort (.succ l))) →
      (T = T₁ ∨ T = T₂) → Bidir E S U k1 (.sub Γ A T) → Bidir E S U k1 (.sub Γ A B)
  /-- Rule `Join-L` (Chapter 5, Section 5.7), into a graph type, with the types read through
  reducts: a join lies below a type above both of its components whose reduct is a constant of a
  class system applied to arguments. -/
  | subJoinL {Γ : Ctx} {A B T₁ T₂ : Term} {j c : Name} {l : Level} {ls : List Level}
      {as : List Term} :
      k1 = true → S.DefEq A (mkJoin j l T₁ T₂) → E.KGJoin S j → l.WF U →
      Bidir E S U k1 (.chk Γ T₁ (sort (.succ l))) → Bidir E S U k1 (.chk Γ T₂ (sort (.succ l))) →
      S.DefEq B (mkApp (const c ls) as) → E.KGConst S c → Bidir E S U k1 (.sub Γ T₁ B) →
      Bidir E S U k1 (.sub Γ T₂ B) → Bidir E S U k1 (.sub Γ A B)
  /-- Rule `Sing-Sub` (Chapter 5, Section 5.7), into a graph type, with the types read through
  reducts: a singleton lies below a type above the type it is formed over whose reduct is a
  constant of a class system applied to arguments. -/
  | subSing {Γ : Ctx} {A B T b : Term} {s c : Name} {l : Level} {ls : List Level}
      {as : List Term} :
      k1 = true → S.DefEq A (mkSing s l T b) → E.KGSing S s → l.WF U →
      Bidir E S U k1 (.chk Γ T (sort (.succ l))) → Bidir E S U k1 (.chk Γ b T) →
      S.DefEq B (mkApp (const c ls) as) → E.KGConst S c → Bidir E S U k1 (.sub Γ T B) →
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
  | piF _ hC₁ hℓ₁ _ hC₂ hℓ₂ ih₁ ih₂ =>
    intro hΓ
    have hA := (ih₁ hΓ).conv hC₁ (.sort hΓ hℓ₁)
    exact .piF hA ((ih₂ (.ext hA)).conv hC₂ (.sort (.ext hA) hℓ₂))
  | infLam _ hC hℓ _ ihA ihb =>
    intro hΓ
    have hA := (ihA hΓ).conv hC (.sort hΓ hℓ)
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
  | sigmaF _ hC₁ hℓ₁ _ hC₂ hℓ₂ ih₁ ih₂ =>
    intro hΓ
    have hA := (ih₁ hΓ).conv hC₁ (.sort hΓ hℓ₁)
    exact .sigmaF hA ((ih₂ (.ext hA)).conv hC₂ (.sort (.ext hA) hℓ₂))
  | infFst _ hC _ ihp ihSig =>
    intro hΓ
    exact .sigmaE₁ ((ihp hΓ).conv hC (ihSig hΓ))
  | infSnd _ hC _ ihp ihSig =>
    intro hΓ
    exact .sigmaE₂ ((ihp hΓ).conv hC (ihSig hΓ))
  | idF _ hC hℓ _ _ ihA iha ihb =>
    intro hΓ
    exact .idF ((ihA hΓ).conv hC (.sort hΓ hℓ)) (iha hΓ) (ihb hΓ)
  | infJ _ hT _ _ _ _ _ ihC ihPi _ ihd ihb ihp =>
    intro hΓ
    exact .idE ((ihC hΓ).conv hT (ihPi hΓ)) (ihd hΓ) (ihb hΓ) (ihp hΓ)
  | infAnn _ hC hℓ _ ihA iha =>
    intro hΓ
    exact .ann ((ihA hΓ).conv hC (.sort hΓ hℓ)) (iha hΓ)
  | chkLam _ hD hℓ₀ hC _ _ hC' hℓ' hAA' _ ihC ihPi ihA ihb =>
    intro hΓ
    have hCwf := (ihC hΓ).conv hD (.sort hΓ hℓ₀)
    have hA := (ihA hΓ).conv hC' (.sort hΓ hℓ')
    have hb := ihb (.ext hA)
    exact (Derivable.piI hb).conv
      ((RuleSet.DefEq.pi hAA' (RuleSet.DefEq.refl _)).trans hS hL hC.symm) hCwf
  | chkPair _ hD hℓ₀ hC _ _ _ ihC ihSig iha ihb =>
    intro hΓ
    have hCwf := (ihC hΓ).conv hD (.sort hΓ hℓ₀)
    obtain ⟨ℓ₁, ℓ₂, hA, hB⟩ := (ihSig hΓ).sigma_inv
    have ha := iha hΓ
    have hb := (ihb hΓ).conv
      (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.of_red (.annE _ _)) 0)
      (hB.subst₀ hE ha)
    exact (Derivable.sigmaI ha hb hB).conv hC.symm hCwf
  | chkRefl _ hD hℓ₀ hC _ _ hxa hay ihC ihId iha =>
    intro hΓ
    have hCwf := (ihC hΓ).conv hD (.sort hΓ hℓ₀)
    have hId := ihId hΓ
    exact ((Derivable.idI (iha hΓ)).conv
      (RuleSet.DefEq.ident (RuleSet.DefEq.refl _) hxa.symm hay) hId).conv hC.symm hCwf
  | chkSub _ hD hℓ₀ _ _ ihB iha ihsub =>
    intro hΓ
    exact (ihsub hΓ).1 ((ihB hΓ).conv hD (.sort hΓ hℓ₀)) (iha hΓ)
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
  | chkSing _ _ hD hℓ₀ hC hs _ _ _ ihC ihT iha =>
    intro hΓ
    have hCwf := (ihC hΓ).conv hD (.sort hΓ hℓ₀)
    exact (Derivable.singI hs (iha hΓ) (ihT hΓ)).conv hC.symm hCwf
  | chkJoin _ _ hD hℓ₀ hC hj hl _ _ hT _ ihC ihT₁ ihT₂ iha =>
    intro hΓ
    have hCwf := (ihC hΓ).conv hD (.sort hΓ hℓ₀)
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
  | subJoinL _ hA hj hl _ _ hB hc _ _ ihT₁ ihT₂ ih₁ ih₂ =>
    intro hΓ
    have hT₁ := ihT₁ hΓ
    have hT₂ := ihT₂ hΓ
    have hJ := HasType.mkJoin_sort hj hl hT₁ hT₂
    refine ⟨?_, ?_⟩
    · intro ℓ hB' a ha
      exact (ha.conv hA hJ).sub
        (.subJoinL hj hT₁ hT₂ hB hc ((ih₁ hΓ).2 hT₁ hB') ((ih₂ hΓ).2 hT₂ hB')) hB'
    · intro ℓ ℓ' hA' hB'
      exact (Derivable.subConv hA hA' hJ).subTrans hJ
        (.subJoinL hj hT₁ hT₂ hB hc ((ih₁ hΓ).2 hT₁ hB') ((ih₂ hΓ).2 hT₂ hB'))
  | subSing _ hA hs hl _ _ hB hc _ ihT ihb ih =>
    intro hΓ
    have hT := ihT hΓ
    have hb := ihb hΓ
    have hSg := HasType.mkSing_sort hs hl hT hb
    refine ⟨?_, ?_⟩
    · intro ℓ hB' a ha
      exact (ha.conv hA hSg).sub (.subSing hs hb hT hB hc ((ih hΓ).2 hT hB')) hB'
    · intro ℓ ℓ' hA' hB'
      exact (Derivable.subConv hA hA' hSg).subTrans hSg
        (.subSing hs hb hT hB hc ((ih hΓ).2 hT hB'))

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
  | subJoinL hk hAj hj hl hT₁ hT₂ hBc hc _ _ _ _ ih₁ ih₂ =>
    intro A' B' hA hB
    exact .subJoinL hk (hA.symm.trans hS hL hAj) hj hl hT₁ hT₂ (hB.symm.trans hS hL hBc) hc
      (ih₁ (RuleSet.DefEq.refl _) hB) (ih₂ (RuleSet.DefEq.refl _) hB)
  | subSing hk hAs hs hl hT hb hBc hc _ _ _ ih =>
    intro A' B' hA hB
    exact .subSing hk (hA.symm.trans hS hL hAs) hs hl hT hb (hB.symm.trans hS hL hBc) hc
      (ih (RuleSet.DefEq.refl _) hB)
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
    ∃ D ℓ, Inf E S U k1 Γ A D ∧ S.DefEq D (Term.sort ℓ) ∧ ℓ.WF U := by
  cases h with
  | chkLam hD hDℓ hℓ _ _ _ _ _ _ _ => exact ⟨_, _, hD, hDℓ, hℓ⟩
  | chkPair hD hDℓ hℓ _ _ _ _ => exact ⟨_, _, hD, hDℓ, hℓ⟩
  | chkRefl hD hDℓ hℓ _ _ _ _ _ => exact ⟨_, _, hD, hDℓ, hℓ⟩
  | chkSub hD hDℓ hℓ _ _ => exact ⟨_, _, hD, hDℓ, hℓ⟩
  | chkSing _ hD hDℓ hℓ _ _ _ _ _ => exact ⟨_, _, hD, hDℓ, hℓ⟩
  | chkJoin _ hD hDℓ hℓ _ _ _ _ _ _ _ => exact ⟨_, _, hD, hDℓ, hℓ⟩

/-- Checking is closed under definitional equality of the expected type, for an expected type
that is a type (`lem:mltt-k0-annotated` (1)). -/
theorem Chk.conv (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {a A A' D : Term}
    {ℓ : Level} (h : Chk E S U k1 Γ a A) (hAA' : S.DefEq A A')
    (hD : Inf E S U k1 Γ A' D) (hDℓ : S.DefEq D (Term.sort ℓ)) (hℓ : ℓ.WF U) :
    Chk E S U k1 Γ a A' := by
  cases h with
  | chkLam _ _ _ hC hP hA hC' hℓ' hAA hb =>
    exact .chkLam hD hDℓ hℓ (hAA'.symm.trans hS hL hC) hP hA hC' hℓ' hAA hb
  | chkPair _ _ _ hC hP ha hb => exact .chkPair hD hDℓ hℓ (hAA'.symm.trans hS hL hC) hP ha hb
  | chkRefl _ _ _ hC hId ha hxa hay =>
    exact .chkRefl hD hDℓ hℓ (hAA'.symm.trans hS hL hC) hId ha hxa hay
  | chkSub _ _ _ ha hsub => exact .chkSub hD hDℓ hℓ ha (SubK.defEq_right hS hL hsub hAA')
  | chkSing hk _ _ _ hC hs hl hT ha =>
    exact .chkSing hk hD hDℓ hℓ (hAA'.symm.trans hS hL hC) hs hl hT ha
  | chkJoin hk _ _ _ hC hj hl hT₁ hT₂ hT ha =>
    exact .chkJoin hk hD hDℓ hℓ (hAA'.symm.trans hS hL hC) hj hl hT₁ hT₂ hT ha

/-- Checking is closed under `⊑_K` up to annotation (the closure step of
`prop:mltt-k1-complete`): a term checked against `A` checks against `B` when `A ⊑_K B` and
`B` is a type, after annotation with `A`, which is a type as the expected type of a checking
judgment. -/
theorem Chk.sub_ann {Γ : Ctx} {a A B D : Term} {ℓ : Level} (h : Chk E S U k1 Γ a A)
    (hsub : SubK E S U k1 Γ A B) (hD : Inf E S U k1 Γ B D) (hDℓ : S.DefEq D (Term.sort ℓ))
    (hℓ : ℓ.WF U) : Chk E S U k1 Γ (ann a A) B := by
  obtain ⟨D', ℓ', hD', hD'ℓ, hℓ'⟩ := h.expected_wf
  exact .chkSub hD hDℓ hℓ (.infAnn hD' hD'ℓ hℓ' h) hsub

end Eigenius
