module

public import EigeniusTheory.TypeTheory.Bidirectional
public import Mathlib.Data.ENat.Basic

/-!
# Derivations with bounded universes

Chapter 2, Section 2.9.3 (the consistency theorems of K₀ and K₁, the bounded form).

`BidirB` is the bidirectional system with a bound `N` on the universes at a valuation `lv` of
the level parameters: the rules that name a universe, Rule `Sort`, `Π-F`, `Σ-F`, and
cumulativity, ask that its level evaluate below `N`. These are the rules at which validity uses a
universe of the model, so a model with the universes of the levels below `N` validates these
derivations. Every bounded derivation is a derivation (`BidirB.toBidir`), and every derivation is
bounded by `⊤` (`Bidir.toBidirB`). A bound on the judgment alone would not suffice: Rule `Inf-App`
names a `Π`-type joinable with the type of the head, typed by a premise of its own, so a
derivation of `f a ⇒ Nat` may name `Π x:((λ y:Sort 99. Nat) Nat). Nat` and the universe `99`.
-/

@[expose] public section

namespace Eigenius

open Term

/-- The derivations of K₀ (`k1 = false`) and K₁ (`k1 = true`) whose universes lie below the bound
`N` at the valuation `lv`: Rule `Sort`, `Π-F`, `Σ-F`, and cumulativity name only universes of
levels below `N`. -/
inductive BidirB (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (lv : Nat → Nat) (N : ℕ∞) :
    KJudgment → Prop
  /-- Rule `Inf-Var`. -/
  | var {Γ : Ctx} {i : Nat} {A : Term} :
      Γ.Lookup i A → BidirB E S U k1 lv N (.inf Γ (bvar i) A)
  /-- Rule `Sort`, inferring. -/
  | sort {Γ : Ctx} {ℓ : Level} :
      ℓ.WF U → ((ℓ.eval lv + 1 : ℕ) : ℕ∞) < N →
      BidirB E S U k1 lv N (.inf Γ (sort ℓ) (sort (.succ ℓ)))
  /-- Rule `Const`, inferring. -/
  | const {Γ : Ctx} {c : Name} {ls : List Level} {m : Nat} {A : Term} :
      E.type? c = some (m, A) → ls.length = m → (∀ l ∈ ls, l.WF U) →
      BidirB E S U k1 lv N (.inf Γ (const c ls) (A.instL ls))
  /-- Rule `Π-F`, inferring: the types inferred for the domain and the codomain reduce to
  universes, which are well formed. -/
  | piF {Γ : Ctx} {A B C₁ C₂ : Term} {ℓ₁ ℓ₂ : Level} :
      BidirB E S U k1 lv N (.inf Γ A C₁) → S.DefEq C₁ (sort ℓ₁) → ℓ₁.WF U →
      BidirB E S U k1 lv N (.inf (A :: Γ) B C₂) → S.DefEq C₂ (sort ℓ₂) → ℓ₂.WF U →
      (((Level.imax ℓ₁ ℓ₂).eval lv : ℕ) : ℕ∞) < N →
      BidirB E S U k1 lv N (.inf Γ (pi A B) (sort (.imax ℓ₁ ℓ₂)))
  /-- Rule `Inf-Lam`. -/
  | infLam {Γ : Ctx} {A b B C : Term} {ℓ : Level} :
      BidirB E S U k1 lv N (.inf Γ A C) → S.DefEq C (sort ℓ) → ℓ.WF U →
      BidirB E S U k1 lv N (.inf (A :: Γ) b B) → BidirB E S U k1 lv N (.inf Γ (lam A b) (pi A B))
  /-- Rule `Inf-App`: the named reduct `Π x:A. B` is a type, and the type of the application
  is `B[(a : A)/x]`. -/
  | infApp {Γ : Ctx} {f a C A B : Term} {ℓ : Level} :
      BidirB E S U k1 lv N (.inf Γ f C) → S.DefEq C (pi A B) →
      BidirB E S U k1 lv N (.inf Γ (pi A B) (sort ℓ)) → BidirB E S U k1 lv N (.chk Γ a A) →
      BidirB E S U k1 lv N (.inf Γ (app f a) (B.inst (ann a A)))
  /-- Rule `Σ-F`, inferring. -/
  | sigmaF {Γ : Ctx} {A B C₁ C₂ : Term} {ℓ₁ ℓ₂ : Level} :
      BidirB E S U k1 lv N (.inf Γ A C₁) → S.DefEq C₁ (sort ℓ₁) → ℓ₁.WF U →
      BidirB E S U k1 lv N (.inf (A :: Γ) B C₂) → S.DefEq C₂ (sort ℓ₂) → ℓ₂.WF U →
      (((Level.max ℓ₁ ℓ₂).eval lv : ℕ) : ℕ∞) < N →
      BidirB E S U k1 lv N (.inf Γ (sigma A B) (sort (.max ℓ₁ ℓ₂)))
  /-- Rule `Σ-E₁`, inferring, with the named reduct a type. -/
  | infFst {Γ : Ctx} {p C A B : Term} {ℓ : Level} :
      BidirB E S U k1 lv N (.inf Γ p C) → S.DefEq C (sigma A B) →
      BidirB E S U k1 lv N (.inf Γ (sigma A B) (sort ℓ)) → BidirB E S U k1 lv N (.inf Γ (fst p) A)
  /-- Rule `Σ-E₂`, inferring. -/
  | infSnd {Γ : Ctx} {p C A B : Term} {ℓ : Level} :
      BidirB E S U k1 lv N (.inf Γ p C) → S.DefEq C (sigma A B) →
      BidirB E S U k1 lv N (.inf Γ (sigma A B) (sort ℓ)) →
      BidirB E S U k1 lv N (.inf Γ (snd p) (B.inst (fst p)))
  /-- Rule `Id-F`, inferring, with the endpoints checked. -/
  | idF {Γ : Ctx} {A a b C : Term} {ℓ : Level} :
      BidirB E S U k1 lv N (.inf Γ A C) → S.DefEq C (sort ℓ) → ℓ.WF U →
      BidirB E S U k1 lv N (.chk Γ a A) → BidirB E S U k1 lv N (.chk Γ b A) →
      BidirB E S U k1 lv N (.inf Γ (ident A a b) (sort .zero))
  /-- Rule `Id-E`, inferring: the type of the motive reduces to `Π y:A. Id A a y → Sort v`, a
  type, from which the base point `a` is read; the remaining premises check. -/
  | infJ {Γ : Ctx} {a C d b p T A : Term} {v ℓ : Level} :
      BidirB E S U k1 lv N (.inf Γ C T) →
      S.DefEq T (pi A (pi (ident A.lift a.lift (bvar 0)) (sort v))) →
      BidirB E S U k1 lv N (.inf Γ (pi A (pi (ident A.lift a.lift (bvar 0)) (sort v))) (sort ℓ)) →
      BidirB E S U k1 lv N (.chk Γ a A) →
      BidirB E S U k1 lv N (.chk Γ d (app (app C a) (refl a))) → BidirB E S U k1 lv N (.chk Γ b A) →
      BidirB E S U k1 lv N (.chk Γ p (ident A a b)) →
      BidirB E S U k1 lv N (.inf Γ (jelim a C d b p) (app (app C b) p))
  /-- Rule `Inf-Ann`. -/
  | infAnn {Γ : Ctx} {a A C : Term} {ℓ : Level} :
      BidirB E S U k1 lv N (.inf Γ A C) → S.DefEq C (sort ℓ) → ℓ.WF U →
      BidirB E S U k1 lv N (.chk Γ a A) → BidirB E S U k1 lv N (.inf Γ (ann a A) A)
  /-- Rule `Chk-Lam`: the expected type is a type and reduces to `Π x:A'. B`, a type; the
  domain of the abstraction is a type equal to `A'`; the body checks under the abstraction's
  own domain. -/
  | chkLam {Γ : Ctx} {A b C D A' B C' : Term} {ℓ₀ ℓ ℓ' : Level} :
      BidirB E S U k1 lv N (.inf Γ C D) → S.DefEq D (sort ℓ₀) → ℓ₀.WF U →
      S.DefEq C (pi A' B) → BidirB E S U k1 lv N (.inf Γ (pi A' B) (sort ℓ)) →
      BidirB E S U k1 lv N (.inf Γ A C') → S.DefEq C' (sort ℓ') → ℓ'.WF U → S.DefEq A A' →
      BidirB E S U k1 lv N (.chk (A :: Γ) b B) → BidirB E S U k1 lv N (.chk Γ (lam A b) C)
  /-- Rule `Chk-Pair`, with the annotated substitution in the type of the second component. -/
  | chkPair {Γ : Ctx} {a b C D A B : Term} {ℓ₀ ℓ : Level} :
      BidirB E S U k1 lv N (.inf Γ C D) → S.DefEq D (sort ℓ₀) → ℓ₀.WF U →
      S.DefEq C (sigma A B) → BidirB E S U k1 lv N (.inf Γ (sigma A B) (sort ℓ)) →
      BidirB E S U k1 lv N (.chk Γ a A) → BidirB E S U k1 lv N (.chk Γ b (B.inst (ann a A))) →
      BidirB E S U k1 lv N (.chk Γ (pair a b) C)
  /-- Rule `Chk-Refl` (`def:mltt-k0` (3)): the endpoints are joinable with the argument. -/
  | chkRefl {Γ : Ctx} {a C D A x y : Term} {ℓ₀ ℓ : Level} :
      BidirB E S U k1 lv N (.inf Γ C D) → S.DefEq D (sort ℓ₀) → ℓ₀.WF U →
      S.DefEq C (ident A x y) → BidirB E S U k1 lv N (.inf Γ (ident A x y) (sort ℓ)) →
      BidirB E S U k1 lv N (.chk Γ a A) → S.DefEq x a → S.DefEq a y →
      BidirB E S U k1 lv N (.chk Γ (refl a) C)
  /-- Rule `Chk-Sub`: the expected type is a type. -/
  | chkSub {Γ : Ctx} {a A B D : Term} {ℓ₀ : Level} :
      BidirB E S U k1 lv N (.inf Γ B D) → S.DefEq D (sort ℓ₀) → ℓ₀.WF U →
      BidirB E S U k1 lv N (.inf Γ a A) → BidirB E S U k1 lv N (.sub Γ A B) →
      BidirB E S U k1 lv N (.chk Γ a B)
  /-- Subsumption by joinability (`def:mltt-k0` (2)). -/
  | subConv {Γ : Ctx} {A B : Term} : S.DefEq A B → BidirB E S U k1 lv N (.sub Γ A B)
  /-- Subsumption by cumulativity (`def:mltt-k0` (2)), with the named universes well
  formed and in the order of cumulativity. -/
  | subCum {Γ : Ctx} {A B : Term} {l₁ l₂ : Level} :
      S.DefEq A (sort l₁) → S.DefEq B (sort l₂) → l₁.CumLe l₂ → l₁.WF U → l₂.WF U →
      ((l₂.eval lv : ℕ) : ℕ∞) < N → BidirB E S U k1 lv N (.sub Γ A B)
  /-- Subsumption at `Π`-types, the `Π`-case of K₁ (`def:mltt-k0`, after the definition): the
  domains joinable, covariant in the codomain under the domain of the right side, with the
  named reducts types. -/
  | subPi {Γ : Ctx} {A B A₁ B₁ A₂ B₂ : Term} {ℓ ℓ' : Level} :
      k1 = true → S.DefEq A (pi A₁ B₁) → S.DefEq B (pi A₂ B₂) →
      BidirB E S U k1 lv N (.inf Γ (pi A₁ B₁) (sort ℓ)) →
      BidirB E S U k1 lv N (.inf Γ (pi A₂ B₂) (sort ℓ')) →
      S.DefEq A₁ A₂ → BidirB E S U k1 lv N (.sub (A₂ :: Γ) B₁ B₂) →
      BidirB E S U k1 lv N (.sub Γ A B)
  /-- Rule `Class-Ent` (Chapter 5, Section 5.5). -/
  | subClassEnt {Γ : Ctx} {A B : Term} {C e : Name} :
      k1 = true → S.DefEq A (const C []) → S.DefEq B (const e []) → E.KGClass S C e →
      BidirB E S U k1 lv N (.sub Γ A B)
  /-- Rule `Class-Sub` (Chapter 5, Section 5.5). -/
  | subClassSub {Γ : Ctx} {A B : Term} {C D : Name} :
      k1 = true → S.DefEq A (const C []) → S.DefEq B (const D []) → E.KGAnc S C D →
      BidirB E S U k1 lv N (.sub Γ A B)
  /-- Rule `Sing-I` (Chapter 5, Section 5.7). -/
  | chkSing {Γ : Ctx} {a C D T : Term} {s : Name} {l ℓ₀ : Level} :
      k1 = true → BidirB E S U k1 lv N (.inf Γ C D) → S.DefEq D (sort ℓ₀) → ℓ₀.WF U →
      S.DefEq C (mkSing s l T a) → E.KGSing S s → l.WF U →
      BidirB E S U k1 lv N (.chk Γ T (sort (.succ l))) → BidirB E S U k1 lv N (.chk Γ a T) →
      BidirB E S U k1 lv N (.chk Γ a C)
  /-- Rule `Join-I` in checking (Chapter 5, Section 5.7). -/
  | chkJoin {Γ : Ctx} {a C D T T₁ T₂ : Term} {j : Name} {l ℓ₀ : Level} :
      k1 = true → BidirB E S U k1 lv N (.inf Γ C D) → S.DefEq D (sort ℓ₀) → ℓ₀.WF U →
      S.DefEq C (mkJoin j l T₁ T₂) → E.KGJoin S j → l.WF U →
      BidirB E S U k1 lv N (.chk Γ T₁ (sort (.succ l))) →
      BidirB E S U k1 lv N (.chk Γ T₂ (sort (.succ l))) → (T = T₁ ∨ T = T₂) →
      BidirB E S U k1 lv N (.chk Γ a T) → BidirB E S U k1 lv N (.chk Γ a C)
  /-- Rule `Join-I` (Chapter 5, Section 5.7). -/
  | subJoinI {Γ : Ctx} {A B T T₁ T₂ : Term} {j : Name} {l : Level} :
      k1 = true → S.DefEq B (mkJoin j l T₁ T₂) → E.KGJoin S j → l.WF U →
      BidirB E S U k1 lv N (.chk Γ T₁ (sort (.succ l))) →
      BidirB E S U k1 lv N (.chk Γ T₂ (sort (.succ l))) → (T = T₁ ∨ T = T₂) →
      BidirB E S U k1 lv N (.sub Γ A T) → BidirB E S U k1 lv N (.sub Γ A B)
  /-- Rule `Join-L` (Chapter 5, Section 5.7), into a graph type. -/
  | subJoinL {Γ : Ctx} {A B T₁ T₂ : Term} {j c : Name} {l : Level} {ls : List Level}
      {as : List Term} :
      k1 = true → S.DefEq A (mkJoin j l T₁ T₂) → E.KGJoin S j → l.WF U →
      BidirB E S U k1 lv N (.chk Γ T₁ (sort (.succ l))) →
      BidirB E S U k1 lv N (.chk Γ T₂ (sort (.succ l))) → S.DefEq B (mkApp (const c ls) as) →
      E.KGConst S c → BidirB E S U k1 lv N (.sub Γ T₁ B) → BidirB E S U k1 lv N (.sub Γ T₂ B) →
      BidirB E S U k1 lv N (.sub Γ A B)
  /-- Rule `Sing-Sub` (Chapter 5, Section 5.7), into a graph type. -/
  | subSing {Γ : Ctx} {A B T b : Term} {s c : Name} {l : Level} {ls : List Level}
      {as : List Term} :
      k1 = true → S.DefEq A (mkSing s l T b) → E.KGSing S s → l.WF U →
      BidirB E S U k1 lv N (.chk Γ T (sort (.succ l))) → BidirB E S U k1 lv N (.chk Γ b T) →
      S.DefEq B (mkApp (const c ls) as) → E.KGConst S c → BidirB E S U k1 lv N (.sub Γ T B) →
      BidirB E S U k1 lv N (.sub Γ A B)


/-- `Γ ⊢ a ⇒ A` with the universes below `N` at `lv`. -/
abbrev InfB (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (lv : Nat → Nat) (N : ℕ∞) (Γ : Ctx)
    (a A : Term) : Prop :=
  BidirB E S U k1 lv N (.inf Γ a A)

/-- `Γ ⊢ a ⇐ A` with the universes below `N` at `lv`. -/
abbrev ChkB (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (lv : Nat → Nat) (N : ℕ∞) (Γ : Ctx)
    (a A : Term) : Prop :=
  BidirB E S U k1 lv N (.chk Γ a A)

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool} {lv : Nat → Nat} {N : ℕ∞}

/-- A derivation with bounded universes is a derivation. -/
theorem BidirB.toBidir {j : KJudgment} (h : BidirB E S U k1 lv N j) : Bidir E S U k1 j := by
  induction h with
  | var hi => exact .var hi
  | sort hℓ _ => exact .sort hℓ
  | const hc hlen hls => exact .const hc hlen hls
  | piF _ hC₁ hℓ₁ _ hC₂ hℓ₂ _ ihA ihB => exact .piF ihA hC₁ hℓ₁ ihB hC₂ hℓ₂
  | infLam _ hC hℓ _ ihA ihb => exact .infLam ihA hC hℓ ihb
  | infApp _ hCpi _ _ ihf ihpi iha => exact .infApp ihf hCpi ihpi iha
  | sigmaF _ hC₁ hℓ₁ _ hC₂ hℓ₂ _ ihA ihB => exact .sigmaF ihA hC₁ hℓ₁ ihB hC₂ hℓ₂
  | infFst _ hCs _ ihp ihsig => exact .infFst ihp hCs ihsig
  | infSnd _ hCs _ ihp ihsig => exact .infSnd ihp hCs ihsig
  | idF _ hC hℓ _ _ ihA iha ihb => exact .idF ihA hC hℓ iha ihb
  | infJ _ hT _ _ _ _ _ ihC ihM iha ihd ihb ihp => exact .infJ ihC hT ihM iha ihd ihb ihp
  | infAnn _ hC hℓ _ ihA iha => exact .infAnn ihA hC hℓ iha
  | chkLam _ hDℓ hℓ₀ hCpi _ _ hC' hℓ' hAA' _ ihCD ihpi ihA ihb =>
    exact .chkLam ihCD hDℓ hℓ₀ hCpi ihpi ihA hC' hℓ' hAA' ihb
  | chkPair _ hDℓ hℓ₀ hCs _ _ _ ihCD ihsig iha ihb =>
    exact .chkPair ihCD hDℓ hℓ₀ hCs ihsig iha ihb
  | chkRefl _ hDℓ hℓ₀ hCid _ _ hxa hay ihCD ihid iha =>
    exact .chkRefl ihCD hDℓ hℓ₀ hCid ihid iha hxa hay
  | chkSub _ hDℓ hℓ₀ _ _ ihBD ihinf ihsub => exact .chkSub ihBD hDℓ hℓ₀ ihinf ihsub
  | subConv hAB => exact .subConv hAB
  | subCum hA hB hle hl₁ hl₂ _ => exact .subCum hA hB hle hl₁ hl₂
  | subPi hk hA hB _ _ hdom _ ihP₁ ihP₂ ihcod => exact .subPi hk hA hB ihP₁ ihP₂ hdom ihcod
  | subClassEnt hk hA hB hC => exact .subClassEnt hk hA hB hC
  | subClassSub hk hA hB hC => exact .subClassSub hk hA hB hC
  | chkSing hk _ hD hℓ₀ hC hs hl _ _ ih₁ ih₂ ih₃ => exact .chkSing hk ih₁ hD hℓ₀ hC hs hl ih₂ ih₃
  | chkJoin hk _ hD hℓ₀ hC hj hl _ _ hT _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkJoin hk ih₁ hD hℓ₀ hC hj hl ih₂ ih₃ hT ih₄
  | subJoinI hk hB hj hl _ _ hT _ ih₁ ih₂ ih₃ => exact .subJoinI hk hB hj hl ih₁ ih₂ hT ih₃
  | subJoinL hk hA hj hl _ _ hB hc _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact .subJoinL hk hA hj hl ih₁ ih₂ hB hc ih₃ ih₄
  | subSing hk hA hs hl _ _ hB hc _ ih₁ ih₂ ih₃ => exact .subSing hk hA hs hl ih₁ ih₂ hB hc ih₃

/-- Every derivation has its universes below `⊤`. -/
theorem Bidir.toBidirB {j : KJudgment} (h : Bidir E S U k1 j) : BidirB E S U k1 lv ⊤ j := by
  induction h with
  | var hi => exact .var hi
  | sort hℓ => exact .sort hℓ (ENat.natCast_lt_top _)
  | const hc hlen hls => exact .const hc hlen hls
  | piF _ hC₁ hℓ₁ _ hC₂ hℓ₂ ihA ihB =>
    exact .piF ihA hC₁ hℓ₁ ihB hC₂ hℓ₂ (ENat.natCast_lt_top _)
  | infLam _ hC hℓ _ ihA ihb => exact .infLam ihA hC hℓ ihb
  | infApp _ hCpi _ _ ihf ihpi iha => exact .infApp ihf hCpi ihpi iha
  | sigmaF _ hC₁ hℓ₁ _ hC₂ hℓ₂ ihA ihB =>
    exact .sigmaF ihA hC₁ hℓ₁ ihB hC₂ hℓ₂ (ENat.natCast_lt_top _)
  | infFst _ hCs _ ihp ihsig => exact .infFst ihp hCs ihsig
  | infSnd _ hCs _ ihp ihsig => exact .infSnd ihp hCs ihsig
  | idF _ hC hℓ _ _ ihA iha ihb => exact .idF ihA hC hℓ iha ihb
  | infJ _ hT _ _ _ _ _ ihC ihM iha ihd ihb ihp => exact .infJ ihC hT ihM iha ihd ihb ihp
  | infAnn _ hC hℓ _ ihA iha => exact .infAnn ihA hC hℓ iha
  | chkLam _ hDℓ hℓ₀ hCpi _ _ hC' hℓ' hAA' _ ihCD ihpi ihA ihb =>
    exact .chkLam ihCD hDℓ hℓ₀ hCpi ihpi ihA hC' hℓ' hAA' ihb
  | chkPair _ hDℓ hℓ₀ hCs _ _ _ ihCD ihsig iha ihb =>
    exact .chkPair ihCD hDℓ hℓ₀ hCs ihsig iha ihb
  | chkRefl _ hDℓ hℓ₀ hCid _ _ hxa hay ihCD ihid iha =>
    exact .chkRefl ihCD hDℓ hℓ₀ hCid ihid iha hxa hay
  | chkSub _ hDℓ hℓ₀ _ _ ihBD ihinf ihsub => exact .chkSub ihBD hDℓ hℓ₀ ihinf ihsub
  | subConv hAB => exact .subConv hAB
  | subCum hA hB hle hl₁ hl₂ => exact .subCum hA hB hle hl₁ hl₂ (ENat.natCast_lt_top _)
  | subPi hk hA hB _ _ hdom _ ihP₁ ihP₂ ihcod => exact .subPi hk hA hB ihP₁ ihP₂ hdom ihcod
  | subClassEnt hk hA hB hC => exact .subClassEnt hk hA hB hC
  | subClassSub hk hA hB hC => exact .subClassSub hk hA hB hC
  | chkSing hk _ hD hℓ₀ hC hs hl _ _ ih₁ ih₂ ih₃ => exact .chkSing hk ih₁ hD hℓ₀ hC hs hl ih₂ ih₃
  | chkJoin hk _ hD hℓ₀ hC hj hl _ _ hT _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkJoin hk ih₁ hD hℓ₀ hC hj hl ih₂ ih₃ hT ih₄
  | subJoinI hk hB hj hl _ _ hT _ ih₁ ih₂ ih₃ => exact .subJoinI hk hB hj hl ih₁ ih₂ hT ih₃
  | subJoinL hk hA hj hl _ _ hB hc _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact .subJoinL hk hA hj hl ih₁ ih₂ hB hc ih₃ ih₄
  | subSing hk hA hs hl _ _ hB hc _ ih₁ ih₂ ih₃ => exact .subSing hk hA hs hl ih₁ ih₂ hB hc ih₃

end Eigenius
