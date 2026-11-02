module

public import EigeniusTheory.TypeTheory.KJModel
public import EigeniusTheory.TypeTheory.KValidity

/-!
# From K₀ to K₀ᴶ

Chapter 2, Section 2.9.3 (the remark on the typed-equality route after `thm:mltt-k0-consistency`).

The bridge (`JoinBridge`) states that two terms checked against one type in K₀, in a
well-formed context, that are joinable are equal at that type in K₀ᴶ. It is the equivalence of
untyped and typed conversion on typable terms, known for pure type systems and open for theories
with cumulative universes; it is a hypothesis here, as it is an open question in the chapter.

Given the bridge, every derivation of K₀ in a well-formed context is a derivation of K₀ᴶ with
the same judgment (`Bidir.toJ`): the typing rules correspond one to one, each joinability
premise between types becoming an equation at a universe that contains both, which the types'
well-formedness derivations supply, the type inferred for a head by validity in K₀
(`Inf.valid`); the endpoint premises of `Chk-Refl` become equations at the type of the
endpoints, by the bridge.
Consistency of K₀ follows from that of K₀ᴶ (`EnvModel.k0_consistency`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-- The equivalence of untyped and typed conversion, open in the chapter, for K₀: two terms
checked against one type in K₀, in a well-formed context, that are joinable, are equal at that
type in K₀ᴶ; and two joinable types of K₀ are equal at a universe in K₀ᴶ. The second clause is
not an instance of the first, since a proposition and a type of a type universe lie in no common
universe. -/
def JoinBridge (E : Env) (U : Nat) : Prop :=
  (∀ {Γ : Ctx} {a b A : Term}, KWfCtx E E.rules U false Γ → Chk E E.rules U false Γ a A →
    Chk E E.rules U false Γ b A → E.rules.DefEq a b → BidirJ E U (.eq Γ a b A)) ∧
  (∀ {Γ : Ctx} {X Y : Term}, KWfCtx E E.rules U false Γ → KType E E.rules U false Γ X →
    KType E E.rules U false Γ Y → E.rules.DefEq X Y → ∃ m, BidirJ E U (.eq Γ X Y (sort m)))

variable {E : Env} {U : Nat}

/-- The bridge at types. -/
theorem JoinBridge.types (hJB : JoinBridge E U) {Γ : Ctx} {X Y : Term}
    (hΓ : KWfCtx E E.rules U false Γ) (hX : KType E E.rules U false Γ X)
    (hY : KType E E.rules U false Γ Y) (h : E.rules.DefEq X Y) :
    ∃ m, BidirJ E U (.eq Γ X Y (sort m)) :=
  hJB.2 hΓ hX hY h

/-- The statement proved for each judgment of K₀: the same judgment in K₀ᴶ, for a well-formed
context, and for a subsumption between types. -/
def KJudgment.ToJ (E : Env) (U : Nat) : KJudgment → Prop
  | .inf Γ a A => KWfCtx E E.rules U false Γ → BidirJ E U (.inf Γ a A)
  | .chk Γ a A => KWfCtx E E.rules U false Γ → BidirJ E U (.chk Γ a A)
  | .sub Γ A B => KWfCtx E E.rules U false Γ → KType E E.rules U false Γ A →
      KType E E.rules U false Γ B → BidirJ E U (.sub Γ A B)

/-- Inversion of `Id-F` in K₀ᴶ: the endpoints check against the type. -/
theorem BidirJ.ident_inv {Γ : Ctx} {A x y T : Term} (h : BidirJ E U (.inf Γ (ident A x y) T)) :
    BidirJ E U (.chk Γ x A) ∧ BidirJ E U (.chk Γ y A) := by
  cases h with
  | idF _ _ _ hx hy => exact ⟨hx, hy⟩

/-- Every derivation of K₀ in a well-formed context is a derivation of K₀ᴶ, given the
equivalence of the two conversions (the typed-equality route of the remark after
`thm:mltt-k0-consistency`). -/
theorem Bidir.toJ (hJB : JoinBridge E U) (hE : E.ClosedTypes) (hK : E.KTyped E.rules false)
    {j : KJudgment} (h : Bidir E E.rules U false j) : j.ToJ E U := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  induction h with
  | var hl =>
    intro _
    exact .var hl
  | sort hℓ =>
    intro _
    exact .sort hℓ
  | const hc hlen hwf =>
    intro _
    exact .const hc hlen hwf
  | piF hA hC₁ hℓ₁ hB hC₂ hℓ₂ ihA ihB =>
    intro hΓ
    have hΓ' : KWfCtx E E.rules U false (_ :: _) := .cons hΓ ⟨_, _, hA, hC₁, hℓ₁⟩
    obtain ⟨_, e₁⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hA) (KType.sort hℓ₁) hC₁
    obtain ⟨_, e₂⟩ := hJB.types hΓ' (Inf.valid hE hK hS hL hΓ' hB) (KType.sort hℓ₂) hC₂
    exact .piF (ihA hΓ) e₁ hℓ₁ (ihB hΓ') e₂ hℓ₂
  | infLam hA hC hℓ _ ihA ihb =>
    intro hΓ
    have hΓ' : KWfCtx E E.rules U false (_ :: _) := .cons hΓ ⟨_, _, hA, hC, hℓ⟩
    obtain ⟨_, e⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hA) (KType.sort hℓ) hC
    exact .infLam (ihA hΓ) e hℓ (ihb hΓ')
  | infApp hf hC hpi _ ihf ihpi iha =>
    intro hΓ
    obtain ⟨_, e⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hf)
      ⟨_, _, hpi, RuleSet.DefEq.refl _, Inf.pi_sort_wf hpi⟩ hC
    exact .infApp (ihf hΓ) e (ihpi hΓ) (iha hΓ)
  | sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂ ihA ihB =>
    intro hΓ
    have hΓ' : KWfCtx E E.rules U false (_ :: _) := .cons hΓ ⟨_, _, hA, hC₁, hℓ₁⟩
    obtain ⟨_, e₁⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hA) (KType.sort hℓ₁) hC₁
    obtain ⟨_, e₂⟩ := hJB.types hΓ' (Inf.valid hE hK hS hL hΓ' hB) (KType.sort hℓ₂) hC₂
    exact .sigmaF (ihA hΓ) e₁ hℓ₁ (ihB hΓ') e₂ hℓ₂
  | infFst hp hC hsig ihp ihsig =>
    intro hΓ
    obtain ⟨_, e⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hp)
      ⟨_, _, hsig, RuleSet.DefEq.refl _, Inf.sigma_sort_wf hsig⟩ hC
    exact .infFst (ihp hΓ) e (ihsig hΓ)
  | infSnd hp hC hsig ihp ihsig =>
    intro hΓ
    obtain ⟨_, e⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hp)
      ⟨_, _, hsig, RuleSet.DefEq.refl _, Inf.sigma_sort_wf hsig⟩ hC
    exact .infSnd (ihp hΓ) e (ihsig hΓ)
  | idF hA hC hℓ _ _ ihA iha ihb =>
    intro hΓ
    obtain ⟨_, e⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hA) (KType.sort hℓ) hC
    exact .idF (ihA hΓ) e hℓ (iha hΓ) (ihb hΓ)
  | infJ hC hT hTpi _ _ _ _ ihC ihTpi _ ihd ihb ihp =>
    intro hΓ
    obtain ⟨_, e⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hC)
      ⟨_, _, hTpi, RuleSet.DefEq.refl _, Inf.pi_sort_wf hTpi⟩ hT
    exact .infJ (ihC hΓ) e (ihTpi hΓ) (ihd hΓ) (ihb hΓ) (ihp hΓ)
  | infAnn hA hC hℓ _ ihA iha =>
    intro hΓ
    obtain ⟨_, e⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hA) (KType.sort hℓ) hC
    exact .infAnn (ihA hΓ) e hℓ (iha hΓ)
  | chkLam hC hD hℓ₀ hCpi hpi hA hC' hℓ' hAA' _ ihC ihpi ihA ihb =>
    intro hΓ
    have hAT : KType E E.rules U false _ _ := ⟨_, _, hA, hC', hℓ'⟩
    obtain ⟨_, e₀⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hC) (KType.sort hℓ₀) hD
    obtain ⟨_, e₁⟩ := hJB.types hΓ ⟨_, _, hC, hD, hℓ₀⟩
      ⟨_, _, hpi, RuleSet.DefEq.refl _, Inf.pi_sort_wf hpi⟩ hCpi
    obtain ⟨_, e₂⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hA) (KType.sort hℓ') hC'
    obtain ⟨_, e₃⟩ := hJB.types hΓ hAT (Inf.pi_inv hpi).1 hAA'
    exact .chkLam (ihC hΓ) e₀ hℓ₀ e₁ (ihpi hΓ) (ihA hΓ) e₂ hℓ' e₃ (ihb (.cons hΓ hAT))
  | chkPair hC hD hℓ₀ hCsig hsig _ _ ihC ihsig iha ihb =>
    intro hΓ
    obtain ⟨_, e₀⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hC) (KType.sort hℓ₀) hD
    obtain ⟨_, e₁⟩ := hJB.types hΓ ⟨_, _, hC, hD, hℓ₀⟩
      ⟨_, _, hsig, RuleSet.DefEq.refl _, Inf.sigma_sort_wf hsig⟩ hCsig
    exact .chkPair (ihC hΓ) e₀ hℓ₀ e₁ (ihsig hΓ) (iha hΓ) (ihb hΓ)
  | chkRefl hC hD hℓ₀ hCid hid ha hxa hay ihC ihid iha =>
    intro hΓ
    obtain ⟨-, hx, hy, hidT⟩ := Inf.ident_inv hid
    obtain ⟨_, e₀⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hC) (KType.sort hℓ₀) hD
    obtain ⟨_, e₁⟩ := hJB.types hΓ ⟨_, _, hC, hD, hℓ₀⟩ hidT hCid
    exact .chkRefl (ihC hΓ) e₀ hℓ₀ e₁ (ihid hΓ) (iha hΓ) (hJB.1 hΓ hx ha hxa) (hJB.1 hΓ ha hy hay)
  | chkSub hB hD hℓ₀ ha _ ihB iha ihsub =>
    intro hΓ
    obtain ⟨_, e₀⟩ := hJB.types hΓ (Inf.valid hE hK hS hL hΓ hB) (KType.sort hℓ₀) hD
    exact .chkSub (ihB hΓ) e₀ hℓ₀ (iha hΓ)
      (ihsub hΓ (Inf.valid hE hK hS hL hΓ ha) ⟨_, _, hB, hD, hℓ₀⟩)
  | subConv h =>
    intro hΓ hAT hBT
    obtain ⟨_, e⟩ := hJB.types hΓ hAT hBT h
    exact .subConv e
  | subCum hA hB hle hl₁ hl₂ =>
    intro hΓ hAT hBT
    obtain ⟨_, e₁⟩ := hJB.types hΓ hAT (KType.sort hl₁) hA
    obtain ⟨_, e₂⟩ := hJB.types hΓ hBT (KType.sort hl₂) hB
    exact .subCum e₁ e₂ hle hl₁ hl₂
  | subPi hk _ _ _ _ _ _ _ _ _ => exact absurd hk Bool.false_ne_true
  | subClassEnt hk _ _ _ => exact absurd hk Bool.false_ne_true
  | subClassSub hk _ _ _ => exact absurd hk Bool.false_ne_true
  | chkSing hk _ _ _ _ _ _ _ _ _ _ _ => exact absurd hk Bool.false_ne_true
  | chkJoin hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hk Bool.false_ne_true
  | subJoinI hk _ _ _ _ _ _ _ _ _ _ => exact absurd hk Bool.false_ne_true
  | subJoinL hk _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hk Bool.false_ne_true
  | subSing hk _ _ _ _ _ _ _ _ _ _ _ => exact absurd hk Bool.false_ne_true

namespace EnvModel

variable {M : ModelStructure.{u}} (EM : EnvModel E M) (lv : Nat → Nat)

/-- The consistency of K₀ through K₀ᴶ, relative to the equivalence of the two conversions (the
typed-equality route of the remark after `thm:mltt-k0-consistency`): a term checked in K₀ in a
well-formed context denotes an element of its type at every environment of the context. -/
theorem k0_consistency (hJB : JoinBridge E U) (hE : E.ClosedTypes)
    (hK : E.KTyped E.rules false) {Γ : Ctx} {a A : Term} (hΓ : KWfCtx E E.rules U false Γ)
    (h : Chk E E.rules U false Γ a A) {ρ : Nat → M.Val} (hρ : EM.EnvOf lv Γ ρ) :
    M.interp EM.cv lv a ρ ∈ M.El (M.interp EM.cv lv A ρ) :=
  EM.interp_mem_of_chk lv (Bidir.toJ hJB hE hK h hΓ) hρ

/-- The consistency of K₀ through K₀ᴶ, in particular: relative to the equivalence of the two
conversions, no closed term checks in K₀ against a type whose interpretation is empty. -/
theorem k0_not_chk_of_El_eq_empty (hJB : JoinBridge E U) (hE : E.ClosedTypes)
    (hK : E.KTyped E.rules false) {a A : Term} (ρ : Nat → M.Val)
    (hA : M.El (M.interp EM.cv lv A ρ) = ∅) : ¬ Chk E E.rules U false [] a A :=
  fun h ↦ EM.not_chk_of_El_eq_empty lv ρ hA (Bidir.toJ hJB hE hK h .nil)

end EnvModel

end Eigenius
