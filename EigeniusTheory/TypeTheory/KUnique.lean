module

public import EigeniusTheory.TypeTheory.KTypes

/-!
# Uniqueness of inferred types and of universes in K₀ and K₁

Chapter 2, Section 2.9.3 (`def:mltt-k0`).

Inference in K₀ and K₁ is syntax-directed, so two derivations of `Γ ⊢ a ⇒ A` and
`Γ ⊢ a ⇒ A'` infer joinable types (`Inf.unique`): the rules read their types off the term,
off the context, or off a reduct named in a premise, and two reducts named for one type are
joinable with injective formers. Hence the universe at which a type is formed is unique up to
level equivalence (`Inf.level_unique`). Since `Prop` lies below no type universe, checking a type
against a universe does not change whether it is a proposition (`Chk.zero_iff`): a type checked
against `Sort ℓ` infers a universe at a level that is zero exactly where `ℓ` is.
-/

@[expose] public section

namespace Eigenius

open Term

/-- The type of a variable in a context is determined. -/
theorem Ctx.Lookup.unique {Γ : Ctx} {i : Nat} {A A' : Term} (h : Γ.Lookup i A)
    (h' : Γ.Lookup i A') : A = A' := by
  induction h generalizing A' with
  | zero => cases h'; rfl
  | succ _ ih =>
    cases h' with
    | succ h' => rw [ih h']

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-- The statement of the uniqueness of inferred types, by judgment shape. -/
def KJudgment.UniqueMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .inf Γ a A => ∀ {A' : Term}, Inf E S U k1 Γ a A' → S.DefEq A A'
  | _ => True

theorem Bidir.uniqueMotive (hS : S.Stable) (hL : S.LevelCompat) {j : KJudgment}
    (h : Bidir E S U k1 j) : j.UniqueMotive E S U k1 := by
  induction h with
  | var hl =>
    intro A' h'
    cases h' with
    | var hl' => rw [hl.unique hl']; exact RuleSet.DefEq.refl _
  | sort _ =>
    intro A' h'
    cases h' with
    | sort _ => exact RuleSet.DefEq.refl _
  | const hc _ _ =>
    intro A' h'
    cases h' with
    | const hc' _ _ =>
      rw [hc] at hc'
      cases hc'
      exact RuleSet.DefEq.refl _
  | piF _ hC₁ _ hC₂ ihA ihB =>
    intro A' h'
    cases h' with
    | piF hA' hC₁' hB' hC₂' =>
      have h₁ := Env.TypeSort.unique hS hL (ihA hA') hC₁ hC₁'
      have h₂ := Env.TypeSort.unique hS hL (ihB hB') hC₂ hC₂'
      exact RuleSet.DefEq.sort (Level.imax_congr h₁ h₂)
  | infLam _ _ _ _ ihb =>
    intro A' h'
    cases h' with
    | infLam _ _ hb' => exact RuleSet.DefEq.pi (RuleSet.DefEq.refl _) (ihb hb')
  | infApp _ hC _ _ ihf _ _ =>
    intro A' h'
    cases h' with
    | infApp hf' hC' _ _ =>
      obtain ⟨hA, hB⟩ := RuleSet.DefEq.pi_inj
        ((hC.symm.trans hS hL (ihf hf')).trans hS hL hC')
      exact RuleSet.DefEq.inst hB (RuleSet.DefEq.ann (RuleSet.DefEq.refl _) hA) 0
  | sigmaF _ hC₁ _ hC₂ ihA ihB =>
    intro A' h'
    cases h' with
    | sigmaF hA' hC₁' hB' hC₂' =>
      have h₁ := Env.TypeSort.unique hS hL (ihA hA') hC₁ hC₁'
      have h₂ := Env.TypeSort.unique hS hL (ihB hB') hC₂ hC₂'
      exact RuleSet.DefEq.sort (Level.max_congr h₁ h₂)
  | infFst _ hC _ ihp _ =>
    intro A' h'
    cases h' with
    | infFst hp' hC' _ =>
      exact (RuleSet.DefEq.sigma_inj ((hC.symm.trans hS hL (ihp hp')).trans hS hL hC')).1
  | infSnd _ hC _ ihp _ =>
    intro A' h'
    cases h' with
    | infSnd hp' hC' _ =>
      have hB := (RuleSet.DefEq.sigma_inj ((hC.symm.trans hS hL (ihp hp')).trans hS hL hC')).2
      exact RuleSet.DefEq.inst hB (RuleSet.DefEq.refl _) 0
  | idF _ _ _ _ _ _ _ =>
    intro A' h'
    cases h' with
    | idF _ _ _ _ => exact RuleSet.DefEq.refl _
  | infJ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro A' h'
    cases h' with
    | infJ _ _ _ _ _ _ _ => exact RuleSet.DefEq.refl _
  | infAnn _ _ _ _ _ =>
    intro A' h'
    cases h' with
    | infAnn _ _ _ => exact RuleSet.DefEq.refl _
  | recEmptyF _ _ =>
    intro A' h'
    cases h' with
    | recEmptyF _ _ => exact RuleSet.DefEq.refl _
  | recConsF _ _ _ _ _ hR _ _ _ =>
    intro A' h'
    cases h' with
    | recConsF _ _ _ _ _ hR' _ =>
      rw [hR.level_eq hR']
      exact RuleSet.DefEq.refl _
  | infProj _ _ hC _ hR hf ihr _ =>
    intro A' h'
    cases h' with
    | infProj _ hr' hC' _ hR' hf' =>
      have hRR' := (hC.symm.trans hS hL (ihr hr')).trans hS hL hC'
      exact RuleSet.DefEq.recFieldType? (RuleSet.DefEq.refl _) hR hR' hRR' hf hf'
  | _ => trivial

/-- Inferred types are unique up to joinability, in K₀ and in K₁. -/
theorem Inf.unique (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {a A A' : Term}
    (h : Inf E S U k1 Γ a A) (h' : Inf E S U k1 Γ a A') : S.DefEq A A' :=
  Bidir.uniqueMotive hS hL h h'

/-- The universe at which a type is formed is unique up to level equivalence. -/
theorem Inf.level_unique (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A D D' : Term}
    {ℓ ℓ' : Level} (h : Inf E S U k1 Γ A D) (hD : S.DefEq D (Term.sort ℓ))
    (h' : Inf E S U k1 Γ A D') (hD' : S.DefEq D' (Term.sort ℓ')) : ℓ ≈ ℓ' :=
  RuleSet.DefEq.sort_inj ((hD.symm.trans hS hL (Inf.unique hS hL h h')).trans hS hL hD')

/-- The universe level given by `TypeSort` for a type is unique up to level equivalence. -/
theorem Inf.typeSort_unique (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A D D' : Term}
    {ℓ ℓ' : Level} (h : Inf E S U k1 Γ A D) (hD : E.TypeSort S U k1 D ℓ)
    (h' : Inf E S U k1 Γ A D') (hD' : E.TypeSort S U k1 D' ℓ') : ℓ ≈ ℓ' :=
  Env.TypeSort.unique hS hL (Inf.unique hS hL h h') hD hD'

/-- Checking a type against a universe does not change whether it is a proposition: the
universe it infers is zero exactly where the universe it is checked against is. -/
theorem Chk.zero_iff (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A T D : Term}
    {ℓ m : Level} (h : Chk E S U k1 Γ A T) (hT : S.DefEq T (Term.sort ℓ)) (hℓ : ℓ.WF U)
    (hA : Inf E S U k1 Γ A D) (hD : E.TypeSort S U k1 D m) (ρ : Nat → Nat) :
    m.eval ρ = 0 ↔ ℓ.eval ρ = 0 := by
  obtain ⟨D₀, m₀, hA₀, hD₀, hm₀⟩ := h.inf_sort_le hS hL hT hℓ
  have hmm₀ := Level.equiv_def.mp (Inf.typeSort_unique hS hL hA hD hA₀ hD₀) ρ
  rw [hmm₀]
  exact ⟨(hm₀ ρ).2, fun h₀ ↦ Nat.le_zero.mp (h₀ ▸ (hm₀ ρ).1)⟩

end Eigenius
