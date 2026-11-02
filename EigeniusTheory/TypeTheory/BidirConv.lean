module

public import EigeniusTheory.TypeTheory.BidirSubstitution

/-!
# Context conversion in K₀ and K₁

Chapter 2, Section 2.9.3 (context conversion, for the `Π`-case of subsumption).

A judgment of K₀ or K₁ holds when an entry of its context is replaced by a definitionally
equal term. The terms of the judgment are unchanged. A type inferred for a term
changes up to definitional equality, since the variable whose entry changed infers the new
entry; the named reducts, chosen up to joinability, stay, and so do the types that the formers
infer. The `Π`-case of subsumption compares the codomains under joinable domains, so the
composition of two `Π`-cases (`SubK.trans`), the inversion of a subsumption into a `Π`-type
(`SubK.pi_inv_right`), and checking against a supertype (`Chk.sub`) move a codomain judgment
from one domain to the other, which is where the lemma is used.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-! ### The types inferred for type formers -/

theorem Inf.pi_sort {Γ : Ctx} {A B T : Term} (h : Inf E S U k1 Γ (Term.pi A B) T) :
    ∃ ℓ, T = Term.sort ℓ := by
  cases h with
  | piF _ _ _ _ _ _ => exact ⟨_, rfl⟩

theorem Inf.sigma_sort {Γ : Ctx} {A B T : Term}
    (h : Inf E S U k1 Γ (Term.sigma A B) T) : ∃ ℓ, T = Term.sort ℓ := by
  cases h with
  | sigmaF _ _ _ _ _ _ => exact ⟨_, rfl⟩

theorem Inf.ident_sort {Γ : Ctx} {A a b T : Term}
    (h : Inf E S U k1 Γ (Term.ident A a b) T) : T = Term.sort .zero := by
  cases h with
  | idF _ _ _ _ _ => rfl

/-! ### Context conversion -/

/-- The statement of context conversion by judgment shape, for the new context `Γ'`: a term
infers a definitionally equal type, and checking and subsumption are unchanged. -/
def KJudgment.ConvMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ' : Ctx) :
    KJudgment → Prop
  | .inf _ b T => ∃ T', Inf E S U k1 Γ' b T' ∧ S.DefEq T' T
  | .chk _ b B => Chk E S U k1 Γ' b B
  | .sub _ A B => SubK E S U k1 Γ' A B

theorem Bidir.ctxConv (hS : S.Stable) (hL : S.LevelCompat) {j : KJudgment}
    (h : Bidir E S U k1 j) : ∀ {Δ Γ : Ctx} {A A' : Term}, j.ctxOf = Δ ++ A :: Γ →
    S.DefEq A A' → j.ConvMotive E S U k1 (Δ ++ A' :: Γ) := by
  induction h with
  | var hi =>
    rename_i Γ₀ i T
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    by_cases hieq : i = Δ.length
    · subst hieq
      refine ⟨_, .var (Ctx.Lookup.narrow_self Δ), ?_⟩
      rw [hi.narrow_eq]
      exact RuleSet.DefEq.liftN hAA'.symm _ 0
    · exact ⟨_, .var (hi.narrow_ne hieq), RuleSet.DefEq.refl _⟩
  | sort hℓ =>
    intro Δ Γ A A' hΔ hAA'
    exact ⟨_, .sort hℓ, RuleSet.DefEq.refl _⟩
  | const hc hlen hls =>
    intro Δ Γ A A' hΔ hAA'
    exact ⟨_, .const hc hlen hls, RuleSet.DefEq.refl _⟩
  | piF _ hC₁ hℓ₁ _ hC₂ hℓ₂ ih₁ ih₂ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C₁', h₁, hC₁'⟩ := ih₁ rfl hAA'
    obtain ⟨C₂', h₂, hC₂'⟩ := ih₂ (Δ := _ :: Δ) rfl hAA'
    exact ⟨_, .piF h₁ (hC₁'.trans hS hL hC₁) hℓ₁ h₂ (hC₂'.trans hS hL hC₂) hℓ₂,
      RuleSet.DefEq.refl _⟩
  | infLam _ hC hℓ _ ih₁ ih₂ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C', h₁, hC'⟩ := ih₁ rfl hAA'
    obtain ⟨B', h₂, hB'⟩ := ih₂ (Δ := _ :: Δ) rfl hAA'
    exact ⟨_, .infLam h₁ (hC'.trans hS hL hC) hℓ h₂,
      RuleSet.DefEq.pi (RuleSet.DefEq.refl _) hB'⟩
  | infApp _ hC _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C', h₁, hC'⟩ := ih₁ rfl hAA'
    obtain ⟨T, h₂, -⟩ := ih₂ rfl hAA'
    obtain ⟨ℓ', rfl⟩ := h₂.pi_sort
    exact ⟨_, .infApp h₁ (hC'.trans hS hL hC) h₂ (ih₃ rfl hAA'), RuleSet.DefEq.refl _⟩
  | sigmaF _ hC₁ hℓ₁ _ hC₂ hℓ₂ ih₁ ih₂ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C₁', h₁, hC₁'⟩ := ih₁ rfl hAA'
    obtain ⟨C₂', h₂, hC₂'⟩ := ih₂ (Δ := _ :: Δ) rfl hAA'
    exact ⟨_, .sigmaF h₁ (hC₁'.trans hS hL hC₁) hℓ₁ h₂ (hC₂'.trans hS hL hC₂) hℓ₂,
      RuleSet.DefEq.refl _⟩
  | infFst _ hC _ ih₁ ih₂ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C', h₁, hC'⟩ := ih₁ rfl hAA'
    obtain ⟨T, h₂, -⟩ := ih₂ rfl hAA'
    obtain ⟨ℓ', rfl⟩ := h₂.sigma_sort
    exact ⟨_, .infFst h₁ (hC'.trans hS hL hC) h₂, RuleSet.DefEq.refl _⟩
  | infSnd _ hC _ ih₁ ih₂ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C', h₁, hC'⟩ := ih₁ rfl hAA'
    obtain ⟨T, h₂, -⟩ := ih₂ rfl hAA'
    obtain ⟨ℓ', rfl⟩ := h₂.sigma_sort
    exact ⟨_, .infSnd h₁ (hC'.trans hS hL hC) h₂, RuleSet.DefEq.refl _⟩
  | idF _ hC hℓ _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C', h₁, hC'⟩ := ih₁ rfl hAA'
    exact ⟨_, .idF h₁ (hC'.trans hS hL hC) hℓ (ih₂ rfl hAA') (ih₃ rfl hAA'),
      RuleSet.DefEq.refl _⟩
  | infJ _ hT _ _ _ _ _ ih₁ ih₂ ihA ih₃ ih₄ ih₅ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨T', h₁, hT'⟩ := ih₁ rfl hAA'
    obtain ⟨T₂, h₂, -⟩ := ih₂ rfl hAA'
    obtain ⟨ℓ', rfl⟩ := h₂.pi_sort
    exact ⟨_, .infJ h₁ (hT'.trans hS hL hT) h₂ (ihA rfl hAA') (ih₃ rfl hAA') (ih₄ rfl hAA')
      (ih₅ rfl hAA'), RuleSet.DefEq.refl _⟩
  | infAnn _ hC hℓ _ ih₁ ih₂ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C', h₁, hC'⟩ := ih₁ rfl hAA'
    exact ⟨_, .infAnn h₁ (hC'.trans hS hL hC) hℓ (ih₂ rfl hAA'), RuleSet.DefEq.refl _⟩
  | chkLam _ hD hℓ₀ hC _ _ hC' hℓ' hdom _ ih₁ ih₂ ih₃ ih₄ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    obtain ⟨T, h₂, -⟩ := ih₂ rfl hAA'
    obtain ⟨ℓ'', rfl⟩ := h₂.pi_sort
    obtain ⟨C'', h₃, hC''⟩ := ih₃ rfl hAA'
    exact .chkLam h₁ (hD'.trans hS hL hD) hℓ₀ hC h₂ h₃ (hC''.trans hS hL hC') hℓ' hdom
      (ih₄ (Δ := _ :: Δ) rfl hAA')
  | chkPair _ hD hℓ₀ hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    obtain ⟨T, h₂, -⟩ := ih₂ rfl hAA'
    obtain ⟨ℓ'', rfl⟩ := h₂.sigma_sort
    exact .chkPair h₁ (hD'.trans hS hL hD) hℓ₀ hC h₂ (ih₃ rfl hAA') (ih₄ rfl hAA')
  | chkRefl _ hD hℓ₀ hC _ _ hxa hay ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D₁, h₁, hD₁⟩ := ih₁ rfl hAA'
    obtain ⟨T, h₂, -⟩ := ih₂ rfl hAA'
    obtain rfl := h₂.ident_sort
    exact .chkRefl h₁ (hD₁.trans hS hL hD) hℓ₀ hC h₂ (ih₃ rfl hAA') hxa hay
  | chkSub _ hD hℓ₀ _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    obtain ⟨T', h₂, hT'⟩ := ih₂ rfl hAA'
    exact .chkSub h₁ (hD'.trans hS hL hD) hℓ₀ h₂ (SubK.defEq_left hS hL (ih₃ rfl hAA') hT'.symm)
  | subConv hAB =>
    intro Δ Γ A A' hΔ hAA'
    exact .subConv hAB
  | subCum hAm hBn hmn hm hn =>
    intro Δ Γ A A' hΔ hAA'
    exact .subCum hAm hBn hmn hm hn
  | subPi hk hA₁ hB₂ _ _ hdom _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨T₁, h₁, -⟩ := ih₁ rfl hAA'
    obtain ⟨ℓ₁', rfl⟩ := h₁.pi_sort
    obtain ⟨T₂, h₂, -⟩ := ih₂ rfl hAA'
    obtain ⟨ℓ₂', rfl⟩ := h₂.pi_sort
    exact .subPi hk hA₁ hB₂ h₁ h₂ hdom (ih₃ (Δ := _ :: Δ) rfl hAA')
  | subClassEnt hk hA hB hC =>
    intro Δ Γ A A' hΔ hAA'
    exact .subClassEnt hk hA hB hC
  | subClassSub hk hA hB hC =>
    intro Δ Γ A A' hΔ hAA'
    exact .subClassSub hk hA hB hC
  | chkSing hk _ hD hℓ₀ hC hs hl _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    exact .chkSing hk h₁ (hD'.trans hS hL hD) hℓ₀ hC hs hl (ih₂ rfl hAA') (ih₃ rfl hAA')
  | chkJoin hk _ hD hℓ₀ hC hj hl _ _ hT _ ih₁ ih₂ ih₃ ih₄ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    exact .chkJoin hk h₁ (hD'.trans hS hL hD) hℓ₀ hC hj hl (ih₂ rfl hAA') (ih₃ rfl hAA') hT
      (ih₄ rfl hAA')
  | subJoinI hk hB hj hl _ _ hT _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    exact .subJoinI hk hB hj hl (ih₁ rfl hAA') (ih₂ rfl hAA') hT (ih₃ rfl hAA')
  | subJoinL hk hA hj hl _ _ hB hc _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    exact .subJoinL hk hA hj hl (ih₁ rfl hAA') (ih₂ rfl hAA') hB hc (ih₃ rfl hAA')
      (ih₄ rfl hAA')
  | subSing hk hA hs hl _ _ hB hc _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    exact .subSing hk hA hs hl (ih₁ rfl hAA') (ih₂ rfl hAA') hB hc (ih₃ rfl hAA')

/-- Context conversion at the innermost entry, for inference. -/
theorem Inf.ctxConv₀ (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A A' b T : Term}
    (h : Inf E S U k1 (A :: Γ) b T) (hAA' : S.DefEq A A') :
    ∃ T', Inf E S U k1 (A' :: Γ) b T' ∧ S.DefEq T' T :=
  h.ctxConv hS hL (Δ := []) rfl hAA'

/-- Context conversion at the innermost entry, for checking. -/
theorem Chk.ctxConv₀ (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A A' b B : Term}
    (h : Chk E S U k1 (A :: Γ) b B) (hAA' : S.DefEq A A') : Chk E S U k1 (A' :: Γ) b B :=
  h.ctxConv hS hL (Δ := []) rfl hAA'

/-- Context conversion at the innermost entry, for subsumption. -/
theorem SubK.ctxConv₀ (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {A A' B B' : Term} (h : SubK E S U k1 (A :: Γ) B B') (hAA' : S.DefEq A A') :
    SubK E S U k1 (A' :: Γ) B B' :=
  h.ctxConv hS hL (Δ := []) rfl hAA'

end Eigenius
