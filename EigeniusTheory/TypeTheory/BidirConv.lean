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
  | piF _ _ _ _ => exact ⟨_, rfl⟩

theorem Inf.sigma_sort {Γ : Ctx} {A B T : Term}
    (h : Inf E S U k1 Γ (Term.sigma A B) T) : ∃ ℓ, T = Term.sort ℓ := by
  cases h with
  | sigmaF _ _ _ _ => exact ⟨_, rfl⟩

theorem Inf.ident_sort {Γ : Ctx} {A a b T : Term}
    (h : Inf E S U k1 Γ (Term.ident A a b) T) : T = Term.sort .zero := by
  cases h with
  | idF _ _ _ _ => rfl

theorem Inf.recCons_sort {Γ : Ctx} {l : Name} {A R T : Term}
    (h : Inf E S U k1 Γ (Term.recCons l A R) T) : ∃ w, T = Term.sort (.succ (.succ w)) := by
  cases h with
  | recConsF _ _ _ _ _ _ _ => exact ⟨_, rfl⟩

theorem Term.IsRecTy.level_eq {R : Term} {w₁ w₂ : Level} (h₁ : R.IsRecTy w₁) (h₂ : R.IsRecTy w₂) :
    w₁ = w₂ := by
  induction h₁ with
  | empty _ => cases h₂; rfl
  | cons _ _ _ _ _ ih => cases h₂ with | cons _ _ _ h₂' _ => exact ih h₂'

theorem Inf.recTy_sort {Γ : Ctx} {R T : Term} {w : Level} (hR : R.IsRecTy w)
    (h : Inf E S U k1 Γ R T) : T = Term.sort (.succ (.succ w)) := by
  cases hR with
  | empty _ => cases h; rfl
  | cons _ _ _ hR' _ =>
    cases h with
    | recConsF _ _ _ _ _ hR'' _ =>
      rw [hR'.level_eq hR'']

theorem Inf.mkRecTy_isRecTy {Γ : Ctx} {w : Level} {fs : List (Name × Term)} {T : Term}
    (h : Inf E S U k1 Γ (mkRecTy w fs) T) : (mkRecTy w fs).IsRecTy w := by
  cases fs with
  | nil => exact .empty w
  | cons p fs =>
    cases h with
    | @recConsF _ _ _ _ _ _ w' _ _ _ _ htail hR hfresh =>
      have hweq : w' = w := by
        clear hfresh htail
        induction fs with
        | nil => cases hR; rfl
        | cons _ fs ih => cases hR with | cons _ _ _ hR' _ => exact ih hR'
      subst hweq
      exact .cons p.1 p.2 (mkRecTy w' fs) hR hfresh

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
  | piF _ hC₁ _ hC₂ ih₁ ih₂ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C₁', h₁, hC₁'⟩ := ih₁ rfl hAA'
    obtain ⟨C₂', h₂, hC₂'⟩ := ih₂ (Δ := _ :: Δ) rfl hAA'
    exact ⟨_, .piF h₁ (hC₁.defEq_left hS hL hC₁') h₂ (hC₂.defEq_left hS hL hC₂'),
      RuleSet.DefEq.refl _⟩
  | infLam _ hC _ ih₁ ih₂ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C', h₁, hC'⟩ := ih₁ rfl hAA'
    obtain ⟨B', h₂, hB'⟩ := ih₂ (Δ := _ :: Δ) rfl hAA'
    exact ⟨_, .infLam h₁ (hC.defEq_left hS hL hC') h₂,
      RuleSet.DefEq.pi (RuleSet.DefEq.refl _) hB'⟩
  | infApp _ hC _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C', h₁, hC'⟩ := ih₁ rfl hAA'
    obtain ⟨T, h₂, -⟩ := ih₂ rfl hAA'
    obtain ⟨ℓ', rfl⟩ := h₂.pi_sort
    exact ⟨_, .infApp h₁ (hC'.trans hS hL hC) h₂ (ih₃ rfl hAA'), RuleSet.DefEq.refl _⟩
  | sigmaF _ hC₁ _ hC₂ ih₁ ih₂ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C₁', h₁, hC₁'⟩ := ih₁ rfl hAA'
    obtain ⟨C₂', h₂, hC₂'⟩ := ih₂ (Δ := _ :: Δ) rfl hAA'
    exact ⟨_, .sigmaF h₁ (hC₁.defEq_left hS hL hC₁') h₂ (hC₂.defEq_left hS hL hC₂'),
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
  | idF _ hC _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C', h₁, hC'⟩ := ih₁ rfl hAA'
    exact ⟨_, .idF h₁ (hC.defEq_left hS hL hC') (ih₂ rfl hAA') (ih₃ rfl hAA'),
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
  | infAnn _ hC _ ih₁ ih₂ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C', h₁, hC'⟩ := ih₁ rfl hAA'
    exact ⟨_, .infAnn h₁ (hC.defEq_left hS hL hC') (ih₂ rfl hAA'), RuleSet.DefEq.refl _⟩
  | chkLam _ hD hC _ _ hC' hdom _ ih₁ ih₂ ih₃ ih₄ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    obtain ⟨T, h₂, -⟩ := ih₂ rfl hAA'
    obtain ⟨ℓ'', rfl⟩ := h₂.pi_sort
    obtain ⟨C'', h₃, hC''⟩ := ih₃ rfl hAA'
    exact .chkLam h₁ (hD.defEq_left hS hL hD') hC h₂ h₃ (hC'.defEq_left hS hL hC'') hdom
      (ih₄ (Δ := _ :: Δ) rfl hAA')
  | chkPair _ hD hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    obtain ⟨T, h₂, -⟩ := ih₂ rfl hAA'
    obtain ⟨ℓ'', rfl⟩ := h₂.sigma_sort
    exact .chkPair h₁ (hD.defEq_left hS hL hD') hC h₂ (ih₃ rfl hAA') (ih₄ rfl hAA')
  | chkRefl _ hD hC _ _ hxa hay ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D₁, h₁, hD₁⟩ := ih₁ rfl hAA'
    obtain ⟨T, h₂, -⟩ := ih₂ rfl hAA'
    obtain rfl := h₂.ident_sort
    exact .chkRefl h₁ (hD.defEq_left hS hL hD₁) hC h₂ (ih₃ rfl hAA') hxa hay
  | chkSub _ hD _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    obtain ⟨T', h₂, hT'⟩ := ih₂ rfl hAA'
    exact .chkSub h₁ (hD.defEq_left hS hL hD') h₂ (SubK.defEq_left hS hL (ih₃ rfl hAA') hT'.symm)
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
  | chkSing hk _ hD hC hs hl _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    exact .chkSing hk h₁ (hD.defEq_left hS hL hD') hC hs hl (ih₂ rfl hAA') (ih₃ rfl hAA')
  | chkJoin hk _ hD hC hj hl _ _ hT _ ih₁ ih₂ ih₃ ih₄ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    exact .chkJoin hk h₁ (hD.defEq_left hS hL hD') hC hj hl (ih₂ rfl hAA') (ih₃ rfl hAA') hT
      (ih₄ rfl hAA')
  | subJoinI hk hB hj hl _ _ hT _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    exact .subJoinI hk hB hj hl (ih₁ rfl hAA') (ih₂ rfl hAA') hT (ih₃ rfl hAA')
  | subJoinL hk hA hj hl _ _ hB _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    exact .subJoinL hk hA hj hl (ih₁ rfl hAA') (ih₂ rfl hAA') hB (ih₃ rfl hAA') (ih₄ rfl hAA')
  | subSing hk hA hs hl _ _ hB _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    exact .subSing hk hA hs hl (ih₁ rfl hAA') (ih₂ rfl hAA') hB (ih₃ rfl hAA')
  | recEmptyF hk hw =>
    intro Δ Γ A A' hΔ hAA'
    exact ⟨_, .recEmptyF hk hw, RuleSet.DefEq.refl _⟩
  | recConsF hk _ hC₁ hu _ hR hfresh ih₁ ih₂ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C₁', h₁, hC₁'⟩ := ih₁ rfl hAA'
    obtain ⟨T₂, h₂, -⟩ := ih₂ (Δ := _ :: Δ) rfl hAA'
    obtain rfl := h₂.recTy_sort hR
    exact ⟨_, .recConsF hk h₁ (hC₁.defEq_left hS hL hC₁') hu h₂ hR hfresh, RuleSet.DefEq.refl _⟩
  | infProj hk _ hCR _ hR hf ih₁ ih₂ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨C', h₁, hC'⟩ := ih₁ rfl hAA'
    obtain ⟨T₂, h₂, -⟩ := ih₂ rfl hAA'
    obtain rfl := h₂.recTy_sort hR
    exact ⟨_, .infProj hk h₁ (hC'.trans hS hL hCR) h₂ hR hf, RuleSet.DefEq.refl _⟩
  | chkRvalEmpty hk _ hD hC hw ih₁ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    exact .chkRvalEmpty hk h₁ (hD.defEq_left hS hL hD') hC hw
  | chkRvalConsHit hk _ hD hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    obtain ⟨T₂, h₂, -⟩ := ih₂ rfl hAA'
    obtain ⟨w', rfl⟩ := h₂.recCons_sort
    exact .chkRvalConsHit hk h₁ (hD.defEq_left hS hL hD') hC h₂ (ih₃ rfl hAA') (ih₄ rfl hAA')
  | chkRvalConsExtra hk _ hD hC _ hR hfresh _ hTT₀ _ hUT hu _ ih₁ ih₂ ih₃ ih₄ ih₅ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    obtain ⟨T₂, h₂, -⟩ := ih₂ rfl hAA'
    obtain rfl := h₂.recTy_sort hR
    obtain ⟨T', h₃, hT'⟩ := ih₃ rfl hAA'
    obtain ⟨UT', h₄, hUT'⟩ := ih₄ rfl hAA'
    exact .chkRvalConsExtra hk h₁ (hD.defEq_left hS hL hD') hC h₂ hR hfresh h₃
      (hT'.trans hS hL hTT₀) h₄ (hUT.defEq_left hS hL hUT') hu (ih₅ rfl hAA')
  | @subRec Γ₀ A₁ B₁ w w' fs fs' hk hA hB hR₁ hR₂ hw hsub _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨T₁, h₁, -⟩ := ih₁ rfl hAA'
    obtain ⟨T₂, h₂, -⟩ := ih₂ rfl hAA'
    obtain rfl := h₁.recTy_sort (Inf.mkRecTy_isRecTy hR₁)
    obtain rfl := h₂.recTy_sort (Inf.mkRecTy_isRecTy hR₂)
    refine .subRec hk hA hB h₁ h₂ hw hsub fun j l A'₀ i A₀ hj hi ↦ ?_
    have hih := ih₃ j l A'₀ i A₀ hj hi (Δ := recTel fs ++ Δ) (Γ := Γ)
      (by simp only [KJudgment.ctxOf, List.append_assoc]) hAA'
    simpa only [KJudgment.ConvMotive, List.append_assoc] using hih
  | chkClassMem hk _ hD hT hc ih₁ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₁, hD'⟩ := ih₁ rfl hAA'
    exact .chkClassMem hk h₁ (hD.defEq_left hS hL hD') hT hc
  | subClassSet hk hA hB hc hcum hℓ =>
    intro Δ Γ A A' hΔ hAA'
    exact .subClassSet hk hA hB hc hcum hℓ
  | subClassVar hk hc _ _ hDc hBe ih₁ ih₂ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    obtain ⟨D', h₂, hD'⟩ := ih₂ rfl hAA'
    exact .subClassVar hk hc (ih₁ rfl hAA') h₂ (hD'.trans hS hL hDc) hBe
  | subRef hk hr hl hl' hA hB hR hR' hcs hcs' hin hin' _ _ _ hanc ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' hΔ hAA'
    simp only [KJudgment.ctxOf] at hΔ
    subst hΔ
    exact .subRef hk hr hl hl' hA hB hR hR' hcs hcs' hin hin' (ih₁ rfl hAA') (ih₂ rfl hAA')
      (ih₃ rfl hAA') hanc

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
