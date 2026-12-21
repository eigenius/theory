module

public import EigeniusTheory.TypeTheory.SValidity

/-!
# Environment weakening of the stratified interpretation

Chapter 2, Section 2.9.3 (the stratified model and the model of an environment).

An environment `E'` that extends `E`, its lookups extending those of `E` and its rules
containing those of `E`, has more derivations than `E`, so its sorts read more terms. On a term
typed in `E` the two agree: a proof in `E` is a proof in `E'`, and conversely `E'` reads the
sort off the term's own derivation lifted to `E'`, by sort agreement in `E'`, which gives a
witness in `E` (`KIsProof.env_iff`, `KIsProp.env_iff`). So the interpretation of a term typed in
`E` is the same in `E` and in `E'`, under valuations of the constants that agree on the
constants of `E` (`Bidir.sEnvWeak`). The model of an environment is built declaration by
declaration on this: the membership of a constant in its type, read in the environment before
it, holds in every environment that extends that one.
-/

@[expose] public section

namespace Eigenius

universe u

open Term

variable {E E' : Env} {U : Nat} {k1 : Bool}

/-- Joinability of contexts is monotone in the rules. -/
theorem CtxJoin.mono_rules {S S' : RuleSet} (hR : ∀ {t u}, S.R t u → S'.R t u) {Γ Γ' : Ctx}
    (h : CtxJoin S Γ Γ') : CtxJoin S' Γ Γ' :=
  h.imp fun _ _ hd ↦ RuleSet.DefEq.mono hR hd

/-! ### The constants of a typed term -/

/-- The constants of a checked or inferring term are declared, by judgment shape. -/
def KJudgment.MentionsMotive (E : Env) : KJudgment → Prop
  | .inf _ t _ => ∀ c, Mentions c t → ∃ x, E.type? c = some x
  | .chk _ t _ => ∀ c, Mentions c t → ∃ x, E.type? c = some x
  | .sub _ _ _ => True

/-- A typed term mentions only declared constants. -/
theorem Bidir.mentions {S : RuleSet} {j : KJudgment} (h : Bidir E S U k1 j) :
    j.MentionsMotive E := by
  induction h with
  | var => intro c hc; exact hc.elim
  | sort => intro c hc; exact hc.elim
  | const hc' => intro c hc; cases hc; exact ⟨_, hc'⟩
  | piF _ _ _ _ ihA ihB => intro c hc; exact hc.elim (ihA c) (ihB c)
  | infLam _ _ _ ihA ihb => intro c hc; exact hc.elim (ihA c) (ihb c)
  | infApp _ _ _ _ ihf _ iha => intro c hc; exact hc.elim (ihf c) (iha c)
  | sigmaF _ _ _ _ ihA ihB => intro c hc; exact hc.elim (ihA c) (ihB c)
  | infFst _ _ _ ihp => intro c hc; exact ihp c hc
  | infSnd _ _ _ ihp => intro c hc; exact ihp c hc
  | idF _ _ _ _ ihA iha ihb =>
    intro c hc; exact hc.elim (ihA c) fun h ↦ h.elim (iha c) (ihb c)
  | infJ _ _ _ _ _ _ _ ihC _ iha ihd ihb ihp =>
    intro c hc
    exact hc.elim (iha c) fun h ↦ h.elim (ihC c) fun h ↦ h.elim (ihd c) fun h ↦
      h.elim (ihb c) (ihp c)
  | infAnn _ _ _ ihA iha => intro c hc; exact hc.elim (iha c) (ihA c)
  | chkLam _ _ _ _ _ _ _ _ _ _ ihA ihb => intro c hc; exact hc.elim (ihA c) (ihb c)
  | chkPair _ _ _ _ _ _ _ _ iha ihb => intro c hc; exact hc.elim (iha c) (ihb c)
  | chkRefl _ _ _ _ _ _ _ _ _ iha => intro c hc; exact iha c hc
  | chkSub _ _ _ _ _ iha => intro c hc; exact iha c hc
  | chkSing _ _ _ _ _ _ _ _ _ _ iha => intro c hc; exact iha c hc
  | chkJoin _ _ _ _ _ _ _ _ _ _ _ _ _ iha => intro c hc; exact iha c hc
  | subConv => trivial
  | subCum => trivial
  | subPi => trivial
  | subClassEnt => trivial
  | subClassSub => trivial
  | subJoinI => trivial
  | subJoinL => trivial
  | subSing => trivial
  | recEmptyF => intro c hc; exact hc.elim
  | recConsF _ _ _ _ _ _ _ ihA ihR => intro c hc; exact hc.elim (ihA c) (ihR c)
  | infProj _ _ _ _ _ _ ihr => intro c hc; exact ihr c hc
  | chkRvalEmpty => intro c hc; exact hc.elim
  | chkRvalConsHit _ _ _ _ _ _ _ _ _ iha ihr => intro c hc; exact hc.elim (iha c) (ihr c)
  | chkRvalConsExtra _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha _ ihr =>
    intro c hc; exact hc.elim (iha c) (ihr c)
  | subRec => trivial
  | chkClassMem _ _ _ _ hcls => intro c hc; cases hc; exact ⟨_, hcls.type?_class⟩
  | subClassSet => trivial
  | subClassVar => trivial
  | subRef => trivial

/-- An inferring term mentions only declared constants. -/
theorem Inf.mentions {S : RuleSet} {Γ : Ctx} {t T : Term} (h : Inf E S U k1 Γ t T) {c : Name}
    (hc : Mentions c t) : ∃ x, E.type? c = some x :=
  Bidir.mentions h c hc

/-- The entries of a well-formed context mention only declared constants. -/
theorem KWfCtx.mentions {S : RuleSet} : ∀ {Γ : Ctx}, KWfCtx E S U k1 Γ →
    ∀ A ∈ Γ, ∀ c, Mentions c A → ∃ x, E.type? c = some x
  | [], _, _, h, _, _ => (List.not_mem_nil h).elim
  | _ :: _, .cons hΓ ⟨_, _, hA, _⟩, B, hB, c, hc => by
    rcases List.mem_cons.1 hB with rfl | hB
    · exact hA.mentions hc
    · exact KWfCtx.mentions hΓ B hB c hc

section Sorts

variable (hT : ∀ c x, E.type? c = some x → E'.type? c = some x)
  (hR : ∀ {t u}, E.rules.R t u → E'.rules.R t u) (hG : E.KGLe E' E'.rules)
include hT hR hG

/-- A proof in `E` is a proof in every environment that extends `E`. -/
theorem KIsProof.env_mono {lv : Nat → Nat} {Γ : Ctx} {t : Term}
    (h : KIsProof E E.rules U k1 lv Γ t) : KIsProof E' E'.rules U k1 lv Γ t := by
  obtain ⟨Γ₀, t₀, T, D, m, hc, hΓ₀, he, h₀, hT₀, hD, hm⟩ := h
  exact ⟨Γ₀, t₀, T, D, m, CtxJoin.mono_rules hR hc, KWfCtx.mono' hT hR hG hΓ₀, he,
    Bidir.mono hT hR hG h₀, Bidir.mono hT hR hG hT₀, RuleSet.DefEq.mono hR hD, hm⟩

/-- A proposition in `E` is a proposition in every environment that extends `E`. -/
theorem KIsProp.env_mono {lv : Nat → Nat} {Γ : Ctx} {X : Term}
    (h : KIsProp E E.rules U k1 lv Γ X) : KIsProp E' E'.rules U k1 lv Γ X := by
  obtain ⟨Γ₀, X₀, D, m, hc, hΓ₀, he, h₀, hD, hm⟩ := h
  exact ⟨Γ₀, X₀, D, m, CtxJoin.mono_rules hR hc, KWfCtx.mono' hT hR hG hΓ₀, he,
    Bidir.mono hT hR hG h₀, RuleSet.DefEq.mono hR hD, hm⟩

variable (hE' : E'.ClosedTypes) (hK' : E'.KTyped E'.rules k1) (hS' : E'.rules.Stable)
  (hL' : E'.rules.LevelCompat)
include hE' hK' hS' hL'

/-- On a term checked in `E`, the environment `E` and an extension of it read the same sort. -/
theorem KIsProof.env_iff (hJ' : SortJoin E' E'.rules U k1) {lv : Nat → Nat} {Γ : Ctx}
    {t T : Term} (hΓ : KWfCtx E E.rules U k1 Γ) (h : Chk E E.rules U k1 Γ t T) :
    KIsProof E E.rules U k1 lv Γ t ↔ KIsProof E' E'.rules U k1 lv Γ t := by
  obtain ⟨D, m, hTD, hD⟩ := h.ktype
  have key := KIsProof.iff_chk_obs (lv := lv) hE' hK' hS' hL' hJ' (KWfCtx.mono' hT hR hG hΓ)
    (Bidir.mono hT hR hG h) (Bidir.mono hT hR hG hTD) (Env.TypeSort.mono hR hG hD).toObs
  refine ⟨KIsProof.env_mono hT hR hG, fun h' ↦ ?_⟩
  have hm := key.1 h'
  rcases hD with ⟨hD, -⟩ | ⟨-, rfl, -⟩
  · exact ⟨Γ, t, T, D, m, CtxJoin.refl Γ, hΓ, LEquiv.refl _, h, hTD, hD, hm⟩
  · simp [Level.eval] at hm

/-- On a type inferred in `E`, the environment `E` and an extension of it read the same
sort. -/
theorem KIsProp.env_iff {lv : Nat → Nat} {Γ : Ctx} {X D : Term} {m : Level}
    (hΓ : KWfCtx E E.rules U k1 Γ) (h : Inf E E.rules U k1 Γ X D) (hD : E.rules.DefEq D (sort m)) :
    KIsProp E E.rules U k1 lv Γ X ↔ KIsProp E' E'.rules U k1 lv Γ X := by
  have key := KIsProp.iff_inf (lv := lv) hE' hK' hS' hL' (KWfCtx.mono' hT hR hG hΓ)
    (Bidir.mono hT hR hG h) (RuleSet.DefEq.mono hR hD)
  exact ⟨KIsProp.env_mono hT hR hG, fun h' ↦
    ⟨Γ, X, D, m, CtxJoin.refl Γ, hΓ, LEquiv.refl _, h, hD, key.1 h'⟩⟩

/-- On a type inferring a universe or `Class` in `E`, the environment `E` and an extension of it
read the same sort. -/
theorem KIsProp.env_iff_sort {lv : Nat → Nat} {Γ : Ctx} {X D : Term} {m : Level}
    (hΓ : KWfCtx E E.rules U k1 Γ) (h : Inf E E.rules U k1 Γ X D)
    (hD : E.TypeSort E.rules U k1 D m) :
    KIsProp E E.rules U k1 lv Γ X ↔ KIsProp E' E'.rules U k1 lv Γ X := by
  have key := KIsProp.iff_inf_obs (lv := lv) hE' hK' hS' hL' (KWfCtx.mono' hT hR hG hΓ)
    (Bidir.mono hT hR hG h) (Env.TypeSort.mono hR hG hD).toObs
  refine ⟨KIsProp.env_mono hT hR hG, fun h' ↦ ?_⟩
  have hm := key.1 h'
  rcases hD with ⟨hD, -⟩ | ⟨-, rfl, -⟩
  · exact ⟨Γ, X, D, m, CtxJoin.refl Γ, hΓ, LEquiv.refl _, h, hD, hm⟩
  · simp [Level.eval] at hm

end Sorts

/-! ### The interpretation -/

/-- The interpretation of the term of a judgment is the same in `E` and in `E'`. -/
def KJudgment.SEnvWeakMotive (E E' : Env) (U : Nat) (k1 : Bool) (M : SModel.{u})
    (cv cv' : Name → (Nat → Nat) → M.Val) (lv : Nat → Nat) : KJudgment → Prop
  | .inf Γ t _ => KWfCtx E E.rules U k1 Γ → ∀ ρ : Nat → M.Val,
      M.interp E E.rules U k1 cv lv Γ t ρ = M.interp E' E'.rules U k1 cv' lv Γ t ρ
  | .chk Γ t _ => KWfCtx E E.rules U k1 Γ → ∀ ρ : Nat → M.Val,
      M.interp E E.rules U k1 cv lv Γ t ρ = M.interp E' E'.rules U k1 cv' lv Γ t ρ
  | .sub _ _ _ => True

/-- Environment weakening of the stratified interpretation: a term typed in `E` has the same
value in `E` and in an extension `E'`, under valuations of the constants that agree on the
constants of `E`. -/
theorem Bidir.sEnvWeak (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1) (hS : E.rules.Stable)
    (hL : E.rules.LevelCompat) (hT : ∀ c x, E.type? c = some x → E'.type? c = some x)
    (hR : ∀ {t u}, E.rules.R t u → E'.rules.R t u) (hG : E.KGLe E' E'.rules)
    (hE' : E'.ClosedTypes) (hK' : E'.KTyped E'.rules k1) (hS' : E'.rules.Stable)
    (hL' : E'.rules.LevelCompat) (hJ' : SortJoin E' E'.rules U k1) {M : SModel.{u}}
    {cv cv' : Name → (Nat → Nat) → M.Val}
    (hcv : ∀ c x, E.type? c = some x → cv c = cv' c) (lv : Nat → Nat) {j : KJudgment}
    (h : Bidir E E.rules U k1 j) : j.SEnvWeakMotive E E' U k1 M cv cv' lv := by
  have hPf : ∀ {Γ : Ctx} {t T : Term}, KWfCtx E E.rules U k1 Γ → Inf E E.rules U k1 Γ t T →
      (KIsProof E E.rules U k1 lv Γ t ↔ KIsProof E' E'.rules U k1 lv Γ t) := fun hΓ h ↦
    KIsProof.env_iff hT hR hG hE' hK' hS' hL' hJ' hΓ (Inf.chk_self h (Inf.valid hE hK hS hL hΓ h))
  have hPc : ∀ {Γ : Ctx} {t T : Term}, KWfCtx E E.rules U k1 Γ → Chk E E.rules U k1 Γ t T →
      (KIsProof E E.rules U k1 lv Γ t ↔ KIsProof E' E'.rules U k1 lv Γ t) := fun hΓ h ↦
    KIsProof.env_iff hT hR hG hE' hK' hS' hL' hJ' hΓ h
  induction h with
  | var hi =>
    intro hΓ ρ
    exact SModel.interp_bvar_eq (hPf hΓ (.var hi)) rfl
  | sort hℓ =>
    intro hΓ ρ
    rfl
  | const hc hlen hls =>
    intro hΓ ρ
    exact SModel.interp_const_eq_cv (hPf hΓ (.const hc hlen hls)) (by rw [hcv _ _ hc])
  | piF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ ρ
    exact SModel.interp_pi_eq
      (KIsProp.env_iff hT hR hG hE' hK' hS' hL' hΓ (.piF hA hC₁ hB hC₂)
        (RuleSet.DefEq.refl _))
      (ihA hΓ ρ) fun v ↦ ihB (.cons hΓ ⟨_, _, hA, hC₁⟩) (SemEnv.push ρ v)
  | infLam hA hC hb ihA ihb =>
    intro hΓ ρ
    exact SModel.interp_lam_eq (hPf hΓ (.infLam hA hC hb))
      (ihA hΓ ρ) fun v ↦ ihb (.cons hΓ ⟨_, _, hA, hC⟩) (SemEnv.push ρ v)
  | infApp hf hC hpi ha ihf ihpi iha =>
    intro hΓ ρ
    exact SModel.interp_app_eq (hPf hΓ (.infApp hf hC hpi ha)) (ihf hΓ ρ) (iha hΓ ρ)
  | sigmaF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ ρ
    exact SModel.interp_sigma_eq
      (KIsProp.env_iff hT hR hG hE' hK' hS' hL' hΓ (.sigmaF hA hC₁ hB hC₂)
        (RuleSet.DefEq.refl _))
      (ihA hΓ ρ) fun v ↦ ihB (.cons hΓ ⟨_, _, hA, hC₁⟩) (SemEnv.push ρ v)
  | infFst hp hC hsig ihp ihsig =>
    intro hΓ ρ
    exact SModel.interp_fst_eq (hPf hΓ (.infFst hp hC hsig)) (ihp hΓ ρ)
  | infSnd hp hC hsig ihp ihsig =>
    intro hΓ ρ
    exact SModel.interp_snd_eq (hPf hΓ (.infSnd hp hC hsig)) (ihp hΓ ρ)
  | idF hA hC ha hb ihA iha ihb =>
    intro hΓ ρ
    exact SModel.interp_ident_eq (iha hΓ ρ) (ihb hΓ ρ)
  | infJ hCm hT hM ha hd hb hp ihCm ihM iha ihd ihb ihp =>
    intro hΓ ρ
    exact SModel.interp_jelim_eq (hPf hΓ (.infJ hCm hT hM ha hd hb hp)) (ihd hΓ ρ)
  | infAnn hA hC ha ihA iha =>
    intro hΓ ρ
    simp only [SModel.interp]
    exact iha hΓ ρ
  | chkLam hC hD hCpi hpi hA hC' hAA' hb ihC ihpi ihA ihb =>
    intro hΓ ρ
    exact SModel.interp_lam_eq (hPc hΓ (.chkLam hC hD hCpi hpi hA hC' hAA' hb))
      (ihA hΓ ρ) fun v ↦ ihb (.cons hΓ ⟨_, _, hA, hC'⟩) (SemEnv.push ρ v)
  | chkPair hC hD hCsig hsig ha hb ihC ihsig iha ihb =>
    intro hΓ ρ
    exact SModel.interp_pair_eq (hPc hΓ (.chkPair hC hD hCsig hsig ha hb))
      (iha hΓ ρ) (ihb hΓ ρ)
  | chkRefl hC hD hCid hid ha hxa hay ihC ihid iha =>
    intro hΓ ρ
    rfl
  | chkSub hB hD ha hsub ihB iha ihsub =>
    intro hΓ ρ
    exact iha hΓ ρ
  | chkSing _ _ _ _ _ _ _ _ _ _ iha =>
    intro hΓ ρ
    exact iha hΓ ρ
  | chkJoin _ _ _ _ _ _ _ _ _ _ _ _ _ iha =>
    intro hΓ ρ
    exact iha hΓ ρ
  | subConv _ => trivial
  | subCum _ _ _ _ _ => trivial
  | subPi => trivial
  | subClassEnt => trivial
  | subClassSub => trivial
  | subJoinI => trivial
  | subJoinL => trivial
  | subSing => trivial
  | recEmptyF hk hw =>
    intro hΓ ρ
    rfl
  | recConsF hk hA hC hu hR hRs hl ihA ihR =>
    intro hΓ ρ
    exact SModel.interp_recCons_eq (ihA hΓ ρ) fun v ↦
      ihR (.cons hΓ ⟨_, _, hA, hC⟩) (SemEnv.push ρ v)
  | infProj hk hr hC hR hRs hf ihr ihR =>
    intro hΓ ρ
    exact SModel.interp_proj_eq (hPf hΓ (.infProj hk hr hC hR hRs hf)) (ihr hΓ ρ)
  | chkRvalEmpty hk hC hD hCe hw ihC =>
    intro hΓ ρ
    simp only [SModel.interp]
    exact SModel.ifProof_congr (hPc hΓ (.chkRvalEmpty hk hC hD hCe hw)) fun _ ↦ rfl
  | chkRvalConsHit hk hC hD hCe hRt ha hr ihC ihRt iha ihr =>
    intro hΓ ρ
    exact SModel.interp_rvalCons_eq (hPc hΓ (.chkRvalConsHit hk hC hD hCe hRt ha hr))
      (iha hΓ ρ) (ihr hΓ ρ)
  | chkRvalConsExtra hk hC hD hCR hR hrec hfresh ha hTT₀ hT₀ hUT hu hr ihC ihR iha ihT₀ ihr =>
    intro hΓ ρ
    exact SModel.interp_rvalCons_eq
      (hPc hΓ (.chkRvalConsExtra hk hC hD hCR hR hrec hfresh ha hTT₀ hT₀ hUT hu hr))
      (iha hΓ ρ) (ihr hΓ ρ)
  | subRec => trivial
  | chkClassMem hk hT hD hTc hc ihT =>
    intro hΓ ρ
    exact SModel.interp_const_eq_cv (hPc hΓ (.chkClassMem hk hT hD hTc hc))
      (by rw [hcv _ _ hc.type?_class])
  | subClassSet => trivial
  | subClassVar => trivial
  | subRef => trivial

/-! ### Dependence on the valuations -/

namespace SModel

variable {M : SModel.{u}} {S : RuleSet} {lv : Nat → Nat}

/-- The interpretation depends on the valuation of the constants only at the constants the term
mentions. -/
theorem interp_cv_congr {cv cv' : Name → (Nat → Nat) → M.Val} : ∀ (t : Term),
    (∀ c, Mentions c t → cv c = cv' c) → ∀ (Γ : Ctx) (ρ : Nat → M.Val),
    M.interp E S U k1 cv lv Γ t ρ = M.interp E S U k1 cv' lv Γ t ρ
  | .bvar _, _, _, _ => rfl
  | .sort _, _, _, _ => rfl
  | .const c _, h, _, _ => interp_const_eq_cv Iff.rfl (by rw [h c rfl])
  | .pi A B, h, Γ, ρ => interp_pi_eq Iff.rfl (interp_cv_congr A (fun c hc ↦ h c (.inl hc)) Γ ρ)
      fun v ↦ interp_cv_congr B (fun c hc ↦ h c (.inr hc)) _ _
  | .lam A b, h, Γ, ρ => interp_lam_eq Iff.rfl
      (interp_cv_congr A (fun c hc ↦ h c (.inl hc)) Γ ρ)
      fun v ↦ interp_cv_congr b (fun c hc ↦ h c (.inr hc)) _ _
  | .app f a, h, Γ, ρ => interp_app_eq Iff.rfl
      (interp_cv_congr f (fun c hc ↦ h c (.inl hc)) Γ ρ)
      (interp_cv_congr a (fun c hc ↦ h c (.inr hc)) Γ ρ)
  | .sigma A B, h, Γ, ρ => interp_sigma_eq Iff.rfl
      (interp_cv_congr A (fun c hc ↦ h c (.inl hc)) Γ ρ)
      fun v ↦ interp_cv_congr B (fun c hc ↦ h c (.inr hc)) _ _
  | .pair a b, h, Γ, ρ => interp_pair_eq Iff.rfl
      (interp_cv_congr a (fun c hc ↦ h c (.inl hc)) Γ ρ)
      (interp_cv_congr b (fun c hc ↦ h c (.inr hc)) Γ ρ)
  | .fst p, h, Γ, ρ => interp_fst_eq Iff.rfl (interp_cv_congr p h Γ ρ)
  | .snd p, h, Γ, ρ => interp_snd_eq Iff.rfl (interp_cv_congr p h Γ ρ)
  | .ident _ a b, h, Γ, ρ => interp_ident_eq
      (interp_cv_congr a (fun c hc ↦ h c (.inr (.inl hc))) Γ ρ)
      (interp_cv_congr b (fun c hc ↦ h c (.inr (.inr hc))) Γ ρ)
  | .refl _, _, _, _ => rfl
  | .jelim _ _ d _ _, h, Γ, ρ => interp_jelim_eq Iff.rfl
      (interp_cv_congr d (fun c hc ↦ h c (.inr (.inr (.inl hc)))) Γ ρ)
  | .ann a _, h, Γ, ρ => by
    simp only [interp]
    exact interp_cv_congr a (fun c hc ↦ h c (.inl hc)) Γ ρ
  | .recEmpty _, _, _, _ => rfl
  | .recCons _ A R, h, Γ, ρ => interp_recCons_eq
      (interp_cv_congr A (fun c hc ↦ h c (.inl hc)) Γ ρ)
      fun v ↦ interp_cv_congr R (fun c hc ↦ h c (.inr hc)) _ _
  | .rvalEmpty, _, _, _ => rfl
  | .rvalCons _ a r, h, Γ, ρ => interp_rvalCons_eq Iff.rfl
      (interp_cv_congr a (fun c hc ↦ h c (.inl hc)) Γ ρ)
      (interp_cv_congr r (fun c hc ↦ h c (.inr hc)) Γ ρ)
  | .proj r _, h, Γ, ρ => interp_proj_eq Iff.rfl (interp_cv_congr r h Γ ρ)

/-- Environments that agree below `k` agree below `k + 1` after a push. -/
theorem push_agree {k : Nat} {ρ ρ' : Nat → M.Val} (h : ∀ i < k, ρ i = ρ' i) (v : M.Val) :
    ∀ i < k + 1, SemEnv.push ρ v i = SemEnv.push ρ' v i
  | 0, _ => rfl
  | i + 1, hi => h i (Nat.lt_of_succ_lt_succ hi)

/-- The interpretation of a term closed at depth `k` depends on the environment only below
`k`. -/
theorem interp_closedN_congr {cv : Name → (Nat → Nat) → M.Val} : ∀ (t : Term) {k : Nat},
    t.ClosedN k → ∀ (Γ : Ctx) {ρ ρ' : Nat → M.Val}, (∀ i < k, ρ i = ρ' i) →
    M.interp E S U k1 cv lv Γ t ρ = M.interp E S U k1 cv lv Γ t ρ'
  | .bvar i, _, h, _, _, _, hρ => interp_bvar_eq Iff.rfl (hρ i h)
  | .sort _, _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _, _ => rfl
  | .pi A B, _, h, Γ, _, _, hρ => interp_pi_eq Iff.rfl (interp_closedN_congr A h.1 Γ hρ)
      fun v ↦ interp_closedN_congr B h.2 _ (push_agree hρ v)
  | .lam A b, _, h, Γ, _, _, hρ => interp_lam_eq Iff.rfl (interp_closedN_congr A h.1 Γ hρ)
      fun v ↦ interp_closedN_congr b h.2 _ (push_agree hρ v)
  | .app f a, _, h, Γ, _, _, hρ => interp_app_eq Iff.rfl (interp_closedN_congr f h.1 Γ hρ)
      (interp_closedN_congr a h.2 Γ hρ)
  | .sigma A B, _, h, Γ, _, _, hρ => interp_sigma_eq Iff.rfl (interp_closedN_congr A h.1 Γ hρ)
      fun v ↦ interp_closedN_congr B h.2 _ (push_agree hρ v)
  | .pair a b, _, h, Γ, _, _, hρ => interp_pair_eq Iff.rfl (interp_closedN_congr a h.1 Γ hρ)
      (interp_closedN_congr b h.2 Γ hρ)
  | .fst p, _, h, Γ, _, _, hρ => interp_fst_eq Iff.rfl (interp_closedN_congr p h Γ hρ)
  | .snd p, _, h, Γ, _, _, hρ => interp_snd_eq Iff.rfl (interp_closedN_congr p h Γ hρ)
  | .ident _ a b, _, h, Γ, _, _, hρ => interp_ident_eq (interp_closedN_congr a h.2.1 Γ hρ)
      (interp_closedN_congr b h.2.2 Γ hρ)
  | .refl _, _, _, _, _, _, _ => rfl
  | .jelim _ _ d _ _, _, h, Γ, _, _, hρ => interp_jelim_eq Iff.rfl
      (interp_closedN_congr d h.2.2.1 Γ hρ)
  | .ann a _, _, h, Γ, _, _, hρ => by
    simp only [interp]
    exact interp_closedN_congr a h.1 Γ hρ
  | .recEmpty _, _, _, _, _, _, _ => rfl
  | .recCons _ A R, _, h, Γ, _, _, hρ => interp_recCons_eq (interp_closedN_congr A h.1 Γ hρ)
      fun v ↦ interp_closedN_congr R h.2 _ (push_agree hρ v)
  | .rvalEmpty, _, _, _, _, _, _ => rfl
  | .rvalCons _ a r, _, h, Γ, _, _, hρ => interp_rvalCons_eq Iff.rfl
      (interp_closedN_congr a h.1 Γ hρ) (interp_closedN_congr r h.2 Γ hρ)
  | .proj r _, _, h, Γ, _, _, hρ => interp_proj_eq Iff.rfl (interp_closedN_congr r h Γ hρ)

/-- Environments that agree at the variables occurring under a binder agree, after a push, at
the variables occurring in its body. -/
theorem push_agree_occurs {t : Term} {ρ ρ' : Nat → M.Val}
    (h : ∀ i, Occurs (i + 1) t → ρ i = ρ' i) (v : M.Val) :
    ∀ i, Occurs i t → SemEnv.push ρ v i = SemEnv.push ρ' v i
  | 0, _ => rfl
  | i + 1, hi => h i hi

/-- The interpretation depends on the environment only at the variables that occur in the
term. -/
theorem interp_occurs_congr {cv : Name → (Nat → Nat) → M.Val} : ∀ (t : Term) (Γ : Ctx)
    {ρ ρ' : Nat → M.Val}, (∀ i, Occurs i t → ρ i = ρ' i) →
    M.interp E S U k1 cv lv Γ t ρ = M.interp E S U k1 cv lv Γ t ρ'
  | .bvar i, _, _, _, hρ => interp_bvar_eq Iff.rfl (hρ i rfl)
  | .sort _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _ => rfl
  | .pi A B, Γ, _, _, hρ => interp_pi_eq Iff.rfl
      (interp_occurs_congr A Γ fun i hi ↦ hρ i (.inl hi))
      fun v ↦ interp_occurs_congr B _ (push_agree_occurs (fun i hi ↦ hρ i (.inr hi)) v)
  | .lam A b, Γ, _, _, hρ => interp_lam_eq Iff.rfl
      (interp_occurs_congr A Γ fun i hi ↦ hρ i (.inl hi))
      fun v ↦ interp_occurs_congr b _ (push_agree_occurs (fun i hi ↦ hρ i (.inr hi)) v)
  | .app f a, Γ, _, _, hρ => interp_app_eq Iff.rfl
      (interp_occurs_congr f Γ fun i hi ↦ hρ i (.inl hi))
      (interp_occurs_congr a Γ fun i hi ↦ hρ i (.inr hi))
  | .sigma A B, Γ, _, _, hρ => interp_sigma_eq Iff.rfl
      (interp_occurs_congr A Γ fun i hi ↦ hρ i (.inl hi))
      fun v ↦ interp_occurs_congr B _ (push_agree_occurs (fun i hi ↦ hρ i (.inr hi)) v)
  | .pair a b, Γ, _, _, hρ => interp_pair_eq Iff.rfl
      (interp_occurs_congr a Γ fun i hi ↦ hρ i (.inl hi))
      (interp_occurs_congr b Γ fun i hi ↦ hρ i (.inr hi))
  | .fst p, Γ, _, _, hρ => interp_fst_eq Iff.rfl (interp_occurs_congr p Γ hρ)
  | .snd p, Γ, _, _, hρ => interp_snd_eq Iff.rfl (interp_occurs_congr p Γ hρ)
  | .ident _ a b, Γ, _, _, hρ => interp_ident_eq
      (interp_occurs_congr a Γ fun i hi ↦ hρ i (.inr (.inl hi)))
      (interp_occurs_congr b Γ fun i hi ↦ hρ i (.inr (.inr hi)))
  | .refl _, _, _, _, _ => rfl
  | .jelim _ _ d _ _, Γ, _, _, hρ => interp_jelim_eq Iff.rfl
      (interp_occurs_congr d Γ fun i hi ↦ hρ i (.inr (.inr (.inl hi))))
  | .ann a _, Γ, _, _, hρ => by
    simp only [interp]
    exact interp_occurs_congr a Γ fun i hi ↦ hρ i (.inl hi)
  | .recEmpty _, _, _, _, _ => rfl
  | .recCons _ A R, Γ, _, _, hρ => interp_recCons_eq
      (interp_occurs_congr A Γ fun i hi ↦ hρ i (.inl hi))
      fun v ↦ interp_occurs_congr R _ (push_agree_occurs (fun i hi ↦ hρ i (.inr hi)) v)
  | .rvalEmpty, _, _, _, _ => rfl
  | .rvalCons _ a r, Γ, _, _, hρ => interp_rvalCons_eq Iff.rfl
      (interp_occurs_congr a Γ fun i hi ↦ hρ i (.inl hi))
      (interp_occurs_congr r Γ fun i hi ↦ hρ i (.inr hi))
  | .proj r _, Γ, _, _, hρ => interp_proj_eq Iff.rfl (interp_occurs_congr r Γ hρ)

/-- The interpretation depends on the environment only at the variables that occur in the
erasure of the term. -/
theorem interp_occurs_erase_congr (hS : S.Stable) (hL : S.LevelCompat)
    {cv : Name → (Nat → Nat) → M.Val} (t : Term) (Γ : Ctx) {ρ ρ' : Nat → M.Val}
    (h : ∀ i, Occurs i t.erase → ρ i = ρ' i) :
    M.interp E S U k1 cv lv Γ t ρ = M.interp E S U k1 cv lv Γ t ρ' := by
  rw [← interp_erase M cv lv hS hL t Γ ρ, ← interp_erase M cv lv hS hL t Γ ρ']
  exact interp_occurs_congr t.erase Γ h

/-- The interpretation depends on the valuation only at the constants that occur in the erasure
of the term. -/
theorem interp_cv_congr_erase (hS : S.Stable) (hL : S.LevelCompat)
    {cv cv' : Name → (Nat → Nat) → M.Val} (t : Term) (h : ∀ c, Mentions c t.erase → cv c = cv' c)
    (Γ : Ctx) (ρ : Nat → M.Val) :
    M.interp E S U k1 cv lv Γ t ρ = M.interp E S U k1 cv' lv Γ t ρ := by
  rw [← interp_erase M cv lv hS hL t Γ ρ, ← interp_erase M cv' lv hS hL t Γ ρ]
  exact interp_cv_congr t.erase h Γ ρ

end SModel

end Eigenius
