module

public import EigeniusTheory.TypeTheory.SSubst

/-!
# Level instantiation and closed terms in the stratified model

Chapter 2, Section 2.9.3 (the model of the environment in the stratified model).

The interpretation of a typed term commutes with level instantiation: instantiating the level
parameters by `ls` and reading the result at the valuation `lv` is reading the term at the
valuation `levelsVal lv ls` (`Bidir.sInstL`), because the sorts commute with it
(`KIsProof.instL_chk`, `KIsProp.instL`), each derivation and its instantiation typing the term
at universes whose levels agree under the two valuations. The value of a closed typed term does
not depend on the context (`SModel.interp_closed`), nor does whether a closed type is a
proposition (`KIsProp.closed`). Together they reduce the model of an environment to statements
about the closed declarations at their own level parameters (`SValidity.lean`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

variable {E : Env} {S : RuleSet} {k1 : Bool}

/-! ### The sorts under level instantiation and in closed terms -/

section Sorts

variable (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable) (hL : S.LevelCompat)
include hE hK hS hL

/-- Level instantiation does not change whether a checked term is a proof. -/
theorem KIsProof.instL_chk {U n : Nat} (hJU : SortJoin E S U k1) (hJn : SortJoin E S n k1)
    {lv : Nat → Nat} {ls : List Level} (hls : ∀ l ∈ ls, l.WF U) {Γ : Ctx} {t T : Term}
    (hΓ : KWfCtx E S n k1 Γ) (h : Chk E S n k1 Γ t T) :
    KIsProof E S U k1 lv (Γ.instL ls) (t.instL ls) ↔
      KIsProof E S n k1 (ModelStructure.levelsVal lv ls) Γ t := by
  obtain ⟨D, m, hT, hD⟩ := h.ktype
  have h' : Chk E S U k1 (Γ.instL ls) (t.instL ls) (T.instL ls) := Bidir.instL hls h
  have hT' : Inf E S U k1 (Γ.instL ls) (T.instL ls) (D.instL ls) := Bidir.instL hls hT
  rw [KIsProof.iff_chk_obs hE hK hS hL hJn hΓ h hT hD.toObs,
    KIsProof.iff_chk_obs hE hK hS hL hJU (KWfCtx.instL hls hΓ) h' hT' (hD.instL hls).toObs,
    Level.eval_inst]
  rfl

/-- Level instantiation does not change whether an inferring term is a proof. -/
theorem KIsProof.instL_inf {U n : Nat} (hJU : SortJoin E S U k1) (hJn : SortJoin E S n k1)
    {lv : Nat → Nat} {ls : List Level} (hls : ∀ l ∈ ls, l.WF U) {Γ : Ctx} {t T : Term}
    (hΓ : KWfCtx E S n k1 Γ) (h : Inf E S n k1 Γ t T) :
    KIsProof E S U k1 lv (Γ.instL ls) (t.instL ls) ↔
      KIsProof E S n k1 (ModelStructure.levelsVal lv ls) Γ t :=
  KIsProof.instL_chk hE hK hS hL hJU hJn hls hΓ (Inf.chk_self h (Inf.valid hE hK hS hL hΓ h))

/-- Level instantiation does not change whether a type is a proposition, for a type that infers
a universe or `Class`. -/
theorem KIsProp.instL_obs {U n : Nat} {lv : Nat → Nat} {ls : List Level}
    (hls : ∀ l ∈ ls, l.WF U) {Γ : Ctx} {X D : Term} {m : Level} (hΓ : KWfCtx E S n k1 Γ)
    (h : Inf E S n k1 Γ X D) (hD : E.TypeSort S n k1 D m) :
    KIsProp E S U k1 lv (Γ.instL ls) (X.instL ls) ↔
      KIsProp E S n k1 (ModelStructure.levelsVal lv ls) Γ X := by
  have h' : Inf E S U k1 (Γ.instL ls) (X.instL ls) (D.instL ls) := Bidir.instL hls h
  rw [KIsProp.iff_inf_obs hE hK hS hL hΓ h hD.toObs,
    KIsProp.iff_inf_obs hE hK hS hL (KWfCtx.instL hls hΓ) h' (hD.instL hls).toObs,
    Level.eval_inst]
  rfl

/-- Level instantiation does not change whether a type is a proposition. -/
theorem KIsProp.instL {U n : Nat} {lv : Nat → Nat} {ls : List Level} (hls : ∀ l ∈ ls, l.WF U)
    {Γ : Ctx} {X D : Term} {m : Level} (hΓ : KWfCtx E S n k1 Γ)
    (h : Inf E S n k1 Γ X D) (hD : S.DefEq D (sort m)) :
    KIsProp E S U k1 lv (Γ.instL ls) (X.instL ls) ↔
      KIsProp E S n k1 (ModelStructure.levelsVal lv ls) Γ X := by
  have h' : Inf E S U k1 (Γ.instL ls) (X.instL ls) (D.instL ls) := Bidir.instL hls h
  rw [KIsProp.iff_inf hE hK hS hL hΓ h hD,
    KIsProp.iff_inf hE hK hS hL (KWfCtx.instL hls hΓ) h' (RuleSet.DefEq.instL hD ls),
    Level.eval_inst]
  rfl

/-- Whether a closed type is a proposition does not depend on the context. -/
theorem KIsProp.closed {U : Nat} {lv : Nat → Nat} {X D : Term} {m : Level}
    (h : Inf E S U k1 [] X D) (hD : S.DefEq D (sort m)) (hcl : X.Closed) {Γ : Ctx}
    (hΓ : KWfCtx E S U k1 Γ) : KIsProp E S U k1 lv Γ X ↔ KIsProp E S U k1 lv [] X := by
  have hw := Inf.weakenMany hE Γ h
  rw [List.append_nil, hcl.liftN_eq (Nat.zero_le _)] at hw
  rw [KIsProp.iff_inf hE hK hS hL hΓ hw (RuleSet.DefEq.liftN hD _ 0),
    KIsProp.iff_inf hE hK hS hL .nil h hD]

/-- Whether a closed type is a proposition does not depend on the context, for a type that
infers an observable sort. -/
theorem KIsProp.closed_obs {U : Nat} {lv : Nat → Nat} {X D : Term} {m : Level}
    (h : Inf E S U k1 [] X D) (hD : ObsTypeSort E S k1 D m) (hcl : X.Closed) {Γ : Ctx}
    (hΓ : KWfCtx E S U k1 Γ) : KIsProp E S U k1 lv Γ X ↔ KIsProp E S U k1 lv [] X := by
  have hw := Inf.weakenMany hE Γ h
  rw [List.append_nil, hcl.liftN_eq (Nat.zero_le _)] at hw
  rw [KIsProp.iff_inf_obs hE hK hS hL hΓ hw (hD.liftN _ 0),
    KIsProp.iff_inf_obs hE hK hS hL .nil h hD]

end Sorts

namespace SModel

variable {M : SModel.{u}} {cv : Name → (Nat → Nat) → M.Val}

/-- The clause of a constant under two valuations. -/
theorem interp_const_eq' {U U' : Nat} {lv lv' : Nat → Nat} {Γ Γ' : Ctx} {c : Name}
    {ls ls' : List Level} {ρ ρ' : Nat → M.Val}
    (hP : KIsProof E S U k1 lv Γ (.const c ls) ↔ KIsProof E S U' k1 lv' Γ' (.const c ls'))
    (hv : cv c (ModelStructure.levelsVal lv ls) = cv c (ModelStructure.levelsVal lv' ls')) :
    M.interp E S U k1 cv lv Γ (.const c ls) ρ = M.interp E S U' k1 cv lv' Γ' (.const c ls') ρ' := by
  simp only [interp]
  exact ifProof_congr hP fun _ ↦ by rw [hv]

/-- The valuation of the levels of a constant after level instantiation. -/
theorem levelsVal_instL (lv : Nat → Nat) (ls us : List Level) :
    ModelStructure.levelsVal lv (us.map (Level.inst ls)) =
      ModelStructure.levelsVal (ModelStructure.levelsVal lv ls) us := by
  funext i
  simp only [ModelStructure.levelsVal, List.getElem?_map]
  cases us[i]? with
  | none => rfl
  | some u =>
    simp only [Option.map_some, Option.getD_some]
    exact Level.eval_inst ls lv u

/-- The value of a closed inferring term does not depend on the context. -/
theorem interp_closed {U : Nat} {lv : Nat → Nat} (hE : E.ClosedTypes)
    (hK : E.KTyped S k1) (hS : S.Stable) (hL : S.LevelCompat) (hJ : SortJoin E S U k1)
    {a A : Term} (ha : Inf E S U k1 [] a A) (hcl : a.Closed) {Γ : Ctx}
    (hΓ : KWfCtx E S U k1 Γ) (ρ : Nat → M.Val) :
    M.interp E S U k1 cv lv Γ a ρ = M.interp E S U k1 cv lv [] a (SemEnv.dropEnv Γ.length ρ) := by
  have h := SModel.interp_liftMany (M := M) (cv := cv) (lv := lv) hE hK hS hL hJ ha Γ
    (by rw [List.append_nil]; exact hΓ) ρ
  rw [List.append_nil, hcl.liftN_eq (Nat.zero_le _)] at h
  exact h

end SModel

/-! ### The interpretation under level instantiation -/

variable {M : SModel.{u}} {cv : Name → (Nat → Nat) → M.Val}

variable (M E S k1 cv) in
/-- Level instantiation for the interpretation of `t` in `Γ`: the instantiated term at the
valuation `lv` has the value of the term at `levelsVal lv ls`. -/
def SInstL (U n : Nat) (ls : List Level) (lv : Nat → Nat) (Γ : Ctx) (t : Term) : Prop :=
  KWfCtx E S n k1 Γ → ∀ ρ : Nat → M.Val,
    M.interp E S U k1 cv lv (Γ.instL ls) (t.instL ls) ρ =
      M.interp E S n k1 cv (ModelStructure.levelsVal lv ls) Γ t ρ

variable (M E S k1 cv) in
/-- Level instantiation by judgment shape. -/
def KJudgment.SInstLMotive (U n : Nat) (ls : List Level) (lv : Nat → Nat) :
    KJudgment → Prop
  | .inf Γ t _ => SInstL E S k1 M cv U n ls lv Γ t
  | .chk Γ t _ => SInstL E S k1 M cv U n ls lv Γ t
  | .sub _ _ _ => True

/-- The interpretation of a typed term commutes with level instantiation. -/
theorem Bidir.sInstL (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {U n : Nat} (hJU : SortJoin E S U k1) (hJn : SortJoin E S n k1)
    {ls : List Level} (hls : ∀ l ∈ ls, l.WF U) (lv : Nat → Nat) {j : KJudgment}
    (h : Bidir E S n k1 j) : j.SInstLMotive E S k1 M cv U n ls lv := by
  induction h with
  | var hi =>
    intro hΓ ρ
    exact SModel.interp_bvar_eq (KIsProof.instL_inf hE hK hS hL hJU hJn hls hΓ (.var hi)) rfl
  | sort hℓ =>
    rename_i Γ ℓ
    intro hΓ ρ
    simp only [Term.instL, SModel.interp]
    rw [Level.eval_inst]
    rfl
  | const hc hlen hls' =>
    intro hΓ ρ
    exact SModel.interp_const_eq'
      (KIsProof.instL_inf hE hK hS hL hJU hJn hls hΓ (.const hc hlen hls'))
      (by rw [SModel.levelsVal_instL])
  | piF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ ρ
    exact SModel.interp_pi_eq
      (KIsProp.instL hE hK hS hL hls hΓ (.piF hA hC₁ hB hC₂) (RuleSet.DefEq.refl _))
      (ihA hΓ ρ) fun v ↦ ihB (.cons hΓ ⟨_, _, hA, hC₁⟩) (SemEnv.push ρ v)
  | infLam hA hC hb ihA ihb =>
    intro hΓ ρ
    exact SModel.interp_lam_eq
      (KIsProof.instL_inf hE hK hS hL hJU hJn hls hΓ (.infLam hA hC hb))
      (ihA hΓ ρ) fun v ↦ ihb (.cons hΓ ⟨_, _, hA, hC⟩) (SemEnv.push ρ v)
  | infApp hf hC hpi ha ihf ihpi iha =>
    intro hΓ ρ
    exact SModel.interp_app_eq
      (KIsProof.instL_inf hE hK hS hL hJU hJn hls hΓ (.infApp hf hC hpi ha))
      (ihf hΓ ρ) (iha hΓ ρ)
  | sigmaF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ ρ
    exact SModel.interp_sigma_eq
      (KIsProp.instL hE hK hS hL hls hΓ (.sigmaF hA hC₁ hB hC₂) (RuleSet.DefEq.refl _))
      (ihA hΓ ρ) fun v ↦ ihB (.cons hΓ ⟨_, _, hA, hC₁⟩) (SemEnv.push ρ v)
  | infFst hp hC hsig ihp ihsig =>
    intro hΓ ρ
    exact SModel.interp_fst_eq
      (KIsProof.instL_inf hE hK hS hL hJU hJn hls hΓ (.infFst hp hC hsig)) (ihp hΓ ρ)
  | infSnd hp hC hsig ihp ihsig =>
    intro hΓ ρ
    exact SModel.interp_snd_eq
      (KIsProof.instL_inf hE hK hS hL hJU hJn hls hΓ (.infSnd hp hC hsig)) (ihp hΓ ρ)
  | idF hA hC ha hb ihA iha ihb =>
    intro hΓ ρ
    exact SModel.interp_ident_eq (iha hΓ ρ) (ihb hΓ ρ)
  | infJ hCm hT hM ha hd hb hp ihCm ihM iha ihd ihb ihp =>
    intro hΓ ρ
    exact SModel.interp_jelim_eq
      (KIsProof.instL_inf hE hK hS hL hJU hJn hls hΓ (.infJ hCm hT hM ha hd hb hp)) (ihd hΓ ρ)
  | infAnn hA hC ha ihA iha =>
    intro hΓ ρ
    simp only [Term.instL, SModel.interp]
    exact iha hΓ ρ
  | chkLam hC hD hCpi hpi hA hC' hAA' hb ihC ihpi ihA ihb =>
    intro hΓ ρ
    exact SModel.interp_lam_eq
      (KIsProof.instL_chk hE hK hS hL hJU hJn hls hΓ
        (.chkLam hC hD hCpi hpi hA hC' hAA' hb))
      (ihA hΓ ρ) fun v ↦ ihb (.cons hΓ ⟨_, _, hA, hC'⟩) (SemEnv.push ρ v)
  | chkPair hC hD hCsig hsig ha hb ihC ihsig iha ihb =>
    intro hΓ ρ
    exact SModel.interp_pair_eq
      (KIsProof.instL_chk hE hK hS hL hJU hJn hls hΓ (.chkPair hC hD hCsig hsig ha hb))
      (iha hΓ ρ) (ihb hΓ ρ)
  | chkRefl hC hD hCid hid ha hxa hay ihC ihid iha =>
    intro hΓ ρ
    rfl
  | chkSub hB hD ha hsub ihB iha ihsub =>
    intro hΓ ρ
    exact iha hΓ ρ
  | chkSing _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | chkJoin _ _ _ _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | recEmptyF _ _ =>
    intro hΓ ρ
    simp only [Term.instL, SModel.interp]
    rw [Level.eval_inst]
    rfl
  | recConsF hk hA hC hu hR hRs hl ihA ihR =>
    intro hΓ ρ
    exact SModel.interp_recCons_eq (ihA hΓ ρ) fun v ↦
      ihR (.cons hΓ ⟨_, _, hA, hC⟩) (SemEnv.push ρ v)
  | infProj hk hr hC hR hRs hf ihr ihR =>
    intro hΓ ρ
    exact SModel.interp_proj_eq
      (KIsProof.instL_inf hE hK hS hL hJU hJn hls hΓ (.infProj hk hr hC hR hRs hf)) (ihr hΓ ρ)
  | chkRvalEmpty hk hC hD hCe hw ihC =>
    intro hΓ ρ
    exact SModel.interp_rvalEmpty_eq
      (KIsProof.instL_chk hE hK hS hL hJU hJn hls hΓ (.chkRvalEmpty hk hC hD hCe hw))
  | chkRvalConsHit hk hC hD hCe hRt ha hr ihC ihRt iha ihr =>
    intro hΓ ρ
    exact SModel.interp_rvalCons_eq
      (KIsProof.instL_chk hE hK hS hL hJU hJn hls hΓ
        (.chkRvalConsHit hk hC hD hCe hRt ha hr))
      (iha hΓ ρ) (ihr hΓ ρ)
  | chkRvalConsExtra hk hC hD hCR hR hrec hfresh ha hTT₀ hT₀ hUT hu hr ihC ihR iha ihT₀ ihr =>
    intro hΓ ρ
    exact SModel.interp_rvalCons_eq
      (KIsProof.instL_chk hE hK hS hL hJU hJn hls hΓ
        (.chkRvalConsExtra hk hC hD hCR hR hrec hfresh ha hTT₀ hT₀ hUT hu hr))
      (iha hΓ ρ) (ihr hΓ ρ)
  | chkClassMem hk hT hD hTc hc ihT =>
    intro hΓ ρ
    exact SModel.interp_const_eq'
      (KIsProof.instL_chk hE hK hS hL hJU hJn hls hΓ (.chkClassMem hk hT hD hTc hc))
      (by rw [SModel.levelsVal_instL])
  | subConv _ => trivial
  | subCum _ _ _ _ _ => trivial
  | subPi => trivial
  | subClassEnt => trivial
  | subClassSub => trivial
  | subJoinI => trivial
  | subJoinL => trivial
  | subSing => trivial
  | subRec => trivial
  | subClassSet => trivial
  | subClassVar => trivial
  | subRef => trivial

end Eigenius
