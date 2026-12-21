module

public import EigeniusTheory.TypeTheory.SSubst

/-!
# Invariance of the stratified model under reduction

Chapter 2, Section 2.9.3 (invariance of the stratified model).

A step of annotated reduction keeps a defined value of a typed term (`Bidir.sInv`), for every
environment, over an annotation of a well-formed environment whose rules `δ` and `ι` keep the
defined values of typed redexes. Being a proof is kept by the step (`KStrata.lean`), and a proof
denotes `∅` (`interp_proof_eq`); otherwise the value is computed by the clauses. At a
`β`-redex the value of the application is defined, so its argument lies in the domain recorded
by the code of the abstraction, and the reduct has the value of the body there by substitution
(`Bidir.sSubst`). An annotation pushed out of the head of an application keeps the value, since
an annotation denotes the value of the term it annotates. No validity is used: the circularity
of validity and invariance does not arise for defined values. The proof follows the induction
of subject reduction (`Bidir.srMotive`), on a derivation of the term, so that every subterm
that steps comes with a derivation.
-/

@[expose] public section

namespace Eigenius

universe u

open Term

namespace SModel

variable {M : SModel.{u}} {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}
  {cv : Name → (Nat → Nat) → M.Val} {lv : Nat → Nat}

theorem ifProof_pos {P : Prop} {x : Option M.Val} (h : P) : M.ifProof P x = some M.empty := by
  unfold ifProof
  exact ite_eq_left h

theorem ifProof_neg {P : Prop} {x : Option M.Val} (h : ¬ P) : M.ifProof P x = x := by
  unfold ifProof
  exact ite_eq_right h

/-- A defined family is defined at every element of the domain. -/
theorem fam_some {a : M.Val} {F : M.Val → Option M.Val} {g : M.Val → M.Val}
    (h : M.fam a F = some g) : ∀ v ∈ M.El a, F v = some (g v) := by
  unfold fam at h
  by_cases hall : ∀ v ∈ M.El a, (F v).isSome
  · rw [ite_eq_left hall] at h
    obtain rfl := Option.some.inj h
    intro v hv
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hall v hv)
    simp [hy]
  · rw [ite_eq_right hall] at h
    cases h

/-- A family whose values are kept is defined, with the same values on the domain. -/
theorem fam_forward {a : M.Val} {F F' : M.Val → Option M.Val} {g : M.Val → M.Val}
    (h : M.fam a F = some g) (hF : ∀ v ∈ M.El a, ∀ y, F v = some y → F' v = some y) :
    ∃ g', M.fam a F' = some g' ∧ ∀ v ∈ M.El a, g' v = g v := by
  have hg := fam_some h
  have hall' : ∀ v ∈ M.El a, (F' v).isSome := fun v hv ↦ by rw [hF v hv _ (hg v hv)]; rfl
  refine ⟨fun v ↦ (F' v).getD M.empty, by unfold fam; rw [ite_eq_left hall'], fun v hv ↦ ?_⟩
  simp [hF v hv _ (hg v hv)]

theorem piV_ext (P : Prop) {a : M.Val} {F G : M.Val → M.Val} (h : ∀ v ∈ M.El a, F v = G v) :
    M.piV P a F = M.piV P a G := by
  unfold piV
  split_ifs
  · exact M.piP_ext a F G h
  · exact M.piD_ext a F G h

theorem sigmaV_ext (P : Prop) {a : M.Val} {F G : M.Val → M.Val} (h : ∀ v ∈ M.El a, F v = G v) :
    M.sigmaV P a F = M.sigmaV P a G := by
  unfold sigmaV
  split_ifs
  · exact M.sigmaP_ext a F G h
  · exact M.sigmaD_ext a F G h

section Facts

variable (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable) (hL : S.LevelCompat)
  (hJ : SortJoin E S U k1)
include hE hK hS hL hJ

/-- A proof denotes `∅`, typed or not. -/
theorem interp_proof_eq : ∀ (t : Term) {Γ : Ctx} {ρ : Nat → M.Val},
    KIsProof E S U k1 lv Γ t → M.interp E S U k1 cv lv Γ t ρ = some M.empty
  | .bvar _, _, _, hP | .const _ _, _, _, hP | .lam _ _, _, _, hP | .app _ _, _, _, hP
  | .pair _ _, _, _, hP | .fst _, _, _, hP | .snd _, _, _, hP | .jelim _ _ _ _ _, _, _, hP => by
    simp only [interp]
    exact ifProof_pos hP
  | .refl _, _, _, _ => rfl
  | .ann a _, Γ, _, hP =>
    interp_proof_eq a (KIsProof.congr hS hL (CtxJoin.refl Γ) (LEquiv.refl _) hP)
  | .sort _, _, _, hP => (KIsProof.not_sort hE hK hS hL hJ hP).elim
  | .pi _ _, _, _, hP => (KIsProof.not_pi hE hK hS hL hJ hP).elim
  | .sigma _ _, _, _, hP => (KIsProof.not_sigma hE hK hS hL hJ hP).elim
  | .ident _ _ _, _, _, hP => (KIsProof.not_ident hE hK hS hL hJ hP).elim
  | .recEmpty _, _, _, hP => (KIsProof.not_recEmpty hE hK hS hL hJ hP).elim
  | .recCons _ _ _, _, _, hP => (KIsProof.not_recCons hE hK hS hL hJ hP).elim
  | .rvalEmpty, _, _, hP | .rvalCons _ _ _, _, _, hP | .proj _ _, _, _, hP => by
    simp only [interp]
    exact ifProof_pos hP

/-- A step that keeps whether a term is a proof keeps its defined value when it does so for the
term that is not a proof. -/
theorem step_of_sorts {Γ : Ctx} {t t' : Term} {ρ : Nat → M.Val} {w : M.Val}
    (hP : KIsProof E S U k1 lv Γ t ↔ KIsProof E S U k1 lv Γ t')
    (hdata : ¬ KIsProof E S U k1 lv Γ t → M.interp E S U k1 cv lv Γ t ρ = some w →
      M.interp E S U k1 cv lv Γ t' ρ = some w)
    (hw : M.interp E S U k1 cv lv Γ t ρ = some w) : M.interp E S U k1 cv lv Γ t' ρ = some w := by
  by_cases hp : KIsProof E S U k1 lv Γ t
  · rw [interp_proof_eq hE hK hS hL hJ t hp] at hw
    obtain rfl := Option.some.inj hw
    exact interp_proof_eq hE hK hS hL hJ t' (hP.mp hp)
  · exact hdata hp hw

end Facts

end SModel

variable {M : SModel.{u}} {E' E : Env} {U : Nat} {k1 : Bool} {cv : Name → (Nat → Nat) → M.Val}
  {lv : Nat → Nat}

variable (M E' U k1 cv lv) in
/-- Invariance of defined values under annotated reduction, by judgment shape: an inferring term
in either position, a checked term in a checking position. -/
def KJudgment.SInvMotive : KJudgment → Prop
  | .inf Γ t _ => KWfCtx E' E'.rules U k1 Γ → ∀ (m : Bool) (t' : Term),
      RedA E' E'.rules U k1 E'.RulesA Γ m t t' → ∀ (ρ : Nat → M.Val) (w : M.Val),
      M.interp E' E'.rules U k1 cv lv Γ t ρ = some w →
        M.interp E' E'.rules U k1 cv lv Γ t' ρ = some w
  | .chk Γ t _ => KWfCtx E' E'.rules U k1 Γ → ∀ t' : Term,
      RedA E' E'.rules U k1 E'.RulesA Γ false t t' → ∀ (ρ : Nat → M.Val) (w : M.Val),
      M.interp E' E'.rules U k1 cv lv Γ t ρ = some w →
        M.interp E' E'.rules U k1 cv lv Γ t' ρ = some w
  | .sub _ _ _ => True

/-- Invariance of defined values under annotated reduction, for rules of the environment that
keep the defined values of typed redexes. -/
theorem Bidir.sInv (hW : E.WF) (h₀ : E'.AnnotatedBy E) (hK : E'.KTyped E'.rules k1)
    (hKB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    (hRa : ∀ {Γ : Ctx} {t u T : Term} {ρ : Nat → M.Val} {w : M.Val},
      KWfCtx E' E'.rules U k1 Γ → E'.RulesA t u → Inf E' E'.rules U k1 Γ t T →
      M.interp E' E'.rules U k1 cv lv Γ t ρ = some w →
        M.interp E' E'.rules U k1 cv lv Γ u ρ = some w)
    {j : KJudgment} (h : Bidir E' E'.rules U k1 j) : j.SInvMotive M E' U k1 cv lv := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hJ : SortJoin E' E'.rules U k1 := SortJoin.env hW h₀ hK hKB hI
  have hstep : ∀ {Γ : Ctx} {m : Bool} {t t' : Term}, RedA E' E'.rules U k1 E'.RulesA Γ m t t' →
      E'.rules.DefEq t t' := fun hst ↦ hst.defEq hS hL (fun hr ↦ Env.RulesA.defEq hr)
  have hPinf : ∀ {Γ : Ctx} {t T t' : Term} (m : Bool), KWfCtx E' E'.rules U k1 Γ →
      Inf E' E'.rules U k1 Γ t T → RedA E' E'.rules U k1 E'.RulesA Γ m t t' →
      (KIsProof E' E'.rules U k1 lv Γ t ↔ KIsProof E' E'.rules U k1 lv Γ t') := by
    intro Γ t T t' m hΓ h hst
    cases m
    · exact KIsProof.redA_inf_chk_env hW h₀ hK hKB hI hΓ h hst
    · exact KIsProof.redA_inf_env hW h₀ hK hKB hI hΓ h hst
  induction h with
  | var hi =>
    intro hΓ m t' hst ρ w hw
    cases hst with
    | rule hr => exact hRa hΓ hr (.var hi) hw
  | sort hℓ =>
    intro hΓ m t' hst ρ w hw
    cases hst with
    | rule hr => exact hRa hΓ hr (.sort hℓ) hw
  | const hc hlen hls =>
    intro hΓ m t' hst ρ w hw
    cases hst with
    | rule hr => exact hRa hΓ hr (.const hc hlen hls) hw
  | piF hA hC₁ hB hC₂ ihA ihB =>
    rename_i Γ A B C₁ C₂ ℓ₁ ℓ₂
    intro hΓ m t' hst ρ w hw
    have hΓA : KWfCtx E' E'.rules U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC₁⟩
    have hpiD : Inf E' E'.rules U k1 Γ (pi A B) (Term.sort (.imax ℓ₁ ℓ₂)) :=
      .piF hA hC₁ hB hC₂
    cases hst with
    | rule hr => exact hRa hΓ hr hpiD hw
    | pi₁ hA' =>
      have hflag := KIsProp.redA_env hE hK hKB hI (lv := lv) hΓ hpiD (RuleSet.DefEq.refl _)
        (.pi₁ hA')
      simp only [SModel.interp] at hw ⊢
      obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hw
      rw [ihA hΓ true _ hA' ρ a ha, Option.bind_some, ← SModel.piV_congr hflag,
        SModel.fam_congr fun v ↦ SModel.interp_ctxJoin M cv lv hS hL B
          (.cons (hstep hA').symm (CtxJoin.refl Γ)) _]
      exact hrest
    | pi₂ hB' =>
      have hflag := KIsProp.redA_env hE hK hKB hI (lv := lv) hΓ hpiD (RuleSet.DefEq.refl _)
        (.pi₂ hB')
      simp only [SModel.interp] at hw ⊢
      obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hrest
      obtain ⟨g', hg', hgg'⟩ := SModel.fam_forward hg fun v _ y hy ↦
        ihB hΓA true _ hB' (SemEnv.push ρ v) y hy
      rw [ha, Option.bind_some, ← SModel.piV_congr hflag, hg', Option.map_some,
        SModel.piV_ext _ hgg']
  | infLam hA hC hb ihA ihb =>
    rename_i Γ A b B C ℓ
    intro hΓ m t' hst ρ w hw
    have hΓA : KWfCtx E' E'.rules U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC⟩
    have hlam : Inf E' E'.rules U k1 Γ (lam A b) (pi A B) := .infLam hA hC hb
    have hP := hPinf m hΓ hlam hst
    refine SModel.step_of_sorts hE hK hS hL hJ hP (fun hnp hw ↦ ?_) hw
    have hnp' := mt hP.mpr hnp
    cases hst with
    | rule hr => exact hRa hΓ hr hlam hw
    | lam₁ hA' =>
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hw
      rw [ihA hΓ true _ hA' ρ a ha, Option.bind_some,
        SModel.fam_congr fun v ↦ SModel.interp_ctxJoin M cv lv hS hL b
          (.cons (hstep hA').symm (CtxJoin.refl Γ)) _]
      exact hrest
    | lam₂ hb' =>
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hrest
      obtain ⟨g', hg', hgg'⟩ := SModel.fam_forward hg fun v _ y hy ↦
        ihb hΓA true _ hb' (SemEnv.push ρ v) y hy
      rw [ha, Option.bind_some, hg', Option.map_some, M.lam_ext a g' g hgg']
    | lam₂Chk hni _ => exact (hni _ hb).elim
  | infApp hf hCpi hpi ha ihf ihpi iha =>
    rename_i Γ f a C A B ℓ
    intro hΓ m t' hst ρ w hw
    have happ : Inf E' E'.rules U k1 Γ (app f a) (B.inst (ann a A)) := .infApp hf hCpi hpi ha
    have hP := hPinf m hΓ happ hst
    refine SModel.step_of_sorts hE hK hS hL hJ hP (fun hnp hw ↦ ?_) hw
    have hnf : ¬ KIsProof E' E'.rules U k1 lv Γ f :=
      mt (KIsProof.app_iff hE hK hS hL hJ hΓ hf hCpi hpi ha).mpr hnp
    cases hst with
    | rule hr => exact hRa hΓ hr happ hw
    | beta A₁ b _ =>
      obtain ⟨B₀, C₁, ℓ₁, rfl, hA₁, hC₁, hb⟩ := Inf.lam_inv hf
      have hA₁K : KType E' E'.rules U k1 Γ A₁ := ⟨_, _, hA₁, hC₁⟩
      have ha' : Chk E' E'.rules U k1 Γ a A₁ :=
        Chk.conv' hS hL ha (RuleSet.DefEq.pi_inj hCpi).1.symm hA₁K
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnf] at hw
      obtain ⟨u, hu, hrest⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨x, hx, happ'⟩ := Option.bind_eq_some_iff.mp hrest
      obtain ⟨a₁, -, hu'⟩ := Option.bind_eq_some_iff.mp hu
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hu'
      have hxdom := M.app_lam_dom _ g x w happ'
      rw [M.app_lam _ g x hxdom] at happ'
      obtain rfl := Option.some.inj happ'
      have hs := Bidir.sSubst (M := M) (cv := cv) (lv := lv) hE hK hS hL hJ hb
        (.cons hΓ hA₁K) .zero (Chk.inf_ann ha') ρ x
        (by simp only [SemEnv.dropEnv_zero, SModel.interp]; exact hx)
      rw [hs, SemEnv.instEnv_zero]
      exact SModel.fam_some hg x hxdom
    | betaAnn A₁ b _ V A' B' hV hP' =>
      obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv hf
      obtain ⟨hA'A, -⟩ := RuleSet.DefEq.pi_inj (hV.symm.trans hS hL hCpi)
      obtain ⟨hsubst, hA₁A', hA₁K⟩ : SModel.SSubst M E' E'.rules U k1 cv lv (A₁ :: Γ) b ∧
          E'.rules.DefEq A₁ A' ∧ KType E' E'.rules U k1 Γ A₁ := by
        cases hchk with
        | chkLam _ _ hCpi' _ hA₁ hC₁ hAA'' hb₁ =>
          obtain ⟨hA'A'', -⟩ := RuleSet.DefEq.pi_inj (hV.symm.trans hS hL hCpi')
          exact ⟨Bidir.sSubst hE hK hS hL hJ hb₁, hAA''.trans hS hL hA'A''.symm,
            ⟨_, _, hA₁, hC₁⟩⟩
        | chkSub _ _ hinf hsub =>
          obtain ⟨B₀, C₁, ℓ₁, rfl, hA₁, hC₁, hb₀⟩ := Inf.lam_inv hinf
          obtain ⟨A₂, B₂, hpi₂, -, hA₂A', -⟩ := SubK.pi_inv_right hS hL hsub hV
            ⟨_, _, hP', .sort (RuleSet.DefEq.refl _) (Inf.pi_sort_wf hP')⟩
          obtain ⟨hA₁A₂, -⟩ := RuleSet.DefEq.pi_inj hpi₂
          exact ⟨Bidir.sSubst hE hK hS hL hJ hb₀, hA₁A₂.trans hS hL hA₂A',
            ⟨_, _, hA₁, hC₁⟩⟩
        | chkSing _ _ _ hC hs _ _ _ =>
          exact absurd (hC.symm.trans hS hL hV)
            (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
        | chkJoin _ _ _ hC hj _ _ _ _ _ =>
          exact absurd (hC.symm.trans hS hL hV)
            (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
      have ha' : Chk E' E'.rules U k1 Γ a A₁ :=
        Chk.conv' hS hL ha (hA'A.symm.trans hS hL hA₁A'.symm) hA₁K
      have hnlam : ¬ KIsProof E' E'.rules U k1 lv Γ (lam A₁ b) := fun h ↦
        hnf (KIsProof.congr hS hL (CtxJoin.refl Γ) (LEquiv.refl _) h)
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnlam] at hw ⊢
      obtain ⟨u, hu, hrest⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨x, hx, happ'⟩ := Option.bind_eq_some_iff.mp hrest
      obtain ⟨a₁, -, hu'⟩ := Option.bind_eq_some_iff.mp hu
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hu'
      have hxdom := M.app_lam_dom _ g x w happ'
      rw [M.app_lam _ g x hxdom] at happ'
      obtain rfl := Option.some.inj happ'
      have hs := hsubst (.cons hΓ hA₁K) .zero (Chk.inf_ann ha') ρ x
        (by simp only [SemEnv.dropEnv_zero, SModel.interp]; exact hx)
      rw [hs, SemEnv.instEnv_zero]
      exact SModel.fam_some hg x hxdom
    | appAnn u V _ A' B' _ _ _ _ =>
      have hnp' : ¬ KIsProof E' E'.rules U k1 lv Γ (app u (ann a A')) := fun h ↦
        hnp (KIsProof.congr hS hL (CtxJoin.refl Γ) (LEquiv.refl _) h)
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      exact hw
    | app₁ hf' =>
      have hnp' := mt hP.mpr hnp
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨u, hu, hrest⟩ := Option.bind_eq_some_iff.mp hw
      rw [ihf hΓ true _ hf' ρ u hu, Option.bind_some]
      exact hrest
    | app₂ ha' =>
      have hnp' := mt hP.mpr hnp
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨u, hu, hrest⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨x, hx, happ'⟩ := Option.bind_eq_some_iff.mp hrest
      rw [hu, Option.bind_some, iha hΓ _ ha' ρ x hx, Option.bind_some]
      exact happ'
  | sigmaF hA hC₁ hB hC₂ ihA ihB =>
    rename_i Γ A B C₁ C₂ ℓ₁ ℓ₂
    intro hΓ m t' hst ρ w hw
    have hΓA : KWfCtx E' E'.rules U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC₁⟩
    have hsigD : Inf E' E'.rules U k1 Γ (sigma A B) (Term.sort (.max ℓ₁ ℓ₂)) :=
      .sigmaF hA hC₁ hB hC₂
    cases hst with
    | rule hr => exact hRa hΓ hr hsigD hw
    | sigma₁ hA' =>
      have hflag := KIsProp.redA_env hE hK hKB hI (lv := lv) hΓ hsigD (RuleSet.DefEq.refl _)
        (.sigma₁ hA')
      simp only [SModel.interp] at hw ⊢
      obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hw
      rw [ihA hΓ true _ hA' ρ a ha, Option.bind_some, ← SModel.sigmaV_congr hflag,
        SModel.fam_congr fun v ↦ SModel.interp_ctxJoin M cv lv hS hL B
          (.cons (hstep hA').symm (CtxJoin.refl Γ)) _]
      exact hrest
    | sigma₂ hB' =>
      have hflag := KIsProp.redA_env hE hK hKB hI (lv := lv) hΓ hsigD (RuleSet.DefEq.refl _)
        (.sigma₂ hB')
      simp only [SModel.interp] at hw ⊢
      obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hrest
      obtain ⟨g', hg', hgg'⟩ := SModel.fam_forward hg fun v _ y hy ↦
        ihB hΓA true _ hB' (SemEnv.push ρ v) y hy
      rw [ha, Option.bind_some, ← SModel.sigmaV_congr hflag, hg', Option.map_some,
        SModel.sigmaV_ext _ hgg']
  | infFst hp hCs hsig ihp ihsig =>
    rename_i Γ p C A B ℓ
    intro hΓ m t' hst ρ w hw
    have hfst : Inf E' E'.rules U k1 Γ (fst p) A := .infFst hp hCs hsig
    have hP := hPinf m hΓ hfst hst
    refine SModel.step_of_sorts hE hK hS hL hJ hP (fun hnp hw ↦ ?_) hw
    have hnpp : ¬ KIsProof E' E'.rules U k1 lv Γ p := fun h ↦
      hnp (KIsProof.fst_of_proof hE hK hS hL hJ hΓ hp hCs hsig h)
    cases hst with
    | rule hr => exact hRa hΓ hr hfst hw
    | fstAnn a b V A' B' hV hSg =>
      have hnpair : ¬ KIsProof E' E'.rules U k1 lv Γ (pair a b) := fun h ↦
        hnpp (KIsProof.congr hS hL (CtxJoin.refl Γ) (LEquiv.refl _) h)
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnpair] at hw ⊢
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨x, hx, hrest⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.mp hrest
      rw [M.fst_pair]
      exact hx
    | fst₁ hp' =>
      have hnp' := mt hP.mpr hnp
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hw
      rw [ihp hΓ true _ hp' ρ y hy, Option.map_some]
  | infSnd hp hCs hsig ihp ihsig =>
    rename_i Γ p C A B ℓ
    intro hΓ m t' hst ρ w hw
    have hsnd : Inf E' E'.rules U k1 Γ (snd p) (B.inst (fst p)) := .infSnd hp hCs hsig
    have hP := hPinf m hΓ hsnd hst
    refine SModel.step_of_sorts hE hK hS hL hJ hP (fun hnp hw ↦ ?_) hw
    have hnpp : ¬ KIsProof E' E'.rules U k1 lv Γ p := fun h ↦
      hnp (KIsProof.snd_of_proof hE hK hS hL hJ hΓ hp hCs hsig h)
    cases hst with
    | rule hr => exact hRa hΓ hr hsnd hw
    | sndAnn a b V A' B' hV hSg =>
      have hnpair : ¬ KIsProof E' E'.rules U k1 lv Γ (pair a b) := fun h ↦
        hnpp (KIsProof.congr hS hL (CtxJoin.refl Γ) (LEquiv.refl _) h)
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnpair] at hw ⊢
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨x, -, hrest⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hrest
      rw [M.snd_pair]
      exact hz
    | snd₁ hp' =>
      have hnp' := mt hP.mpr hnp
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hw
      rw [ihp hΓ true _ hp' ρ y hy, Option.map_some]
  | idF hA hC ha hb ihA iha ihb =>
    intro hΓ m t' hst ρ w hw
    cases hst with
    | rule hr => exact hRa hΓ hr (.idF hA hC ha hb) hw
    | ident₁ _ =>
      simp only [SModel.interp] at hw ⊢
      exact hw
    | ident₂ ha' =>
      simp only [SModel.interp] at hw ⊢
      obtain ⟨x, hx, hrest⟩ := Option.bind_eq_some_iff.mp hw
      rw [iha hΓ _ ha' ρ x hx, Option.bind_some]
      exact hrest
    | ident₃ hb' =>
      simp only [SModel.interp] at hw ⊢
      obtain ⟨x, hx, hrest⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hrest
      rw [hx, Option.bind_some, ihb hΓ _ hb' ρ y hy, Option.map_some]
  | infJ hC hT hM ha hd hb hp ihC ihM iha ihd ihb ihp =>
    rename_i Γ a C d b p T A v ℓ
    intro hΓ m t' hst ρ w hw
    have hJd : Inf E' E'.rules U k1 Γ (jelim a C d b p) (app (app C b) p) :=
      .infJ hC hT hM ha hd hb hp
    have hP := hPinf m hΓ hJd hst
    refine SModel.step_of_sorts hE hK hS hL hJ hP (fun hnp hw ↦ ?_) hw
    cases hst with
    | rule hr => exact hRa hΓ hr hJd hw
    | jRefl _ _ _ _ _ =>
      simp only [SModel.interp, SModel.ifProof_neg hnp] at hw ⊢
      exact hw
    | jelim₀ _ =>
      have hnp' := mt hP.mpr hnp
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      exact hw
    | jelim₁ _ =>
      have hnp' := mt hP.mpr hnp
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      exact hw
    | jelim₂ hd' =>
      have hnp' := mt hP.mpr hnp
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      exact ihd hΓ _ hd' ρ w hw
    | jelim₃ _ =>
      have hnp' := mt hP.mpr hnp
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      exact hw
    | jelim₄ _ =>
      have hnp' := mt hP.mpr hnp
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      exact hw
  | infAnn hA hC ha ihA iha =>
    intro hΓ m t' hst ρ w hw
    cases hst with
    | rule hr => exact hRa hΓ hr (.infAnn hA hC ha) hw
    | annInf _ _ =>
      simp only [SModel.interp] at hw
      exact hw
    | annChk _ _ =>
      simp only [SModel.interp] at hw
      exact hw
    | ann₁ ha' =>
      simp only [SModel.interp] at hw ⊢
      exact iha hΓ _ ha' ρ w hw
    | ann₂ _ =>
      simp only [SModel.interp] at hw ⊢
      exact hw
  | chkLam hCD hDℓ hCpi hpi hA hC' hAA' hb ihCD ihpi ihA ihb =>
    rename_i Γ A b C D A' B C' ℓ₀ ℓ ℓ'
    intro hΓ t' hst ρ w hw
    have hchk : Chk E' E'.rules U k1 Γ (lam A b) C :=
      .chkLam hCD hDℓ hCpi hpi hA hC' hAA' hb
    have hΓA : KWfCtx E' E'.rules U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC'⟩
    have hP := KIsProof.redA_chk_env hW h₀ hK hKB hI (lv := lv) hΓ hchk hst
    refine SModel.step_of_sorts hE hK hS hL hJ hP (fun hnp hw ↦ ?_) hw
    have hnp' := mt hP.mpr hnp
    cases hst with
    | rule hr => exact (Env.RulesA.shape hr).elim
    | lam₁ hA' =>
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hw
      rw [ihA hΓ true _ hA' ρ a ha, Option.bind_some,
        SModel.fam_congr fun v ↦ SModel.interp_ctxJoin M cv lv hS hL b
          (.cons (hstep hA').symm (CtxJoin.refl Γ)) _]
      exact hrest
    | lam₂ hb' =>
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hrest
      obtain ⟨g', hg', hgg'⟩ := SModel.fam_forward hg fun v _ y hy ↦
        ihb hΓA _ hb'.to_chk (SemEnv.push ρ v) y hy
      rw [ha, Option.bind_some, hg', Option.map_some, M.lam_ext a g' g hgg']
    | lam₂Chk _ hb' =>
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hrest
      obtain ⟨g', hg', hgg'⟩ := SModel.fam_forward hg fun v _ y hy ↦
        ihb hΓA _ hb' (SemEnv.push ρ v) y hy
      rw [ha, Option.bind_some, hg', Option.map_some, M.lam_ext a g' g hgg']
  | chkPair hCD hDℓ hCs hsig ha hb ihCD ihsig iha ihb =>
    rename_i Γ a b C D A B ℓ₀ ℓ
    intro hΓ t' hst ρ w hw
    have hchk : Chk E' E'.rules U k1 Γ (pair a b) C := .chkPair hCD hDℓ hCs hsig ha hb
    have hP := KIsProof.redA_chk_env hW h₀ hK hKB hI (lv := lv) hΓ hchk hst
    refine SModel.step_of_sorts hE hK hS hL hJ hP (fun hnp hw ↦ ?_) hw
    have hnp' := mt hP.mpr hnp
    cases hst with
    | rule hr => exact (Env.RulesA.shape hr).elim
    | pair₁ ha' =>
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨x, hx, hrest⟩ := Option.bind_eq_some_iff.mp hw
      rw [iha hΓ _ ha' ρ x hx, Option.bind_some]
      exact hrest
    | pair₂ hb' =>
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨x, hx, hrest⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hrest
      rw [hx, Option.bind_some, ihb hΓ _ hb' ρ y hy, Option.map_some]
  | chkRefl hCD hDℓ hCid hid ha hxa hay ihCD ihid iha =>
    intro hΓ t' hst ρ w hw
    cases hst with
    | rule hr => exact (Env.RulesA.shape hr).elim
    | refl₁ _ =>
      simp only [SModel.interp] at hw ⊢
      exact hw
  | chkSub hBD hDℓ hinf hsub ihBD ihinf ihsub =>
    intro hΓ t' hst ρ w hw
    exact ihinf hΓ false t' hst ρ w hw
  | chkSing _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | chkJoin _ _ _ _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | recEmptyF hk hw' =>
    intro hΓ m t' hst ρ w hw
    cases hst with
    | rule hr => exact hRa hΓ hr (.recEmptyF hk hw') hw
  | recConsF hk hA hC hu hR hRs hl ihA ihR =>
    rename_i Γ l A R C₁ u w₀
    intro hΓ m t' hst ρ w hw
    have hΓA : KWfCtx E' E'.rules U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC⟩
    cases hst with
    | rule hr => exact hRa hΓ hr (.recConsF hk hA hC hu hR hRs hl) hw
    | recCons₁ hA' =>
      simp only [SModel.interp] at hw ⊢
      obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hw
      rw [ihA hΓ true _ hA' ρ a ha, Option.bind_some,
        SModel.fam_congr fun v ↦ SModel.interp_ctxJoin M cv lv hS hL R
          (.cons (hstep hA').symm (CtxJoin.refl Γ)) _]
      exact hrest
    | recCons₂ hR' =>
      simp only [SModel.interp] at hw ⊢
      obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hrest
      obtain ⟨g', hg', hgg'⟩ := SModel.fam_forward hg fun v _ y hy ↦
        ihR hΓA true _ hR' (SemEnv.push ρ v) y hy
      rw [ha, Option.bind_some, hg', Option.map_some, M.recCons_ext l a g' g hgg']
  | infProj hk hr hC hR hRs hf ihr ihR =>
    rename_i Γ r C R A l w₀
    intro hΓ m t' hst ρ w hw
    have hproj : Inf E' E'.rules U k1 Γ (proj r l) A := .infProj hk hr hC hR hRs hf
    have hP := hPinf m hΓ hproj hst
    refine SModel.step_of_sorts hE hK hS hL hJ hP (fun hnp hw ↦ ?_) hw
    have hnr : ¬ KIsProof E' E'.rules U k1 lv Γ r :=
      KIsProof.not_of_inf_succ hE hK hS hL hJ hΓ hr hC hR (RuleSet.DefEq.refl _)
    cases hst with
    | rule hr' => exact hRa hΓ hr' hproj hw
    | projHitAnn _ a r' A₀ A₁ _ ht _ _ _ _ =>
      have he : LEquiv r.erase (rvalCons l a r').erase := by
        rw [← ht, erase_stripAnn]
        exact LEquiv.refl _
      have hnv : ¬ KIsProof E' E'.rules U k1 lv Γ (rvalCons l a r') := fun h ↦
        hnr (KIsProof.congr hS hL (CtxJoin.refl Γ) he.symm h)
      simp only [SModel.interp, SModel.ifProof_neg hnp] at hw ⊢
      rw [SModel.interp_congr M cv lv hS hL (CtxJoin.refl Γ) he ρ] at hw
      simp only [SModel.interp, SModel.ifProof_neg hnv] at hw
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨x, hx, hrest⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.mp hrest
      rw [M.proj_rvalCons_eq]
      exact hx
    | projMissAnn _ a r' R₀ B A₁ k _ hne ht _ _ _ _ _ _ _ =>
      have he : LEquiv r.erase (rvalCons k a r').erase := by
        rw [← ht, erase_stripAnn]
        exact LEquiv.refl _
      have hnv : ¬ KIsProof E' E'.rules U k1 lv Γ (rvalCons k a r') := fun h ↦
        hnr (KIsProof.congr hS hL (CtxJoin.refl Γ) he.symm h)
      have hnp' : ¬ KIsProof E' E'.rules U k1 lv Γ (proj (ann r' R₀) l) := fun h ↦
        hnp (hP.mpr (KIsProof.congr hS hL (CtxJoin.refl Γ) (LEquiv.refl _) h))
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      rw [SModel.interp_congr M cv lv hS hL (CtxJoin.refl Γ) he ρ] at hw
      simp only [SModel.interp, SModel.ifProof_neg hnv] at hw
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨x, -, hrest⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hrest
      rw [M.proj_rvalCons_ne x z hne, hz, Option.map_some]
    | proj₁ hr' =>
      have hnp' := mt hP.mpr hnp
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hw
      rw [ihr hΓ true _ hr' ρ y hy, Option.map_some]
  | chkRvalEmpty hk hCD hDℓ hCe hw' ihCD =>
    intro hΓ t' hst ρ w hw
    cases hst with
    | rule hr => exact (Env.RulesA.shape hr).elim
  | chkRvalConsHit hk hCD hDℓ hCe hRt ha hr ihCD ihRt iha ihr =>
    rename_i Γ l a r C D A R ℓ₀ w₀
    intro hΓ t' hst ρ w hw
    have hchk : Chk E' E'.rules U k1 Γ (rvalCons l a r) C :=
      .chkRvalConsHit hk hCD hDℓ hCe hRt ha hr
    have hP := KIsProof.redA_chk_env hW h₀ hK hKB hI (lv := lv) hΓ hchk hst
    refine SModel.step_of_sorts hE hK hS hL hJ hP (fun hnp hw ↦ ?_) hw
    have hnp' := mt hP.mpr hnp
    cases hst with
    | rule hr' => exact (Env.RulesA.shape hr').elim
    | rvalCons₁ ha' =>
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨x, hx, hrest⟩ := Option.bind_eq_some_iff.mp hw
      rw [iha hΓ _ ha'.to_chk ρ x hx, Option.bind_some]
      exact hrest
    | rvalCons₁Chk _ ha' =>
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨x, hx, hrest⟩ := Option.bind_eq_some_iff.mp hw
      rw [iha hΓ _ ha' ρ x hx, Option.bind_some]
      exact hrest
    | rvalCons₂ hr' =>
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨x, hx, hrest⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hrest
      rw [hx, Option.bind_some, ihr hΓ _ hr' ρ y hy, Option.map_some]
  | chkRvalConsExtra hk hCD hDℓ hCR hR hrec hfresh ha hTT₀ hT₀ hUT hu hr ihCD ihR iha ihT₀ ihr =>
    rename_i Γ l a r C D T T₀ UT R ℓ₀ u w₀
    intro hΓ t' hst ρ w hw
    have hchk : Chk E' E'.rules U k1 Γ (rvalCons l a r) C :=
      .chkRvalConsExtra hk hCD hDℓ hCR hR hrec hfresh ha hTT₀ hT₀ hUT hu hr
    have hP := KIsProof.redA_chk_env hW h₀ hK hKB hI (lv := lv) hΓ hchk hst
    refine SModel.step_of_sorts hE hK hS hL hJ hP (fun hnp hw ↦ ?_) hw
    have hnp' := mt hP.mpr hnp
    cases hst with
    | rule hr' => exact (Env.RulesA.shape hr').elim
    | rvalCons₁ ha' =>
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨x, hx, hrest⟩ := Option.bind_eq_some_iff.mp hw
      rw [iha hΓ true _ ha' ρ x hx, Option.bind_some]
      exact hrest
    | rvalCons₁Chk hni _ => exact (hni _ ha).elim
    | rvalCons₂ hr' =>
      simp only [SModel.interp, SModel.ifProof_neg hnp, SModel.ifProof_neg hnp'] at hw ⊢
      obtain ⟨x, hx, hrest⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hrest
      rw [hx, Option.bind_some, ihr hΓ _ hr' ρ y hy, Option.map_some]
  | chkClassMem hk hT hD hTc hc ihT =>
    intro hΓ t' hst ρ w hw
    cases hst with
    | rule hr => exact (Env.RulesA.kg_not_red hc.choose_spec.1 hr).elim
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

/-- Many annotated steps keep a defined value of an inferring term. -/
theorem RedAStar.sInv (hW : E.WF) (h₀ : E'.AnnotatedBy E) (hK : E'.KTyped E'.rules k1)
    (hKB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    (hRa : ∀ {Γ : Ctx} {t u T : Term} {ρ : Nat → M.Val} {w : M.Val},
      KWfCtx E' E'.rules U k1 Γ → E'.RulesA t u → Inf E' E'.rules U k1 Γ t T →
      M.interp E' E'.rules U k1 cv lv Γ t ρ = some w →
        M.interp E' E'.rules U k1 cv lv Γ u ρ = some w)
    {Γ : Ctx} {t T t₁ : Term} {ρ : Nat → M.Val} {w : M.Val} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (h : Inf E' E'.rules U k1 Γ t T) (hst : RedAStar E' E'.rules U k1 E'.RulesA Γ true t t₁)
    (hw : M.interp E' E'.rules U k1 cv lv Γ t ρ = some w) :
    M.interp E' E'.rules U k1 cv lv Γ t₁ ρ = some w := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  induction hst with
  | refl => exact hw
  | tail hst' hstep ih =>
    obtain ⟨T', h', -⟩ := Inf.relStar (R := fun Γ ↦ RedA E' E'.rules U k1 E'.RulesA Γ true) hS hL
      (fun hΓ' h hst ↦ Inf.redA_env hE hK hKB hI hΓ' h hst) hΓ h hst'
    exact Bidir.sInv hW h₀ hK hKB hI hRa h' hΓ true _ hstep ρ w ih

/-- Joinable typed terms have one defined value: the reductions of their erasures to a common
reduct lift to annotated reductions, which keep the values, to terms of one erasure up to level
equivalence. -/
theorem SModel.interp_join_env (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hKB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    (hRa : ∀ {Γ : Ctx} {t u T : Term} {ρ : Nat → M.Val} {w : M.Val},
      KWfCtx E' E'.rules U k1 Γ → E'.RulesA t u → Inf E' E'.rules U k1 Γ t T →
      M.interp E' E'.rules U k1 cv lv Γ t ρ = some w →
        M.interp E' E'.rules U k1 cv lv Γ u ρ = some w)
    {Γ : Ctx} {t t' T T' : Term} {ρ : Nat → M.Val} {w w' : M.Val}
    (hΓ : KWfCtx E' E'.rules U k1 Γ) (h : Chk E' E'.rules U k1 Γ t T)
    (h' : Chk E' E'.rules U k1 Γ t' T') (htt' : E'.rules.DefEq t t')
    (hw : M.interp E' E'.rules U k1 cv lv Γ t ρ = some w)
    (hw' : M.interp E' E'.rules U k1 cv lv Γ t' ρ = some w') : w = w' := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  obtain ⟨x, y, hx, hy, hxy⟩ := (h₀.defEq hW).mpr htt'
  obtain ⟨t₁, -, hst₁, he₁, -, -⟩ :=
    Inf.lift_ered (R := fun Γ ↦ RedA E' E'.rules U k1 E'.RulesA Γ true) hS hL
    (fun hΓ' h hred ↦ Inf.lift_env hW h₀ hK hKB hI hΓ' h hred)
    (fun hΓ' h hst ↦ Inf.redA_env hE hK hKB hI hΓ' h hst) hΓ (Chk.inf_ann h)
    (RuleSet.RedStar.ered (a := t) (Env.rules_eraseCompat E) hx)
  obtain ⟨t₁', -, hst₁', he₁', -, -⟩ :=
    Inf.lift_ered (R := fun Γ ↦ RedA E' E'.rules U k1 E'.RulesA Γ true) hS hL
    (fun hΓ' h hred ↦ Inf.lift_env hW h₀ hK hKB hI hΓ' h hred)
    (fun hΓ' h hst ↦ Inf.redA_env hE hK hKB hI hΓ' h hst) hΓ (Chk.inf_ann h')
    (RuleSet.RedStar.ered (a := t') (Env.rules_eraseCompat E) hy)
  have h₁ := RedAStar.sInv hW h₀ hK hKB hI hRa hΓ (Chk.inf_ann h) hst₁
    (by simp only [SModel.interp]; exact hw)
  have h₁' := RedAStar.sInv hW h₀ hK hKB hI hRa hΓ (Chk.inf_ann h') hst₁'
    (by simp only [SModel.interp]; exact hw')
  rw [SModel.interp_congr M cv lv hS hL (CtxJoin.refl Γ) (t' := t₁')
    (by rw [he₁, he₁']; exact Term.LEquiv.erase hxy) ρ] at h₁
  rw [h₁] at h₁'
  exact Option.some.inj h₁'

end Eigenius
