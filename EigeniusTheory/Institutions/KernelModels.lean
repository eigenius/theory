module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import EigeniusTheory.Institutions.Kernel
public import EigeniusTheory.Institutions.Logic
public import EigeniusTheory.TypeTheory.SConsistency

/-!
# The kernel theory as a logic

Chapter 4, Section 4.7 (`thm:inst-kernel-logic`), with the set-theoretic model of Chapter 2.

Relative to a chain of Grothendieck universes `V 0 ∈ V 1 ∈ ⋯`, the kernel calculus is sound for
set-theoretic models, so that the kernel theory with these models is a logic in Meseguer's sense
(`def:inst-logic`). A model of a kernel signature is a valuation of the constants under which the
signature, or a well-formed extension of it that the kernel checks, has the model of Chapter 2
(`SSet.EnvData`); along an inclusion of signatures a model keeps its valuation. A sentence holds
in a model when its value, a proposition, has the element `∅`. A sentence has one value over a
signature and over an extension (`KSen.interp_prefix`, by `Bidir.sEnvWeak` after the translation
into K₁), which is the satisfaction condition. Soundness relativizes a derivation over an axiom
context to a closed proof that the axioms imply the sentence (`KSign.HasType.lams`), takes its
value in the model (`HasType.sound_of_model`), and discharges the hypotheses one at a time, each
holding in the model (`KSat.of_imp`, `KSat.of_pis`). A theory with a model does not entail
`Π P:Prop. P` (`KEnt.consistent`).
-/

@[expose] public section

namespace Eigenius

open CategoryTheory Opposite Term

universe u

/-- A prefix of an environment that the kernel checks is checked. -/
theorem Env.KChecked.of_append {E : Env} (ext : Env) (h : (E ++ ext).KChecked) : E.KChecked := by
  induction ext using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton ext x ih => exact ih (Env.KChecked.init (by rwa [← List.append_assoc] at h))

theorem Env.KChecked.of_prefix {E E' : Env} (h : E <+: E') (hKC : E'.KChecked) : E.KChecked := by
  obtain ⟨ext, rfl⟩ := h
  exact hKC.of_append ext

/-- `Π P:Prop. P` as a sentence of every kernel signature. -/
def KSen.false (E : KSign) : KSen E :=
  ⟨pi (sort .zero) (bvar 0), by
    have hT₀ : E.HasType [] (sort .zero) (sort (.succ .zero)) :=
      .sort (KSign.WfCtx.axCtx []) trivial
    exact HasType.piProp hT₀ (.var (.ext hT₀) .zero)⟩

section

variable (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n)) (hVV : ∀ n, V n ∈ V (n + 1))

local notation "𝕄" => SSet.model V hV hVV

/-- A set-theoretic model of a kernel signature (`thm:inst-kernel-logic`): a valuation of the
constants under which the signature, or a well-formed extension of it that the kernel checks, has
the model of Chapter 2. -/
def KModel (E : KSign) : Type (u + 1) :=
  {cv : Name → (Nat → Nat) → ZFSet.{u} //
    ∃ E' : Env, E.1 <+: E' ∧ E'.WF ∧ E'.KChecked ∧ ∃ D : SSet.EnvData V hV hVV E', D.cv = cv}

/-- Satisfaction: a sentence holds in a model when its value, a proposition, has the element
`∅`. -/
def KSat (E : KSign) (cv : Name → (Nat → Nat) → ZFSet.{u}) (φ : KSen E) : Prop :=
  ∃ w, (𝕄).interp E.1 E.1.rules 0 true cv (fun _ ↦ 0) [] φ.1 (fun _ ↦ ∅) = some w ∧
    (𝕄).empty ∈ (𝕄).El w

variable {V hV hVV}

/-- The reduct of a model along an inclusion of signatures keeps its valuation. -/
def KModel.reduct {E E' : KSign} (h : E ≤ E') (M : KModel V hV hVV E') : KModel V hV hVV E :=
  ⟨M.1, by
    obtain ⟨E'', h', hW, hKC, D, hD⟩ := M.2
    exact ⟨E'', List.IsPrefix.trans h h', hW, hKC, D, hD⟩⟩

/-- A signature with a model is checked by the kernel. -/
theorem KModel.kChecked {E : KSign} (M : KModel V hV hVV E) : E.1.KChecked := by
  obtain ⟨E', h, -, hKC, -⟩ := M.2
  exact hKC.of_prefix h

variable (V hV hVV) in
/-- The model functor: over each kernel signature its models as a codiscrete category, with the
reducts along inclusions. -/
def KModF : KSignᵒᵖ ⥤ Cat.{0, u + 1} where
  obj X := Cat.of (Codiscrete (KModel V hV hVV X.unop))
  map f := (Codiscrete.functorOfFun (KModel.reduct (leOfHom f.unop))).toCatHom
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _))
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _))

/-- A sentence has one value over a signature and over an extension that the kernel checks. -/
theorem KSen.interp_prefix {E : KSign} {E' : Env} (hpre : E.1 <+: E') (hW : E'.WF)
    (hKC : E'.KChecked) (cv : Name → (Nat → Nat) → ZFSet.{u}) (lv : Nat → Nat) (φ : KSen E)
    (ρ : Nat → ZFSet.{u}) :
    (𝕄).interp E' E'.rules 0 true cv lv [] φ.1 ρ =
      (𝕄).interp E.1 E.1.rules 0 true cv lv [] φ.1 ρ := by
  obtain ⟨ext, rfl⟩ := hpre
  have hKC₀ : E.1.KChecked := hKC.of_append ext
  have hK₀ := hKC₀.ktyped E.2
  have h₀ := Env.AnnotatedBy.refl E.2 hK₀
  have hS₀ : E.1.rules.Stable := Env.rules_stable E.1
  have hL₀ : E.1.rules.LevelCompat := Env.rules_levelCompat E.1
  have hS : (E.1 ++ ext).rules.Stable := Env.rules_stable _
  have hL : (E.1 ++ ext).rules.LevelCompat := Env.rules_levelCompat _
  obtain ⟨φ', A', hφe, -, -, -, hφ'⟩ := HasType.translate_closed h₀.wf.closedTypes
    h₀.wf.typedDecls h₀.ktyped hS₀ hL₀ (h₀.transport E.2 φ.2)
  have hJ : SortJoin (E.1 ++ ext) (E.1 ++ ext).rules 0 true := hKC.sortJoin hW 0
  have hw := Bidir.sEnvWeak (M := 𝕄) (cv := cv) (cv' := cv) E.2.closedTypes hK₀ hS₀ hL₀
    (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append hW.closedTypes
    (hKC.ktyped hW) hS hL hJ (fun _ _ _ ↦ rfl) lv hφ' .nil ρ
  rw [SModel.interp_congr (𝕄) cv lv hS hL (CtxJoin.refl []) (t := φ.1) (t' := φ')
      (by rw [hφe]; exact LEquiv.refl _) ρ,
    SModel.interp_congr (𝕄) cv lv hS₀ hL₀ (CtxJoin.refl []) (t := φ.1) (t' := φ')
      (by rw [hφe]; exact LEquiv.refl _) ρ]
  exact hw.symm

/-- A sentence has one value under a sentence as hypothesis and in the empty context. -/
theorem KSen.interp_cons {E : KSign} (hKC : E.1.KChecked) (cv : Name → (Nat → Nat) → ZFSet.{u})
    (lv : Nat → Nat) (χ φ : KSen E) (ρ ρ' : Nat → ZFSet.{u}) :
    (𝕄).interp E.1 E.1.rules 0 true cv lv [χ.1] φ.1 ρ =
      (𝕄).interp E.1 E.1.rules 0 true cv lv [] φ.1 ρ' := by
  have hE := E.2.closedTypes
  have hK := hKC.ktyped E.2
  have h₀ := Env.AnnotatedBy.refl E.2 hK
  have hS : E.1.rules.Stable := Env.rules_stable E.1
  have hL : E.1.rules.LevelCompat := Env.rules_levelCompat E.1
  have hJ : SortJoin E.1 E.1.rules 0 true := hKC.sortJoin E.2 0
  obtain ⟨χ', B, -, hBe, hχd, -, hχ'⟩ := HasType.translate_closed h₀.wf.closedTypes
    h₀.wf.typedDecls h₀.ktyped hS hL (h₀.transport E.2 χ.2)
  obtain ⟨φ', A, hφe, hAe, -, -, hφ'⟩ := HasType.translate_closed h₀.wf.closedTypes
    h₀.wf.typedDecls h₀.ktyped hS hL (h₀.transport E.2 φ.2)
  have hχK : KType E.1 E.1.rules 0 true [] χ' :=
    Chk.ktype_of_sort hS hL hχ' (RuleSet.DefEq.of_erase_eq hBe) trivial
  obtain ⟨D, -, hD, -, -⟩ := Chk.ktype_of_sort hS hL hφ' (RuleSet.DefEq.of_erase_eq hAe) trivial
  have hcl : φ'.Closed := (HasType.closedN hE (Chk.sound hE hS hL (KSign.WfCtx.axCtx []) hφ')).1
  calc (𝕄).interp E.1 E.1.rules 0 true cv lv [χ.1] φ.1 ρ
      = (𝕄).interp E.1 E.1.rules 0 true cv lv [χ'] φ' ρ :=
        SModel.interp_congr (𝕄) cv lv hS hL (List.Forall₂.cons hχd .nil)
          (by rw [hφe]; exact LEquiv.refl _) ρ
    _ = (𝕄).interp E.1 E.1.rules 0 true cv lv [] φ' (SemEnv.dropEnv [χ'].length ρ) :=
        SModel.interp_closed (M := 𝕄) (cv := cv) (lv := lv) hE hK hS hL hJ hD hcl
          (.cons .nil hχK) ρ
    _ = (𝕄).interp E.1 E.1.rules 0 true cv lv [] φ' ρ' :=
        SModel.interp_closedN_congr _ hcl [] fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    _ = (𝕄).interp E.1 E.1.rules 0 true cv lv [] φ.1 ρ' :=
        (SModel.interp_congr (𝕄) cv lv hS hL (CtxJoin.refl [])
          (by rw [hφe]; exact LEquiv.refl _) ρ').symm

/-- The value of a sentence is a proposition. -/
theorem KSen.interp_mem {E : KSign} (hKC : E.1.KChecked) (D : SSet.EnvData V hV hVV E.1)
    (φ : KSen E) (lv : Nat → Nat) (ρ : Nat → ZFSet.{u}) :
    ∃ w, (𝕄).interp E.1 E.1.rules 0 true D.cv lv [] φ.1 ρ = some w ∧
      w ∈ (𝕄).El ((𝕄).sortVal 0) := by
  obtain ⟨v, w, hv, hw, hvw⟩ := HasType.sound_of_model V hV hVV E.2 hKC D 0 lv ρ φ.2
  simp only [SModel.interp, Level.eval, Option.some.injEq] at hw
  exact ⟨v, hv, by rw [← hw] at hvw; exact hvw⟩

/-- A sentence with a proof holds in every model. -/
theorem KSat.of_hasType {E : KSign} (hKC : E.1.KChecked) (D : SSet.EnvData V hV hVV E.1)
    {φ : KSen E} {t : Term} (ht : E.HasType [] t φ.1) : KSat V hV hVV E D.cv φ := by
  obtain ⟨v, w, -, hw, hvw⟩ :=
    HasType.sound_of_model V hV hVV E.2 hKC D 0 (fun _ ↦ 0) (fun _ ↦ ∅) ht
  obtain ⟨w', hw', hw'm⟩ := KSen.interp_mem hKC D φ (fun _ ↦ 0) (fun _ ↦ ∅)
  rw [hw] at hw'
  cases hw'
  refine ⟨w, hw, ?_⟩
  rw [← (𝕄).eq_empty_of_isProp w ((𝕄).isProp_of_mem_sort_zero w hw'm) v hvw]
  exact hvw

/-- Modus ponens in a model: if `χ ⇒ ψ` and `χ` hold, so does `ψ`. -/
theorem KSat.of_imp {E : KSign} (hKC : E.1.KChecked) (D : SSet.EnvData V hV hVV E.1)
    {χ ψ : KSen E} (himp : KSat V hV hVV E D.cv (KSen.pis [χ] ψ))
    (hχ : KSat V hV hVV E D.cv χ) : KSat V hV hVV E D.cv ψ := by
  obtain ⟨w, hw, hew⟩ := himp
  obtain ⟨a, ha, hea⟩ := hχ
  change (𝕄).interp E.1 E.1.rules 0 true D.cv (fun _ ↦ 0) [] (pi χ.1 ψ.1) (fun _ ↦ ∅) = some w
    at hw
  simp only [SModel.interp] at hw
  rw [ha, Option.bind_some] at hw
  obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hG := SModel.fam_some hF
  obtain ⟨w', hw', hw'm⟩ := KSen.interp_mem hKC D ψ (fun _ ↦ 0) (fun _ ↦ ∅)
  have hFv : ∀ v ∈ (𝕄).El a, F v = w' := fun v hv ↦ by
    have h := hG v hv
    rw [KSen.interp_cons hKC D.cv _ χ ψ _ (fun _ ↦ ∅), hw'] at h
    exact (Option.some.inj h).symm
  have h := SModel.empty_mem_of_mem_piV (fun v hv ↦ by rw [hFv v hv]; exact hw'm) hew
    (𝕄).empty hea
  exact ⟨w', hw', by rw [← hFv _ hea]; exact h⟩

/-- If `Γ₀ ⇒ ψ` and the sentences of `Γ₀` hold, so does `ψ`. -/
theorem KSat.of_pis {E : KSign} (hKC : E.1.KChecked) (D : SSet.EnvData V hV hVV E.1) :
    ∀ (L : List (KSen E)) (ψ : KSen E), (∀ χ ∈ L, KSat V hV hVV E D.cv χ) →
      KSat V hV hVV E D.cv (KSen.pis L ψ) → KSat V hV hVV E D.cv ψ
  | [], _, _, h => h
  | χ :: L, ψ, hL, h =>
    KSat.of_imp hKC D (KSat.of_pis hKC D L (KSen.pis [χ] ψ)
      (fun χ' hχ' ↦ hL χ' (List.mem_cons_of_mem _ hχ')) h) (hL χ List.mem_cons_self)

/-- Soundness over a signature that the kernel checks, in a model of the signature itself. -/
theorem KEnt.sound_of_data {E : KSign} (hKC : E.1.KChecked) (D : SSet.EnvData V hV hVV E.1)
    {Γ : Set (KSen E)} {φ : KSen E} (h : KEnt E Γ φ) (hΓ : ∀ ψ ∈ Γ, KSat V hV hVV E D.cv ψ) :
    KSat V hV hVV E D.cv φ := by
  obtain ⟨L, t, hL, ht⟩ := h
  exact KSat.of_pis hKC D L φ (fun χ hχ ↦ hΓ χ (hL χ hχ))
    (KSat.of_hasType hKC D (KSign.HasType.lams (axCtx L) [] (by simpa using ht)))

/-- Satisfaction along an inclusion: a sentence holds over an extension that the kernel checks
iff it holds over the signature. -/
theorem KSat.prefix_iff {E E' : KSign} (h : E ≤ E') (hKC : E'.1.KChecked)
    (cv : Name → (Nat → Nat) → ZFSet.{u}) (φ : KSen E) :
    KSat V hV hVV E' cv (KSen.map h φ) ↔ KSat V hV hVV E cv φ := by
  unfold KSat
  rw [show (KSen.map h φ).1 = φ.1 from rfl, KSen.interp_prefix h E'.2 hKC]

/-- Soundness of the kernel calculus for set-theoretic models (`thm:inst-kernel-logic`): in a
model, the sentences that a theory entails hold where its axioms hold. -/
theorem KEnt.sound {E : KSign} {Γ : Set (KSen E)} {φ : KSen E} (h : KEnt E Γ φ)
    (M : KModel V hV hVV E) (hΓ : ∀ ψ ∈ Γ, KSat V hV hVV E M.1 ψ) : KSat V hV hVV E M.1 φ := by
  obtain ⟨E', hpre, hW', hKC', D, hD⟩ := M.2
  have hf : E ≤ (⟨E', hW'⟩ : KSign) := hpre
  rw [← KSat.prefix_iff hf hKC', ← hD]
  refine KEnt.sound_of_data hKC' D (KEnt.translation hf h) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [hD, KSat.prefix_iff hf hKC']
  exact hΓ ψ hψ

/-- A theory with a model does not entail `Π P:Prop. P` (`thm:inst-kernel-logic`). -/
theorem KEnt.consistent {E : KSign} {Γ : Set (KSen E)} (M : KModel V hV hVV E)
    (hΓ : ∀ ψ ∈ Γ, KSat V hV hVV E M.1 ψ) : ¬ KEnt E Γ (KSen.false E) := fun h ↦ by
  obtain ⟨w, hw, hew⟩ := KEnt.sound h M hΓ
  rw [SSet.El_interp_false V hV hVV hw] at hew
  exact hew

variable (V hV hVV) in
/-- Theorem `thm:inst-kernel-logic`: the kernel calculus with its set-theoretic models is a logic
(`def:inst-logic`). -/
def KLogic : Logic KSign where
  toEntailmentSystem := KEntSystem
  Mod := KModF V hV hVV
  sat E M φ := KSat V hV hVV E M.as.1 φ
  satisfaction f M' φ := KSat.prefix_iff (leOfHom f) M'.as.kChecked M'.as.1 φ
  sound _ _ _ h M hΓ := KEnt.sound h M.as hΓ

end

end Eigenius
