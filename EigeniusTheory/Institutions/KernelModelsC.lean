module

public import EigeniusTheory.Institutions.KernelModels
public import EigeniusTheory.Institutions.KernelSign

/-!
# The kernel theory as a logic along signature morphisms

Chapter 4, Section 4.7 (`thm:inst-kernel-logic`), over `Sign_K` (`def:inst-kernel-sign`).

A model of a kernel signature `Σ` is a signature morphism `τ : Σ → Σ''` into a signature that
the kernel checks, with a model of Chapter 2 of `Σ''` (`SSet.EnvData`); a sentence `φ` holds in
it when `τ̂(φ)` holds in that model. The reduct along `σ : Σ → Σ'` composes, `τ' ∘ σ`, so the
satisfaction condition is the functoriality of the translation (`Term.mapC_mapC`). Soundness
translates an entailment along `τ` (`KEnt.mapC`) and applies the soundness of `KernelModels` in
`Σ''` (`KEnt.sound_of_data`). A model of `KernelModels`, a valuation under which `Σ` or a checked
extension has the model of Chapter 2, is the case of an inclusion (`KModel.toC`, with the same
satisfaction, `KModel.toC_sat`). The valuation `c ↦ ⟦τ(c)⟧` that a model assigns to the constants
of `Σ` need not be a model of `Σ` in the sense of Chapter 2, which gives each inductive type its
own fixed point.
-/

@[expose] public section

namespace Eigenius

open CategoryTheory Opposite Term

universe u

section

variable (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n)) (hVV : ∀ n, V n ∈ V (n + 1))

/-- A set-theoretic model of a kernel signature along signature morphisms
(`thm:inst-kernel-logic`): a signature morphism into a signature that the kernel checks, with a
model of Chapter 2 of the target. -/
structure KModelC (E : KSigCat) where
  /-- The target signature. -/
  tgt : KSigCat
  /-- The signature morphism into the target. -/
  mor : E ⟶ tgt
  /-- The kernel checks the target. -/
  kChecked : tgt.1.KChecked
  /-- The model of Chapter 2 of the target. -/
  data : SSet.EnvData V hV hVV tgt.1

/-- Satisfaction: `φ` holds in a model when its translation holds in the model of the target. -/
def KSatC (E : KSigCat) (M : KModelC V hV hVV E) (φ : KSen E) : Prop :=
  KSat V hV hVV M.tgt M.data.cv (KSen.mapC M.mor φ)

variable {V hV hVV}

/-- The reduct of a model along a signature morphism composes the morphisms. -/
def KModelC.reduct {E E' : KSigCat} (σ : E ⟶ E') (M : KModelC V hV hVV E') : KModelC V hV hVV E :=
  ⟨M.tgt, σ ≫ M.mor, M.kChecked, M.data⟩

variable (V hV hVV) in
/-- The model functor on `Sign_K`: over each kernel signature its models as a codiscrete
category, with the reducts along signature morphisms. -/
def KModFC : KSigCatᵒᵖ ⥤ Cat.{0, u + 1} where
  obj X := Cat.of (Codiscrete (KModelC V hV hVV X.unop))
  map f := (Codiscrete.functorOfFun (KModelC.reduct f.unop)).toCatHom
  map_id X := Cat.Hom.ext (CategoryTheory.Functor.ext
    (fun _ ↦ rfl)
    (fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _))
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.ext
    (fun M ↦ by simp [Codiscrete.functorOfFun, Codiscrete.functor, KModelC.reduct])
    (fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _))

/-- The satisfaction condition along a signature morphism: `σ̂(φ)` holds in a model iff `φ` holds
in its reduct. -/
theorem KSatC.mapC_iff {E E' : KSigCat} (σ : E ⟶ E') (M : KModelC V hV hVV E') (φ : KSen E) :
    KSatC V hV hVV E' M (KSen.mapC σ φ) ↔ KSatC V hV hVV E (M.reduct σ) φ := by
  unfold KSatC KModelC.reduct
  rw [show KSen.mapC M.mor (KSen.mapC σ φ) = KSen.mapC (σ ≫ M.mor) φ from
    Subtype.ext (Term.mapC_mapC M.mor.map φ.1)]

/-- Soundness of the kernel calculus for models along signature morphisms
(`thm:inst-kernel-logic`). -/
theorem KEnt.soundC {E : KSigCat} {Γ : Set (KSen E)} {φ : KSen E} (h : KEnt E Γ φ)
    (M : KModelC V hV hVV E) (hΓ : ∀ ψ ∈ Γ, KSatC V hV hVV E M ψ) : KSatC V hV hVV E M φ := by
  refine KEnt.sound_of_data M.kChecked M.data (KEnt.mapC M.mor h) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  exact hΓ ψ hψ

/-- A theory with a model along signature morphisms does not entail `Π P:Prop. P`. -/
theorem KEnt.consistentC {E : KSigCat} {Γ : Set (KSen E)} (M : KModelC V hV hVV E)
    (hΓ : ∀ ψ ∈ Γ, KSatC V hV hVV E M ψ) : ¬ KEnt E Γ (KSen.false E) := fun h ↦ by
  obtain ⟨w, hw, hew⟩ := KEnt.soundC h M hΓ
  rw [SSet.El_interp_false V hV hVV hw] at hew
  exact hew

/-- A model of `KernelModels` is a model along the inclusion into the checked extension. -/
noncomputable def KModel.toC {E : KSign} (M : KModel V hV hVV E) : KModelC V hV hVV E :=
  let h := M.2
  ⟨⟨h.choose, h.choose_spec.2.1⟩, KSigMor.ofPrefix h.choose_spec.1, h.choose_spec.2.2.1,
    h.choose_spec.2.2.2.choose⟩

/-- A model of `KernelModels` and its model along the inclusion satisfy the same sentences. -/
theorem KModel.toC_sat {E : KSign} (M : KModel V hV hVV E) (φ : KSen E) :
    KSatC V hV hVV E M.toC φ ↔ KSat V hV hVV E M.1 φ := by
  have h := M.2
  have hf : E ≤ (⟨h.choose, h.choose_spec.2.1⟩ : KSign) := h.choose_spec.1
  unfold KSatC KModel.toC
  rw [h.choose_spec.2.2.2.choose_spec, ← KSat.prefix_iff hf h.choose_spec.2.2.1]
  exact Iff.of_eq (congrArg _ (Subtype.ext (Term.mapC_const_id φ.1)))

variable (V hV hVV) in
/-- Theorem `thm:inst-kernel-logic` along signature morphisms: the kernel calculus on `Sign_K`
with its set-theoretic models is a logic (`def:inst-logic`). -/
def KLogicC : Logic KSigCat where
  toEntailmentSystem := KEntSystemC
  Mod := KModFC V hV hVV
  sat E M φ := KSatC V hV hVV E M.as φ
  satisfaction σ M' φ := KSatC.mapC_iff σ M'.as φ
  sound _ _ _ h M hΓ := KEnt.soundC h M.as hΓ

end

end Eigenius
