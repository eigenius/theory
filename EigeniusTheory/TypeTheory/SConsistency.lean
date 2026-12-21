module

public import EigeniusTheory.TypeTheory.SEnvRec

/-!
# Consistency in the set-theoretic model

Chapter 2, Section 2.9.3 (`thm:mltt-declarative-consistency`, `thm:mltt-k1-consistency`).

Relative to a chain of Grothendieck universes `V 0 ∈ V 1 ∈ ⋯` with `ω ∈ V 0`, a well-formed
environment whose declarations the kernel checks, each over the declarations before it, with
the restriction on large elimination of `IndDecl.KChecked`, and whose axioms have values in the
model, has a model in `SSet.model` (`SSet.envData_nonempty`). So no closed term checks in K₁ or
has in the declarative system the type `Π P:Prop. P` there (`Chk.consistency_of_model`,
`HasType.consistency_of_model`); a closed term has its value in its type there
(`HasType.sound_of_model`). Every Grothendieck universe holds the finite von Neumann
ordinals, so the universes of a chain above the first contain `ω` (`SSet.omega_mem_succ`), and
for an environment without axioms a chain of Grothendieck universes suffices
(`HasType.consistency_of_checked`). The environments include the class systems of knowledge
graphs (Chapter 5, `SSet.EnvData.kg`), with Rules `Class-Ent` and `Class-Sub` and the rules of
joins and singletons in K₁ and in the declarative system, and in K₁ the universe `Class`, the
refinements of a type by classes, and the record types of TTR with their subtyping in width,
depth, and order: for a class system, the theorems are `thm:kg-model`.
-/

@[expose] public section

namespace Eigenius

universe u

open Term

namespace SSet

/-- A Grothendieck universe holds the finite von Neumann ordinals, the elements of `ω`. -/
theorem omega_subset {W : ZFSet.{u}} (hW : IsGrothendieck W) : ZFSet.omega.{u} ⊆ W := by
  intro x hx
  induction x using Quotient.inductionOn with
  | h y =>
    obtain ⟨⟨n⟩, hn⟩ := hx
    rw [show (⟦y⟧ : ZFSet.{u}) = ZFSet.mk (PSet.ofNat n) from ZFSet.sound hn]
    clear hn
    induction n with
    | zero => exact hW.empty_mem
    | succ n ih =>
      have hins : (ZFSet.mk (PSet.ofNat (n + 1)) : ZFSet.{u}) =
          {ZFSet.mk (PSet.ofNat n)} ∪ ZFSet.mk (PSet.ofNat n) := by
        show insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n)) = _
        ext z
        simp [ZFSet.mem_insert_iff, ZFSet.mem_union, ZFSet.mem_singleton]
      rw [hins]
      exact hW.union_mem (hW.singleton_mem ih) ih

/-- The universes of a chain above the first contain `ω`. -/
theorem omega_mem_succ {V : Nat → ZFSet.{u}} (hV : ∀ n, IsGrothendieck (V n))
    (hVV : ∀ n, V n ∈ V (n + 1)) : ZFSet.omega.{u} ∈ V 1 :=
  (hV 1).isTransitive.mem_trans (ZFSet.mem_powerset.2 (omega_subset (hV 0)))
    ((hV 1).powerset_mem (hVV 0))

end SSet

/-- Theorem `thm:mltt-k1-consistency` in the set-theoretic model: relative to a chain of
Grothendieck universes with `ω ∈ V 0`, no closed term checks in K₁ against `Π P:Prop. P` in a
well-formed environment whose declarations the kernel checks over their prefixes and whose
axioms have values in the model. -/
theorem Chk.consistency_of_model (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n))
    (hVV : ∀ n, V n ∈ V (n + 1)) (hω : ZFSet.omega ∈ V 0) {E : Env} (hW : E.WF)
    (hKC : E.KChecked) (hax : SSet.AxiomsInhabited V hV hVV E) (U : Nat) (a : Term) :
    ¬ Chk E E.rules U true [] a (.pi (.sort .zero) (.bvar 0)) := by
  obtain ⟨D⟩ := SSet.envData_nonempty hω hKC hW hax
  have hK := hKC.ktyped hW
  exact SEnvModel.consistency hW (Env.AnnotatedBy.refl hW hK) hK (hKC.ktypedBodies hW)
    (hKC.kindWf hW) (D.model hW hKC U) (fun _ ↦ 0) (fun _ ↦ (∅ : ZFSet.{u}))
    fun _ hW' ↦ SSet.El_interp_false V hV hVV hW'

/-- Theorem `thm:mltt-declarative-consistency` in the set-theoretic model: relative to a chain
of Grothendieck universes with `ω ∈ V 0`, no closed term of the declarative system has the type
`Π P:Prop. P` in a well-formed environment whose declarations the kernel checks over their
prefixes and whose axioms have values in the model. -/
theorem HasType.consistency_of_model (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n))
    (hVV : ∀ n, V n ∈ V (n + 1)) (hω : ZFSet.omega ∈ V 0) {E : Env} (hW : E.WF)
    (hKC : E.KChecked) (hax : SSet.AxiomsInhabited V hV hVV E) (U : Nat) (a : Term) :
    ¬ HasType E E.rules U [] a (.pi (.sort .zero) (.bvar 0)) := by
  obtain ⟨D⟩ := SSet.envData_nonempty hω hKC hW hax
  exact HasType.consistency_of_kernel hW (hKC.ktyped hW) (hKC.ktypedBodies hW) (hKC.kindWf hW)
    (D.model hW hKC U) (fun _ ↦ 0) (fun _ ↦ (∅ : ZFSet.{u}))
    fun _ hW' ↦ SSet.El_interp_false V hV hVV hW'

/-- Soundness of the declarative system in the set-theoretic model, of which
`thm:mltt-declarative-consistency` is the particular case: in the model of a well-formed
environment whose declarations the kernel checks over their prefixes, a closed term has a defined
value in the defined interpretation of its type. -/
theorem HasType.sound_of_model (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n))
    (hVV : ∀ n, V n ∈ V (n + 1)) {E : Env} (hW : E.WF) (hKC : E.KChecked)
    (D : SSet.EnvData V hV hVV E) (U : Nat) (lv : Nat → Nat) (ρ : Nat → ZFSet.{u}) {a A : Term}
    (h : HasType E E.rules U [] a A) :
    ∃ v w, (SSet.model V hV hVV).interp E E.rules U true D.cv lv [] a ρ = some v ∧
      (SSet.model V hV hVV).interp E E.rules U true D.cv lv [] A ρ = some w ∧
      v ∈ (SSet.model V hV hVV).El w := by
  have hK := hKC.ktyped hW
  have h₀ := Env.AnnotatedBy.refl hW hK
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨a', A', hae, hAe, -, -, ha'⟩ := HasType.translate_closed h₀.wf.closedTypes
    h₀.wf.typedDecls h₀.ktyped hS hL (h₀.transport hW h)
  obtain ⟨v, w, hv, hw, hvw⟩ := SEnvModel.sound hW h₀ hK (hKC.ktypedBodies hW) (hKC.kindWf hW)
    (D.model hW hKC U) lv .nil ha' ((D.model hW hKC U).envOf_nil lv ρ)
  refine ⟨v, w, ?_, ?_, hvw⟩
  · rw [SModel.interp_congr (SSet.model V hV hVV) D.cv lv hS hL (CtxJoin.refl []) (t := a)
      (t' := a') (by rw [hae]; exact LEquiv.refl _) ρ]
    exact hv
  · rw [SModel.interp_congr (SSet.model V hV hVV) D.cv lv hS hL (CtxJoin.refl []) (t := A)
      (t' := A') (by rw [hAe]; exact LEquiv.refl _) ρ]
    exact hw

/-- Theorem `thm:mltt-declarative-consistency` for an environment without axioms, relative to a
chain of Grothendieck universes: no closed term of the declarative system has the type
`Π P:Prop. P` in a well-formed environment without axioms whose declarations the kernel checks
over their prefixes. The chain from its second universe on contains `ω` in its first. -/
theorem HasType.consistency_of_checked
    (hV : ∃ V : Nat → ZFSet.{u}, (∀ n, IsGrothendieck (V n)) ∧ ∀ n, V n ∈ V (n + 1))
    {E : Env} (hW : E.WF) (hKC : E.KChecked) (hnoax : ∀ c n A, Decl.ax c n A ∉ E) (U : Nat)
    (a : Term) : ¬ HasType E E.rules U [] a (.pi (.sort .zero) (.bvar 0)) := by
  obtain ⟨V, hV, hVV⟩ := hV
  exact HasType.consistency_of_model (fun n ↦ V (n + 1)) (fun n ↦ hV _) (fun n ↦ hVV _)
    (SSet.omega_mem_succ hV hVV) hW hKC (SSet.axiomsInhabited_of_noAx hnoax) U a

end Eigenius
