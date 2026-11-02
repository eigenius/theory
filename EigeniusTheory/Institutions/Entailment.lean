module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.Set.Image

/-!
# Entailment systems

Chapter 4, Section 4.2 (`def:inst-entailment`), after Meseguer (1989, Definition 1).

An entailment system has a sentence functor and, per signature, a relation `Γ ⊢ φ` between sets
of sentences and sentences that is reflexive, monotone, transitive, and preserved by signature
morphisms. The closure `clo S Γ` of a set of sentences is the set of its consequences.
-/

@[expose] public section

namespace Eigenius

open CategoryTheory

universe u v w

/-- An entailment system over the signature category `Sign` (`def:inst-entailment`). -/
structure EntailmentSystem (Sign : Type u) [Category.{v} Sign] where
  /-- The sentence functor. -/
  Sen : Sign ⥤ Type w
  /-- Entailment over a signature: `Ent S Γ φ` is `Γ ⊢_S φ`. -/
  Ent : ∀ S : Sign, Set (Sen.obj S) → Sen.obj S → Prop
  /-- Reflexivity: `{φ} ⊢ φ`. -/
  refl : ∀ (S : Sign) (φ : Sen.obj S), Ent S {φ} φ
  /-- Monotonicity: `Γ ⊢ φ` and `Γ ⊆ Γ'` imply `Γ' ⊢ φ`. -/
  mono : ∀ (S : Sign) {Γ Γ' : Set (Sen.obj S)} {φ : Sen.obj S}, Ent S Γ φ → Γ ⊆ Γ' → Ent S Γ' φ
  /-- Transitivity: if `Γ ⊢ φ` for every `φ ∈ Δ` and `Γ ∪ Δ ⊢ ψ`, then `Γ ⊢ ψ`. -/
  trans : ∀ (S : Sign) {Γ Δ : Set (Sen.obj S)} {ψ : Sen.obj S},
    (∀ φ ∈ Δ, Ent S Γ φ) → Ent S (Γ ∪ Δ) ψ → Ent S Γ ψ
  /-- `⊢`-translation: `Γ ⊢ φ` implies `H(Γ) ⊢ H(φ)` for every signature morphism `H`. -/
  translation : ∀ {S S' : Sign} (H : S ⟶ S') {Γ : Set (Sen.obj S)} {φ : Sen.obj S},
    Ent S Γ φ → Ent S' (Sen.map H '' Γ) (Sen.map H φ)

namespace EntailmentSystem

variable {Sign : Type u} [Category.{v} Sign] (E : EntailmentSystem Sign)

/-- The closure of `Γ` under entailment: the set of sentences `Γ` entails. -/
def clo (S : Sign) (Γ : Set (E.Sen.obj S)) : Set (E.Sen.obj S) :=
  {φ | E.Ent S Γ φ}

variable {E}

@[simp]
theorem mem_clo {S : Sign} {Γ : Set (E.Sen.obj S)} {φ : E.Sen.obj S} :
    φ ∈ E.clo S Γ ↔ E.Ent S Γ φ :=
  Iff.rfl

/-- `Γ ⊆ clo Γ`, by reflexivity and monotonicity. -/
theorem subset_clo (S : Sign) (Γ : Set (E.Sen.obj S)) : Γ ⊆ E.clo S Γ := by
  intro φ hφ
  exact E.mono S (E.refl S φ) (Set.singleton_subset_iff.mpr hφ)

/-- `clo` is monotone. -/
theorem clo_mono (S : Sign) : Monotone (E.clo S) := by
  intro Γ Γ' h φ hφ
  exact E.mono S hφ h

/-- `clo (clo Γ) ⊆ clo Γ`, by transitivity. -/
theorem clo_clo_subset (S : Sign) (Γ : Set (E.Sen.obj S)) :
    E.clo S (E.clo S Γ) ⊆ E.clo S Γ := by
  intro ψ hψ
  refine E.trans S (Δ := E.clo S Γ) (fun _ hφ ↦ hφ) ?_
  exact E.mono S hψ Set.subset_union_right

/-- `clo` is idempotent. -/
theorem clo_clo (S : Sign) (Γ : Set (E.Sen.obj S)) : E.clo S (E.clo S Γ) = E.clo S Γ :=
  Set.Subset.antisymm (clo_clo_subset S Γ) (subset_clo S (E.clo S Γ))

/-- Sets with the same closure have the same closure after adjoining a set. -/
theorem clo_union_congr_left (S : Sign) {Γ Γ' : Set (E.Sen.obj S)} (h : E.clo S Γ = E.clo S Γ')
    (Δ : Set (E.Sen.obj S)) : E.clo S (Γ ∪ Δ) = E.clo S (Γ' ∪ Δ) := by
  have key : ∀ {A B : Set (E.Sen.obj S)}, E.clo S A = E.clo S B →
      E.clo S (A ∪ Δ) ⊆ E.clo S (B ∪ Δ) := by
    intro A B hAB
    have h1 : A ∪ Δ ⊆ E.clo S (B ∪ Δ) := by
      refine Set.union_subset ?_ (Set.subset_union_right.trans (E.subset_clo _ _))
      calc A ⊆ E.clo S A := E.subset_clo _ _
        _ = E.clo S B := hAB
        _ ⊆ E.clo S (B ∪ Δ) := E.clo_mono _ Set.subset_union_left
    exact (E.clo_mono _ h1).trans (E.clo_clo_subset _ _)
  exact Set.Subset.antisymm (key h) (key h.symm)

/-- Translation carries the closure of `Γ` into the closure of the translation of `Γ`. -/
theorem image_clo_subset {S S' : Sign} (H : S ⟶ S') (Γ : Set (E.Sen.obj S)) :
    E.Sen.map H '' E.clo S Γ ⊆ E.clo S' (E.Sen.map H '' Γ) := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact E.translation H hφ

end EntailmentSystem

end Eigenius
