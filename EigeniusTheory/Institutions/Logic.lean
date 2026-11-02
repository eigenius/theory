module

public import EigeniusTheory.Institutions.Basic
public import EigeniusTheory.Institutions.Entailment

/-!
# Logics

Chapter 4, Section 4.2 (`def:inst-logic`).

A logic in Meseguer's sense pairs an entailment system with an institution over the same
signatures and sentences, such that entailment is sound for satisfaction; it is complete when
semantic consequence is entailment. The structure extends an entailment system by the model
functor, the satisfaction relation, the satisfaction condition, and soundness, so that the
entailment system and the institution share their sentence functor.
-/

@[expose] public section

namespace Eigenius

open CategoryTheory Opposite

universe u v w u' v'

/-- A logic (`def:inst-logic`): an entailment system with a model functor and a satisfaction
relation over the same signatures and sentences, satisfying the satisfaction condition, such that
`Γ ⊢_Σ φ` implies that every model of `Γ` is a model of `φ`. -/
structure Logic (Sign : Type u) [Category.{v} Sign] extends EntailmentSystem.{u, v, w} Sign where
  /-- The model functor, contravariant in the signature. -/
  Mod : Signᵒᵖ ⥤ Cat.{v', u'}
  /-- Satisfaction of a sentence by a model over the same signature. -/
  sat : ∀ S : Sign, Mod.obj (op S) → Sen.obj S → Prop
  /-- The satisfaction condition: `M' ⊨ Sen(f)(φ)` iff `Mod(f)(M') ⊨ φ`. -/
  satisfaction : ∀ {S S' : Sign} (f : S ⟶ S') (M' : Mod.obj (op S')) (φ : Sen.obj S),
    sat S' M' (Sen.map f φ) ↔ sat S ((Mod.map f.op).toFunctor.obj M') φ
  /-- Soundness: a model of `Γ` is a model of every sentence that `Γ` entails. -/
  sound : ∀ (S : Sign) (Γ : Set (Sen.obj S)) (φ : Sen.obj S), Ent S Γ φ →
    ∀ M : Mod.obj (op S), (∀ ψ ∈ Γ, sat S M ψ) → sat S M φ

namespace Logic

variable {Sign : Type u} [Category.{v} Sign] (L : Logic Sign)

/-- The institution of a logic. -/
def toInstitution : Institution Sign where
  Sen := L.Sen
  Mod := L.Mod
  sat := L.sat
  satisfaction := L.satisfaction

/-- Soundness as semantic consequence in the institution of the logic. -/
theorem semCons {S : Sign} {Γ : Set (L.Sen.obj S)} {φ : L.Sen.obj S} (h : L.Ent S Γ φ) :
    L.toInstitution.SemCons S Γ φ :=
  L.sound S Γ φ h

/-- A logic is complete (`def:inst-logic`) when semantic consequence is entailment. -/
def Complete : Prop :=
  ∀ (S : Sign) (Γ : Set (L.Sen.obj S)) (φ : L.Sen.obj S), L.toInstitution.SemCons S Γ φ →
    L.Ent S Γ φ

end Logic

end Eigenius
