module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Opposites

/-!
# Institutions and comorphisms

Chapter 4, Section 4.1 (`def:inst-institution`, `def:inst-comorphism`), after Goguen and
Burstall (1984) and Meseguer (1989, Definition 3).

An institution over a category `Sign` of signatures has a sentence functor `Sen : Sign ⥤ Type`,
a model functor `Mod : Signᵒᵖ ⥤ Cat`, and a satisfaction relation per signature, subject to the
satisfaction condition: truth is invariant under change of notation.

The category `Sign` is a parameter rather than a field so that institutions over different
signature categories can be related by comorphisms without bundling instances.
-/

@[expose] public section

namespace Eigenius

open CategoryTheory Opposite

universe u v w u' v'

/-- An institution over the signature category `Sign` (`def:inst-institution`). -/
structure Institution (Sign : Type u) [Category.{v} Sign] where
  /-- The sentence functor. -/
  Sen : Sign ⥤ Type w
  /-- The model functor, contravariant in the signature. -/
  Mod : Signᵒᵖ ⥤ Cat.{v', u'}
  /-- Satisfaction of a sentence by a model over the same signature. -/
  sat : ∀ S : Sign, (Mod.obj (op S)) → Sen.obj S → Prop
  /-- The satisfaction condition: `M' ⊨ Sen(f)(φ)` iff `Mod(f)(M') ⊨ φ`. -/
  satisfaction : ∀ {S S' : Sign} (f : S ⟶ S') (M' : Mod.obj (op S')) (φ : Sen.obj S),
    sat S' M' (Sen.map f φ) ↔ sat S ((Mod.map f.op).toFunctor.obj M') φ

namespace Institution

variable {Sign : Type u} [Category.{v} Sign] {Sign' : Type u'} [Category.{v'} Sign']

/-- An institution comorphism `⟨Φ, α, β⟩ : I → I'` (`def:inst-comorphism` (b)): sentences travel
forward along `α`, models backward along `β`, and satisfaction is preserved. -/
structure Comorphism (I : Institution Sign) (I' : Institution Sign') where
  /-- The signature translation. -/
  Φ : Sign ⥤ Sign'
  /-- The sentence translation, natural in the signature. -/
  α : I.Sen ⟶ Φ ⋙ I'.Sen
  /-- The model reduct, natural in the signature. -/
  β : Φ.op ⋙ I'.Mod ⟶ I.Mod
  /-- `m' ⊨' α(φ)` iff `β(m') ⊨ φ`. -/
  compat : ∀ (S : Sign) (m' : I'.Mod.obj (op (Φ.obj S))) (φ : I.Sen.obj S),
    I'.sat (Φ.obj S) m' (α.app S φ) ↔ I.sat S ((β.app (op S)).toFunctor.obj m') φ

/-- Semantic consequence over a signature: every model of `Γ` is a model of `φ`. -/
def SemCons (I : Institution Sign) (S : Sign) (Γ : Set (I.Sen.obj S)) (φ : I.Sen.obj S) : Prop :=
  ∀ M : I.Mod.obj (op S), (∀ ψ ∈ Γ, I.sat S M ψ) → I.sat S M φ

end Institution

end Eigenius
