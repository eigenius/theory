module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.Set.Image

/-!
# Theories

Chapter 4, Section 4.2 (`def:inst-theories`), after Meseguer (1989, Definition 2).

A theory over a sentence functor is a signature with a set of axioms over it. The category `Th₀`
has the axiom-preserving morphisms: signature morphisms that carry every axiom of the source to an
axiom of the target. `Th₀` depends on the sentence functor only, not on entailment, which is why
it is defined here over a functor `Sen` rather than over an entailment system.
-/

@[expose] public section

namespace Eigenius

open CategoryTheory

universe u v w

/-- A theory over `Sen`: a signature and a set of axioms over it (`def:inst-theories`). -/
structure Theory {Sign : Type u} [Category.{v} Sign] (Sen : Sign ⥤ Type w) where
  /-- The signature. -/
  sig : Sign
  /-- The axioms. -/
  ax : Set (Sen.obj sig)

namespace Theory

variable {Sign : Type u} [Category.{v} Sign] {Sen : Sign ⥤ Type w}

/-- An axiom-preserving theory morphism (`def:inst-theories`): a signature morphism that carries
axioms to axioms. These are the morphisms of `Th₀`. -/
@[ext]
structure Hom (T T' : Theory Sen) where
  /-- The underlying signature morphism. -/
  toHom : T.sig ⟶ T'.sig
  /-- Axioms are carried to axioms. -/
  ax_subset : Sen.map toHom '' T.ax ⊆ T'.ax

/-- Theories with axiom-preserving morphisms form the category `Th₀`. -/
instance : Category (Theory Sen) where
  Hom := Hom
  id T := ⟨𝟙 T.sig, by simpa only [Functor.map_id, types_id, Set.image_id] using subset_rfl⟩
  comp f g := ⟨f.toHom ≫ g.toHom, by
    rw [Functor.map_comp, types_comp, Set.image_comp]
    exact (Set.image_mono f.ax_subset).trans g.ax_subset⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[simp]
theorem id_toHom (T : Theory Sen) : (𝟙 T : T ⟶ T).toHom = 𝟙 T.sig :=
  rfl

@[simp]
theorem comp_toHom {T T' T'' : Theory Sen} (f : T ⟶ T') (g : T' ⟶ T'') :
    (f ≫ g).toHom = f.toHom ≫ g.toHom :=
  rfl

/-- The projection to signatures, `sign : Th₀ → Sign`. -/
@[simps]
def sign : Theory Sen ⥤ Sign where
  obj := Theory.sig
  map := Hom.toHom

/-- The sentences over theories, `Sen ∘ sign`, given directly so that `(sentences Sen).obj T` is
`Sen.obj T.sig` by reducible unfolding. -/
abbrev sentences (Sen : Sign ⥤ Type w) : Theory Sen ⥤ Type w where
  obj T := Sen.obj T.sig
  map f := Sen.map f.toHom
  map_id _ := Sen.map_id _
  map_comp _ _ := Sen.map_comp _ _

/-- The functor `Σ ↦ (Σ, ∅)` embedding signatures as axiom-free theories
(Lemma `thm:inst-pi-of-ent`). -/
@[simps]
def ofSign : Sign ⥤ Theory Sen where
  obj S := ⟨S, ∅⟩
  map f := ⟨f, by simp⟩

end Theory

end Eigenius
