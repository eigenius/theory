module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import EigeniusTheory.Institutions.Basic
public import EigeniusTheory.Institutions.PiInstitution

/-!
# Theory morphisms and Meseguer's `E†`

Chapter 4, Sections 4.2 and 4.5 (`def:inst-theories`, `thm:inst-dagger`, `thm:inst-dagger-G`),
after Meseguer (1989, Definition 2 and Proposition 9).

A theory morphism `H : (Σ, Γ) → (Σ', Γ')` is a signature morphism with `Γ' ⊢ H(φ)` for every
axiom `φ ∈ Γ`; theories with theory morphisms form `Th`, of which `Th₀` is the subcategory of
axiom-preserving morphisms. Every entailment system `E` underlies the institution `E†` whose
models over `Σ` are the theory morphisms out of `(Σ, ∅)`, the under category `(Σ, ∅)/Th`, with
reducts by precomposition and `G ⊨ φ` iff `Γ' ⊢ G(φ)`. `E†` is sound and complete. Each model
`G` determines the closed set `th(G) = Sen(G)⁻¹(Γ'•)` with the same satisfied sentences, and
the identity out of `(Σ, m)` recovers a closed `m`. Exactness, initial models, and liberality
are not stated.
-/

@[expose] public section

namespace Eigenius

open CategoryTheory Opposite

universe u v w

variable {Sign : Type u} [Category.{v} Sign]

/-- A theory morphism (`def:inst-theories`, Meseguer's `Th`): a signature morphism under which
every axiom of the source is a theorem of the target. -/
@[ext]
structure Theory.ThHom (E : EntailmentSystem Sign) (T T' : Theory E.Sen) where
  /-- The underlying signature morphism. -/
  toHom : T.sig ⟶ T'.sig
  /-- `Γ' ⊢ H(φ)` for every `φ ∈ Γ`. -/
  ent : ∀ φ ∈ T.ax, E.Ent T'.sig T'.ax (E.Sen.map toHom φ)

/-- The objects of `Th`: the theories of `E`, wrapped so that the category structure with
theory morphisms does not clash with `Th₀`. -/
structure Th (E : EntailmentSystem Sign) where
  /-- The theory. -/
  T : Theory E.Sen

namespace Th

variable {E : EntailmentSystem Sign}

/-- `Th`: theories with theory morphisms. -/
instance : Category (Th E) where
  Hom X Y := Theory.ThHom E X.T Y.T
  id X := ⟨𝟙 X.T.sig, fun φ hφ ↦ by
    simpa only [Functor.map_id, types_id_apply] using
      E.mono _ (E.refl _ φ) (Set.singleton_subset_iff.mpr hφ)⟩
  comp {X Y Z} f g := ⟨f.toHom ≫ g.toHom, fun φ hφ ↦ by
    rw [Functor.map_comp, types_comp_apply]
    refine E.trans _ (Δ := E.Sen.map g.toHom '' Y.T.ax) ?_ ?_
    · rintro _ ⟨ψ, hψ, rfl⟩
      exact g.ent ψ hψ
    · exact E.mono _ (E.translation g.toHom (f.ent φ hφ)) Set.subset_union_right⟩
  id_comp _ := Theory.ThHom.ext (Category.id_comp _)
  comp_id _ := Theory.ThHom.ext (Category.comp_id _)
  assoc _ _ _ := Theory.ThHom.ext (Category.assoc _ _ _)

/-- An axiom-preserving morphism is a theory morphism: `Th₀ ⊆ Th`. -/
def ofHom {T T' : Theory E.Sen} (f : T ⟶ T') : Th.mk T ⟶ Th.mk T' :=
  ⟨f.toHom, fun φ hφ ↦
    E.mono _ (E.refl _ _) (Set.singleton_subset_iff.mpr (f.ax_subset ⟨φ, hφ, rfl⟩))⟩

variable (E) in
/-- The functor `Σ ↦ (Σ, ∅)` into `Th`. -/
def ofSign : Sign ⥤ Th E where
  obj S := ⟨⟨S, ∅⟩⟩
  map f := ⟨f, fun _ hφ ↦ hφ.elim⟩
  map_id _ := Theory.ThHom.ext rfl
  map_comp _ _ := Theory.ThHom.ext rfl

end Th

namespace EntailmentSystem

variable (E : EntailmentSystem Sign)

/-- The models of `E†` over `Σ`: theory morphisms out of `(Σ, ∅)`. -/
abbrev DaggerMod (S : Sign) : Type _ :=
  Under ((Th.ofSign E).obj S)

/-- `G ⊨_Σ φ` iff `Γ' ⊢_Σ' G(φ)` for `G : (Σ, ∅) → (Σ', Γ')`. -/
def daggerSat {S : Sign} (G : E.DaggerMod S) (φ : E.Sen.obj S) : Prop :=
  E.Ent G.right.T.sig G.right.T.ax (E.Sen.map G.hom.toHom φ)

/-- The satisfaction condition of `E†` is functoriality of `Sen`. -/
theorem daggerSat_map {S S' : Sign} (f : S ⟶ S') (G : E.DaggerMod S') (φ : E.Sen.obj S) :
    E.daggerSat G (E.Sen.map f φ) ↔ E.daggerSat ((Under.map ((Th.ofSign E).map f)).obj G) φ := by
  have h : E.Sen.map G.hom.toHom (E.Sen.map f φ) = E.Sen.map (f ≫ G.hom.toHom) φ :=
    (congrArg (fun k ↦ k φ) (E.Sen.map_comp f G.hom.toHom)).symm
  exact Iff.of_eq (congrArg (E.Ent G.right.T.sig G.right.T.ax) h)

/-- Meseguer's `E†` (Proposition 9, `thm:inst-dagger`): the institution on `E` whose models over
`Σ` are the theory morphisms `G : (Σ, ∅) → (Σ', Γ')`, with reducts by precomposition and
`G ⊨_Σ φ` iff `Γ' ⊢_Σ' G(φ)`. -/
def dagger : Institution Sign where
  Sen := E.Sen
  Mod := (Th.ofSign E).op ⋙ Under.mapFunctor (Th E)
  sat _ G φ := E.daggerSat G φ
  satisfaction f M' φ := E.daggerSat_map f M' φ

/-- The model `1 : (Σ, ∅) → (Σ, Γ)` of `E†`. -/
def daggerModel (S : Sign) (Γ : Set (E.Sen.obj S)) : E.DaggerMod S :=
  @Under.mk (Th E) _ ((Th.ofSign E).obj S) (Th.mk ⟨S, Γ⟩)
    (Theory.ThHom.mk (𝟙 S) fun _ hφ ↦ hφ.elim)

/-- In the model `1 : (Σ, ∅) → (Σ, Γ)`, satisfaction is entailment from `Γ`. -/
theorem daggerModel_sat (S : Sign) (Γ : Set (E.Sen.obj S)) (φ : E.Sen.obj S) :
    E.daggerSat (E.daggerModel S Γ) φ ↔ E.Ent S Γ φ := by
  show E.Ent S Γ (E.Sen.map (𝟙 S) φ) ↔ E.Ent S Γ φ
  rw [Functor.map_id, types_id_apply]

/-- Proposition `thm:inst-dagger`: `E†` is a complete logic, `Γ ⊢_Σ φ` iff `Γ ⊨_Σ φ`. Soundness
is `⊢`-translation and transitivity; completeness is the model `1 : (Σ, ∅) → (Σ, Γ)`. -/
theorem dagger_semCons_iff (S : Sign) (Γ : Set (E.Sen.obj S)) (φ : E.Sen.obj S) :
    E.dagger.SemCons S Γ φ ↔ E.Ent S Γ φ := by
  constructor
  · intro h
    exact (E.daggerModel_sat S Γ φ).mp
      (h (E.daggerModel S Γ) fun ψ hψ ↦ (E.daggerModel_sat S Γ ψ).mpr
        (E.mono _ (E.refl _ ψ) (Set.singleton_subset_iff.mpr hψ)))
  · intro h (G : E.DaggerMod S) hG
    show E.Ent G.right.T.sig G.right.T.ax (E.Sen.map G.hom.toHom φ)
    refine E.trans _ (Δ := E.Sen.map G.hom.toHom '' Γ) ?_ ?_
    · rintro _ ⟨ψ, hψ, rfl⟩
      exact hG ψ hψ
    · exact E.mono _ (E.translation G.hom.toHom h) Set.subset_union_right

/-- `th(G) = Sen(G)⁻¹(Γ'•)`, the sentences a model of `E†` satisfies
(Proposition `thm:inst-dagger-G`). -/
def daggerTh {S : Sign} (G : E.DaggerMod S) : Set (E.Sen.obj S) :=
  E.Sen.map G.hom.toHom ⁻¹' E.clo _ G.right.T.ax

/-- Proposition `thm:inst-dagger-G`: `G ⊨ φ` iff `φ ∈ th(G)`. -/
theorem daggerSat_iff_mem_daggerTh {S : Sign} (G : E.DaggerMod S) (φ : E.Sen.obj S) :
    E.daggerSat G φ ↔ φ ∈ E.daggerTh G :=
  Iff.rfl

/-- Proposition `thm:inst-dagger-G`: `th(G)` is closed. -/
theorem clo_daggerTh {S : Sign} (G : E.DaggerMod S) :
    E.clo S (E.daggerTh G) = E.daggerTh G := by
  refine Set.Subset.antisymm (fun φ hφ ↦ ?_) (E.subset_clo _ _)
  have h1 : E.Ent S (E.daggerTh G) φ := hφ
  show E.Ent _ _ (E.Sen.map G.hom.toHom φ)
  refine E.trans _ (Δ := E.Sen.map G.hom.toHom '' E.daggerTh G) ?_ ?_
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact hψ
  · exact E.mono _ (E.translation G.hom.toHom h1) Set.subset_union_right

/-- Proposition `thm:inst-dagger-G`: `th(1 : (Σ, ∅) → (Σ, m)) = m` for closed `m`. -/
theorem daggerTh_daggerModel {S : Sign} {m : Set (E.Sen.obj S)} (hm : E.clo S m = m) :
    E.daggerTh (E.daggerModel S m) = m := by
  show E.Sen.map (𝟙 S) ⁻¹' E.clo S m = m
  rw [Functor.map_id, types_id, Set.preimage_id, hm]

end EntailmentSystem

end Eigenius
