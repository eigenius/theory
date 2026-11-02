module

public import Mathlib.Order.Closure
public import EigeniusTheory.Institutions.Entailment
public import EigeniusTheory.Institutions.Theories

/-!
# π-institutions

Chapter 4, Section 4.2 (`def:inst-pi-institution`, `def:inst-pi-comorphism`), after Fiadeiro and
Sernadas (1988), in the form of Bittencourt Rios et al. (2022, Definitions 1.5 and 1.6(b)).

A π-institution is institution theory without models: a sentence functor and, per signature, a
closure operator on sets of sentences, such that translation along a signature morphism carries
the closure of `Γ` into the closure of the translation of `Γ` (structurality). A comorphism is a
signature functor with a natural sentence translation that preserves consequence.

The constructions `PiInstitution.ofEntailment` and `PiInstitution.ofEntailmentTh` are Definition
`def:inst-pi-of-ent` (a) and (b), and Lemma `thm:inst-pi-of-ent` is the proof that both are
π-institutions together with the comorphism `⟨F, 1⟩` between them.
-/

@[expose] public section

namespace Eigenius

open CategoryTheory

universe u v w u' v'

/-- A π-institution over the signature category `Sign` (`def:inst-pi-institution`). -/
structure PiInstitution (Sign : Type u) [Category.{v} Sign] where
  /-- The sentence functor. -/
  Sen : Sign ⥤ Type w
  /-- The consequence closure operator over each signature. -/
  C : ∀ S : Sign, ClosureOperator (Set (Sen.obj S))
  /-- Structurality: `Sen(f)(C_S(Γ)) ⊆ C_{S'}(Sen(f)(Γ))`. -/
  structural : ∀ {S S' : Sign} (f : S ⟶ S') (Γ : Set (Sen.obj S)),
    Sen.map f '' C S Γ ⊆ C S' (Sen.map f '' Γ)

namespace PiInstitution

variable {Sign : Type u} [Category.{v} Sign] {Sign' : Type u'} [Category.{v'} Sign']

/-- A π-institution comorphism `⟨Φ, α⟩ : J → J'` (`def:inst-pi-comorphism`): consequence is
preserved, `φ ∈ C_S(Γ)` implies `α_S(φ) ∈ C'_{ΦS}(α_S(Γ))`. -/
structure Comorphism (J : PiInstitution Sign) (J' : PiInstitution Sign') where
  /-- The signature translation. -/
  Φ : Sign ⥤ Sign'
  /-- The sentence translation, natural in the signature. -/
  α : J.Sen ⟶ Φ ⋙ J'.Sen
  /-- Preservation of consequence. -/
  preserves : ∀ (S : Sign) (Γ : Set (J.Sen.obj S)) (φ : J.Sen.obj S),
    φ ∈ J.C S Γ → α.app S φ ∈ J'.C (Φ.obj S) (α.app S '' Γ)

/-- The entailment relation of a π-institution: `Γ ⊢_S φ` iff `φ ∈ C_S(Γ)`
(Bittencourt Rios et al. 2022, Remark 1.7). -/
def Ent (J : PiInstitution Sign) (S : Sign) (Γ : Set (J.Sen.obj S)) (φ : J.Sen.obj S) : Prop :=
  φ ∈ J.C S Γ

/-! ### The signature-level π-institution of an entailment system -/

/-- The π-institution of an entailment system (`def:inst-pi-of-ent` (a)): `C_S(Γ)` is the set of
sentences `Γ` entails. Lemma `thm:inst-pi-of-ent` is the proof that this is a π-institution. -/
abbrev ofEntailment (E : EntailmentSystem Sign) : PiInstitution Sign where
  Sen := E.Sen
  C S := ClosureOperator.mk' (E.clo S) (EntailmentSystem.clo_mono S)
    (EntailmentSystem.subset_clo S) (EntailmentSystem.clo_clo_subset S)
  structural f Γ := EntailmentSystem.image_clo_subset f Γ

@[simp]
theorem ofEntailment_C (E : EntailmentSystem Sign) (S : Sign) (Γ : Set (E.Sen.obj S)) :
    (ofEntailment E).C S Γ = E.clo S Γ :=
  rfl

/-- Entailment in the π-institution of `E` is entailment in `E`. -/
theorem ofEntailment_ent (E : EntailmentSystem Sign) (S : Sign) (Γ : Set (E.Sen.obj S))
    (φ : E.Sen.obj S) : (ofEntailment E).Ent S Γ φ ↔ E.Ent S Γ φ :=
  Iff.rfl

/-! ### The theory-level π-institution of an entailment system -/

/-- The theory-level π-institution of `E` (`def:inst-pi-of-ent` (b)): the signatures are the
theories of `E` with axiom-preserving morphisms, and `C_{(Σ,Γ)}(Δ)` is the closure of `Γ ∪ Δ`.
That this is a π-institution is Lemma `thm:inst-pi-of-ent`. -/
abbrev ofEntailmentTh (E : EntailmentSystem Sign) : PiInstitution (Theory E.Sen) where
  Sen := Theory.sentences E.Sen
  C T := ClosureOperator.mk' (fun Δ ↦ E.clo T.sig (T.ax ∪ Δ))
    (by
      intro Δ Δ' h
      exact E.clo_mono _ (Set.union_subset_union_right _ h))
    (fun Δ ↦ Set.subset_union_right.trans (E.subset_clo _ _))
    (by
      intro Δ
      have h1 : T.ax ∪ E.clo T.sig (T.ax ∪ Δ) ⊆ E.clo T.sig (T.ax ∪ Δ) :=
        Set.union_subset (Set.subset_union_left.trans (E.subset_clo _ _)) subset_rfl
      exact (E.clo_mono _ h1).trans (E.clo_clo_subset _ _))
  structural H Δ := by
    refine (E.image_clo_subset H.toHom _).trans (E.clo_mono _ ?_)
    rw [Set.image_union]
    exact Set.union_subset_union_left _ H.ax_subset

@[simp]
theorem ofEntailmentTh_C (E : EntailmentSystem Sign) (T : Theory E.Sen)
    (Δ : Set (E.Sen.obj T.sig)) : (ofEntailmentTh E).C T Δ = E.clo T.sig (T.ax ∪ Δ) :=
  rfl

/-- Over an axiom-free theory, the theory-level closure is the signature-level closure
(Lemma `thm:inst-pi-of-ent`, last claim). -/
theorem ofEntailmentTh_C_ofSign (E : EntailmentSystem Sign) (S : Sign) (Γ : Set (E.Sen.obj S)) :
    (ofEntailmentTh E).C (Theory.ofSign.obj S) Γ = (ofEntailment E).C S Γ := by
  show E.clo S (∅ ∪ Γ) = E.clo S Γ
  rw [Set.empty_union]

/-- The comorphism `⟨F, 1⟩ : J(E) → J^th(E)` of Lemma `thm:inst-pi-of-ent`, with `F Σ = (Σ, ∅)`. -/
def ofEntailmentToTh (E : EntailmentSystem Sign) :
    (ofEntailment E).Comorphism (ofEntailmentTh E) where
  Φ := Theory.ofSign
  α := { app := fun _ ↦ ↾(fun φ ↦ φ), naturality := fun _ _ _ ↦ rfl }
  preserves S _ _ h := E.mono S h fun x hx ↦ Or.inr ⟨x, hx, rfl⟩

end PiInstitution

end Eigenius
