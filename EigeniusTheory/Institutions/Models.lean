module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import EigeniusTheory.Institutions.Basic
public import EigeniusTheory.Institutions.PiInstitution
public import EigeniusTheory.Institutions.Transport

/-!
# The model level

Chapter 4, Section 4.5 (`def:inst-G`, `thm:inst-G-models`, `thm:inst-satisfaction`,
`thm:inst-completeness`, `thm:inst-every-comorphism`), after Mariano and Pinto (2017).

The functor `G` turns a π-institution into an institution whose models over a signature are the
closed sets of sentences, as a codiscrete category, with reducts by preimage and satisfaction by
membership. The satisfaction condition then holds by construction, and semantic consequence in
`G J` is the closure `C`. A π-institution comorphism `⟨Φ, α⟩` becomes the institution comorphism
`⟨Φ, α, α⁻¹⟩`. A map of proof calculi gives one by forgetting witnesses
(`ProofCalculusMap.toInstitution`), at the signature level when it is α-plain
(`ProofCalculusMap.toInstitutionSig`, the maps of `thm:inst-adopt` among them); the models of
`G J^th(E)` over a theory are the closed theories over its signature that contain its axioms
(`PiInstitution.ofEntailmentTh_closed_iff`).
-/

@[expose] public section

namespace Eigenius

open CategoryTheory Opposite

universe u v w u' v'

namespace PiInstitution

variable {Sign : Type u} [Category.{v} Sign] (J : PiInstitution Sign)

/-- A closed set of `S`-sentences, a fixed point of `C_S`: the models of `G J` over `S`
(`def:inst-G`). -/
def Closed (S : Sign) : Type w :=
  {m : Set (J.Sen.obj S) // J.C S m = m}

variable {J}

/-- The preimage of a closed set under a consequence-preserving map is closed
(Proposition `thm:inst-G-models`). Structurality and the comorphism condition are the two
instances. -/
theorem closed_preimage {Sign' : Type u'} [Category.{v'} Sign'] {J' : PiInstitution Sign'}
    {S : Sign} {S' : Sign'} (t : J.Sen.obj S → J'.Sen.obj S')
    (ht : ∀ (Γ : Set (J.Sen.obj S)) (φ : J.Sen.obj S), φ ∈ J.C S Γ → t φ ∈ J'.C S' (t '' Γ))
    {m : Set (J'.Sen.obj S')} (hm : J'.C S' m = m) : J.C S (t ⁻¹' m) = t ⁻¹' m := by
  refine le_antisymm ?_ ((J.C S).le_closure _)
  intro φ hφ
  have h1 : t φ ∈ J'.C S' (t '' (t ⁻¹' m)) := ht _ φ hφ
  have h2 : J'.C S' (t '' (t ⁻¹' m)) ⊆ m := by
    intro x hx
    have := (J'.C S').monotone (Set.image_preimage_subset t m) hx
    rwa [hm] at this
  exact h2 h1

/-- The reduct of a closed set along a signature morphism, `Mod(f) = Sen(f)⁻¹` (`def:inst-G`). -/
def reduct {S S' : Sign} (f : S ⟶ S') (m : J.Closed S') : J.Closed S :=
  ⟨J.Sen.map f ⁻¹' m.1, closed_preimage _ (fun Γ φ hφ ↦ J.structural f Γ ⟨φ, hφ, rfl⟩) m.2⟩

variable (J) in
/-- The model functor of `G J` (`def:inst-G`): over each signature the closed sets as a codiscrete
category, with reducts by preimage. -/
def modelFunctor : Signᵒᵖ ⥤ Cat.{0, w} where
  obj X := Cat.of (Codiscrete (J.Closed X.unop))
  map h := (Codiscrete.functorOfFun (reduct h.unop)).toCatHom
  map_id X := Cat.Hom.ext (Functor.ext
    (fun m ↦ Codiscrete.ext (Subtype.ext (by
      show J.Sen.map (𝟙 X).unop ⁻¹' m.as.1 = m.as.1
      simp [types_id])))
    (fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _))
  map_comp f g := Cat.Hom.ext (Functor.ext
    (fun m ↦ Codiscrete.ext (Subtype.ext (by
      show J.Sen.map (f ≫ g).unop ⁻¹' m.as.1 =
        J.Sen.map g.unop ⁻¹' (J.Sen.map f.unop ⁻¹' m.as.1)
      simp [types_comp, Set.preimage_comp])))
    (fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _))

variable (J) in
/-- The institution `G J` of a π-institution (`def:inst-G`): models are closed sets, satisfaction
is membership, and the satisfaction condition holds by construction
(Proposition `thm:inst-satisfaction`). -/
def toInstitution : Institution Sign where
  Sen := J.Sen
  Mod := J.modelFunctor
  sat _ m φ := φ ∈ m.as.1
  satisfaction _ _ _ := Iff.rfl

/-- Proposition `thm:inst-completeness`: in `G J`, semantic consequence is the closure `C`. -/
theorem semCons_iff (S : Sign) (Γ : Set (J.Sen.obj S)) (φ : J.Sen.obj S) :
    J.toInstitution.SemCons S Γ φ ↔ φ ∈ J.C S Γ := by
  constructor
  · intro h
    exact h ⟨⟨J.C S Γ, (J.C S).idempotent Γ⟩⟩ fun ψ hψ ↦ (J.C S).le_closure Γ hψ
  · intro h m hm
    have h1 : J.C S Γ ⊆ m.as.1 := by
      have := (J.C S).monotone (show Γ ⊆ m.as.1 from hm)
      rwa [m.as.2] at this
    exact h1 h

/-- Proposition `thm:inst-completeness`, second half: for an entailment system `E`, entailment and
semantic consequence in `G J(E)` coincide, so `E` with these models is a complete logic
(`def:inst-logic`). -/
theorem ofEntailment_semCons_iff (E : EntailmentSystem Sign) (S : Sign) (Γ : Set (E.Sen.obj S))
    (φ : E.Sen.obj S) : (ofEntailment E).toInstitution.SemCons S Γ φ ↔ E.Ent S Γ φ := by
  rw [semCons_iff]
  rfl

/-- `G⟨Φ, α⟩ = ⟨Φ, α, α⁻¹⟩` (`def:inst-G`): the model component is the preimage under `α`, which
is closed and natural by Proposition `thm:inst-G-models`, and the compatibility condition is
Proposition `thm:inst-satisfaction`. -/
def Comorphism.toInstitution {Sign' : Type u'} [Category.{v'} Sign'] {J' : PiInstitution Sign'}
    (c : J.Comorphism J') : J.toInstitution.Comorphism J'.toInstitution where
  Φ := c.Φ
  α := c.α
  β :=
    { app := fun X ↦ (Codiscrete.functorOfFun fun m' ↦
        (⟨c.α.app X.unop ⁻¹' m'.1,
          closed_preimage _ (c.preserves X.unop) m'.2⟩ : J.Closed X.unop)).toCatHom
      naturality := fun X Y h ↦ Cat.Hom.ext (Functor.ext
        (fun m' ↦ Codiscrete.ext (Subtype.ext (by
          ext x
          show J'.Sen.map (c.Φ.map h.unop) (c.α.app Y.unop x) ∈ m'.as.1 ↔
            c.α.app X.unop (J.Sen.map h.unop x) ∈ m'.as.1
          rw [NatTrans.naturality_apply]
          rfl)))
        (fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _)) }
  compat _ _ _ := Iff.rfl

/-- Corollary `thm:inst-every-comorphism`, last claim: the models of `G J^th(E)` over a theory
`(Σ, Γ)` are the closed theories over `Σ` that contain `Γ`. -/
theorem ofEntailmentTh_closed_iff (E : EntailmentSystem Sign) (T : Theory E.Sen)
    (m : Set (E.Sen.obj T.sig)) : (ofEntailmentTh E).C T m = m ↔ E.clo T.sig m = m ∧ T.ax ⊆ m := by
  rw [ofEntailmentTh_C]
  constructor
  · intro h
    have hax : T.ax ⊆ m := h ▸ Set.subset_union_left.trans (E.subset_clo _ _)
    exact ⟨le_antisymm ((E.clo_mono _ Set.subset_union_right).trans h.le) (E.subset_clo _ _), hax⟩
  · rintro ⟨h, hax⟩
    rwa [Set.union_eq_self_of_subset_left hax]

end PiInstitution

namespace ProofCalculusMap

variable {Sign : Type u} [Category.{v} Sign] {Sign' : Type u'} [Category.{v'} Sign']
  {P : ProofCalculus.{u, v, w} Sign}
  {P' : ProofCalculus.{u', v', w} Sign'} (m : ProofCalculusMap P P')

/-- Corollary `thm:inst-every-comorphism`: a map of proof calculi gives, by forgetting witnesses
(Theorem `thm:inst-forgetting`) and `G`, the institution comorphism
`⟨Φ, α, α⁻¹⟩ : G J^th(E) → G J^th(E')`, whose compatibility is the satisfaction condition. -/
def toInstitution :
    (PiInstitution.ofEntailmentTh P.toEntailmentSystem).toInstitution.Comorphism
      (PiInstitution.ofEntailmentTh P'.toEntailmentSystem).toInstitution :=
  m.forget.toInstitution

/-- Corollary `thm:inst-every-comorphism`, the α-plain case: when the map adds no axioms over an
axiom-free theory, `⟨Φ◇, α, α⁻¹⟩ : G J(E) → G J(E')` (Corollary `thm:inst-forgetting-sig`). -/
def toInstitutionSig (hplain : ∀ S : Sign, m.ent.ax ⟨S, ∅⟩ = ∅) :
    (PiInstitution.ofEntailment P.toEntailmentSystem).toInstitution.Comorphism
      (PiInstitution.ofEntailment P'.toEntailmentSystem).toInstitution :=
  (m.ent.comorphismSig fun S ↦ by rw [hplain S]; exact Set.empty_subset _).toInstitution

/-- The maps of Proposition `thm:inst-adopt` are α-plain: over an axiom-free theory they add no
axioms. -/
theorem ofTransportPlain_ax_empty (Ψ : Sign ⥤ Sign')
    (α : ∀ S : Sign, P.Sen.obj S → P'.Sen.obj (Ψ.obj S))
    (hα : ∀ {S S' : Sign} (f : S ⟶ S') (φ : P.Sen.obj S),
      α S' (P.Sen.map f φ) = P'.Sen.map (Ψ.map f) (α S φ))
    (γ : P.proofs ⟶ (EntailmentMap.alphaExtension (Ψ ⋙ Theory.ofSign) α hα ⋙ P'.proofs))
    (hγ : ∀ (T : Theory P.Sen) (p : P.proofs.obj T),
      P'.π.app _ (γ.app T p) = α T.sig (P.π.app T p)) (S : Sign) :
    (ofTransportPlain Ψ α hα γ hγ).ent.ax ⟨S, ∅⟩ = ∅ := by
  show ∅ ∪ α S '' ∅ = ∅
  rw [Set.image_empty, Set.union_empty]

end ProofCalculusMap

end Eigenius
