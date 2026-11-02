module

public import EigeniusTheory.Institutions.PiInstitution

/-!
# Maps of entailment systems and forgetting witnesses

Chapter 4, Sections 4.2 and 4.4 (`def:inst-ent-map`, `thm:inst-forgetting`,
`thm:inst-forgetting-sig`, `sec:inst-composition`), after Meseguer (1989, Definitions 21 and 23,
Lemmas 22 and 24).

A map of entailment systems translates theories to theories and sentences to sentences and
preserves entailment. It is given here in the normal form that Meseguer's Lemma 22 provides: the
theory translation acts on signatures through a functor `sig` and on axiom sets through `ax`, and
the sentence translation `α` is natural on signatures. Condition (1) of α-sensibility, that the
theory translation lies over a signature functor, therefore holds by construction, and condition
(2) is the field `sensible`. The sentence translation is stored pointwise with its naturality law;
`EntailmentMap.natTrans` packages it as the natural transformation `Sen ⇒ Sen' ∘ Φ◇` of the book.

Theorem `thm:inst-forgetting` is `EntailmentMap.comorphismTh`: the map is a π-institution
comorphism between the theory-level π-institutions, which is the functor `U` on morphisms. Its
corollary `thm:inst-forgetting-sig` is `EntailmentMap.comorphismSig`, and `EntailmentMap.comp` is
the composition of maps.
-/

@[expose] public section

namespace Eigenius

open CategoryTheory

universe u v w u' v' u'' v''

variable {Sign : Type u} [Category.{v} Sign] {Sign' : Type u'} [Category.{v'} Sign']

/-- A map of entailment systems `(Φ, α) : E → E'` (`def:inst-ent-map`) in Meseguer's normal
form: `Φ(Σ, Γ) = (sig Σ, ax (Σ, Γ))` and `α` natural on signatures. -/
structure EntailmentMap (E : EntailmentSystem Sign) (E' : EntailmentSystem Sign') where
  /-- The signature translation `Φ◇`. -/
  sig : Sign ⥤ Sign'
  /-- The axioms of the translated theory. -/
  ax : (T : Theory E.Sen) → Set (E'.Sen.obj (sig.obj T.sig))
  /-- Axiom-preserving morphisms are carried to axiom-preserving morphisms. -/
  ax_map : ∀ {T T' : Theory E.Sen} (f : T ⟶ T'),
    E'.Sen.map (sig.map f.toHom) '' ax T ⊆ ax T'
  /-- The sentence translation over each signature. -/
  α : ∀ S : Sign, E.Sen.obj S → E'.Sen.obj (sig.obj S)
  /-- Naturality of the sentence translation. -/
  α_natural : ∀ {S S' : Sign} (f : S ⟶ S') (φ : E.Sen.obj S),
    α S' (E.Sen.map f φ) = E'.Sen.map (sig.map f) (α S φ)
  /-- α-sensibility, condition (2): the translated theory has the theorems of the translated
  axioms over the translation of the empty theory. -/
  sensible : ∀ T : Theory E.Sen,
    E'.clo _ (ax T) = E'.clo _ (ax ⟨T.sig, ∅⟩ ∪ α T.sig '' T.ax)
  /-- Entailment is preserved. -/
  preserves : ∀ (S : Sign) (Γ : Set (E.Sen.obj S)) (φ : E.Sen.obj S), E.Ent S Γ φ →
    E'.Ent (sig.obj S) (ax ⟨S, ∅⟩ ∪ α S '' Γ) (α S φ)

namespace EntailmentMap

variable {E : EntailmentSystem Sign} {E' : EntailmentSystem Sign'} (m : EntailmentMap E E')

/-- The sentence translation as the natural transformation `α : Sen ⇒ Sen' ∘ Φ◇`. -/
def natTrans : E.Sen ⟶ m.sig ⋙ E'.Sen where
  app S := ↾(m.α S)
  naturality _ _ f := by
    ext φ
    exact m.α_natural f φ

/-- The action of the map on theories, `Φ : Th₀ → Th₀'`. -/
abbrev theoryFunctor : Theory E.Sen ⥤ Theory E'.Sen where
  obj T := ⟨m.sig.obj T.sig, m.ax T⟩
  map f := ⟨m.sig.map f.toHom, m.ax_map f⟩
  map_id _ := Theory.Hom.ext (m.sig.map_id _)
  map_comp _ _ := Theory.Hom.ext (m.sig.map_comp _ _)

/-- The sentence translation on theories, `α_T = α_Σ` (Meseguer, Lemma 22). -/
def theoryNatTrans : Theory.sentences E.Sen ⟶ (m.theoryFunctor ⋙ Theory.sentences E'.Sen) where
  app T := ↾(m.α T.sig)
  naturality _ _ f := by
    ext φ
    exact m.α_natural f.toHom φ

/-- Theorem `thm:inst-forgetting`: a map of entailment systems is a π-institution comorphism
`⟨Φ, α⟩ : J^th(E) → J^th(E')`. This is the functor `U` on morphisms; the witness component `γ` of
a map of proof calculi plays no part, so `U` factors through `ent`. -/
def comorphismTh : (PiInstitution.ofEntailmentTh E).Comorphism (PiInstitution.ofEntailmentTh E')
    where
  Φ := m.theoryFunctor
  α := m.theoryNatTrans
  preserves T Δ φ h := by
    have h1 : E'.Ent (m.sig.obj T.sig) (m.ax ⟨T.sig, ∅⟩ ∪ m.α T.sig '' (T.ax ∪ Δ))
        (m.α T.sig φ) :=
      m.preserves T.sig (T.ax ∪ Δ) φ h
    have h2 : m.ax ⟨T.sig, ∅⟩ ∪ m.α T.sig '' T.ax ⊆ E'.clo _ (m.ax T) := by
      rw [m.sensible T]
      exact E'.subset_clo _ _
    show E'.Ent _ (m.ax T ∪ m.α T.sig '' Δ) (m.α T.sig φ)
    refine E'.trans _ (Δ := m.ax ⟨T.sig, ∅⟩ ∪ m.α T.sig '' T.ax) ?_ ?_
    · intro ψ hψ
      exact E'.mono _ (h2 hψ) Set.subset_union_left
    · refine E'.mono _ h1 ?_
      rw [Set.image_union]
      intro x hx
      simp only [Set.mem_union] at hx ⊢
      tauto

/-- Corollary `thm:inst-forgetting-sig`: when the axioms the map adds at each signature are
theorems of the empty theory, in particular when the map is α-plain, `⟨Φ◇, α⟩ : J(E) → J(E')` is a
π-institution comorphism at the signature level. -/
def comorphismSig (h : ∀ S : Sign, m.ax ⟨S, ∅⟩ ⊆ E'.clo (m.sig.obj S) ∅) :
    (PiInstitution.ofEntailment E).Comorphism (PiInstitution.ofEntailment E') where
  Φ := m.sig
  α := m.natTrans
  preserves S Γ φ hφ := by
    have h1 := m.preserves S Γ φ hφ
    show E'.Ent _ (m.α S '' Γ) (m.α S φ)
    refine E'.trans _ (Δ := m.ax ⟨S, ∅⟩) ?_ ?_
    · intro ψ hψ
      exact E'.mono _ (h S hψ) (Set.empty_subset _)
    · exact E'.mono _ h1 (Set.union_comm _ _).subset

/-- The translation of a set of sentences by a map is determined, up to closure over the axioms
the map adds, by the closure of the set. -/
theorem clo_ax_union_image_congr (S : Sign) {A B : Set (E.Sen.obj S)}
    (h : E.clo S A = E.clo S B) :
    E'.clo _ (m.ax ⟨S, ∅⟩ ∪ m.α S '' A) = E'.clo _ (m.ax ⟨S, ∅⟩ ∪ m.α S '' B) := by
  have key : ∀ {A B : Set (E.Sen.obj S)}, E.clo S A = E.clo S B →
      E'.clo _ (m.ax ⟨S, ∅⟩ ∪ m.α S '' B) ⊆ E'.clo _ (m.ax ⟨S, ∅⟩ ∪ m.α S '' A) := by
    intro A B hAB
    have h1 : m.ax ⟨S, ∅⟩ ∪ m.α S '' B ⊆ E'.clo _ (m.ax ⟨S, ∅⟩ ∪ m.α S '' A) := by
      refine Set.union_subset (Set.subset_union_left.trans (E'.subset_clo _ _)) ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      have hψ' : ψ ∈ E.clo S A := by
        rw [hAB]
        exact E.subset_clo _ _ hψ
      exact m.preserves S A ψ hψ'
    exact (E'.clo_mono _ h1).trans (E'.clo_clo_subset _ _)
  exact Set.Subset.antisymm (key h.symm) (key h)

variable {Sign'' : Type u''} [Category.{v''} Sign''] {E'' : EntailmentSystem Sign''}

/-- Composition of maps of entailment systems, `(Φ₂Φ₁, α₂Φ₁ · α₁)` (Meseguer, after
Definition 23; Section `sec:inst-composition`). -/
def comp (m₂ : EntailmentMap E' E'') : EntailmentMap E E'' where
  sig := m.sig ⋙ m₂.sig
  ax T := m₂.ax (m.theoryFunctor.obj T)
  ax_map f := m₂.ax_map (m.theoryFunctor.map f)
  α S φ := m₂.α _ (m.α S φ)
  α_natural f φ := by
    simp only [m.α_natural, m₂.α_natural, Functor.comp_map]
  sensible T := by
    show E''.clo _ (m₂.ax (m.theoryFunctor.obj T)) =
      E''.clo _ (m₂.ax (m.theoryFunctor.obj ⟨T.sig, ∅⟩) ∪
        (m₂.α (m.sig.obj T.sig) ∘ m.α T.sig) '' T.ax)
    rw [m₂.sensible (m.theoryFunctor.obj T),
      E''.clo_union_congr_left _ (m₂.sensible (m.theoryFunctor.obj ⟨T.sig, ∅⟩)),
      m₂.clo_ax_union_image_congr _ (m.sensible T), Set.image_union, Set.image_comp,
      Set.union_assoc]
  preserves S Γ φ h := by
    have h1 := m₂.preserves _ _ _ (m.preserves S Γ φ h)
    have h2 : m₂.ax ⟨m.sig.obj S, ∅⟩ ∪ m₂.α _ '' m.ax ⟨S, ∅⟩ ⊆
        E''.clo _ (m₂.ax (m.theoryFunctor.obj ⟨S, ∅⟩)) := by
      rw [m₂.sensible (m.theoryFunctor.obj ⟨S, ∅⟩)]
      exact E''.subset_clo _ _
    show E''.Ent _ (m₂.ax (m.theoryFunctor.obj ⟨S, ∅⟩) ∪ (m₂.α (m.sig.obj S) ∘ m.α S) '' Γ)
      (m₂.α _ (m.α S φ))
    refine E''.trans _ (Δ := m₂.ax ⟨m.sig.obj S, ∅⟩ ∪ m₂.α _ '' m.ax ⟨S, ∅⟩) ?_ ?_
    · intro ψ hψ
      exact E''.mono _ (h2 hψ) Set.subset_union_left
    · refine E''.mono _ h1 ?_
      rw [Set.image_union, Set.image_comp]
      intro x hx
      simp only [Set.mem_union] at hx ⊢
      tauto

end EntailmentMap

end Eigenius
