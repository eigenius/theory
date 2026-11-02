module

public import EigeniusTheory.Institutions.KernelSign
public import EigeniusTheory.Institutions.ProofCalculus

/-!
# The kernel proof calculus along signature morphisms

Chapter 4, Section 4.3 (`def:inst-kernel-proofs`, `thm:inst-nat`, `thm:inst-kernel-pc`), over
`Sign_K` (`def:inst-kernel-sign`).

The witnesses of a theory are those of `Kernel`: an axiom context, a term, and the sentence the
term proves over the context. Along an axiom-preserving morphism with signature morphism `σ` the
axiom context and the sentence are translated by `Sen(σ)` and the term by `σ̂`; the translated
witness is typed by the translation lemma (`Derivable.mapC`), and the functor laws are those of
`σ̂` (`Term.mapC_const_id`, `Term.mapC_mapC`). Along an inclusion `σ̂` is the identity, so the
term is unchanged, as in `Kernel` (`KWitnessC.term_map_ofPrefix`). `π` takes a witness to its
sentence and is natural by construction; its image is the set of theorems. The kernel calculus
over `Sign_K` is therefore a proof calculus (`KCalcC`) whose entailment system is `KEntSystemC`.
-/

@[expose] public section

namespace Eigenius

open CategoryTheory Term

/-- `Sen(1) = 1`. -/
theorem KSen.mapC_id (E : KSigCat) (φ : KSen E) : KSen.mapC (𝟙 E) φ = φ :=
  Subtype.ext (Term.mapC_const_id φ.1)

/-- `Sen(σ ≫ σ') = Sen(σ') ∘ Sen(σ)`. -/
theorem KSen.mapC_comp {E E' E'' : KSigCat} (σ : E ⟶ E') (σ' : E' ⟶ E'') (φ : KSen E) :
    KSen.mapC (σ ≫ σ') φ = KSen.mapC σ' (KSen.mapC σ φ) :=
  Subtype.ext (Term.mapC_mapC σ'.map φ.1).symm

/-- A kernel witness in a theory over `Sign_K` (`def:inst-kernel-proofs`): a term with the
sentence it proves and the finite axiom context `Γ₀ ⊆ Γ` over which `Σ; ax Γ₀ ⊢ t : φ`. -/
@[ext]
structure KWitnessC (T : Theory KSenC) where
  /-- The axiom context `Γ₀ ⊆ Γ`. -/
  ctx : List (KSen T.sig)
  /-- The term. -/
  term : Term
  /-- The sentence proved. -/
  sen : KSen T.sig
  /-- `Γ₀ ⊆ Γ`. -/
  ctx_subset : ∀ χ ∈ ctx, χ ∈ T.ax
  /-- `Σ; ax Γ₀ ⊢ t : φ`. -/
  typed : KSign.HasType T.sig (axCtx ctx) term sen.1

namespace KWitnessC

/-- `P_K(H)` along an axiom-preserving morphism with signature morphism `σ`
(`def:inst-kernel-proofs`): the axiom context and the sentence by `Sen(σ)`, the term by `σ̂`. -/
def map {T T' : Theory KSenC} (H : T ⟶ T') (w : KWitnessC T) : KWitnessC T' where
  ctx := w.ctx.map (KSen.mapC H.toHom)
  term := w.term.mapC H.toHom.map
  sen := KSen.mapC H.toHom w.sen
  ctx_subset χ hχ := by
    obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp hχ
    exact H.ax_subset ⟨χ', w.ctx_subset χ' hχ', rfl⟩
  typed := by
    have h := Derivable.mapC H.toHom T'.sig.2.closedTypes w.typed
    simpa [Judgment.mapC, axCtx, List.map_map, Function.comp_def, KSen.mapC] using h

/-- `P_K(1) = 1`. -/
theorem map_id (T : Theory KSenC) (w : KWitnessC T) : KWitnessC.map (𝟙 T) w = w :=
  KWitnessC.ext ((List.map_congr_left fun φ _ ↦ KSen.mapC_id T.sig φ).trans (List.map_id _))
    (Term.mapC_const_id w.term) (KSen.mapC_id T.sig w.sen)

/-- `P_K(H ≫ H') = P_K(H') ∘ P_K(H)`. -/
theorem map_comp {T T' T'' : Theory KSenC} (H : T ⟶ T') (H' : T' ⟶ T'') (w : KWitnessC T) :
    KWitnessC.map (H ≫ H') w = KWitnessC.map H' (KWitnessC.map H w) := by
  refine KWitnessC.ext ?_ (Term.mapC_mapC H'.toHom.map w.term).symm
    (KSen.mapC_comp H.toHom H'.toHom w.sen)
  show w.ctx.map _ = (w.ctx.map _).map _
  rw [List.map_map]
  exact List.map_congr_left fun φ _ ↦ KSen.mapC_comp H.toHom H'.toHom φ

/-- Along an inclusion of environments the term of a witness is unchanged. -/
theorem term_map_ofPrefix {T T' : Theory KSenC} (H : T ⟶ T') (h : T.sig.1 <+: T'.sig.1)
    (hH : H.toHom = KSigMor.ofPrefix h) (w : KWitnessC T) : (KWitnessC.map H w).term = w.term := by
  show w.term.mapC H.toHom.map = w.term
  rw [hH]
  exact Term.mapC_const_id w.term

end KWitnessC

/-- `proofs_K = Pr ∘ P_K` on `Th₀` over `Sign_K` (`def:inst-kernel-proofs`, Lemma
`thm:inst-nat`). -/
abbrev KProofsC : Theory KSenC ⥤ Type where
  obj := KWitnessC
  map H := ↾(KWitnessC.map H)
  map_id T := ConcreteCategory.hom_ext _ _ (KWitnessC.map_id T)
  map_comp H H' := ConcreteCategory.hom_ext _ _ (KWitnessC.map_comp H H')

/-- `π_T(t, φ) = φ` (`def:inst-kernel-proofs`), natural by construction (Lemma `thm:inst-nat`). -/
def KPiC : KProofsC ⟶ Theory.sentences KSenC where
  app _ := ↾fun w ↦ w.sen
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- Theorem `thm:inst-kernel-pc`: the kernel over `Sign_K` is a proof calculus; the image of
`π_T` is the set of theorems of `T`. -/
def KCalcC : ProofCalculus KSigCat where
  toEntailmentSystem := KEntSystemC
  Struct := Type
  P := KProofsC
  Pr := 𝟭 Type
  π := KPiC
  range_π T := by
    ext φ
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.ctx, w.term, w.ctx_subset, w.typed⟩
    · intro h
      obtain ⟨L, t, hL, ht⟩ := (h : KEnt T.sig T.ax φ)
      exact ⟨⟨L, t, φ, hL, ht⟩, rfl⟩

/-- The entailment system of the kernel calculus over `Sign_K` is `KEntSystemC`. -/
theorem KCalcC_toEntailmentSystem : KCalcC.toEntailmentSystem = KEntSystemC :=
  rfl

/-- Theorem `thm:inst-kernel-pc`, compactness: an entailment over `Sign_K` uses finitely many
axioms. -/
theorem KCalcC.compact {E : KSigCat} {Γ : Set (KSen E)} {φ : KSen E} (h : KCalcC.Ent E Γ φ) :
    ∃ Γ₀ ⊆ Γ, Γ₀.Finite ∧ KCalcC.Ent E Γ₀ φ :=
  KEnt.compact h

end Eigenius
