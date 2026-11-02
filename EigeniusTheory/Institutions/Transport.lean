module

public import EigeniusTheory.Institutions.ProofCalculus

/-!
# Witness transport and the collapse of the witness level

Chapter 4, Sections 4.3 and 4.4 (`thm:inst-invariant`, `thm:inst-adopt`, `thm:inst-collapse`),
after Meseguer (1989, Section 4.1 and Proposition 34).

A functor `Ψ : Sign → Th₀'` with a natural sentence translation `α` extends to theories by
`Ψ(Σ, Γ) = (sign'(ΨΣ), Γ_{ΨΣ} ∪ α_Σ(Γ))`, an α-simple functor, α-plain when `Ψ` factors through
`Σ' ↦ (Σ', ∅)`. A natural witness transport `γ` satisfying the transport invariant
`π'(γ(p)) = α(π(p))` makes `(Ψ, α, γ)` a map of proof calculi: preservation of entailment is a
consequence of the invariant, since every theorem has a proof whose transport proves the
translated theorem. Meseguer's `E^♮` is the proof calculus with exactly one proof per theorem,
and the unit `(1, 1, π) : P → ent(P)^♮` of the adjunction `ent ⊣ ( )^♮` has bijective components
exactly when each `π_T` is injective, which is the abstract content of the collapse of the
witness level.
-/

@[expose] public section

namespace Eigenius

open CategoryTheory

universe u v w u' v'

variable {Sign : Type u} [Category.{v} Sign] {Sign' : Type u'} [Category.{v'} Sign']

namespace EntailmentMap

variable {E : EntailmentSystem Sign} {E' : EntailmentSystem Sign'}

/-- The α-extension to theories of a functor `Ψ : Sign → Th₀'` with a sentence translation `α`
natural on signatures (`def:inst-ent-map`, after Meseguer §4.1):
`Ψ(Σ, Γ) = (sign'(ΨΣ), Γ_{ΨΣ} ∪ α_Σ(Γ))`, an α-simple functor. -/
def alphaExtension (Ψ : Sign ⥤ Theory E'.Sen)
    (α : ∀ S : Sign, E.Sen.obj S → E'.Sen.obj (Ψ.obj S).sig)
    (hα : ∀ {S S' : Sign} (f : S ⟶ S') (φ : E.Sen.obj S),
      α S' (E.Sen.map f φ) = E'.Sen.map (Ψ.map f).toHom (α S φ)) :
    Theory E.Sen ⥤ Theory E'.Sen where
  obj T := ⟨(Ψ.obj T.sig).sig, (Ψ.obj T.sig).ax ∪ α T.sig '' T.ax⟩
  map {T T'} f := ⟨(Ψ.map f.toHom).toHom, by
    rw [Set.image_union]
    refine Set.union_subset_union (Ψ.map f.toHom).ax_subset ?_
    rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    exact ⟨E.Sen.map f.toHom φ, f.ax_subset ⟨φ, hφ, rfl⟩, hα f.toHom φ⟩⟩
  map_id _ := Theory.Hom.ext (by simp)
  map_comp _ _ := Theory.Hom.ext (by simp)

/-- The axioms of the α-plain extension, `Ψ = Ψ◇ ⋙ (Σ' ↦ (Σ', ∅))`, are the translated axioms:
`Φ(Σ, Γ) = (Ψ◇Σ, α_Σ(Γ))` (Proposition `thm:inst-adopt`). -/
theorem alphaExtension_plain_ax (Ψ : Sign ⥤ Sign')
    (α : ∀ S : Sign, E.Sen.obj S → E'.Sen.obj (Ψ.obj S))
    (hα : ∀ {S S' : Sign} (f : S ⟶ S') (φ : E.Sen.obj S),
      α S' (E.Sen.map f φ) = E'.Sen.map (Ψ.map f) (α S φ)) (T : Theory E.Sen) :
    ((alphaExtension (Ψ ⋙ Theory.ofSign) α hα).obj T).ax = α T.sig '' T.ax :=
  Set.empty_union _

/-- The map of entailment systems of an α-simple functor (`def:inst-ent-map`): α-sensibility
holds by construction, and the preservation condition is the hypothesis. -/
def ofSimple (Ψ : Sign ⥤ Theory E'.Sen)
    (α : ∀ S : Sign, E.Sen.obj S → E'.Sen.obj (Ψ.obj S).sig)
    (hα : ∀ {S S' : Sign} (f : S ⟶ S') (φ : E.Sen.obj S),
      α S' (E.Sen.map f φ) = E'.Sen.map (Ψ.map f).toHom (α S φ))
    (hpres : ∀ (S : Sign) (Γ : Set (E.Sen.obj S)) (φ : E.Sen.obj S), E.Ent S Γ φ →
      E'.Ent (Ψ.obj S).sig ((Ψ.obj S).ax ∪ α S '' Γ) (α S φ)) :
    EntailmentMap E E' where
  sig := Ψ ⋙ Theory.sign
  ax T := (Ψ.obj T.sig).ax ∪ α T.sig '' T.ax
  ax_map f := ((alphaExtension Ψ α hα).map f).ax_subset
  α := α
  α_natural f φ := hα f φ
  sensible T := by
    show E'.clo _ ((Ψ.obj T.sig).ax ∪ α T.sig '' T.ax) =
      E'.clo _ ((Ψ.obj T.sig).ax ∪ α T.sig '' ∅ ∪ α T.sig '' T.ax)
    rw [Set.image_empty, Set.union_empty]
  preserves S Γ φ h := by
    show E'.Ent _ ((Ψ.obj S).ax ∪ α S '' ∅ ∪ α S '' Γ) (α S φ)
    rw [Set.image_empty, Set.union_empty]
    exact hpres S Γ φ h

/-- The theory functor of `ofSimple` is the α-extension. -/
theorem ofSimple_theoryFunctor (Ψ : Sign ⥤ Theory E'.Sen)
    (α : ∀ S : Sign, E.Sen.obj S → E'.Sen.obj (Ψ.obj S).sig) (hα) (hpres) :
    (ofSimple Ψ α hα hpres).theoryFunctor = alphaExtension Ψ α hα :=
  rfl

end EntailmentMap

namespace ProofCalculusMap

variable {P : ProofCalculus Sign} {P' : ProofCalculus Sign'}

/-- Lemma `thm:inst-invariant`: a functor `Ψ : Sign → Th₀'`, a natural sentence translation `α`,
and a natural witness transport `γ` into the proofs over the α-extension of `Ψ` that satisfies
the transport invariant `π'(γ(p)) = α(π(p))` form a map of proof calculi. Preservation of
entailment follows from the invariant: a theorem has a proof, whose transport proves the
translated theorem. -/
def ofTransport (Ψ : Sign ⥤ Theory P'.Sen)
    (α : ∀ S : Sign, P.Sen.obj S → P'.Sen.obj (Ψ.obj S).sig)
    (hα : ∀ {S S' : Sign} (f : S ⟶ S') (φ : P.Sen.obj S),
      α S' (P.Sen.map f φ) = P'.Sen.map (Ψ.map f).toHom (α S φ))
    (γ : P.proofs ⟶ (EntailmentMap.alphaExtension Ψ α hα ⋙ P'.proofs))
    (hγ : ∀ (T : Theory P.Sen) (p : P.proofs.obj T),
      P'.π.app _ (γ.app T p) = α T.sig (P.π.app T p)) :
    ProofCalculusMap P P' where
  ent := EntailmentMap.ofSimple Ψ α hα fun S Γ φ h ↦ by
    obtain ⟨p, hp⟩ := P.exists_proof ⟨S, Γ⟩ φ h
    have := P'.ent_π _ (γ.app ⟨S, Γ⟩ p)
    rw [hγ, hp] at this
    exact this
  γ := γ
  transport := hγ

/-- Proposition `thm:inst-adopt`: the α-plain case of Lemma `thm:inst-invariant`. The theory
functor is `(Σ, Γ) ↦ (Ψ◇Σ, α_Σ(Γ))`, with the translated axioms as the target axioms, and a
transport with the invariant gives a map of proof calculi. -/
def ofTransportPlain (Ψ : Sign ⥤ Sign')
    (α : ∀ S : Sign, P.Sen.obj S → P'.Sen.obj (Ψ.obj S))
    (hα : ∀ {S S' : Sign} (f : S ⟶ S') (φ : P.Sen.obj S),
      α S' (P.Sen.map f φ) = P'.Sen.map (Ψ.map f) (α S φ))
    (γ : P.proofs ⟶ (EntailmentMap.alphaExtension (Ψ ⋙ Theory.ofSign) α hα ⋙ P'.proofs))
    (hγ : ∀ (T : Theory P.Sen) (p : P.proofs.obj T),
      P'.π.app _ (γ.app T p) = α T.sig (P.π.app T p)) :
    ProofCalculusMap P P' :=
  ofTransport (Ψ ⋙ Theory.ofSign) α hα γ hγ

/-- The translated theories of an adopting map have the translated axioms. -/
theorem ofTransportPlain_ax (Ψ : Sign ⥤ Sign')
    (α : ∀ S : Sign, P.Sen.obj S → P'.Sen.obj (Ψ.obj S))
    (hα : ∀ {S S' : Sign} (f : S ⟶ S') (φ : P.Sen.obj S),
      α S' (P.Sen.map f φ) = P'.Sen.map (Ψ.map f) (α S φ))
    (γ : P.proofs ⟶ (EntailmentMap.alphaExtension (Ψ ⋙ Theory.ofSign) α hα ⋙ P'.proofs))
    (hγ : ∀ (T : Theory P.Sen) (p : P.proofs.obj T),
      P'.π.app _ (γ.app T p) = α T.sig (P.π.app T p)) (T : Theory P.Sen) :
    (ofTransportPlain Ψ α hα γ hγ).ent.ax T = α T.sig '' T.ax :=
  Set.empty_union _

end ProofCalculusMap

/-! ### Meseguer's `E^♮` and the unit of `ent ⊣ ( )^♮` -/

namespace EntailmentSystem

variable (E : EntailmentSystem Sign)

/-- The theorems of a theory, `thm(T) = Γ•`, as a functor `Th₀ → Set`: an axiom-preserving
morphism carries theorems to theorems by `⊢`-translation and monotonicity. -/
def thm : Theory E.Sen ⥤ Type w where
  obj T := {φ : E.Sen.obj T.sig // E.Ent T.sig T.ax φ}
  map f := ↾fun φ ↦ ⟨E.Sen.map f.toHom φ.1, E.mono _ (E.translation f.toHom φ.2) f.ax_subset⟩
  map_id T := ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext (by simp)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext (by simp)

/-- Meseguer's `E^♮` (Proposition 34): the proof calculus on `E` with exactly one proof per
theorem, `proofs = thm` and `π` the inclusion. -/
def natural : ProofCalculus Sign where
  toEntailmentSystem := E
  Struct := Type w
  P := E.thm
  Pr := 𝟭 (Type w)
  π := { app := fun _ ↦ ↾fun φ ↦ φ.1, naturality := fun _ _ _ ↦ rfl }
  range_π T := by
    ext φ
    constructor
    · rintro ⟨ψ, rfl⟩
      exact ψ.2
    · intro h
      exact ⟨⟨φ, h⟩, rfl⟩

/-- `π` is injective in `E^♮`. -/
theorem natural_π_injective (T : Theory E.Sen) : Function.Injective (E.natural.π.app T) :=
  fun _ _ h ↦ Subtype.ext h

end EntailmentSystem

namespace EntailmentMap

/-- The identity map of entailment systems. -/
def id (E : EntailmentSystem Sign) : EntailmentMap E E where
  sig := 𝟭 Sign
  ax T := T.ax
  ax_map f := f.ax_subset
  α _ φ := φ
  α_natural _ _ := rfl
  sensible T := by
    show E.clo _ T.ax = E.clo _ (∅ ∪ (fun φ ↦ φ) '' T.ax)
    rw [Set.image_id', Set.empty_union]
  preserves S Γ φ h := by
    show E.Ent S (∅ ∪ (fun φ ↦ φ) '' Γ) φ
    rwa [Set.image_id', Set.empty_union]

end EntailmentMap

namespace ProofCalculus

variable (P : ProofCalculus Sign)

/-- The unit `(1, 1, π) : P → ent(P)^♮` of Meseguer's adjunction `ent ⊣ ( )^♮` (Proposition 34)
at a proof calculus: each proof is sent to the theorem it proves. -/
def unit : ProofCalculusMap P P.toEntailmentSystem.natural where
  ent := EntailmentMap.id P.toEntailmentSystem
  γ :=
    { app := fun T ↦ ↾fun p ↦ ⟨P.π.app T p, P.ent_π T p⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        Subtype.ext (NatTrans.naturality_apply P.π f p) }
  transport _ _ := rfl

/-- Proposition `thm:inst-collapse`, the abstract part: when each `π_T` is injective, the unit
has bijective components, each `proofs(T)` in bijection with the theorems of `T`, which is the
isomorphism `P ≅ ent(P)^♮` componentwise. -/
theorem unit_γ_bijective (h : ∀ T : Theory P.Sen, Function.Injective (P.π.app T))
    (T : Theory P.Sen) : Function.Bijective (P.unit.γ.app T) := by
  refine ⟨fun p q hpq ↦ h T (congrArg Subtype.val hpq), fun φ ↦ ?_⟩
  obtain ⟨p, hp⟩ := P.exists_proof T φ.1 φ.2
  exact ⟨p, Subtype.ext hp⟩

end ProofCalculus

end Eigenius
