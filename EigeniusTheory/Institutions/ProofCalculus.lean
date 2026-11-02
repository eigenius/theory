module

public import EigeniusTheory.Institutions.EntailmentMap

/-!
# Proof calculi and witness transport

Chapter 4, Sections 4.2 and 4.4 (`def:inst-proof-calculus`, `def:inst-pc-map`), after Meseguer
(1989, Definitions 12 and 33).

A proof calculus gives each theory a proof-theoretic structure whose proofs project, by `π`, onto
the theorems of the theory. This is the witness level: the proofs are the witnesses the system
stores. A map of proof calculi is a map of entailment systems with a witness transport `γ` whose
output proves the translated sentence, `π'(γ(p)) = α(π(p))`.

Forgetting witnesses, Theorem `thm:inst-forgetting`, sends a proof calculus to the theory-level
π-institution of its entailment system and a map to the comorphism `EntailmentMap.comorphismTh`
of its entailment map; the transport `γ` is discarded.
-/

@[expose] public section

namespace Eigenius

open CategoryTheory

universe u v w s t u' v'

/-- A proof calculus (`def:inst-proof-calculus`): an entailment system with, for each theory, a
proof-theoretic structure whose proofs project onto the theorems of the theory. -/
structure ProofCalculus (Sign : Type u) [Category.{v} Sign] extends EntailmentSystem.{u, v, w} Sign
    where
  /-- The category of proof-theoretic structures. -/
  Struct : Type s
  [instStruct : Category.{t} Struct]
  /-- The proof-theoretic structure of each theory. -/
  P : Theory Sen ⥤ Struct
  /-- The proofs of a structure. -/
  Pr : Struct ⥤ Type w
  /-- `π : proofs ⇒ Sen`: the sentence each proof proves. -/
  π : (P ⋙ Pr) ⟶ Theory.sentences Sen
  /-- The image of `π_T` is the set of theorems of `T`. -/
  range_π : ∀ T : Theory Sen, Set.range (π.app T) = {φ | Ent T.sig T.ax φ}

attribute [instance] ProofCalculus.instStruct

namespace ProofCalculus

variable {Sign : Type u} [Category.{v} Sign] (P : ProofCalculus Sign)

/-- The proofs of a theory, `proofs = Pr ∘ P`. -/
abbrev proofs : Theory P.Sen ⥤ Type w :=
  P.P ⋙ P.Pr

/-- Every proof proves a theorem of its theory. -/
theorem ent_π (T : Theory P.Sen) (p : P.proofs.obj T) : P.Ent T.sig T.ax (P.π.app T p) := by
  have h : P.π.app T p ∈ Set.range (P.π.app T) := ⟨p, rfl⟩
  rw [P.range_π] at h
  exact h

/-- Every theorem of a theory has a proof. -/
theorem exists_proof (T : Theory P.Sen) (φ : P.Sen.obj T.sig) (h : P.Ent T.sig T.ax φ) :
    ∃ p : P.proofs.obj T, P.π.app T p = φ := by
  have h' : φ ∈ Set.range (P.π.app T) := by
    rw [P.range_π]
    exact h
  exact h'

end ProofCalculus

variable {Sign : Type u} [Category.{v} Sign] {Sign' : Type u'} [Category.{v'} Sign']

/-- A map of proof calculi (`def:inst-pc-map`): a map of entailment systems with a witness
transport `γ` such that the transported witness proves the translated sentence. -/
structure ProofCalculusMap (P : ProofCalculus Sign) (P' : ProofCalculus Sign') where
  /-- The underlying map of entailment systems. -/
  ent : EntailmentMap P.toEntailmentSystem P'.toEntailmentSystem
  /-- The witness transport. -/
  γ : P.proofs ⟶ (ent.theoryFunctor ⋙ P'.proofs)
  /-- The transport invariant `π'Φ · γ = α · π`. -/
  transport : ∀ (T : Theory P.Sen) (p : P.proofs.obj T),
    P'.π.app (ent.theoryFunctor.obj T) (γ.app T p) = ent.α T.sig (P.π.app T p)

namespace ProofCalculusMap

variable {P : ProofCalculus Sign} {P' : ProofCalculus Sign'} (m : ProofCalculusMap P P')

/-- Forgetting witnesses (Theorem `thm:inst-forgetting`): the comorphism `⟨Φ, α⟩` of the
underlying entailment map, with `γ` discarded. -/
def forget : (PiInstitution.ofEntailmentTh P.toEntailmentSystem).Comorphism
    (PiInstitution.ofEntailmentTh P'.toEntailmentSystem) :=
  m.ent.comorphismTh

variable {Sign'' : Type u} [Category.{v} Sign''] {P'' : ProofCalculus Sign''}

/-- Composition of maps of proof calculi (Section `sec:inst-composition`): the entailment maps
compose, the transports paste, and the transport invariant holds end to end. -/
def comp (m₂ : ProofCalculusMap P' P'') : ProofCalculusMap P P'' where
  ent := m.ent.comp m₂.ent
  γ := m.γ ≫ Functor.whiskerLeft m.ent.theoryFunctor m₂.γ
  transport T p := by
    show P''.π.app _ (m₂.γ.app _ (m.γ.app T p)) = m₂.ent.α _ (m.ent.α _ (P.π.app T p))
    rw [m₂.transport, m.transport]

end ProofCalculusMap

/-- A map of proof calculi on a category `C` of theories over `ι : C ⥤ Th₀` (Propositions
`thm:inst-discharge` and `thm:inst-relativise`): a translation `Φ` of the theories of `C`, a
sentence translation natural on `C`, and a natural witness transport with the transport
invariant, preserving entailment in the theory-relative form of Meseguer's Lemma 24:
`Δ ⊢_T ψ` gives `α_T(Δ) ⊢'_{Φ T} α_T(ψ)`. A map of proof calculi is one on `Th₀` itself
(`ProofCalculusMap.toOn`). -/
structure ProofCalculusMapOn {P : ProofCalculus Sign} {C : Type s} [Category.{t} C]
    (ι : C ⥤ Theory P.Sen) (P' : ProofCalculus Sign') where
  /-- The translation of the theories of `C`. -/
  Φ : C ⥤ Theory P'.Sen
  /-- The sentence translation at each theory of `C`. -/
  α : ∀ c : C, P.Sen.obj (ι.obj c).sig → P'.Sen.obj (Φ.obj c).sig
  /-- Naturality of the sentence translation on `C`. -/
  α_natural : ∀ {c c' : C} (f : c ⟶ c') (φ : P.Sen.obj (ι.obj c).sig),
    α c' (P.Sen.map (ι.map f).toHom φ) = P'.Sen.map (Φ.map f).toHom (α c φ)
  /-- The witness transport. -/
  γ : ι ⋙ P.proofs ⟶ Φ ⋙ P'.proofs
  /-- The transport invariant `π' · γ = α · π`. -/
  transport : ∀ (c : C) (p : P.proofs.obj (ι.obj c)),
    P'.π.app (Φ.obj c) (γ.app c p) = α c (P.π.app (ι.obj c) p)
  /-- Entailment is preserved relative to the theory. -/
  preserves : ∀ (c : C) (Δ : Set (P.Sen.obj (ι.obj c).sig)) (ψ : P.Sen.obj (ι.obj c).sig),
    P.Ent (ι.obj c).sig ((ι.obj c).ax ∪ Δ) ψ →
      P'.Ent (Φ.obj c).sig ((Φ.obj c).ax ∪ α c '' Δ) (α c ψ)

/-- A map of proof calculi is a map on `Th₀`: entailment relative to a theory is preserved by
α-sensibility, as in Theorem `thm:inst-forgetting`. -/
def ProofCalculusMap.toOn {P : ProofCalculus Sign} {P' : ProofCalculus Sign'}
    (m : ProofCalculusMap P P') : ProofCalculusMapOn (𝟭 (Theory P.Sen)) P' where
  Φ := m.ent.theoryFunctor
  α T := m.ent.α T.sig
  α_natural f φ := m.ent.α_natural f.toHom φ
  γ := m.γ
  transport := m.transport
  preserves T Δ ψ h := m.forget.preserves T Δ ψ h

end Eigenius
