module

public import EigeniusTheory.Justification.Support

/-!
# Justification logic as a logic

Chapter 3, Section 3.8 (`def:jl-calculus`, `thm:jl-translation`, `thm:jl-monotone`).

A signature of the justification fragment is a kernel environment with a constant
specification. A morphism acts on closed propositions, terms, and types, preserving the
weak-head destructors, typing, and the propositions of admitted leaves; on a justification term
it translates the codes of the `inst` nodes, and it preserves derivability, which is the
translation condition of an entailment system for the atomic fragment. A comorphism contributes
a bridge leaf `β` with `P_β = P ⇒ α(P)`; the support of the translated term `app(β, j)` adds `β`
to every alternative, so the lattice valuation meets with `v(β)` and warrant weakens or stays
the same.
-/

@[expose] public section

namespace Eigenius

/-! ### Signature morphisms -/

/-- A morphism of proposition systems (`def:jl-calculus`): the action of a kernel signature
morphism `σ` on closed propositions, terms, and types. It preserves implications, universal
propositions with their instances at translated terms (`σ(B[a/x]) = σ(B)[σ(a)/x]`), and typing
(the substitution lemma). -/
structure PropositionSystem.Hom (K K' : PropositionSystem) where
  /-- The action on propositions. -/
  prp : K.Prp → K'.Prp
  /-- The action on terms. -/
  term : K.Term → K'.Term
  /-- The action on types. -/
  ty : K.Ty → K'.Ty
  /-- `σ(A ⇒ B) = σ(A) ⇒ σ(B)`. -/
  impl : ∀ {F A B : K.Prp}, K.impl? F = some (A, B) → K'.impl? (prp F) = some (prp A, prp B)
  /-- `σ(Π x:T. B) = Π x:σ(T). σ(B)` with `σ(B)[σ(a)/x] = σ(B[a/x])`. -/
  pi : ∀ {F : K.Prp} {T : K.Ty} {B : K.Term → K.Prp}, K.pi? F = some (T, B) →
    ∃ B' : K'.Term → K'.Prp, K'.pi? (prp F) = some (ty T, B') ∧ ∀ a, B' (term a) = prp (B a)
  /-- `Σ ⊢ a : T` implies `Σ' ⊢ σ(a) : σ(T)`. -/
  hasType : ∀ {a : K.Term} {T : K.Ty}, K.HasType a T → K'.HasType (term a) (ty T)

namespace JTerm

variable {Name Code Code' : Type}

/-- The action of a translation on a term: at the codes of its `inst` nodes
(`thm:jl-translation`). -/
def map (f : Code → Code') : JTerm Name Code → JTerm Name Code'
  | decl r => decl r
  | obs r => obs r
  | ver r => ver r
  | app s t => app (s.map f) (t.map f)
  | sum s t => sum (s.map f) (t.map f)
  | inst j a => inst (j.map f) (f a)

@[simp] theorem map_ofLeaf (f : Code → Code') (l : Leaf Name) :
    (ofLeaf l : JTerm Name Code).map f = ofLeaf l := by
  rcases l with ⟨k, r⟩
  cases k <;> rfl

@[simp] theorem map_app (f : Code → Code') (s t : JTerm Name Code) :
    (app s t).map f = app (s.map f) (t.map f) := rfl

@[simp] theorem map_sum (f : Code → Code') (s t : JTerm Name Code) :
    (sum s t).map f = sum (s.map f) (t.map f) := rfl

@[simp] theorem map_inst (f : Code → Code') (j : JTerm Name Code) (a : Code) :
    (inst j a).map f = inst (j.map f) (f a) := rfl

/-- Translation leaves the leaves unchanged. -/
theorem leaves_map (f : Code → Code') (j : JTerm Name Code) : (j.map f).leaves = j.leaves := by
  induction j with
  | decl r => rfl
  | obs r => rfl
  | ver r => rfl
  | app s t ihs iht => simp [map, ihs, iht]
  | sum s t ihs iht => simp [map, ihs, iht]
  | inst j a ih => simp [map, ih]

end JTerm

/-- The condition on constant specifications of a signature morphism (`def:jl-calculus`): every
admitted leaf is admitted in the target with the translated proposition. -/
structure ConstantSpec.Hom {K K' : PropositionSystem} (σ : K.Hom K') {Name : Type}
    (C : ConstantSpec K Name) (C' : ConstantSpec K' Name) : Prop where
  /-- `P'_λ = σ(P_λ)` for every admitted `λ`. -/
  cs : ∀ (l : Leaf Name) (P : K.Prp), C.cs l = some P → C'.cs l = some (σ.prp P)

/-- A sentence `JB(j, P)` of the justification fragment (`def:jl-calculus`), as a pair. -/
abbrev JSentence (K : PropositionSystem) (Name : Type) : Type :=
  JTerm Name K.Term × K.Prp

/-- The translation of sentences along `σ`. -/
def PropositionSystem.Hom.sentence {K K' : PropositionSystem} (σ : K.Hom K') {Name : Type}
    (s : JSentence K Name) : JSentence K' Name :=
  (s.1.map σ.term, σ.prp s.2)

/-- The closed theory of `(Σ, cs)` (Section 3.8, Models): the sentences `JB(j, P)` with
`P ∈ Evid(j)`. -/
def ConstantSpec.closedTheory {K : PropositionSystem} {Name : Type} (C : ConstantSpec K Name) :
    Set (JSentence K Name) :=
  {s | s.2 ∈ C.evid s.1}

namespace ConstantSpec.Hom

variable {K K' : PropositionSystem} {σ : K.Hom K'} {Name : Type} {C : ConstantSpec K Name}
  {C' : ConstantSpec K' Name}

/-- Proposition `thm:jl-translation`, for derivations: `⊢ JB(j, P)` implies
`⊢ JB(σ(j), σ(P))`. -/
theorem jb_map (h : ConstantSpec.Hom σ C C') {j : JTerm Name K.Term} {P : K.Prp}
    (hj : C.JB j P) : C'.JB (j.map σ.term) (σ.prp P) := by
  induction hj with
  | leaf hl =>
    rw [JTerm.map_ofLeaf]
    exact JB.leaf (h.cs _ _ hl)
  | app hF _ _ ihs iht => exact JB.app (σ.impl hF) ihs iht
  | sumL _ ih => exact JB.sumL ih
  | sumR _ ih => exact JB.sumR ih
  | inst hp _ ha ih =>
    obtain ⟨B', hp', hB'⟩ := σ.pi hp
    rw [JTerm.map_inst, ← hB' _]
    exact JB.inst hp' ih (σ.hasType ha)

/-- Proposition `thm:jl-translation`: `P ∈ Evid(j)` implies `σ(P) ∈ Evid'(σ(j))`. -/
theorem mem_evid_map (h : ConstantSpec.Hom σ C C') {j : JTerm Name K.Term} {P : K.Prp}
    (hP : P ∈ C.evid j) : σ.prp P ∈ C'.evid (j.map σ.term) :=
  (C'.jb_iff_mem_evid _ _).mp (h.jb_map ((C.jb_iff_mem_evid _ _).mpr hP))

/-- The translation condition: `σ` maps the closed theory of the source into the closed theory
of the target. -/
theorem mapsTo_closedTheory (h : ConstantSpec.Hom σ C C') :
    Set.MapsTo σ.sentence C.closedTheory C'.closedTheory :=
  fun _ hs ↦ h.mem_evid_map hs

end ConstantSpec.Hom

/-! ### Warrant transport along a bridge -/

namespace ConstantSpec

variable {K : PropositionSystem} {Name : Type} [DecidableEq Name] (C : ConstantSpec K Name)

/-- Theorem `thm:jl-monotone`, the support equation: for a bridge `β` with `P_β = P ⇒ α(P)`,
`supp(app(β, j), α(P)) = {a ∪ {β} | a ∈ supp(j, P)}`. -/
theorem supp_app_bridge {β : Leaf Name} {Q P αP : K.Prp} (hβ : C.cs β = some Q)
    (hQ : K.impl? Q = some (P, αP)) (j : JTerm Name K.Term) :
    C.supp (.app (JTerm.ofLeaf β) j) αP = (C.supp j P).image fun a ↦ a ∪ {β} := by
  rw [supp_app, evid_ofLeaf, hβ, Option.toFinset_some, Finset.singleton_biUnion,
    PropositionSystem.suppApp, hQ, supp_ofLeaf]
  simp only [hβ, true_and, ↓reduceIte]
  split_ifs with hP
  · rw [Finset.image₂_singleton_left]
    exact Finset.image_congr fun a _ ↦ Finset.union_comm _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp fun hn ↦ hP ((C.supp_nonempty_iff j P).mp hn),
      Finset.image_empty]

section Valuation

variable {L : Type} [DistribLattice L] [BoundedOrder L]

/-- Theorem `thm:jl-monotone`: `h_v(supp(app(β, j), α(P))) = v(β) ⊓ h_v(supp(j, P))`. -/
theorem hv_app_bridge (v : Leaf Name → L) {β : Leaf Name} {Q P αP : K.Prp}
    (hβ : C.cs β = some Q) (hQ : K.impl? Q = some (P, αP)) (j : JTerm Name K.Term) :
    hv v (C.supp (.app (JTerm.ofLeaf β) j) αP) = v β ⊓ hv v (C.supp j P) := by
  rw [C.supp_app_bridge hβ hQ, ← Finset.image₂_singleton_right, hv_image₂, inf_comm]
  congr 1
  simp [hv]

/-- Theorem `thm:jl-monotone`: warrant weakens or stays the same along a bridge. -/
theorem hv_app_bridge_le (v : Leaf Name → L) {β : Leaf Name} {Q P αP : K.Prp}
    (hβ : C.cs β = some Q) (hQ : K.impl? Q = some (P, αP)) (j : JTerm Name K.Term) :
    hv v (C.supp (.app (JTerm.ofLeaf β) j) αP) ≤ hv v (C.supp j P) := by
  rw [C.hv_app_bridge v hβ hQ]
  exact inf_le_right

/-- Theorem `thm:jl-monotone` (1): the grade of the translated claim is `v(β) ⊓` the grade of
the source claim. -/
theorem grade_app_bridge (v : LeafKind → L) {β : Leaf Name} {Q P αP : K.Prp}
    (hβ : C.cs β = some Q) (hQ : K.impl? Q = some (P, αP)) (j : JTerm Name K.Term) :
    C.grade v (.app (JTerm.ofLeaf β) j) αP = v β.kind ⊓ C.grade v j P :=
  C.hv_app_bridge _ hβ hQ j

/-- Theorem `thm:jl-monotone` (1): the grade of the translated claim is at most the grade of
the source claim. -/
theorem grade_app_bridge_le (v : LeafKind → L) {β : Leaf Name} {Q P αP : K.Prp}
    (hβ : C.cs β = some Q) (hQ : K.impl? Q = some (P, αP)) (j : JTerm Name K.Term) :
    C.grade v (.app (JTerm.ofLeaf β) j) αP ≤ C.grade v j P :=
  C.hv_app_bridge_le _ hβ hQ j

/-- Theorem `thm:jl-monotone` (1): equality holds iff `v(β)` is at least the source grade. -/
theorem grade_app_bridge_eq_iff (v : LeafKind → L) {β : Leaf Name} {Q P αP : K.Prp}
    (hβ : C.cs β = some Q) (hQ : K.impl? Q = some (P, αP)) (j : JTerm Name K.Term) :
    C.grade v (.app (JTerm.ofLeaf β) j) αP = C.grade v j P ↔ C.grade v j P ≤ v β.kind := by
  rw [C.grade_app_bridge v hβ hQ, inf_eq_right]

end Valuation

/-- Theorem `thm:jl-monotone` (2): `fv` is preserved iff `β` is a `ver` leaf. -/
theorem fv_app_bridge_iff {β : Leaf Name} {Q P αP : K.Prp} (hβ : C.cs β = some Q)
    (hQ : K.impl? Q = some (P, αP)) (j : JTerm Name K.Term) :
    C.fv (.app (JTerm.ofLeaf β) j) αP ↔ C.fv j P ∧ β.kind = LeafKind.ver := by
  unfold fv
  rw [C.supp_app_bridge hβ hQ]
  constructor
  · rintro ⟨c, hc, hver⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨⟨a, ha, fun l hl ↦ hver l (Finset.mem_union_left _ hl)⟩,
      hver β (Finset.mem_union_right _ (Finset.mem_singleton_self β))⟩
  · rintro ⟨⟨a, ha, hver⟩, hβv⟩
    refine ⟨a ∪ {β}, Finset.mem_image_of_mem _ ha, fun l hl ↦ ?_⟩
    rcases Finset.mem_union.mp hl with hl | hl
    · exact hver l hl
    · rw [Finset.mem_singleton] at hl
      subst hl
      exact hβv

/-- Theorem `thm:jl-monotone` (3): the translated claim does not survive without the bridge's
resource. -/
theorem not_sw_app_bridge {β : Leaf Name} {Q P αP : K.Prp} (hβ : C.cs β = some Q)
    (hQ : K.impl? Q = some (P, αP)) (j : JTerm Name K.Term) :
    ¬ C.sw (.app (JTerm.ofLeaf β) j) αP β.res := by
  rintro ⟨c, hc, hres⟩
  rw [C.supp_app_bridge hβ hQ] at hc
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc
  exact hres β (Finset.mem_union_right _ (Finset.mem_singleton_self β)) rfl

end ConstantSpec

end Eigenius
