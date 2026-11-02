module

public import EigeniusTheory.Justification.Semiring

/-!
# Curry-style and Church-style presentations

Chapter 3, Section 3.9 (`def:jl-church`, `thm:jl-sum-splits`, `thm:jl-pair-simulation`).

A Church-style family is indexed by the proposition a term justifies, so a term justifies
exactly one proposition and a sum constructor satisfying the Sum axioms is typable only on
summands of the same index. In the Curry-style `JTerm`, conjunction introduction is definable
up to one verified leaf `κ` with `P_κ = Π (A B : Prop). A ⇒ B ⇒ A ∧ B`: the term
`app(app(inst(inst(κ, ⌜A⌝), ⌜B⌝), s), t)` justifies `A ∧ B` with support
`{{κ}} · supp(s, A) · supp(t, B)`, so the lattice valuation meets with `v(κ)`, and `fv` and `sw`
at resources other than that of `κ` are the conjunctions of the summands' values. The former
`pair` itself (`def:jl-pair`) is not a constructor of `JTerm` and is not formalized.
-/

@[expose] public section

namespace Eigenius

/-! ### Church-style families -/

/-- A Church-style justification family over `K` (`def:jl-church`): a family indexed by
propositions, with a constructor for each admitted leaf and a constructor for application. -/
structure ChurchFamily (K : PropositionSystem) {Name : Type} (C : ConstantSpec K Name) where
  /-- The family `G : Prop → Type`. -/
  G : K.Prp → Type
  /-- The constructor of an admitted leaf, of type `G(P_λ)`. -/
  leaf : ∀ (l : Leaf Name) (P : K.Prp), C.cs l = some P → G P
  /-- Application `G(A ⇒ B) → G(A) → G(B)`. -/
  app : ∀ {F A B : K.Prp}, K.impl? F = some (A, B) → G F → G A → G B

namespace ChurchFamily

variable {K : PropositionSystem} {Name : Type} {C : ConstantSpec K Name} (Γ : ChurchFamily K C)

/-- `Evid_G(g) = {P | g : G(P)}`: the index of a term, a set with one element. -/
def evid {P : K.Prp} (_g : Γ.G P) : Set K.Prp :=
  {P}

/-- Proposition `thm:jl-sum-splits`: a binary constructor `⊕ : G(A) → G(B) → G(idx A B)` for
which the Sum axioms hold, `Evid_G(s) ∪ Evid_G(t) ⊆ Evid_G(s ⊕ t)`, is typable only on summands
with `Evid_G(s) = Evid_G(t)`, that is, with `A = B`. -/
theorem sum_splits (idx : K.Prp → K.Prp → K.Prp)
    (oplus : ∀ {A B : K.Prp}, Γ.G A → Γ.G B → Γ.G (idx A B))
    (hsum : ∀ {A B : K.Prp} (s : Γ.G A) (t : Γ.G B), Γ.evid s ∪ Γ.evid t ⊆ Γ.evid (oplus s t))
    {A B : K.Prp} (s : Γ.G A) (t : Γ.G B) : Γ.evid s = Γ.evid t ∧ A = B := by
  have hA : A ∈ Γ.evid (oplus s t) := hsum s t (Or.inl rfl)
  have hB : B ∈ Γ.evid (oplus s t) := hsum s t (Or.inr rfl)
  have hAB : A = B := (Set.mem_singleton_iff.mp hA).trans (Set.mem_singleton_iff.mp hB).symm
  exact ⟨by rw [evid, evid, hAB], hAB⟩

end ChurchFamily

/-! ### Conjunction introduction up to one verified leaf -/

namespace ConstantSpec

open PropositionSystem

variable {K : PropositionSystem} {Name : Type} (C : ConstantSpec K Name)

/-- The term `k = app(app(inst(inst(κ, ⌜A⌝), ⌜B⌝), s), t)` of Proposition
`thm:jl-pair-simulation`. -/
def pairTerm (κ : Leaf Name) (cA cB : K.Term) (s t : JTerm Name K.Term) : JTerm Name K.Term :=
  .app (.app (.inst (.inst (JTerm.ofLeaf κ) cA) cB) s) t

/-- The data of Proposition `thm:jl-pair-simulation`, read through the kernel interface: the
leaf `κ` is admitted with `P_κ = Π (A B : Prop). A ⇒ B ⇒ A ∧ B`, whose two instantiations at the
codes `cA`, `cB` of `A` and `B` (both of type `Prop`) give `A ⇒ B ⇒ A ∧ B`. -/
structure PairData (κ : Leaf Name) (A B AB : K.Prp) (cA cB : K.Term) where
  /-- `P_κ`. -/
  Pκ : K.Prp
  /-- `κ` is admitted with `P_κ`. -/
  cs_κ : C.cs κ = some Pκ
  /-- The type `Prop` of the codes. -/
  TProp : K.Ty
  /-- The first instance function, `A ↦ Π (B : Prop). A ⇒ B ⇒ A ∧ B`. -/
  B₁ : K.Term → K.Prp
  /-- `P_κ` is a universal proposition over `Prop`. -/
  pi₁ : K.pi? Pκ = some (TProp, B₁)
  /-- The second instance function, `B ↦ A ⇒ B ⇒ A ∧ B`. -/
  B₂ : K.Term → K.Prp
  /-- The first instance is a universal proposition over `Prop`. -/
  pi₂ : K.pi? (B₁ cA) = some (TProp, B₂)
  /-- `⌜A⌝ : Prop`. -/
  hA : K.HasType cA TProp
  /-- `⌜B⌝ : Prop`. -/
  hB : K.HasType cB TProp
  /-- `B ⇒ A ∧ B`. -/
  Q : K.Prp
  /-- The second instance is `A ⇒ (B ⇒ A ∧ B)`. -/
  impl₁ : K.impl? (B₂ cB) = some (A, Q)
  /-- `B ⇒ A ∧ B` is an implication. -/
  impl₂ : K.impl? Q = some (B, AB)

variable {C}

namespace PairData

variable {κ : Leaf Name} {A B AB : K.Prp} {cA cB : K.Term} (D : C.PairData κ A B AB cA cB)
include D

/-- `Evid(κ) = {P_κ}`. -/
theorem evid_leaf : C.evid (JTerm.ofLeaf κ) = {D.Pκ} := by
  rw [evid_ofLeaf, D.cs_κ, Option.toFinset_some]

/-- `Evid(inst(κ, ⌜A⌝)) = {Π (B : Prop). A ⇒ B ⇒ A ∧ B}`. -/
theorem evid_inst₁ : C.evid (.inst (JTerm.ofLeaf κ) cA) = {D.B₁ cA} := by
  rw [evid_inst, D.evid_leaf, Finset.singleton_biUnion, instStep, D.pi₁]
  simp [D.hA]

/-- `Evid(inst(inst(κ, ⌜A⌝), ⌜B⌝)) = {A ⇒ B ⇒ A ∧ B}`. -/
theorem evid_inst₂ : C.evid (.inst (.inst (JTerm.ofLeaf κ) cA) cB) = {D.B₂ cB} := by
  rw [evid_inst, D.evid_inst₁, Finset.singleton_biUnion, instStep, D.pi₂]
  simp [D.hB]

/-- `Evid(app(inst(inst(κ, ⌜A⌝), ⌜B⌝), s)) = {B ⇒ A ∧ B}` when `A ∈ Evid(s)`. -/
theorem evid_app₁ {s : JTerm Name K.Term} (hs : A ∈ C.evid s) :
    C.evid (.app (.inst (.inst (JTerm.ofLeaf κ) cA) cB) s) = {D.Q} := by
  rw [evid_app, D.evid_inst₂, Finset.singleton_biUnion, appStep, D.impl₁]
  simp [hs]

/-- Proposition `thm:jl-pair-simulation`, the evidence claim: `A ∧ B ∈ Evid(k)`. -/
theorem mem_evid_pairTerm {s t : JTerm Name K.Term} (hs : A ∈ C.evid s) (ht : B ∈ C.evid t) :
    AB ∈ C.evid (pairTerm κ cA cB s t) := by
  rw [pairTerm, evid_app, D.evid_app₁ hs, Finset.singleton_biUnion]
  exact mem_appStep.mpr ⟨B, D.impl₂, ht⟩

variable [DecidableEq Name]

theorem supp_leaf : C.supp (JTerm.ofLeaf κ) D.Pκ = {{κ}} := by
  rw [supp_ofLeaf, D.cs_κ]
  simp

theorem supp_inst₁ : C.supp (.inst (JTerm.ofLeaf κ) cA) (D.B₁ cA) = {{κ}} := by
  rw [supp_inst, D.evid_leaf, Finset.singleton_biUnion, suppInst, D.pi₁]
  simp [D.hA, D.supp_leaf]

theorem supp_inst₂ : C.supp (.inst (.inst (JTerm.ofLeaf κ) cA) cB) (D.B₂ cB) = {{κ}} := by
  rw [supp_inst, D.evid_inst₁, Finset.singleton_biUnion, suppInst, D.pi₂]
  simp [D.hB, D.supp_inst₁]

theorem supp_app₁ {s : JTerm Name K.Term} (hs : A ∈ C.evid s) :
    C.supp (.app (.inst (.inst (JTerm.ofLeaf κ) cA) cB) s) D.Q =
      Finset.image₂ (· ∪ ·) {{κ}} (C.supp s A) := by
  rw [supp_app, D.evid_inst₂, Finset.singleton_biUnion, suppApp, D.impl₁]
  simp [hs, D.supp_inst₂]

/-- Proposition `thm:jl-pair-simulation`, the support equation:
`supp(k, A ∧ B) = {{κ}} · supp(s, A) · supp(t, B)`. -/
theorem supp_pairTerm {s t : JTerm Name K.Term} (hs : A ∈ C.evid s) (ht : B ∈ C.evid t) :
    C.supp (pairTerm κ cA cB s t) AB =
      Finset.image₂ (· ∪ ·) (Finset.image₂ (· ∪ ·) {{κ}} (C.supp s A)) (C.supp t B) := by
  rw [pairTerm, supp_app, D.evid_app₁ hs, Finset.singleton_biUnion, suppApp, D.impl₂]
  simp [ht, D.supp_app₁ hs]

/-- Proposition `thm:jl-pair-simulation`, the support equation in `Why(X)`. -/
theorem suppW_pairTerm {s t : JTerm Name K.Term} (hs : A ∈ C.evid s) (ht : B ∈ C.evid t) :
    C.suppW (pairTerm κ cA cB s t) AB = ⟨{{κ}}⟩ * C.suppW s A * C.suppW t B :=
  Why.ext (D.supp_pairTerm hs ht)

/-- Proposition `thm:jl-pair-simulation`: `h_v(supp(k, A ∧ B)) = v(κ) ⊓ h_v(supp(s, A) ·
supp(t, B))`. -/
theorem hv_pairTerm {L : Type} [DistribLattice L] [BoundedOrder L] (v : Leaf Name → L)
    {s t : JTerm Name K.Term} (hs : A ∈ C.evid s) (ht : B ∈ C.evid t) :
    hv v (C.supp (pairTerm κ cA cB s t) AB) =
      v κ ⊓ hv v (Finset.image₂ (· ∪ ·) (C.supp s A) (C.supp t B)) := by
  rw [D.supp_pairTerm hs ht, hv_image₂, hv_image₂, hv_image₂, inf_assoc]
  congr 1
  simp [hv]

/-- Proposition `thm:jl-pair-simulation`: for a verified `κ`, `fv(k, A ∧ B)` iff `fv(s, A)` and
`fv(t, B)`, the value `fv(pair(s, t), A ∧ B)` has when `A ∧ B` has one decomposition. -/
theorem fv_pairTerm_iff (hκ : κ.kind = LeafKind.ver) {s t : JTerm Name K.Term}
    (hs : A ∈ C.evid s) (ht : B ∈ C.evid t) :
    C.fv (pairTerm κ cA cB s t) AB ↔ C.fv s A ∧ C.fv t B := by
  unfold fv
  rw [D.supp_pairTerm hs ht]
  constructor
  · rintro ⟨c, hc, hver⟩
    obtain ⟨ab, hab, b, hb, rfl⟩ := Finset.mem_image₂.mp hc
    obtain ⟨k, -, a, ha, rfl⟩ := Finset.mem_image₂.mp hab
    exact ⟨⟨a, ha, fun l hl ↦ hver l (Finset.mem_union_left _ (Finset.mem_union_right _ hl))⟩,
      ⟨b, hb, fun l hl ↦ hver l (Finset.mem_union_right _ hl)⟩⟩
  · rintro ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
    refine ⟨{κ} ∪ a ∪ b, Finset.mem_image₂_of_mem
      (Finset.mem_image₂_of_mem (Finset.mem_singleton_self _) ha) hb, fun l hl ↦ ?_⟩
    rcases Finset.mem_union.mp hl with hl | hl
    · rcases Finset.mem_union.mp hl with hl | hl
      · rw [Finset.mem_singleton] at hl
        subst hl
        exact hκ
      · exact hva l hl
    · exact hvb l hl

/-- Proposition `thm:jl-pair-simulation`: at a resource other than that of `κ`, `sw(k, A ∧ B, r)`
iff `sw(s, A, r)` and `sw(t, B, r)`. -/
theorem sw_pairTerm_iff {r : Name} (hr : r ≠ κ.res) {s t : JTerm Name K.Term}
    (hs : A ∈ C.evid s) (ht : B ∈ C.evid t) :
    C.sw (pairTerm κ cA cB s t) AB r ↔ C.sw s A r ∧ C.sw t B r := by
  unfold sw
  rw [D.supp_pairTerm hs ht]
  constructor
  · rintro ⟨c, hc, hres⟩
    obtain ⟨ab, hab, b, hb, rfl⟩ := Finset.mem_image₂.mp hc
    obtain ⟨k, -, a, ha, rfl⟩ := Finset.mem_image₂.mp hab
    exact ⟨⟨a, ha, fun l hl ↦ hres l (Finset.mem_union_left _ (Finset.mem_union_right _ hl))⟩,
      ⟨b, hb, fun l hl ↦ hres l (Finset.mem_union_right _ hl)⟩⟩
  · rintro ⟨⟨a, ha, hra⟩, ⟨b, hb, hrb⟩⟩
    refine ⟨{κ} ∪ a ∪ b, Finset.mem_image₂_of_mem
      (Finset.mem_image₂_of_mem (Finset.mem_singleton_self _) ha) hb, fun l hl ↦ ?_⟩
    rcases Finset.mem_union.mp hl with hl | hl
    · rcases Finset.mem_union.mp hl with hl | hl
      · rw [Finset.mem_singleton] at hl
        subst hl
        exact hr.symm
      · exact hra l hl
    · exact hrb l hl

end PairData

end ConstantSpec

end Eigenius
