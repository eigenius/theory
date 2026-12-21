module

public import Mathlib.Order.FixedPoints
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

/-!
# Knowledge graphs, classes, and membership

Chapter 5, Sections 5.1, 5.5, 5.6, and 5.7 (`def:kg-graph`, `def:kg-req`, `thm:kg-coherence`,
`cor:kg-equivalence`, `def:kg-value-typing`, `def:kg-membership`,
`prop:kg-membership-decidable`, `lem:kg-named-sound`, `lem:kg-value-sub`, `def:kg-refinement`,
`thm:kg-refinement-sound`, `def:kg-admissible`, `prop:kg-resource-type`, `prop:kg-enum-subset`,
`def:kg-conditional`), at the level of TTR's witness judgment over a graph.

A knowledge graph carries properties with field types, classes with own requirements, declared
parents, and conditional requirements, and resources with records and declared classes.
Declared subclassing generates the preorder `⊑*`, along which requirements are inherited, so
the record type of a subclass has at least the labels of its ancestors (coherence), and
equivalent classes have one record type. Value typing is relative to a membership relation
`M`, monotone in `M`; membership is the greatest fixed point of `Φ(M)`, declared membership
together with structural membership relative to `M`. The greatest fixed point is reached by the
descending iteration from the full relation in at most `|R|·|C|` steps, which is the decidability
of membership for a finite graph. Named subsumption, value-type subsumption, and refinement
subsumption are sound by coinduction, and a valid resource inhabits its own record type refined
by its declared classes. Enumerations are joins of singletons over IRIs.

The kernel of Chapter 2 is extended by record types, the universe `Class`, and refinements in
`TypeTheory/Typing.lean` and `TypeTheory/Bidirectional.lean`, with the model of `thm:kg-model` in
`TypeTheory/SEnvKG.lean`. The definitions and results here are the TTR-level semantics of the
chapter, stated on the witness judgment over a graph and not on the kernel's judgments. The
kernel's record types are connected to the canonical order of `KnowledgeGraphs/Canonical.lean` in
`TypeTheory/RecCanonical.lean`.
-/

@[expose] public section

namespace Eigenius.KG

/-! ### Values and field types -/

/-- A value (`def:kg-graph`): a literal, an IRI used as a reference, a list, or an embedded
record without an IRI. -/
inductive Value (IRI Lit : Type) : Type
  /-- A literal of a basic type. -/
  | lit (l : Lit)
  /-- A reference to a resource. -/
  | ref (i : IRI)
  /-- A list of values. -/
  | list (vs : List (Value IRI Lit))
  /-- An embedded record: labels with values. -/
  | record (ρ : List (IRI × Value IRI Lit))

/-- A field type (Section 5.5, Field types; Section 5.7): a basic type, the type `IRI` of
identifiers, `Entity`, a class type, a list type, a join, a meet, a singleton, or a record type
with its labels and the field type at each label (`def:kg-ttr-rectype`). -/
inductive FieldType (IRI Lit B : Type) : Type
  /-- A basic type, a literal datatype with its facets. -/
  | basic (b : B)
  /-- The basic type `IRI` of identifiers (`def:kg-tags`). -/
  | iri
  /-- `Entity`, the type of resources. -/
  | entity
  /-- A class type: references to members of the class. -/
  | cls (C : IRI)
  /-- `List T`. -/
  | list (T : FieldType IRI Lit B)
  /-- A join `T₁ ∨ ⋯ ∨ Tₙ` (`def:kg-ttr-meet-join`). -/
  | join (Ts : List (FieldType IRI Lit B))
  /-- A meet `T₁ ∧ T₂`. -/
  | meet (T₁ T₂ : FieldType IRI Lit B)
  /-- A singleton type `sing a` (`def:kg-ttr-singleton`). -/
  | sing (a : Value IRI Lit)
  /-- A record type: the labels it constrains and the field type at each label; fields are
  unordered, and membership is width-inclusive. -/
  | rcd (labels : Set IRI) (ty : IRI → FieldType IRI Lit B)

/-- A record type as a pair of labels and field types (`def:kg-ttr-rectype`). -/
structure RecType (IRI Lit B : Type) where
  /-- The labels. -/
  labels : Set IRI
  /-- The field type at each label. -/
  ty : IRI → FieldType IRI Lit B

/-- The record type as a field type of embedded records. -/
def RecType.toFieldType {IRI Lit B : Type} (R : RecType IRI Lit B) : FieldType IRI Lit B :=
  .rcd R.labels R.ty

/-- A conditional requirement `(k, V, Q, Q_rec)` (`def:kg-conditional`): if property `k` holds
a value in `V`, the properties in `Q` are required and those in `Q_rec` recommended. -/
structure CondReq (IRI Lit : Type) where
  /-- The property tested. -/
  k : IRI
  /-- The tags that trigger the requirement. -/
  V : Set (Value IRI Lit)
  /-- The conditionally required properties. -/
  Q : Set IRI
  /-- The conditionally recommended properties. -/
  Qrec : Set IRI

/-! ### Descending iteration to a greatest fixed point -/

/-- A monotone map on subsets whose values lie in a finite set `U` reaches its greatest fixed
point by the descending iteration `U ⊇ f(U) ⊇ ⋯` within `|U|` steps. -/
theorem gfp_eq_iterate_of_finite {α : Type} (f : Set α →o Set α) {U : Set α} (hU : U.Finite)
    (hf : ∀ M, f M ⊆ U) : ∃ k ≤ U.ncard, f.gfp = f^[k] U := by
  have hanti : ∀ k, f^[k + 1] U ⊆ f^[k] U := by
    intro k
    induction k with
    | zero => exact hf U
    | succ k ih =>
      calc f^[k + 1 + 1] U = f (f^[k + 1] U) := Function.iterate_succ_apply' f (k + 1) U
        _ ⊆ f (f^[k] U) := f.monotone ih
        _ = f^[k + 1] U := (Function.iterate_succ_apply' f k U).symm
  have hsub : ∀ k, f^[k] U ⊆ U := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih => exact (hanti k).trans ih
  have hge : ∀ k, f.gfp ⊆ f^[k] U := by
    intro k
    induction k with
    | zero =>
      calc f.gfp = f f.gfp := f.map_gfp.symm
        _ ⊆ U := hf _
    | succ k ih =>
      calc f.gfp = f f.gfp := f.map_gfp.symm
        _ ⊆ f (f^[k] U) := f.monotone ih
        _ = f^[k + 1] U := (Function.iterate_succ_apply' f k U).symm
  have hfix : ∀ k, f^[k + 1] U = f^[k] U → f.gfp = f^[k] U := by
    intro k hk
    refine Set.Subset.antisymm (hge k) (OrderHom.le_gfp f ?_)
    rw [← Function.iterate_succ_apply' f k, hk]
  have hstab : ∃ k ≤ U.ncard, f^[k + 1] U = f^[k] U := by
    by_contra hcon
    have hne : ∀ k ≤ U.ncard, f^[k + 1] U ≠ f^[k] U := fun k hk heq ↦ hcon ⟨k, hk, heq⟩
    have hstrict : ∀ k ≤ U.ncard, f^[k + 1] U ⊂ f^[k] U :=
      fun k hk ↦ Set.ssubset_iff_subset_ne.mpr ⟨hanti k, hne k hk⟩
    have hcard : ∀ k ≤ U.ncard + 1, (f^[k] U).ncard + k ≤ U.ncard := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 : (f^[k + 1] U).ncard < (f^[k] U).ncard :=
          Set.ncard_lt_ncard (hstrict k (Nat.le_of_succ_le_succ hk)) (hU.subset (hsub k))
        omega
    have := hcard (U.ncard + 1) (le_refl _)
    omega
  obtain ⟨k, hk, heq⟩ := hstab
  exact ⟨k, hk, hfix k heq⟩

/-! ### Knowledge graphs -/

/-- A knowledge graph (`def:kg-graph`), with the conditional requirements of
`def:kg-conditional` and the system of basic types given by `litOf`. The vocabulary is
closed: declared parents, equivalence declarations, and declared classes name classes, and a
resource outside `R` declares no class. -/
structure KGraph (IRI Lit B : Type) where
  /-- The resources `R`. -/
  res : Finset IRI
  /-- The properties `P ⊆ R`. -/
  props : Finset IRI
  /-- The classes `C ⊆ R`. -/
  classes : Finset IRI
  props_subset : props ⊆ res
  classes_subset : classes ⊆ res
  /-- The field type `τ_p` of a property. -/
  ty : IRI → FieldType IRI Lit B
  /-- The optional domain of a property. -/
  dom : IRI → Option IRI
  /-- The own required properties `Req₀(C)`. -/
  req₀ : IRI → Finset IRI
  /-- The recommended properties `Rec(C)`. -/
  recm : IRI → Finset IRI
  /-- The declared parents `Par(C)`. -/
  par : IRI → Finset IRI
  par_classes : ∀ C, par C ⊆ classes
  /-- The `EquivalentClasses` declarations, each a set of classes. -/
  equivDecls : Set (Finset IRI)
  equivDecls_classes : ∀ E ∈ equivDecls, E ⊆ classes
  /-- The conditional requirements declared on a class. -/
  cond : IRI → Set (CondReq IRI Lit)
  /-- The record `ρ_r` of a resource: the value of each property it carries. -/
  rho : IRI → IRI → Option (Value IRI Lit)
  /-- The declared classes `S_r`. -/
  S : IRI → Finset IRI
  S_classes : ∀ r, S r ⊆ classes
  S_res : ∀ r, r ∉ res → S r = ∅
  /-- The witnesses of the basic types: `litOf b l` when the literal `l` is of type `b` and
  satisfies its facets (`def:kg-ttr-basic`). -/
  litOf : B → Lit → Prop

namespace KGraph

variable {IRI Lit B : Type} (G : KGraph IRI Lit B)

/-! ### Declared subclassing and inherited requirements -/

/-- Declared subclassing `C ⊑ D` (`def:kg-req`): `D` is a declared parent of `C`, or `C` and `D`
are listed together in an `EquivalentClasses` declaration. -/
def DeclSub (C D : IRI) : Prop :=
  D ∈ G.par C ∨ ∃ E ∈ G.equivDecls, C ∈ E ∧ D ∈ E

/-- `C ⊑* D`, the reflexive-transitive closure of declared subclassing, a preorder. -/
abbrev Anc : IRI → IRI → Prop :=
  Relation.ReflTransGen G.DeclSub

theorem anc_refl (C : IRI) : G.Anc C C :=
  Relation.ReflTransGen.refl

theorem anc_trans {C D E : IRI} (h₁ : G.Anc C D) (h₂ : G.Anc D E) : G.Anc C E :=
  h₁.trans h₂

theorem anc_of_declSub {C D : IRI} (h : G.DeclSub C D) : G.Anc C D :=
  Relation.ReflTransGen.single h

/-- Declared subclassing stays among the classes. -/
theorem declSub_classes {C D : IRI} (h : G.DeclSub C D) : D ∈ G.classes := by
  rcases h with h | ⟨E, hE, -, hD⟩
  · exact G.par_classes C h
  · exact G.equivDecls_classes E hE hD

/-- An ancestor of a class is a class. -/
theorem anc_classes {C D : IRI} (h : G.Anc C D) (hC : C ∈ G.classes) : D ∈ G.classes := by
  induction h with
  | refl => exact hC
  | tail _ h _ => exact G.declSub_classes h

/-- Equivalence `C ≈ D`: mutual `⊑*` (`def:kg-req`). -/
def Eqv (C D : IRI) : Prop :=
  G.Anc C D ∧ G.Anc D C

/-- The requirements `Req(C) = ⋃ {Req₀(D) | C ⊑* D}` (`def:kg-req`). -/
def Req (C : IRI) : Set IRI :=
  {p | ∃ D, G.Anc C D ∧ p ∈ G.req₀ D}

/-- The record type `R_C = ⟨p : τ_p | p ∈ Req(C)⟩` of a class (`def:kg-req`). -/
def RC (C : IRI) : RecType IRI Lit B :=
  ⟨G.Req C, G.ty⟩

/-- The inherited conditional requirements of a class (`def:kg-conditional`). -/
def CondReqs (C : IRI) : Set (CondReq IRI Lit) :=
  {κ | ∃ D, G.Anc C D ∧ κ ∈ G.cond D}

/-- Theorem `thm:kg-coherence`, the labels: `C ⊑* D` gives `Req(D) ⊆ Req(C)`. The field types
agree, since both are `τ_p`. -/
theorem req_mono {C D : IRI} (h : G.Anc C D) : G.Req D ⊆ G.Req C := by
  rintro p ⟨E, hDE, hp⟩
  exact ⟨E, G.anc_trans h hDE, hp⟩

/-- Inherited conditional requirements are inherited along `⊑*`. -/
theorem condReqs_mono {C D : IRI} (h : G.Anc C D) : G.CondReqs D ⊆ G.CondReqs C := by
  rintro κ ⟨E, hDE, hκ⟩
  exact ⟨E, G.anc_trans h hDE, hκ⟩

/-- Corollary `cor:kg-equivalence`: equivalent classes have one record type. -/
theorem RC_eq_of_eqv {C D : IRI} (h : G.Eqv C D) : G.RC C = G.RC D := by
  unfold RC
  rw [Set.Subset.antisymm (G.req_mono h.2) (G.req_mono h.1)]

/-! ### Value typing relative to a membership relation -/

variable [DecidableEq IRI]

/-- Value typing `v :_M T` relative to a membership relation `M ⊆ R × C`
(`def:kg-value-typing`): literals by the basic types, references at a class type by `M`, at
`Entity` by `R`, lists elementwise, joins by some disjunct, meets by both, singletons by
equality, and records width-inclusively at the labels of the record type. -/
inductive VTy (M : Set (IRI × IRI)) : Value IRI Lit → FieldType IRI Lit B → Prop
  | basic {b : B} {l : Lit} : G.litOf b l → VTy M (.lit l) (.basic b)
  | iri (i : IRI) : VTy M (.ref i) .iri
  | entity {i : IRI} : i ∈ G.res → VTy M (.ref i) .entity
  | cls {i D : IRI} : (i, D) ∈ M → VTy M (.ref i) (.cls D)
  | list {vs : List (Value IRI Lit)} {T : FieldType IRI Lit B} :
      (∀ v ∈ vs, VTy M v T) → VTy M (.list vs) (.list T)
  | join {v : Value IRI Lit} {T : FieldType IRI Lit B} {Ts : List (FieldType IRI Lit B)} :
      T ∈ Ts → VTy M v T → VTy M v (.join Ts)
  | meet {v : Value IRI Lit} {T₁ T₂ : FieldType IRI Lit B} :
      VTy M v T₁ → VTy M v T₂ → VTy M v (.meet T₁ T₂)
  | sing (a : Value IRI Lit) : VTy M a (.sing a)
  | rcd {ρ : List (IRI × Value IRI Lit)} {labels : Set IRI} {ty : IRI → FieldType IRI Lit B} :
      (∀ ℓ ∈ labels, ∃ w, ρ.lookup ℓ = some w) →
      (∀ ℓ ∈ labels, ∀ w, ρ.lookup ℓ = some w → VTy M w (ty ℓ)) →
      VTy M (.record ρ) (.rcd labels ty)

/-- Class types occur positively: value typing is monotone in `M`
(Proposition `prop:kg-membership-decidable`). -/
theorem vty_mono {M M' : Set (IRI × IRI)} (hM : M ⊆ M') {v : Value IRI Lit}
    {T : FieldType IRI Lit B} (h : G.VTy M v T) : G.VTy M' v T := by
  induction h with
  | basic h => exact .basic h
  | iri i => exact .iri i
  | entity h => exact .entity h
  | cls h => exact .cls (hM h)
  | list _ ih => exact .list ih
  | join hT _ ih => exact .join hT ih
  | meet _ _ ih₁ ih₂ => exact .meet ih₁ ih₂
  | sing a => exact .sing a
  | rcd hex _ ih => exact .rcd hex ih

/-- A record `ρ` (the value of each property) inhabits a record type `R` relative to `M`:
every label of `R` is present with a value of its field type (`def:kg-value-typing`). -/
def RecTy (M : Set (IRI × IRI)) (ρ : IRI → Option (Value IRI Lit)) (R : RecType IRI Lit B) :
    Prop :=
  ∀ ℓ ∈ R.labels, ∃ v, ρ ℓ = some v ∧ G.VTy M v (R.ty ℓ)

theorem recTy_mono {M M' : Set (IRI × IRI)} (hM : M ⊆ M') {ρ : IRI → Option (Value IRI Lit)}
    {R : RecType IRI Lit B} (h : G.RecTy M ρ R) : G.RecTy M' ρ R :=
  fun ℓ hℓ ↦ let ⟨v, hv, hT⟩ := h ℓ hℓ; ⟨v, hv, G.vty_mono hM hT⟩

/-- A record meets a conditional requirement relative to `M` (`def:kg-conditional`): when it
holds a tag of `V` at `k`, it carries each property of `Q` with a value of its field type,
that is, `ρ :_M Φ_κ(ρ.k)`. -/
def CondTy (M : Set (IRI × IRI)) (ρ : IRI → Option (Value IRI Lit)) (κ : CondReq IRI Lit) :
    Prop :=
  ∀ v, ρ κ.k = some v → v ∈ κ.V → ∀ q ∈ κ.Q, ∃ w, ρ q = some w ∧ G.VTy M w (G.ty q)

theorem condTy_mono {M M' : Set (IRI × IRI)} (hM : M ⊆ M') {ρ : IRI → Option (Value IRI Lit)}
    {κ : CondReq IRI Lit} (h : G.CondTy M ρ κ) : G.CondTy M' ρ κ :=
  fun v hv hV q hq ↦ let ⟨w, hw, hT⟩ := h v hv hV q hq; ⟨w, hw, G.vty_mono hM hT⟩

/-! ### Membership -/

/-- Declared membership: some declared class of `r` is a subclass of `C` (`def:kg-membership`). -/
def Declared (r C : IRI) : Prop :=
  ∃ D ∈ G.S r, G.Anc D C

/-- Structural membership relative to `M`: `ρ_r :_M R_C`, and each inherited conditional
requirement is met (`def:kg-membership`, `def:kg-conditional`). -/
def Structural (M : Set (IRI × IRI)) (r C : IRI) : Prop :=
  G.RecTy M (G.rho r) (G.RC C) ∧ ∀ κ ∈ G.CondReqs C, G.CondTy M (G.rho r) κ

theorem structural_mono {M M' : Set (IRI × IRI)} (hM : M ⊆ M') {r C : IRI}
    (h : G.Structural M r C) : G.Structural M' r C :=
  ⟨G.recTy_mono hM h.1, fun κ hκ ↦ G.condTy_mono hM (h.2 κ hκ)⟩

/-- The operator `Φ(M) = {(r, C) | ∃ D ∈ S_r. D ⊑* C and ρ_r :_M R_C}` (`def:kg-membership`),
monotone in `M`. -/
def phi : Set (IRI × IRI) →o Set (IRI × IRI) where
  toFun M := {rc | G.Declared rc.1 rc.2 ∧ G.Structural M rc.1 rc.2}
  monotone' _ _ hM _ h := ⟨h.1, G.structural_mono hM h.2⟩

theorem mem_phi {M : Set (IRI × IRI)} {r C : IRI} :
    (r, C) ∈ G.phi M ↔ G.Declared r C ∧ G.Structural M r C :=
  Iff.rfl

/-- Membership, the greatest fixed point `νΦ` (`def:kg-membership`). -/
def Member : Set (IRI × IRI) :=
  G.phi.gfp

/-- `r : C`. -/
def Mem (r C : IRI) : Prop :=
  (r, C) ∈ G.Member

/-- `νΦ = Φ(νΦ)`. -/
theorem phi_member : G.phi G.Member = G.Member :=
  G.phi.map_gfp

/-- Proposition `prop:kg-membership-decidable`, the fixed-point equation: `r : C` iff `r` is a
declared member of `C` and `ρ_r :_{νΦ} R_C`. -/
theorem mem_iff {r C : IRI} : G.Mem r C ↔ G.Declared r C ∧ G.Structural G.Member r C := by
  have h := G.mem_phi (M := G.Member) (r := r) (C := C)
  rwa [G.phi_member] at h

/-- Coinduction: a relation below its image lies in `νΦ`. -/
theorem le_member {M : Set (IRI × IRI)} (h : M ⊆ G.phi M) : M ⊆ G.Member :=
  OrderHom.le_gfp G.phi h

/-- Membership lies within `R × C`. -/
theorem phi_subset_prod (M : Set (IRI × IRI)) : G.phi M ⊆ ↑(G.res ×ˢ G.classes) := by
  rintro ⟨r, C⟩ ⟨⟨D, hD, hDC⟩, -⟩
  have hr : r ∈ G.res := by
    by_contra hr
    rw [G.S_res r hr] at hD
    exact absurd hD (Finset.notMem_empty D)
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hr, G.anc_classes hDC (G.S_classes r hD)⟩)

theorem mem_res_classes {r C : IRI} (h : G.Mem r C) : r ∈ G.res ∧ C ∈ G.classes := by
  have h' : (r, C) ∈ G.phi G.Member := by
    rw [G.phi_member]
    exact h
  exact Finset.mem_product.mp (Finset.mem_coe.mp (G.phi_subset_prod G.Member h'))

/-- Lemma `lem:kg-named-sound`: a member of `C` is a member of every ancestor of `C`, by
coinduction with coherence. -/
theorem mem_of_anc {r C D : IRI} (h : G.Mem r C) (hCD : G.Anc C D) : G.Mem r D := by
  let M' : Set (IRI × IRI) := G.Member ∪ {rd | ∃ C, (rd.1, C) ∈ G.Member ∧ G.Anc C rd.2}
  have hM' : M' ⊆ G.phi M' := by
    rintro ⟨r, D⟩ (hrD | ⟨C, hrC, hCD⟩)
    · have h' : (r, D) ∈ G.phi G.Member := by
        rw [G.phi_member]
        exact hrD
      exact G.phi.monotone Set.subset_union_left h'
    · have h' : (r, C) ∈ G.phi G.Member := by
        rw [G.phi_member]
        exact hrC
      have h := G.mem_phi.mp h'
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨E, hE, hEC⟩ := h.1
        exact ⟨E, hE, G.anc_trans hEC hCD⟩
      · exact G.recTy_mono Set.subset_union_left fun ℓ hℓ ↦ h.2.1 ℓ (G.req_mono hCD hℓ)
      · exact fun κ hκ ↦ G.condTy_mono Set.subset_union_left (h.2.2 κ (G.condReqs_mono hCD hκ))
  exact G.le_member hM' (Or.inr ⟨C, h, hCD⟩)

/-- Proposition `prop:kg-membership-decidable`, decidability for a finite graph: `νΦ` is reached
by the descending iteration `R × C ⊇ Φ(R × C) ⊇ ⋯` within `|R|·|C|` steps, each step a
finite evaluation. -/
theorem member_eq_iterate :
    ∃ k ≤ (G.res ×ˢ G.classes).card, G.Member = G.phi^[k] ↑(G.res ×ˢ G.classes) := by
  obtain ⟨k, hk, h⟩ := gfp_eq_iterate_of_finite G.phi (Finset.finite_toSet (G.res ×ˢ G.classes))
    G.phi_subset_prod
  refine ⟨k, ?_, h⟩
  rwa [Set.ncard_coe_finset] at hk

/-! ### Subsumption of field types -/

/-- Subsumption of field types `⊢ T ⊑ T'`, derived by reflexivity, transitivity, Class-Sub,
Class-Ent, covariance of `List`, Rec-Sub, Join-I, Join-L, and Sing-Sub (Lemma
`lem:kg-value-sub`; the rules of Sections 5.4, 5.5, and 5.7). -/
inductive FSub : FieldType IRI Lit B → FieldType IRI Lit B → Prop
  | refl (T : FieldType IRI Lit B) : FSub T T
  | trans {T U V : FieldType IRI Lit B} : FSub T U → FSub U V → FSub T V
  /-- Class-Sub: declared subclassing. -/
  | classSub {C D : IRI} : G.DeclSub C D → FSub (.cls C) (.cls D)
  /-- Class-Ent: every class is included in `Entity`. -/
  | classEnt {C : IRI} : C ∈ G.classes → FSub (.cls C) .entity
  /-- Covariance of `List`. -/
  | list {T T' : FieldType IRI Lit B} : FSub T T' → FSub (.list T) (.list T')
  /-- Rec-Sub: fewer labels, each at a subtype. -/
  | recSub {labels labels' : Set IRI} {ty ty' : IRI → FieldType IRI Lit B} :
      labels' ⊆ labels → (∀ ℓ ∈ labels', FSub (ty ℓ) (ty' ℓ)) →
      FSub (.rcd labels ty) (.rcd labels' ty')
  /-- Join-I. -/
  | joinI {T : FieldType IRI Lit B} {Ts : List (FieldType IRI Lit B)} : T ∈ Ts → FSub T (.join Ts)
  /-- Join-L. -/
  | joinL {Ts : List (FieldType IRI Lit B)} {U : FieldType IRI Lit B} :
      (∀ T ∈ Ts, FSub T U) → FSub (.join Ts) U
  /-- Sing-Sub: `sing a ⊑ T` when `a : T`. -/
  | singSub {a : Value IRI Lit} {T : FieldType IRI Lit B} : G.VTy G.Member a T → FSub (.sing a) T

/-- Join-Incl, derived from Join-I, Join-L, and transitivity (Section 5.7). -/
theorem FSub.joinIncl {Ts Ts' : List (FieldType IRI Lit B)}
    (h : ∀ T ∈ Ts, ∃ T' ∈ Ts', G.FSub T T') : G.FSub (.join Ts) (.join Ts') :=
  .joinL fun T hT ↦ let ⟨_, hT', hTT'⟩ := h T hT; .trans hTT' (.joinI hT')

/-- Lemma `lem:kg-value-sub`: value typing relative to `νΦ` respects subsumption. -/
theorem vty_of_fsub {T T' : FieldType IRI Lit B} (h : G.FSub T T') :
    ∀ {v : Value IRI Lit}, G.VTy G.Member v T → G.VTy G.Member v T' := by
  induction h with
  | refl T => exact id
  | trans _ _ ih₁ ih₂ => exact fun hv ↦ ih₂ (ih₁ hv)
  | classSub hCD =>
    intro v hv
    cases hv with
    | cls h => exact .cls (G.mem_of_anc h (G.anc_of_declSub hCD))
  | classEnt _ =>
    intro v hv
    cases hv with
    | cls h => exact .entity (G.mem_res_classes h).1
  | list _ ih =>
    intro v hv
    cases hv with
    | list h => exact .list fun w hw ↦ ih (h w hw)
  | recSub hsub _ ih =>
    intro v hv
    cases hv with
    | rcd hex h =>
      exact .rcd (fun ℓ hℓ ↦ hex ℓ (hsub hℓ)) fun ℓ hℓ w hw ↦ ih ℓ hℓ (h ℓ (hsub hℓ) w hw)
  | joinI hT => exact fun hv ↦ .join hT hv
  | joinL _ ih =>
    intro v hv
    cases hv with
    | join hT h => exact ih _ hT h
  | singSub ha =>
    intro v hv
    cases hv with
    | sing => exact ha

/-- Rec-Sub between record types of resources: `R ⊑ R'` when `R'` has fewer labels, each at a
subtype. -/
def RSub (R R' : RecType IRI Lit B) : Prop :=
  R'.labels ⊆ R.labels ∧ ∀ ℓ ∈ R'.labels, G.FSub (R.ty ℓ) (R'.ty ℓ)

/-- Theorem `thm:kg-coherence`: `C ⊑* D` gives `R_C ⊑ R_D` by Width, the field types agreeing
by reflexivity. -/
theorem rsub_RC_of_anc {C D : IRI} (h : G.Anc C D) : G.RSub (G.RC C) (G.RC D) :=
  ⟨G.req_mono h, fun _ _ ↦ .refl _⟩

/-- Record typing respects Rec-Sub, with the same record (Theorem `thm:kg-subsumption-sound`
(1) read at the level of values). -/
theorem recTy_of_rsub {R R' : RecType IRI Lit B} (h : G.RSub R R')
    {ρ : IRI → Option (Value IRI Lit)} (hρ : G.RecTy G.Member ρ R) : G.RecTy G.Member ρ R' :=
  fun ℓ hℓ ↦ let ⟨v, hv, hT⟩ := hρ ℓ (h.1 hℓ); ⟨v, hv, G.vty_of_fsub (h.2 ℓ hℓ) hT⟩

/-! ### Refinement -/

/-- `r : R ∧ ⋀ S` (`def:kg-refinement`): `ρ_r :_{νΦ} R` and `r : D` for every `D ∈ S`. -/
def RefMem (R : RecType IRI Lit B) (S : Set IRI) (r : IRI) : Prop :=
  G.RecTy G.Member (G.rho r) R ∧ ∀ D ∈ S, G.Mem r D

/-- Theorem `thm:kg-refinement-sound`: Ref-Sub is sound, with the same resource and record. -/
theorem refMem_of_sub {R R' : RecType IRI Lit B} {S S' : Set IRI} (hR : G.RSub R R')
    (hS : ∀ D' ∈ S', ∃ D ∈ S, G.Anc D D') {r : IRI} (h : G.RefMem R S r) : G.RefMem R' S' r :=
  ⟨G.recTy_of_rsub hR h.1, fun D' hD' ↦
    let ⟨D, hD, hDD'⟩ := hS D' hD'; G.mem_of_anc (h.2 D hD) hDD'⟩

/-! ### Admissible width and validity -/

/-- The record of `r` is admissible (`def:kg-admissible`): every property it carries is
declared, and `r` is a member of the property's domain when one is declared. -/
def Admissible (r : IRI) : Prop :=
  ∀ p v, G.rho r p = some v → p ∈ G.props ∧ ∀ D, G.dom p = some D → G.Mem r D

/-- `r` is valid (`def:kg-admissible`): admissible, every carried value of its field type, and
a member of each declared class. -/
def Valid (r : IRI) : Prop :=
  G.Admissible r ∧ (∀ p v, G.rho r p = some v → G.VTy G.Member v (G.ty p)) ∧
    ∀ D ∈ G.S r, G.Mem r D

/-- A graph is valid when each of its resources is. -/
def ValidGraph : Prop :=
  ∀ r ∈ G.res, G.Valid r

/-- The own record type `R_r = ⟨p : τ_p | p ∈ labels(ρ_r)⟩` of a resource (`def:kg-refinement`). -/
def ownRecType (r : IRI) : RecType IRI Lit B :=
  ⟨{p | ∃ v, G.rho r p = some v}, G.ty⟩

/-- Proposition `prop:kg-resource-type`, first claim: a valid resource inhabits
`R_r ∧ ⋀ S_r`. -/
theorem refMem_own_of_valid {r : IRI} (h : G.Valid r) : G.RefMem (G.ownRecType r) ↑(G.S r) r :=
  ⟨fun p hp ↦ by
    obtain ⟨v, hv⟩ := hp
    exact ⟨v, hv, h.2.1 p v hv⟩, fun D hD ↦ h.2.2 D (Finset.mem_coe.mp hD)⟩

/-- Proposition `prop:kg-resource-type`, second claim: a resource declared in `C` whose record
inhabits `R_C` structurally inhabits `R_C ∧ C`. -/
theorem refMem_RC_of_declared {r C : IRI} (hC : C ∈ G.S r) (h : G.Structural G.Member r C) :
    G.RefMem (G.RC C) {C} r :=
  ⟨h.1, fun D hD ↦ by
    rw [Set.mem_singleton_iff.mp hD]
    exact G.mem_iff.mpr ⟨⟨C, hC, G.anc_refl C⟩, h⟩⟩

/-! ### Enumerations -/

/-- `En(V) = sing v₁ ∨ ⋯ ∨ sing vₙ`, the singletons formed over `IRI` (Section 5.7). -/
def En (V : List IRI) : FieldType IRI Lit B :=
  .join (V.map fun i ↦ .sing (.ref i))

/-- Proposition `prop:kg-enum-subset` (1): `a : En(V)` iff `a` is an IRI in `V`. -/
theorem vty_en_iff {M : Set (IRI × IRI)} {v : Value IRI Lit} {V : List IRI} :
    G.VTy M v (En V) ↔ ∃ i ∈ V, v = .ref i := by
  constructor
  · intro h
    cases h with
    | join hT hv =>
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hT
      cases hv with
      | sing => exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact .join (List.mem_map.mpr ⟨i, hi, rfl⟩) (.sing _)

/-- Proposition `prop:kg-enum-subset` (2): `En(V) ⊑ IRI`, with identity coercion. -/
theorem fsub_en_iri (V : List IRI) : G.FSub (En V) .iri :=
  .joinL fun T hT ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hT
    exact .singSub (.iri i)

/-- Proposition `prop:kg-enum-subset` (3): `V ⊆ V'` gives `En(V) ⊑ En(V')`. -/
theorem fsub_en_mono {V V' : List IRI} (h : V ⊆ V') : G.FSub (En V) (En V') :=
  FSub.joinIncl G fun T hT ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hT
    exact ⟨_, List.mem_map.mpr ⟨i, h hi, rfl⟩, .refl _⟩

end KGraph

end Eigenius.KG
