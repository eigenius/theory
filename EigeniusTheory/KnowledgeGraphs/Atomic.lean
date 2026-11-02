module

public import EigeniusTheory.KnowledgeGraphs.Graph

/-!
# Mapping Atomic Data

Chapter 5, Appendix 5.A (`def:kg-atomic-valid`, `def:kg-atomic-map`, `thm:kg-atomic-sound`).

An Atomic Data store has resources with their classes and property maps, and its `Property` and
`Class` resources form its schema. The mapping `𝒜` reads it as a knowledge graph without
subclassing and without domains: the field type of a property is the basic type of its datatype,
the class type of its `classtype` or `Entity`, a list of that for `resourceArray`, met with the
enumeration of its `allows-only` values. A closed, Atomic-valid store maps to a valid graph in
which every resource is a member of each of its classes, by coinduction with the declared
classes as the candidate relation. The faithfulness conjecture `conj:kg-atomic-faithful` is not
stated.
-/

@[expose] public section

namespace Eigenius.KG

/-- An Atomic Data datatype as the mapping reads it: a literal datatype, `atomicURL`, or
`resourceArray`. -/
inductive ADatatype (B : Type) : Type
  /-- A literal datatype. -/
  | literal (b : B)
  /-- A reference to a resource. -/
  | atomicURL
  /-- A list of references. -/
  | resourceArray

/-- An Atomic Data store (Appendix 5.A, The mapping): resources with their `isA` classes and
property maps, the `Property` resources with `datatype`, `classtype`, and `allows-only`, and the
`Class` resources with `requires` and `recommends`. -/
structure AtomicStore (IRI Lit B : Type) where
  /-- The resources, by subject URL. -/
  res : Finset IRI
  /-- The `isA` classes of a resource. -/
  isA : IRI → Finset IRI
  /-- The property map of a resource. -/
  val : IRI → IRI → Option (Value IRI Lit)
  /-- The `Property` resources. -/
  props : Finset IRI
  /-- The `Class` resources. -/
  classes : Finset IRI
  props_subset : props ⊆ res
  classes_subset : classes ⊆ res
  isA_classes : ∀ r, isA r ⊆ classes
  isA_res : ∀ r, r ∉ res → isA r = ∅
  /-- The `datatype` of a property. -/
  datatype : IRI → ADatatype B
  /-- The `classtype` of a property, for URL values. -/
  classtype : IRI → Option IRI
  classtype_classes : ∀ p K, classtype p = some K → K ∈ classes
  /-- The `allows-only` values of a property. -/
  allowsOnly : IRI → Option (List IRI)
  /-- The `requires` of a class. -/
  requires : IRI → Finset IRI
  /-- The `recommends` of a class. -/
  recommends : IRI → Finset IRI
  /-- Conformance of literals to literal datatypes. -/
  litOf : B → Lit → Prop

namespace AtomicStore

variable {IRI Lit B : Type} (S : AtomicStore IRI Lit B)

/-! ### The mapping -/

/-- The type of a single URL value of `p`: its `classtype`, or `Entity`. -/
def urlType (p : IRI) : FieldType IRI Lit B :=
  match S.classtype p with
  | some K => .cls K
  | none => .entity

/-- The type of one value of `p` before `allows-only`: the basic type of a literal datatype, or
the URL type. -/
def elemType (p : IRI) : FieldType IRI Lit B :=
  match S.datatype p with
  | .literal b => .basic b
  | .atomicURL => S.urlType p
  | .resourceArray => S.urlType p

/-- The element type met with `En(V)` when `allows-only V` is present. -/
def allowedType (p : IRI) : FieldType IRI Lit B :=
  match S.allowsOnly p with
  | some V => .meet (S.elemType p) (KGraph.En V)
  | none => S.elemType p

/-- The field type `τ_p` of the mapping (`def:kg-atomic-map`): a list of the allowed element type
for `resourceArray`, the allowed element type otherwise. -/
def fieldType (p : IRI) : FieldType IRI Lit B :=
  match S.datatype p with
  | .resourceArray => .list (S.allowedType p)
  | _ => S.allowedType p

/-- The graph `𝒜(S)` (`def:kg-atomic-map`): no parents, no equivalences, no domains, no
conditional requirements. -/
def toGraph : KGraph IRI Lit B where
  res := S.res
  props := S.props
  classes := S.classes
  props_subset := S.props_subset
  classes_subset := S.classes_subset
  ty := S.fieldType
  dom _ := none
  req₀ := S.requires
  recm := S.recommends
  par _ := ∅
  par_classes _ := Finset.empty_subset _
  equivDecls := ∅
  equivDecls_classes _ h := h.elim
  cond _ := ∅
  rho := S.val
  S := S.isA
  S_classes := S.isA_classes
  S_res := S.isA_res
  litOf := S.litOf

/-- Atomic Data has no subclassing: `⊑*` is the identity. -/
theorem toGraph_anc_iff {C D : IRI} : S.toGraph.Anc C D ↔ C = D := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ h _ =>
      rcases h with h | ⟨E, hE, -⟩
      · exact absurd h (Finset.notMem_empty _)
      · exact hE.elim
  · rintro rfl
    exact S.toGraph.anc_refl C

/-- The requirements of a class of `𝒜(S)` are its `requires`. -/
theorem toGraph_req (K : IRI) : S.toGraph.Req K = ↑(S.requires K) := by
  ext p
  constructor
  · rintro ⟨D, hD, hp⟩
    rw [S.toGraph_anc_iff.mp hD]
    exact hp
  · intro hp
    exact ⟨K, S.toGraph.anc_refl K, hp⟩

/-! ### Atomic validity -/

/-- The URLs occurring in a value, at the top or in a list. -/
inductive Urls : Value IRI Lit → IRI → Prop
  | ref (u : IRI) : Urls (.ref u) u
  | list {vs : List (Value IRI Lit)} {w : Value IRI Lit} {u : IRI} :
      w ∈ vs → Urls w u → Urls (.list vs) u

/-- A value lies in the allowed values `V`: a URL in `V`, or a list of such. -/
inductive Allowed (V : List IRI) : Value IRI Lit → Prop
  | ref {u : IRI} : u ∈ V → Allowed V (.ref u)
  | list {vs : List (Value IRI Lit)} : (∀ w ∈ vs, Allowed V w) → Allowed V (.list vs)

/-- (A3): a value conforms to the `datatype` of its property. -/
def Conforms (p : IRI) (v : Value IRI Lit) : Prop :=
  match S.datatype p with
  | .literal b => ∃ l, v = .lit l ∧ S.litOf b l
  | .atomicURL => ∃ u, v = .ref u
  | .resourceArray => ∃ us : List IRI, v = .list (us.map .ref)

/-- Atomic validity of a resource (`def:kg-atomic-valid`, (A1) to (A5)). -/
def AtomicValid (r : IRI) : Prop :=
  (∀ p v, S.val r p = some v → p ∈ S.props) ∧
  (∀ K ∈ S.isA r, ∀ p ∈ S.requires K, ∃ v, S.val r p = some v) ∧
  (∀ p v, S.val r p = some v → S.Conforms p v) ∧
  (∀ p v, S.val r p = some v → ∀ K', S.classtype p = some K' → ∀ u, Urls v u → K' ∈ S.isA u) ∧
  (∀ p v, S.val r p = some v → ∀ V, S.allowsOnly p = some V → Allowed V v)

/-- The store is closed (`def:kg-atomic-valid`): every URL in a value is the subject of a
resource. -/
def Closed : Prop :=
  ∀ r p v, S.val r p = some v → ∀ u, Urls v u → u ∈ S.res

/-! ### Soundness -/

variable [DecidableEq IRI]

/-- The candidate relation `M₀ = {(r, K) | K ∈ isA(r)}`. -/
def declaredRel : Set (IRI × IRI) :=
  {rK | rK.2 ∈ S.isA rK.1}

/-- A URL value of `p` has the URL type relative to `M₀`. -/
theorem vty_urlType {r p : IRI} {v : Value IRI Lit} (hc : S.Closed) (hv : S.val r p = some v)
    (h4 : ∀ K', S.classtype p = some K' → ∀ u, Urls v u → K' ∈ S.isA u) {u : IRI}
    (hu : Urls v u) : S.toGraph.VTy S.declaredRel (.ref u) (S.urlType p) := by
  unfold urlType
  rcases hK : S.classtype p with _ | K
  · exact .entity (hc r p v hv u hu)
  · exact .cls (h4 K hK u hu)

/-- A value of `p` has the allowed element type relative to `M₀`, when it is a URL. -/
theorem vty_allowedType_ref {r p : IRI} {v : Value IRI Lit} (hc : S.Closed)
    (hv : S.val r p = some v) (h4 : ∀ K', S.classtype p = some K' → ∀ u, Urls v u → K' ∈ S.isA u)
    (hd : ∀ b, S.datatype p ≠ .literal b)
    {u : IRI} (hu : Urls v u) (hall : ∀ V, S.allowsOnly p = some V → u ∈ V) :
    S.toGraph.VTy S.declaredRel (.ref u) (S.allowedType p) := by
  have helem : S.toGraph.VTy S.declaredRel (.ref u) (S.elemType p) := by
    unfold elemType
    rcases hdt : S.datatype p with b | _ | _
    · exact absurd hdt (hd b)
    · exact S.vty_urlType hc hv h4 hu
    · exact S.vty_urlType hc hv h4 hu
  unfold allowedType
  rcases hV : S.allowsOnly p with _ | V
  · exact helem
  · exact .meet helem (S.toGraph.vty_en_iff.mpr ⟨u, hall V hV, rfl⟩)

/-- Every value of a property of a closed, Atomic-valid resource has the property's field type
relative to `M₀`: by cases on the datatype, with (A3) to (A5) and closedness. -/
theorem vty_fieldType {r : IRI} (hc : S.Closed) (hr : S.AtomicValid r) {p : IRI}
    {v : Value IRI Lit} (hv : S.val r p = some v) :
    S.toGraph.VTy S.declaredRel v (S.fieldType p) := by
  obtain ⟨-, -, h3, h4, h5⟩ := hr
  have h3p := h3 p v hv
  have h4p := h4 p v hv
  have h5p := h5 p v hv
  unfold fieldType
  unfold Conforms at h3p
  rcases hdt : S.datatype p with b | _ | _
  · -- a literal: the allowed type is the element type, since `En(V)` has no literal values
    rw [hdt] at h3p
    obtain ⟨l, rfl, hl⟩ := h3p
    unfold allowedType
    rcases hV : S.allowsOnly p with _ | V
    · unfold elemType
      rw [hdt]
      exact .basic hl
    · exfalso
      cases h5p V hV
  · rw [hdt] at h3p
    obtain ⟨u, rfl⟩ := h3p
    exact S.vty_allowedType_ref hc hv h4p (fun b h ↦ by rw [hdt] at h; cases h) (.ref u)
      fun V hV ↦ by
        cases h5p V hV with
        | ref h => exact h
  · rw [hdt] at h3p
    obtain ⟨us, rfl⟩ := h3p
    refine .list fun w hw ↦ ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    exact S.vty_allowedType_ref hc hv h4p (fun b h ↦ by rw [hdt] at h; cases h)
      (.list hw (.ref u)) fun V hV ↦ by
        cases h5p V hV with
        | list h =>
          cases h _ hw with
          | ref h' => exact h'

/-- Theorem `thm:kg-atomic-sound`, the coinductive step: `M₀ ⊆ Φ(M₀)` for a closed store of
Atomic-valid resources. -/
theorem declaredRel_le_phi (hc : S.Closed) (hv : ∀ r ∈ S.res, S.AtomicValid r) :
    S.declaredRel ⊆ S.toGraph.phi S.declaredRel := by
  rintro ⟨r, K⟩ hrK
  have hK : K ∈ S.isA r := hrK
  have hr : r ∈ S.res := by
    by_contra hr
    rw [S.isA_res r hr] at hK
    exact absurd hK (Finset.notMem_empty K)
  have hval := hv r hr
  refine ⟨⟨K, hK, S.toGraph.anc_refl K⟩, fun p hp ↦ ?_, fun κ hκ ↦ ?_⟩
  · have hp' : p ∈ S.requires K := by
      have hp'' : p ∈ S.toGraph.Req K := hp
      rw [S.toGraph_req] at hp''
      exact Finset.mem_coe.mp hp''
    obtain ⟨v, hv'⟩ := hval.2.1 K hK p hp'
    exact ⟨v, hv', S.vty_fieldType hc hval hv'⟩
  · obtain ⟨D, -, hκ⟩ := hκ
    exact hκ.elim

/-- Theorem `thm:kg-atomic-sound`: in a closed store of Atomic-valid resources, every resource is
a member of each of its classes. -/
theorem mem_of_isA (hc : S.Closed) (hv : ∀ r ∈ S.res, S.AtomicValid r) {r K : IRI}
    (hK : K ∈ S.isA r) : S.toGraph.Mem r K :=
  S.toGraph.le_member (S.declaredRel_le_phi hc hv) hK

/-- Theorem `thm:kg-atomic-sound`: `𝒜(S)` is a valid graph. -/
theorem toGraph_valid (hc : S.Closed) (hv : ∀ r ∈ S.res, S.AtomicValid r) :
    S.toGraph.ValidGraph := by
  intro r hr
  have hval := hv r hr
  have hle : S.declaredRel ⊆ S.toGraph.Member := S.toGraph.le_member (S.declaredRel_le_phi hc hv)
  refine ⟨fun p v hpv ↦ ⟨hval.1 p v hpv, fun D hD ↦ by simp [toGraph] at hD⟩, fun p v hpv ↦ ?_,
    fun D hD ↦ S.mem_of_isA hc hv hD⟩
  exact S.toGraph.vty_mono hle (S.vty_fieldType hc hval hpv)

/-- Theorem `thm:kg-atomic-sound`, the last claim: each resource inhabits
`R_r ∧ ⋀ isA(r)` (Proposition `prop:kg-resource-type`). -/
theorem refMem_own (hc : S.Closed) (hv : ∀ r ∈ S.res, S.AtomicValid r) {r : IRI}
    (hr : r ∈ S.res) : S.toGraph.RefMem (S.toGraph.ownRecType r) ↑(S.isA r) r :=
  S.toGraph.refMem_own_of_valid (S.toGraph_valid hc hv r hr)

end AtomicStore

end Eigenius.KG
