module

public import Mathlib.Order.FixedPoints
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import EigeniusTheory.Justification.Support

/-!
# Well-foundedness

Chapter 3, Section 3.7 (`def:jl-chain-state`, `def:jl-wellfounded`, `thm:jl-wf-cycle`,
`def:jl-edge-check`, `thm:jl-wf-sum`).

A chain state carries finitely many resources over a constant specification; a derived
resource carries a justification term and the proposition it justifies. The operator `Φ`
collects the derived resources with an alternative that rests on primitive resources and on
derived resources already collected; the chain state is well-founded when every derived
resource lies in the least fixed point `WF`. Failure is circularity: outside `WF`, every
alternative passes through a derived resource outside `WF`, and following such leaves is
eventually periodic. The edge check, acyclicity of the reference graph, is well-foundedness of
the reference relation; it implies well-foundedness of the state, which Sum preserves, and it
rejects a well-founded state whose term cites its own resource in one summand.
-/

@[expose] public section

namespace Eigenius

/-- A chain state (`def:jl-chain-state`): resources `R` over a constant specification, the
derived ones `D ⊆ R` carrying a term `j_r` and a proposition `P_r ∈ Evid(j_r)`. The term and
the proposition of a primitive resource are unused. -/
structure ChainState (K : PropositionSystem) (Name : Type) where
  /-- The constant specification. -/
  cs : ConstantSpec K Name
  /-- The resources `R`. -/
  res : Finset Name
  /-- The derived resources `D`. -/
  derived : Finset Name
  /-- Derived resources are resources. -/
  derived_subset : derived ⊆ res
  /-- The term `j_r` of a resource. -/
  term : Name → JTerm Name K.Term
  /-- The proposition `P_r` of a resource. -/
  prop : Name → K.Prp
  /-- `P_r ∈ Evid(j_r)` for a derived resource. -/
  evid_term : ∀ r ∈ derived, prop r ∈ cs.evid (term r)

namespace ChainState

variable {K : PropositionSystem} {Name : Type} [DecidableEq Name] (S : ChainState K Name)

/-! ### The operator `Φ` and its least fixed point -/

/-- `res(a) ∩ D ⊆ W`: the derived resources of the alternative `a` lie in `W`. -/
def RestsOn (a : Finset (Leaf Name)) (W : Set Name) : Prop :=
  ∀ l ∈ a, l.res ∈ S.derived → l.res ∈ W

/-- The operator `Φ(W) = {r ∈ D | ∃ a ∈ supp(j_r, P_r). res(a) ∩ D ⊆ W}` (`def:jl-wellfounded`),
monotone in `W`. -/
def phi : Set Name →o Set Name where
  toFun W := {r | r ∈ S.derived ∧ ∃ a ∈ S.cs.supp (S.term r) (S.prop r), S.RestsOn a W}
  monotone' := by
    rintro W W' hW r ⟨hr, a, ha, h⟩
    exact ⟨hr, a, ha, fun l hl hd ↦ hW (h l hl hd)⟩

theorem mem_phi {W : Set Name} {r : Name} :
    r ∈ S.phi W ↔ r ∈ S.derived ∧ ∃ a ∈ S.cs.supp (S.term r) (S.prop r), S.RestsOn a W :=
  Iff.rfl

/-- `WF`, the least fixed point of `Φ` (`def:jl-wellfounded`). -/
def WF : Set Name :=
  S.phi.lfp

/-- `WF = Φ(WF)`. -/
theorem phi_WF : S.phi S.WF = S.WF :=
  S.phi.map_lfp

/-- `WF ⊆ D`. -/
theorem WF_subset_derived : S.WF ⊆ S.derived :=
  S.phi.lfp_le fun _ hr ↦ hr.1

/-- The chain state is well-founded when `D = WF` (`def:jl-wellfounded`). -/
def WellFounded : Prop :=
  (S.derived : Set Name) = S.WF

/-- Well-foundedness is `D ⊆ WF`, since `WF ⊆ D` always holds. -/
theorem wellFounded_iff : S.WellFounded ↔ ∀ r ∈ S.derived, r ∈ S.WF := by
  constructor
  · intro h r hr
    have h' : (S.derived : Set Name) = S.WF := h
    exact h' ▸ Finset.mem_coe.mpr hr
  · intro h
    exact Set.Subset.antisymm (fun r hr ↦ h r (Finset.mem_coe.mp hr)) S.WF_subset_derived

open Classical in
/-- The well-founded alternatives `supp^WF(j, P)` (Section 3.7, Stability), over which the
queries are evaluated after a change of the constant specification. -/
noncomputable def suppWF (j : JTerm Name K.Term) (P : K.Prp) : Finset (Finset (Leaf Name)) :=
  (S.cs.supp j P).filter fun a ↦ S.RestsOn a S.WF

/-! ### Failure is circularity -/

/-- Lemma `thm:jl-wf-cycle`, first statement: for `r ∈ D ∖ WF`, every alternative of
`supp(j_r, P_r)` contains a leaf whose resource lies in `D ∖ WF`. -/
theorem exists_leaf_notMem_WF {r : Name} (hr : r ∈ S.derived) (hWF : r ∉ S.WF)
    {a : Finset (Leaf Name)} (ha : a ∈ S.cs.supp (S.term r) (S.prop r)) :
    ∃ l ∈ a, l.res ∈ S.derived ∧ l.res ∉ S.WF := by
  by_contra h
  apply hWF
  rw [← S.phi_WF]
  exact ⟨hr, a, ha, fun l hl hd ↦ by_contra fun hw ↦ h ⟨l, hl, hd, hw⟩⟩

/-- Lemma `thm:jl-wf-cycle`, second statement: choosing one such leaf per resource gives a
function `f` on `D ∖ WF`, whose iteration from `r` stays in `D ∖ WF` and is eventually periodic,
so following the chosen leaves from `r` reaches a cycle in `D ∖ WF`. -/
theorem exists_cycle {r : Name} (hr : r ∈ S.derived) (hWF : r ∉ S.WF) :
    ∃ f : Name → Name,
      (∀ r' ∈ S.derived, r' ∉ S.WF → f r' ∈ S.derived ∧ f r' ∉ S.WF ∧
        ∃ a ∈ S.cs.supp (S.term r') (S.prop r'), ∃ l ∈ a, l.res = f r') ∧
      (∀ n, f^[n] r ∈ S.derived ∧ f^[n] r ∉ S.WF) ∧
      ∃ m n, m < n ∧ f^[m] r = f^[n] r := by
  classical
  have : Nonempty Name := ⟨r⟩
  have hchoice : ∀ r', r' ∈ S.derived → r' ∉ S.WF → ∃ r'', r'' ∈ S.derived ∧ r'' ∉ S.WF ∧
      ∃ a ∈ S.cs.supp (S.term r') (S.prop r'), ∃ l ∈ a, l.res = r'' := by
    intro r' hr' hWF'
    obtain ⟨a, ha⟩ := (S.cs.supp_nonempty_iff _ _).mpr (S.evid_term r' hr')
    obtain ⟨l, hl, hd, hw⟩ := S.exists_leaf_notMem_WF hr' hWF' ha
    exact ⟨l.res, hd, hw, a, ha, l, hl, rfl⟩
  choose! f hf using hchoice
  have horbit : ∀ n, f^[n] r ∈ S.derived ∧ f^[n] r ∉ S.WF := by
    intro n
    induction n with
    | zero => exact ⟨hr, hWF⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hf _ ih.1 ih.2).1, (hf _ ih.1 ih.2).2.1⟩
  refine ⟨f, hf, horbit, ?_⟩
  have hmaps : Set.MapsTo (fun n ↦ f^[n] r) Set.univ ((S.derived : Set Name) \ S.WF) :=
    fun n _ ↦ ⟨Finset.mem_coe.mpr (horbit n).1, (horbit n).2⟩
  obtain ⟨m, -, n, -, hmn, h⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo hmaps
    (S.derived.finite_toSet.subset Set.sdiff_subset)
  rcases Nat.lt_or_gt_of_ne hmn with h' | h'
  · exact ⟨m, n, h', h⟩
  · exact ⟨n, m, h', h.symm⟩

/-! ### The edge check -/

/-- The reference graph (`def:jl-edge-check`): `Ref r' r` is an edge `r → r'`, for `r ∈ D` and
`r' ∈ res(cited(j_r)) ∩ D`. -/
def Ref (r' r : Name) : Prop :=
  r ∈ S.derived ∧ r' ∈ S.derived ∧ ∃ l ∈ ConstantSpec.cited (S.term r), l.res = r'

/-- The edge check (`def:jl-edge-check`): the reference graph is acyclic. -/
def EdgeCheck : Prop :=
  ∀ r, ¬ Relation.TransGen S.Ref r r

/-- On the finite set `D`, acyclicity of the reference graph is well-foundedness of the
reference relation. -/
theorem edgeCheck_iff_wellFounded : S.EdgeCheck ↔ _root_.WellFounded S.Ref := by
  constructor
  · intro hac
    let Ref' : S.derived → S.derived → Prop := fun x y ↦ S.Ref x.1 y.1
    have : Std.Irrefl (Relation.TransGen Ref') :=
      ⟨fun x h ↦ hac x.1 (Relation.TransGen.lift Subtype.val (fun _ _ h ↦ h) x x h)⟩
    have hwf' : _root_.WellFounded Ref' :=
      Subrelation.wf (fun h ↦ Relation.TransGen.single h)
        (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen Ref'))
    have key : ∀ x : S.derived, Acc Ref' x → Acc S.Ref x.1 := by
      intro x hx
      induction hx with
      | intro x _ ih => exact Acc.intro x.1 fun r' h ↦ ih ⟨r', h.2.1⟩ h
    refine ⟨fun r ↦ ?_⟩
    by_cases hr : r ∈ S.derived
    · exact key ⟨r, hr⟩ (hwf'.apply _)
    · exact Acc.intro r fun r' h ↦ absurd h.1 hr
  · intro hwf r hcyc
    exact hwf.transGen.irrefl.irrefl r hcyc

/-- Theorem `thm:jl-wf-sum` (1): a chain state that passes the edge check is well-founded. -/
theorem wellFounded_of_edgeCheck (h : S.EdgeCheck) : S.WellFounded := by
  rw [wellFounded_iff]
  have hwf := S.edgeCheck_iff_wellFounded.mp h
  intro r
  refine hwf.induction (C := fun r ↦ r ∈ S.derived → r ∈ S.WF) r ?_
  intro r ih hr
  obtain ⟨a, ha⟩ := (S.cs.supp_nonempty_iff _ _).mpr (S.evid_term r hr)
  rw [← S.phi_WF]
  refine ⟨hr, a, ha, fun l hl hd ↦ ih l.res ⟨hr, hd, l, ?_, rfl⟩ hd⟩
  exact List.mem_toFinset.mpr (S.cs.admitted_mem_of_mem_supp ha l hl).2

/-- The chain state with `j_r` replaced by `sum(j_r, t)` (Theorem `thm:jl-wf-sum` (2)). -/
def sumAt (r : Name) (t : JTerm Name K.Term) : ChainState K Name where
  cs := S.cs
  res := S.res
  derived := S.derived
  derived_subset := S.derived_subset
  term := Function.update S.term r (.sum (S.term r) t)
  prop := S.prop
  evid_term r' hr' := by
    by_cases h : r' = r
    · subst h
      rw [Function.update_self]
      exact S.cs.mem_evid_sum.mpr (Or.inl (S.evid_term r' hr'))
    · rw [Function.update_of_ne h]
      exact S.evid_term r' hr'

/-- Replacing a term by a sum enlarges `Φ`. -/
theorem phi_le_phi_sumAt (r : Name) (t : JTerm Name K.Term) (W : Set Name) :
    S.phi W ≤ (S.sumAt r t).phi W := by
  rintro r' ⟨hr', a, ha, hW⟩
  refine ⟨hr', a, ?_, hW⟩
  show a ∈ S.cs.supp (Function.update S.term r (.sum (S.term r) t) r') (S.prop r')
  by_cases h : r' = r
  · subst h
    rw [Function.update_self, ConstantSpec.supp_sum]
    exact Finset.mem_union_left _ ha
  · rw [Function.update_of_ne h]
    exact ha

/-- Theorem `thm:jl-wf-sum` (2): Sum preserves well-foundedness. -/
theorem wellFounded_sumAt (h : S.WellFounded) (r : Name) (t : JTerm Name K.Term) :
    (S.sumAt r t).WellFounded := by
  rw [wellFounded_iff] at h ⊢
  intro r' hr'
  have hle : S.WF ≤ (S.sumAt r t).WF :=
    S.phi.lfp_le ((S.phi_le_phi_sumAt r t _).trans (le_of_eq (S.sumAt r t).phi_WF))
  exact hle (h r' hr')

end ChainState

/-! ### A well-founded chain state that the edge check rejects -/

namespace ChainState.Example

/-- The proposition system of the example: `false` is the proposition `P` and `true` is
`P ⇒ P`; there are no universal propositions and no typed instances. -/
def exK : PropositionSystem where
  Prp := Bool
  Term := Unit
  Ty := Unit
  impl? := fun F ↦ if F then some (false, false) else none
  pi? := fun _ ↦ none
  HasType := fun _ _ ↦ False
  Provable := fun _ ↦ True
  provable_app := fun _ _ _ ↦ trivial
  provable_inst := fun _ _ _ ↦ trivial

/-- The admitted leaves: `λ₀ = obs(0)` and `λ = decl(1)` with `P`, `δ = decl(2)` with `P ⇒ P`. -/
def exAdmitted : Finset (Leaf (Fin 3)) :=
  {(.obs, 0), (.decl, 1), (.decl, 2)}

/-- The proposition of each resource. -/
def exProp (r : Fin 3) : Bool :=
  decide (r = 2)

/-- The constant specification of the example. -/
def exCS : ConstantSpec exK (Fin 3) where
  cs l := if l ∈ exAdmitted then some (exProp l.res) else none
  res_unique k k' r P P' h h' := by
    split_ifs at h h'
    simp_all
  ver_provable _ _ _ := trivial

/-- `λ₀` is admitted with `P`. -/
theorem exCS_obs : exCS.cs (.obs, 0) = some false :=
  rfl

/-- `λ` is admitted with `P`. -/
theorem exCS_decl : exCS.cs (.decl, 1) = some false :=
  rfl

/-- `j_r = sum(λ₀, app(δ, λ))`, whose second summand cites `r` itself. -/
def exTerm : JTerm (Fin 3) Unit :=
  .sum (.obs 0) (.app (.decl 2) (.decl 1))

/-- The chain state: `0` and `2` primitive, `1` derived with `j_r` and `P`. -/
def exState : ChainState exK (Fin 3) where
  cs := exCS
  res := {0, 1, 2}
  derived := {1}
  derived_subset := by decide
  term _ := exTerm
  prop _ := false
  evid_term _ _ :=
    exCS.mem_evid_sum.mpr (Or.inl ((exCS.mem_evid_leaf (l := (.obs, 0))).mpr exCS_obs))

/-- `{λ₀} ∈ supp(j_r, P)` rests on the primitive resource `0`, so `r ∈ Φ(∅) ⊆ WF`. -/
theorem exState_wellFounded : exState.WellFounded := by
  rw [ChainState.wellFounded_iff]
  intro r hr
  have hr1 : r = 1 := Finset.mem_singleton.mp hr
  subst hr1
  rw [← exState.phi_WF]
  refine ⟨hr, {(.obs, 0)}, ?_, ?_⟩
  · exact exCS.mem_supp_sum.mpr
      (Or.inl ((exCS.mem_supp_leaf (l := (.obs, 0))).mpr ⟨exCS_obs, rfl⟩))
  · intro l hl hd
    rw [Finset.mem_singleton] at hl
    subst hl
    exact absurd hd (by simp [exState, Leaf.res])

/-- The reference graph has the loop `1 → 1`. -/
theorem exState_ref_self : exState.Ref 1 1 :=
  ⟨Finset.mem_singleton_self 1, Finset.mem_singleton_self 1, (.decl, 1),
    List.mem_toFinset.mpr (by simp [exState, exTerm, JTerm.leaves]), rfl⟩

theorem exState_not_edgeCheck : ¬ exState.EdgeCheck :=
  fun h ↦ h 1 (Relation.TransGen.single exState_ref_self)

/-- Theorem `thm:jl-wf-sum` (3): a well-founded chain state that the edge check rejects. -/
theorem exists_wellFounded_not_edgeCheck :
    ∃ S : ChainState exK (Fin 3), S.WellFounded ∧ ¬ S.EdgeCheck :=
  ⟨exState, exState_wellFounded, exState_not_edgeCheck⟩

end ChainState.Example

end Eigenius
