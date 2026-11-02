module

public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Minimal
public import EigeniusTheory.Justification.Evidence

/-!
# Support relative to a proposition

Chapter 3, Section 3.6 (`def:jl-support`, `thm:jl-supp-nonempty`, `def:jl-term-support`,
`thm:jl-refines`, `thm:jl-phantom`, `def:jl-queries`, `def:jl-valuation`,
`thm:jl-lattice-hom`, `thm:jl-verified-factive`).

Support determines the leaves on which a justification of `P` rests: a finite set of
alternatives, each a finite set of admitted leaves of the term. It refines the term support,
which ignores the proposition, and it excludes phantom summands. Queries are evaluated through
the lattice valuation `h_v`, which is a homomorphism for union and the product of alternatives
and is invariant under absorption. An all-verified alternative yields a kernel proof.
-/

@[expose] public section

namespace Eigenius

namespace PropositionSystem

variable {K : PropositionSystem} {Name : Type} [DecidableEq Name]

/-- The alternatives for `P` in `app s t` contributed by a member `F` of `Evid(s)`, given the
supports `sS` of `s` and `sT` of `t`. -/
def suppApp (evT : Finset K.Prp) (sS sT : K.Prp → Finset (Finset (Leaf Name))) (P F : K.Prp) :
    Finset (Finset (Leaf Name)) :=
  match K.impl? F with
  | some (A, B) => if B = P ∧ A ∈ evT then Finset.image₂ (· ∪ ·) (sS F) (sT A) else ∅
  | none => ∅

/-- The alternatives for `P` in `inst j a` contributed by a member `F` of `Evid(j)`. -/
def suppInst (a : K.Term) (sJ : K.Prp → Finset (Finset (Leaf Name))) (P F : K.Prp) :
    Finset (Finset (Leaf Name)) :=
  match K.pi? F with
  | some (T, B) => if K.HasType a T ∧ B a = P then sJ F else ∅
  | none => ∅

theorem mem_suppApp {evT : Finset K.Prp} {sS sT : K.Prp → Finset (Finset (Leaf Name))}
    {P F : K.Prp} {c : Finset (Leaf Name)} :
    c ∈ suppApp evT sS sT P F ↔
      ∃ A, K.impl? F = some (A, P) ∧ A ∈ evT ∧ ∃ a ∈ sS F, ∃ b ∈ sT A, a ∪ b = c := by
  unfold suppApp
  cases h : K.impl? F with
  | none => simp
  | some AB =>
    obtain ⟨A, B⟩ := AB
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro hmem
      split_ifs at hmem with hc
      · obtain ⟨rfl, hA⟩ := hc
        exact ⟨A, ⟨rfl, rfl⟩, hA, Finset.mem_image₂.mp hmem⟩
      · exact absurd hmem (Finset.notMem_empty _)
    · rintro ⟨A', ⟨rfl, rfl⟩, hA, a, ha, b, hb, rfl⟩
      split_ifs with h
      · exact Finset.mem_image₂_of_mem ha hb
      · exact absurd ⟨rfl, hA⟩ h

omit [DecidableEq Name] in
theorem mem_suppInst {a : K.Term} {sJ : K.Prp → Finset (Finset (Leaf Name))} {P F : K.Prp}
    {c : Finset (Leaf Name)} :
    c ∈ suppInst a sJ P F ↔ ∃ T B, K.pi? F = some (T, B) ∧ K.HasType a T ∧ B a = P ∧ c ∈ sJ F := by
  unfold suppInst
  cases h : K.pi? F with
  | none => simp
  | some TB =>
    obtain ⟨T, B⟩ := TB
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro hmem
      split_ifs at hmem with hc
      · obtain ⟨hT, rfl⟩ := hc
        exact ⟨T, B, ⟨rfl, rfl⟩, hT, rfl, hmem⟩
      · exact absurd hmem (Finset.notMem_empty _)
    · rintro ⟨T', B', ⟨rfl, rfl⟩, hT, rfl, hmem⟩
      split_ifs with h
      · exact hmem
      · exact absurd ⟨hT, rfl⟩ h

end PropositionSystem

namespace ConstantSpec

open PropositionSystem

variable {K : PropositionSystem} {Name : Type} [DecidableEq Name] (C : ConstantSpec K Name)

/-- Support relative to a proposition (`def:jl-support`): the alternatives for `P` in `j`. -/
def supp : JTerm Name K.Term → K.Prp → Finset (Finset (Leaf Name))
  | .decl r, P => if C.cs (.decl, r) = some P then {{(.decl, r)}} else ∅
  | .obs r, P => if C.cs (.obs, r) = some P then {{(.obs, r)}} else ∅
  | .ver r, P => if C.cs (.ver, r) = some P then {{(.ver, r)}} else ∅
  | .app s t, P => (C.evid s).biUnion (suppApp (C.evid t) (supp s) (supp t) P)
  | .sum s t, P => supp s P ∪ supp t P
  | .inst j a, P => (C.evid j).biUnion (suppInst a (supp j) P)

@[simp]
theorem supp_ofLeaf (l : Leaf Name) (P : K.Prp) :
    C.supp (JTerm.ofLeaf l) P = if C.cs l = some P then {{l}} else ∅ := by
  rcases l with ⟨k, r⟩
  cases k <;> rfl

@[simp]
theorem supp_app (s t : JTerm Name K.Term) (P : K.Prp) :
    C.supp (.app s t) P = (C.evid s).biUnion (suppApp (C.evid t) (C.supp s) (C.supp t) P) :=
  rfl

@[simp]
theorem supp_sum (s t : JTerm Name K.Term) (P : K.Prp) :
    C.supp (.sum s t) P = C.supp s P ∪ C.supp t P :=
  rfl

@[simp]
theorem supp_inst (j : JTerm Name K.Term) (a : K.Term) (P : K.Prp) :
    C.supp (.inst j a) P = (C.evid j).biUnion (suppInst a (C.supp j) P) :=
  rfl

theorem mem_supp_leaf {l : Leaf Name} {P : K.Prp} {c : Finset (Leaf Name)} :
    c ∈ C.supp (JTerm.ofLeaf l) P ↔ C.cs l = some P ∧ c = {l} := by
  rw [supp_ofLeaf]
  split_ifs with h <;> simp [h]

theorem mem_supp_app {s t : JTerm Name K.Term} {P : K.Prp} {c : Finset (Leaf Name)} :
    c ∈ C.supp (.app s t) P ↔ ∃ F ∈ C.evid s, ∃ A, K.impl? F = some (A, P) ∧ A ∈ C.evid t ∧
      ∃ a ∈ C.supp s F, ∃ b ∈ C.supp t A, a ∪ b = c := by
  simp only [supp_app, Finset.mem_biUnion, mem_suppApp]

theorem mem_supp_sum {s t : JTerm Name K.Term} {P : K.Prp} {c : Finset (Leaf Name)} :
    c ∈ C.supp (.sum s t) P ↔ c ∈ C.supp s P ∨ c ∈ C.supp t P := by
  simp only [supp_sum, Finset.mem_union]

theorem mem_supp_inst {j : JTerm Name K.Term} {a : K.Term} {P : K.Prp} {c : Finset (Leaf Name)} :
    c ∈ C.supp (.inst j a) P ↔
      ∃ F ∈ C.evid j, ∃ T B, K.pi? F = some (T, B) ∧ K.HasType a T ∧ B a = P ∧ c ∈ C.supp j F := by
  simp only [supp_inst, Finset.mem_biUnion, mem_suppInst]

/-- Lemma `thm:jl-supp-nonempty`, first half: support detects justification. -/
theorem supp_nonempty_iff (j : JTerm Name K.Term) (P : K.Prp) :
    (C.supp j P).Nonempty ↔ P ∈ C.evid j := by
  induction j generalizing P with
  | decl r =>
    rw [show JTerm.decl r = JTerm.ofLeaf (.decl, r) from rfl, supp_ofLeaf, mem_evid_leaf]
    split_ifs with h <;> simp [h]
  | obs r =>
    rw [show JTerm.obs r = JTerm.ofLeaf (.obs, r) from rfl, supp_ofLeaf, mem_evid_leaf]
    split_ifs with h <;> simp [h]
  | ver r =>
    rw [show JTerm.ver r = JTerm.ofLeaf (.ver, r) from rfl, supp_ofLeaf, mem_evid_leaf]
    split_ifs with h <;> simp [h]
  | app s t ihs iht =>
    rw [mem_evid_app]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨F, hF, A, hi, hA, -⟩ := C.mem_supp_app.mp hc
      exact ⟨F, hF, A, hi, hA⟩
    · rintro ⟨F, hF, A, hi, hA⟩
      obtain ⟨a, ha⟩ := (ihs F).mpr hF
      obtain ⟨b, hb⟩ := (iht A).mpr hA
      exact ⟨a ∪ b, C.mem_supp_app.mpr ⟨F, hF, A, hi, hA, a, ha, b, hb, rfl⟩⟩
  | sum s t ihs iht =>
    rw [mem_evid_sum, ← ihs, ← iht, supp_sum, Finset.union_nonempty]
  | inst j a ih =>
    rw [mem_evid_inst]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨F, hF, T, B, hp, ha, hB, -⟩ := C.mem_supp_inst.mp hc
      exact ⟨F, hF, T, B, hp, ha, hB.symm⟩
    · rintro ⟨F, hF, T, B, hp, ha, rfl⟩
      obtain ⟨c, hc⟩ := (ih F).mpr hF
      exact ⟨c, C.mem_supp_inst.mpr ⟨F, hF, T, B, hp, ha, rfl, hc⟩⟩

/-- Lemma `thm:jl-supp-nonempty`, second half: every alternative consists of admitted leaves of
the term. -/
theorem admitted_mem_of_mem_supp {j : JTerm Name K.Term} {P : K.Prp} {c : Finset (Leaf Name)}
    (hc : c ∈ C.supp j P) : ∀ l ∈ c, C.Admitted l ∧ l ∈ j.leaves := by
  induction j generalizing P c with
  | decl r =>
    obtain ⟨h, rfl⟩ := C.mem_supp_leaf (l := (.decl, r)).mp hc
    intro l hl
    rw [Finset.mem_singleton] at hl
    subst hl
    exact ⟨C.admitted_of_eq_some h, by simp⟩
  | obs r =>
    obtain ⟨h, rfl⟩ := C.mem_supp_leaf (l := (.obs, r)).mp hc
    intro l hl
    rw [Finset.mem_singleton] at hl
    subst hl
    exact ⟨C.admitted_of_eq_some h, by simp⟩
  | ver r =>
    obtain ⟨h, rfl⟩ := C.mem_supp_leaf (l := (.ver, r)).mp hc
    intro l hl
    rw [Finset.mem_singleton] at hl
    subst hl
    exact ⟨C.admitted_of_eq_some h, by simp⟩
  | app s t ihs iht =>
    obtain ⟨F, -, A, -, -, a, ha, b, hb, rfl⟩ := C.mem_supp_app.mp hc
    intro l hl
    rcases Finset.mem_union.mp hl with hl | hl
    · obtain ⟨h1, h2⟩ := ihs ha l hl
      exact ⟨h1, by simp [h2]⟩
    · obtain ⟨h1, h2⟩ := iht hb l hl
      exact ⟨h1, by simp [h2]⟩
  | sum s t ihs iht =>
    rcases C.mem_supp_sum.mp hc with hc | hc
    · intro l hl
      obtain ⟨h1, h2⟩ := ihs hc l hl
      exact ⟨h1, by simp [h2]⟩
    · intro l hl
      obtain ⟨h1, h2⟩ := iht hc l hl
      exact ⟨h1, by simp [h2]⟩
  | inst j a ih =>
    obtain ⟨F, -, T, B, -, -, -, hcF⟩ := C.mem_supp_inst.mp hc
    intro l hl
    obtain ⟨h1, h2⟩ := ih hcF l hl
    exact ⟨h1, by simp [h2]⟩

/-- Theorem `thm:jl-phantom`: a summand that does not justify `P` contributes no alternative. -/
theorem supp_sum_of_notMem {s t : JTerm Name K.Term} {P : K.Prp} (h : P ∉ C.evid t) :
    C.supp (.sum s t) P = C.supp s P := by
  have ht : C.supp t P = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp fun hn ↦ h ((C.supp_nonempty_iff t P).mp hn)
  rw [supp_sum, ht, Finset.union_empty]

/-! ### Term support -/

/-- Term support (`def:jl-term-support`), which ignores the proposition. -/
def termSupp : JTerm Name K.Term → Finset (Finset (Leaf Name))
  | .decl r => {{(.decl, r)}}
  | .obs r => {{(.obs, r)}}
  | .ver r => {{(.ver, r)}}
  | .app s t => Finset.image₂ (· ∪ ·) (termSupp s) (termSupp t)
  | .sum s t => termSupp s ∪ termSupp t
  | .inst j _ => termSupp j

/-- Proposition `thm:jl-refines`: support refines term support. -/
theorem supp_subset_termSupp (j : JTerm Name K.Term) (P : K.Prp) :
    C.supp j P ⊆ termSupp j := by
  induction j generalizing P with
  | decl r =>
    intro c hc
    obtain ⟨-, rfl⟩ := C.mem_supp_leaf (l := (.decl, r)).mp hc
    simp [termSupp]
  | obs r =>
    intro c hc
    obtain ⟨-, rfl⟩ := C.mem_supp_leaf (l := (.obs, r)).mp hc
    simp [termSupp]
  | ver r =>
    intro c hc
    obtain ⟨-, rfl⟩ := C.mem_supp_leaf (l := (.ver, r)).mp hc
    simp [termSupp]
  | app s t ihs iht =>
    intro c hc
    obtain ⟨F, -, A, -, -, a, ha, b, hb, rfl⟩ := C.mem_supp_app.mp hc
    exact Finset.mem_image₂_of_mem (ihs F ha) (iht A hb)
  | sum s t ihs iht =>
    intro c hc
    rcases C.mem_supp_sum.mp hc with hc | hc
    · exact Finset.mem_union_left _ (ihs P hc)
    · exact Finset.mem_union_right _ (iht P hc)
  | inst j a ih =>
    intro c hc
    obtain ⟨F, -, T, B, -, -, -, hcF⟩ := C.mem_supp_inst.mp hc
    exact ih F hcF

/-- Every alternative of the term support consists of leaves of the term. -/
theorem subset_leaves_of_mem_termSupp {j : JTerm Name K.Term} {c : Finset (Leaf Name)}
    (hc : c ∈ termSupp j) : ∀ l ∈ c, l ∈ j.leaves := by
  induction j generalizing c with
  | decl r => simp [termSupp] at hc; subst hc; simp
  | obs r => simp [termSupp] at hc; subst hc; simp
  | ver r => simp [termSupp] at hc; subst hc; simp
  | app s t ihs iht =>
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hc
    intro l hl
    rcases Finset.mem_union.mp hl with hl | hl
    · simp [ihs ha l hl]
    · simp [iht hb l hl]
  | sum s t ihs iht =>
    rcases Finset.mem_union.mp hc with hc | hc
    · intro l hl; simp [ihs hc l hl]
    · intro l hl; simp [iht hc l hl]
  | inst j a ih =>
    intro l hl
    simpa using ih hc l hl

/-! ### Queries -/

/-- `fv(j, P)`: some alternative is all-verified (`def:jl-queries`). -/
def fv (j : JTerm Name K.Term) (P : K.Prp) : Prop :=
  ∃ c ∈ C.supp j P, ∀ l ∈ c, l.kind = LeafKind.ver

/-- `sw(j, P, r)`: the counterfactual, some alternative avoids the resource `r`
(`def:jl-queries`). -/
def sw (j : JTerm Name K.Term) (P : K.Prp) (r : Name) : Prop :=
  ∃ c ∈ C.supp j P, ∀ l ∈ c, l.res ≠ r

/-- `lo(j, P)`: exposure, the leaves of all alternatives (`def:jl-queries`). -/
def lo (j : JTerm Name K.Term) (P : K.Prp) : Finset (Leaf Name) :=
  (C.supp j P).biUnion id

/-- `cited(j)`: the audit surface, the leaves of the term (`def:jl-queries`). -/
def cited (j : JTerm Name K.Term) : Finset (Leaf Name) :=
  j.leaves.toFinset

/-- `claims(j)`: the propositions the evidence supports (`def:jl-queries`). -/
abbrev claims (j : JTerm Name K.Term) : Finset K.Prp :=
  C.evid j

/-- Exposure is within the audit surface (after `def:jl-queries`). -/
theorem lo_subset_cited (j : JTerm Name K.Term) (P : K.Prp) : C.lo j P ⊆ cited j := by
  intro l hl
  obtain ⟨c, hc, hl⟩ := Finset.mem_biUnion.mp hl
  exact List.mem_toFinset.mpr ((C.admitted_mem_of_mem_supp hc l hl).2)

/-! ### Lattice valuation -/

section Valuation

variable {L : Type} [DistribLattice L] [BoundedOrder L]

omit [DecidableEq Name] in
/-- The lattice valuation `h_v` (`def:jl-valuation`): the join over alternatives of the meet
over their leaves. -/
def hv (v : Leaf Name → L) (S : Finset (Finset (Leaf Name))) : L :=
  S.sup fun c ↦ c.inf v

omit [DecidableEq Name] in
theorem hv_empty (v : Leaf Name → L) : hv v ∅ = ⊥ :=
  Finset.sup_empty

omit [DecidableEq Name] in
theorem hv_singleton_empty (v : Leaf Name → L) : hv v {∅} = ⊤ := by
  simp [hv]

/-- `h_v` preserves the sum of alternatives (Theorem `thm:jl-lattice-hom`). -/
theorem hv_union (v : Leaf Name → L) (S T : Finset (Finset (Leaf Name))) :
    hv v (S ∪ T) = hv v S ⊔ hv v T :=
  Finset.sup_union

theorem sup_image₂ {α β γ M : Type} [SemilatticeSup M] [OrderBot M] [DecidableEq γ]
    (f : α → β → γ) (s : Finset α) (t : Finset β) (g : γ → M) :
    (Finset.image₂ f s t).sup g = s.sup fun a ↦ t.sup fun b ↦ g (f a b) := by
  apply le_antisymm
  · refine Finset.sup_le fun c hc ↦ ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hc
    exact le_trans (Finset.le_sup (f := fun b ↦ g (f a b)) hb)
      (Finset.le_sup (f := fun a ↦ t.sup fun b ↦ g (f a b)) ha)
  · exact Finset.sup_le fun a ha ↦ Finset.sup_le fun b hb ↦
      Finset.le_sup (f := g) (Finset.mem_image₂_of_mem ha hb)

/-- `h_v` preserves the product of alternatives (Theorem `thm:jl-lattice-hom`). -/
theorem hv_image₂ (v : Leaf Name → L) (S T : Finset (Finset (Leaf Name))) :
    hv v (Finset.image₂ (· ∪ ·) S T) = hv v S ⊓ hv v T := by
  unfold hv
  rw [sup_image₂]
  calc (S.sup fun c ↦ T.sup fun d ↦ (c ∪ d).inf v)
      = S.sup fun c ↦ T.sup fun d ↦ c.inf v ⊓ d.inf v := by
        simp only [Finset.inf_union]
    _ = S.sup fun c ↦ c.inf v ⊓ T.sup fun d ↦ d.inf v := by
        refine Finset.sup_congr rfl fun c _ ↦ ?_
        rw [Finset.sup_inf_distrib_left]
    _ = (S.sup fun c ↦ c.inf v) ⊓ T.sup fun d ↦ d.inf v := by
        rw [Finset.sup_inf_distrib_right]

omit [DecidableEq Name] in
/-- The inclusion-minimal alternatives, `Min(S)`. -/
def minimals {X : Type} [DecidableEq X] (S : Finset (Finset X)) : Finset (Finset X) :=
  S.filter fun c ↦ ∀ d ∈ S, d ⊆ c → d = c

omit [DecidableEq Name] in
theorem mem_minimals {X : Type} [DecidableEq X] {S : Finset (Finset X)} {c : Finset X} :
    c ∈ minimals S ↔ c ∈ S ∧ ∀ d ∈ S, d ⊆ c → d = c :=
  Finset.mem_filter

omit [DecidableEq Name] in
/-- Every alternative contains a minimal one. -/
theorem exists_minimal_subset {X : Type} [DecidableEq X] {S : Finset (Finset X)} {c : Finset X}
    (hc : c ∈ S) : ∃ m ∈ minimals S, m ⊆ c := by
  suffices h : ∀ n, ∀ c ∈ S, c.card = n → ∃ m ∈ minimals S, m ⊆ c from h _ c hc rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc hn
    by_cases hmin : ∀ d ∈ S, d ⊆ c → d = c
    · exact ⟨c, Finset.mem_filter.mpr ⟨hc, hmin⟩, subset_rfl⟩
    · push Not at hmin
      obtain ⟨d, hd, hdc, hne⟩ := hmin
      have hlt : d.card < n :=
        hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hdc, hne⟩)
      obtain ⟨m, hm, hmd⟩ := ih d.card hlt d hd rfl
      exact ⟨m, hm, hmd.trans hdc⟩

/-- `h_v` is invariant under absorption: `h_v(S) = h_v(Min(S))` (Theorem `thm:jl-lattice-hom`). -/
theorem hv_minimals (v : Leaf Name → L) (S : Finset (Finset (Leaf Name))) :
    hv v (minimals S) = hv v S := by
  apply le_antisymm
  · exact Finset.sup_mono (Finset.filter_subset _ _)
  · refine Finset.sup_le fun c hc ↦ ?_
    obtain ⟨m, hm, hmc⟩ := exists_minimal_subset hc
    exact le_trans (Finset.inf_mono hmc) (Finset.le_sup (f := fun c ↦ c.inf v) hm)

end Valuation

/-- Theorem `thm:jl-lattice-hom` (1): `fv` is `h_v` in the two-element lattice with `v` true on
verified leaves. -/
theorem fv_iff_hv (j : JTerm Name K.Term) (P : K.Prp) :
    C.fv j P ↔ hv (fun l ↦ l.kind = LeafKind.ver) (C.supp j P) := by
  simp [fv, hv, Finset.sup_eq_iSup, Finset.inf_eq_iInf, iSup_Prop_eq, iInf_Prop_eq]

/-- Theorem `thm:jl-lattice-hom` (2): `sw` is `h_v` in the two-element lattice with `v` true on
leaves whose resource is not `r`. -/
theorem sw_iff_hv (j : JTerm Name K.Term) (P : K.Prp) (r : Name) :
    C.sw j P r ↔ hv (fun l ↦ l.res ≠ r) (C.supp j P) := by
  simp [sw, hv, Finset.sup_eq_iSup, Finset.inf_eq_iInf, iSup_Prop_eq, iInf_Prop_eq]

/-- The grade of `j` for `P` under a valuation of kinds in a bounded distributive lattice
(Theorem `thm:jl-lattice-hom` (3)): the best alternative's weakest leaf. -/
def grade {L : Type} [DistribLattice L] [BoundedOrder L] (v : LeafKind → L)
    (j : JTerm Name K.Term) (P : K.Prp) : L :=
  hv (fun l ↦ v l.kind) (C.supp j P)

/-! ### Factivity for verified alternatives -/

/-- Theorem `thm:jl-verified-factive`: an all-verified alternative yields a kernel proof of
`P`. -/
theorem provable_of_mem_supp {j : JTerm Name K.Term} {P : K.Prp} {c : Finset (Leaf Name)}
    (hc : c ∈ C.supp j P) (hver : ∀ l ∈ c, l.kind = LeafKind.ver) : K.Provable P := by
  induction j generalizing P c with
  | decl r =>
    obtain ⟨-, rfl⟩ := C.mem_supp_leaf (l := (.decl, r)).mp hc
    exact absurd (hver _ (Finset.mem_singleton_self _)) (by simp)
  | obs r =>
    obtain ⟨-, rfl⟩ := C.mem_supp_leaf (l := (.obs, r)).mp hc
    exact absurd (hver _ (Finset.mem_singleton_self _)) (by simp)
  | ver r =>
    obtain ⟨h, -⟩ := C.mem_supp_leaf (l := (.ver, r)).mp hc
    exact C.ver_provable r P h
  | app s t ihs iht =>
    obtain ⟨F, -, A, hi, -, a, ha, b, hb, rfl⟩ := C.mem_supp_app.mp hc
    have hF := ihs ha fun l hl ↦ hver l (Finset.mem_union_left _ hl)
    have hA := iht hb fun l hl ↦ hver l (Finset.mem_union_right _ hl)
    exact K.provable_app hi hF hA
  | sum s t ihs iht =>
    rcases C.mem_supp_sum.mp hc with hc | hc
    · exact ihs hc hver
    · exact iht hc hver
  | inst j a ih =>
    obtain ⟨F, -, T, B, hp, ha, rfl, hcF⟩ := C.mem_supp_inst.mp hc
    exact K.provable_inst hp (ih hcF hver) ha

/-- Theorem `thm:jl-verified-factive`, in particular: `fv(j, P)` implies that `P` is provable. -/
theorem provable_of_fv {j : JTerm Name K.Term} {P : K.Prp} (h : C.fv j P) : K.Provable P := by
  obtain ⟨c, hc, hver⟩ := h
  exact C.provable_of_mem_supp hc hver

/-! ### Computed grades -/

/-- The grade of a bare leaf is the value of its kind. -/
theorem grade_ofLeaf {L : Type} [DistribLattice L] [BoundedOrder L] (v : LeafKind → L)
    {l : Leaf Name} {P : K.Prp} (hl : C.cs l = some P) :
    C.grade v (JTerm.ofLeaf l) P = v l.kind := by
  simp [grade, hv, supp_ofLeaf, hl]

/-- Proposition `thm:jl-grade-loses`: two observations `obs(r₁)`, `obs(r₂)` of `P` have equal
grades for `P` under every valuation of kinds, while `sw(obs(r₁), P, r₁)` is false and
`sw(obs(r₂), P, r₁)` is true. -/
theorem grade_loses {r₁ r₂ : Name} {P : K.Prp} (h₁ : C.cs (.obs, r₁) = some P)
    (h₂ : C.cs (.obs, r₂) = some P) (hne : r₁ ≠ r₂) :
    (∀ {L : Type} [DistribLattice L] [BoundedOrder L] (v : LeafKind → L),
      C.grade v (.obs r₁) P = C.grade v (.obs r₂) P) ∧
      ¬ C.sw (.obs r₁) P r₁ ∧ C.sw (.obs r₂) P r₁ := by
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · exact (C.grade_ofLeaf v h₁).trans (C.grade_ofLeaf v h₂).symm
  · rintro ⟨c, hc, hres⟩
    obtain ⟨-, rfl⟩ := C.mem_supp_leaf (l := (.obs, r₁)).mp hc
    exact hres _ (Finset.mem_singleton_self _) rfl
  · exact ⟨{(.obs, r₂)}, C.mem_supp_leaf (l := (.obs, r₂)).mpr ⟨h₂, rfl⟩,
      fun l hl ↦ by rw [Finset.mem_singleton] at hl; subst hl; exact hne.symm⟩

end ConstantSpec

end Eigenius
