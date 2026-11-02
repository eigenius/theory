module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

/-!
# Field sets and the canonical order

Chapter 5, Section 5.4 (`def:kg-canonical`, `thm:kg-canonical-order`).

A field set assigns to finitely many labels a type expression, each mentioning only other
labels of the set; `ℓ' ≺ ℓ` when `ℓ'` is free in the type of `ℓ`. The canonical order selects,
among the fields not yet selected all of whose predecessors are selected, the one with the least
label, and repeats. It selects every field exactly when the dependency relation is acyclic; the
selected sequence is a telescope, each type mentioning only labels selected before it; and it is
a function of the field set, so record types with equal field sets have one canonical telescope.
-/

@[expose] public section

namespace Eigenius.KG

/-- A field set (`def:kg-canonical`): the labels of a record type, the type expression at each
label, the labels free in a type expression, and the requirement that a type mentions only
other labels of the set. -/
structure FieldSet (L A : Type) where
  /-- The labels. -/
  labels : Finset L
  /-- The type expression at each label. -/
  ty : L → A
  /-- The labels free in a type expression, `FL`. -/
  fl : A → Finset L
  /-- `FL(A_ℓ) ⊆ labels ∖ {ℓ}`. -/
  fl_subset : ∀ ℓ ∈ labels, ∀ ℓ' ∈ fl (ty ℓ), ℓ' ∈ labels ∧ ℓ' ≠ ℓ

namespace FieldSet

variable {L A : Type} [LinearOrder L] (Φ : FieldSet L A)

/-- The dependency relation `ℓ' ≺ ℓ`: `ℓ'` is free in the type of the field `ℓ`. -/
def Prec (ℓ' ℓ : L) : Prop :=
  ℓ ∈ Φ.labels ∧ ℓ' ∈ Φ.fl (Φ.ty ℓ)

/-- `≺` is acyclic: no label depends on itself through a chain of dependencies. -/
def Acyclic : Prop :=
  ∀ ℓ, ¬ Relation.TransGen Φ.Prec ℓ ℓ

omit [LinearOrder L] in
theorem mem_labels_of_prec {ℓ' ℓ : L} (h : Φ.Prec ℓ' ℓ) : ℓ' ∈ Φ.labels :=
  (Φ.fl_subset ℓ h.1 ℓ' h.2).1

/-- On the finite set of labels, acyclicity is well-foundedness of `≺`. -/
theorem wellFounded_prec_of_acyclic (h : Φ.Acyclic) : WellFounded Φ.Prec := by
  let P : Φ.labels → Φ.labels → Prop := fun x y ↦ Φ.Prec x.1 y.1
  have : Std.Irrefl (Relation.TransGen P) :=
    ⟨fun x hx ↦ h x.1 (Relation.TransGen.lift Subtype.val (fun _ _ h ↦ h) x x hx)⟩
  have hwf' : WellFounded P :=
    Subrelation.wf (fun h ↦ Relation.TransGen.single h)
      (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen P))
  have key : ∀ x : Φ.labels, Acc P x → Acc Φ.Prec x.1 := by
    intro x hx
    induction hx with
    | intro x _ ih => exact Acc.intro x.1 fun ℓ' h ↦ ih ⟨ℓ', Φ.mem_labels_of_prec h⟩ h
  refine ⟨fun ℓ ↦ ?_⟩
  by_cases hℓ : ℓ ∈ Φ.labels
  · exact key ⟨ℓ, hℓ⟩ (hwf'.apply _)
  · exact Acc.intro ℓ fun _ h ↦ absurd h.1 hℓ

/-- The fields selectable after `sel`: unselected, with every predecessor selected. -/
def avail (sel : Finset L) : Finset L :=
  (Φ.labels \ sel).filter fun ℓ ↦ Φ.fl (Φ.ty ℓ) ⊆ sel

theorem mem_avail {sel : Finset L} {ℓ : L} :
    ℓ ∈ Φ.avail sel ↔ ℓ ∈ Φ.labels ∧ ℓ ∉ sel ∧ Φ.fl (Φ.ty ℓ) ⊆ sel := by
  simp [avail, and_assoc]

/-- The canonical order from the selected set `sel` (`def:kg-canonical`): Kahn's step, taking
the least available label, until none is available. -/
def canonAux (sel : Finset L) : List L :=
  if h : (Φ.avail sel).Nonempty then
    (Φ.avail sel).min' h :: canonAux (insert ((Φ.avail sel).min' h) sel)
  else []
termination_by (Φ.labels \ sel).card
decreasing_by
  have hm : (Φ.avail sel).min' h ∈ Φ.labels \ sel :=
    Finset.mem_of_mem_filter _ ((Φ.avail sel).min'_mem h)
  rw [Finset.sdiff_insert]
  exact Finset.card_erase_lt_of_mem hm

/-- The canonical order `canon(Φ)`. -/
def canon : List L :=
  Φ.canonAux ∅

/-- The telescope condition on a sequence of labels after `sel`: each type mentions only labels
in `sel` or earlier in the sequence. -/
def Telescope : Finset L → List L → Prop
  | _, [] => True
  | sel, ℓ :: rest => Φ.fl (Φ.ty ℓ) ⊆ sel ∧ Telescope (insert ℓ sel) rest

/-- No label is available once every label is selected. -/
theorem avail_eq_empty_of_card_zero {sel : Finset L} (hn : (Φ.labels \ sel).card = 0) :
    ¬ (Φ.avail sel).Nonempty := by
  rintro ⟨ℓ, hℓ⟩
  have := Finset.mem_of_mem_filter _ hℓ
  rw [Finset.card_eq_zero] at hn
  rw [hn] at this
  exact absurd this (Finset.notMem_empty ℓ)

/-- Selecting the least available label removes one unselected label. -/
theorem card_sdiff_insert_min {sel : Finset L} {n : ℕ} (hn : (Φ.labels \ sel).card = n + 1)
    (h : (Φ.avail sel).Nonempty) :
    (Φ.labels \ insert ((Φ.avail sel).min' h) sel).card = n := by
  have hm := Φ.mem_avail.mp ((Φ.avail sel).min'_mem h)
  rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hm.1, hm.2.1⟩)]
  omega

/-- Theorem `thm:kg-canonical-order` (2): the canonical order is a telescope. -/
theorem telescope_canonAux : ∀ (n : ℕ) (sel : Finset L), (Φ.labels \ sel).card = n →
    Φ.Telescope sel (Φ.canonAux sel)
  | 0, sel, hn => by
    rw [canonAux]
    split_ifs with h
    · exact absurd h (Φ.avail_eq_empty_of_card_zero hn)
    · trivial
  | n + 1, sel, hn => by
    rw [canonAux]
    split_ifs with h
    · exact ⟨(Φ.mem_avail.mp ((Φ.avail sel).min'_mem h)).2.2,
        telescope_canonAux n _ (Φ.card_sdiff_insert_min hn h)⟩
    · trivial

theorem telescope_canon : Φ.Telescope ∅ Φ.canon :=
  Φ.telescope_canonAux _ ∅ rfl

/-- Every selected label is an unselected label of the set, and no label is selected twice. -/
theorem canonAux_mem_nodup : ∀ (n : ℕ) (sel : Finset L), (Φ.labels \ sel).card = n →
    (∀ ℓ ∈ Φ.canonAux sel, ℓ ∈ Φ.labels ∧ ℓ ∉ sel) ∧ (Φ.canonAux sel).Nodup
  | 0, sel, hn => by
    rw [canonAux]
    split_ifs with h
    · exact absurd h (Φ.avail_eq_empty_of_card_zero hn)
    · exact ⟨fun _ h ↦ by simp at h, List.nodup_nil⟩
  | n + 1, sel, hn => by
    rw [canonAux]
    split_ifs with h
    · have hm := Φ.mem_avail.mp ((Φ.avail sel).min'_mem h)
      obtain ⟨hmem, hnodup⟩ := canonAux_mem_nodup n _ (Φ.card_sdiff_insert_min hn h)
      refine ⟨?_, ?_⟩
      · intro ℓ hℓ
        rcases List.mem_cons.mp hℓ with rfl | hℓ
        · exact ⟨hm.1, hm.2.1⟩
        · have := hmem ℓ hℓ
          exact ⟨this.1, fun hs ↦ this.2 (Finset.mem_insert_of_mem hs)⟩
      · exact List.nodup_cons.mpr ⟨fun hℓ ↦ (hmem _ hℓ).2 (Finset.mem_insert_self _ _), hnodup⟩
    · exact ⟨fun _ h ↦ by simp at h, List.nodup_nil⟩

theorem canon_nodup : Φ.canon.Nodup :=
  (Φ.canonAux_mem_nodup _ ∅ rfl).2

theorem mem_labels_of_mem_canon {ℓ : L} (h : ℓ ∈ Φ.canon) : ℓ ∈ Φ.labels :=
  ((Φ.canonAux_mem_nodup _ ∅ rfl).1 ℓ h).1

/-- Under acyclicity, every unselected label is eventually selected: a `≺`-minimal unselected
label is available at every stage. -/
theorem mem_canonAux_of_acyclic (hac : Φ.Acyclic) : ∀ (n : ℕ) (sel : Finset L),
    (Φ.labels \ sel).card = n → ∀ ℓ ∈ Φ.labels, ℓ ∉ sel → ℓ ∈ Φ.canonAux sel
  | 0, sel, hn, ℓ, hℓ, hs => by
    exfalso
    rw [Finset.card_eq_zero] at hn
    have : ℓ ∈ Φ.labels \ sel := Finset.mem_sdiff.mpr ⟨hℓ, hs⟩
    rw [hn] at this
    exact absurd this (Finset.notMem_empty ℓ)
  | n + 1, sel, hn, ℓ, hℓ, hs => by
    have hne : (↑(Φ.labels \ sel) : Set L).Nonempty := ⟨ℓ, Finset.mem_sdiff.mpr ⟨hℓ, hs⟩⟩
    obtain ⟨m, hm, hmin⟩ := (Φ.wellFounded_prec_of_acyclic hac).has_min _ hne
    have hm' := Finset.mem_sdiff.mp (Finset.mem_coe.mp hm)
    have havail : m ∈ Φ.avail sel := by
      refine Φ.mem_avail.mpr ⟨hm'.1, hm'.2, fun ℓ' hℓ' ↦ ?_⟩
      by_contra hℓ's
      have hprec : Φ.Prec ℓ' m := ⟨hm'.1, hℓ'⟩
      exact hmin ℓ' (Finset.mem_coe.mpr
        (Finset.mem_sdiff.mpr ⟨Φ.mem_labels_of_prec hprec, hℓ's⟩)) hprec
    rw [canonAux]
    split_ifs with h
    · by_cases heq : ℓ = (Φ.avail sel).min' h
      · rw [heq]
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_canonAux_of_acyclic hac n _
          (Φ.card_sdiff_insert_min hn h) ℓ hℓ fun hi ↦ (Finset.mem_insert.mp hi).elim heq hs)
    · exact absurd ⟨m, havail⟩ h

/-- A label on a `≺`-cycle is never selected, since one of its predecessors on the cycle is
never selected before it. -/
theorem notMem_canonAux_of_cycle : ∀ (n : ℕ) (sel : Finset L), (Φ.labels \ sel).card = n →
    (∀ ℓ, Relation.TransGen Φ.Prec ℓ ℓ → ℓ ∉ sel) →
    ∀ ℓ₀, Relation.TransGen Φ.Prec ℓ₀ ℓ₀ → ℓ₀ ∉ Φ.canonAux sel
  | 0, sel, hn, _, _, _ => by
    rw [canonAux]
    split_ifs with h
    · exact absurd h (Φ.avail_eq_empty_of_card_zero hn)
    · simp
  | n + 1, sel, hn, hinv, ℓ₀, hcyc => by
    rw [canonAux]
    split_ifs with h
    · have hm := Φ.mem_avail.mp ((Φ.avail sel).min'_mem h)
      have hnot : ¬ Relation.TransGen Φ.Prec ((Φ.avail sel).min' h) ((Φ.avail sel).min' h) := by
        intro hc
        obtain ⟨c, hmc, hcm⟩ := Relation.TransGen.tail'_iff.mp hc
        have hcc : Relation.TransGen Φ.Prec c c := Relation.TransGen.head' hcm hmc
        exact hinv c hcc (hm.2.2 hcm.2)
      have hinv' : ∀ ℓ, Relation.TransGen Φ.Prec ℓ ℓ → ℓ ∉ insert ((Φ.avail sel).min' h) sel := by
        intro ℓ hℓ hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hnot hℓ
        · exact hinv ℓ hℓ hi
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact hnot hcyc
      · exact notMem_canonAux_of_cycle n _ (Φ.card_sdiff_insert_min hn h) hinv' ℓ₀ hcyc hmem
    · simp

/-- Theorem `thm:kg-canonical-order` (1): the canonical order selects every field iff `≺` is
acyclic. -/
theorem canon_length_eq_iff : Φ.canon.length = Φ.labels.card ↔ Φ.Acyclic := by
  constructor
  · intro hlen ℓ₀ hcyc
    have hℓ₀ : ℓ₀ ∈ Φ.labels := by
      obtain ⟨c, -, hcℓ⟩ := Relation.TransGen.tail'_iff.mp hcyc
      exact hcℓ.1
    have hnot : ℓ₀ ∉ Φ.canon :=
      Φ.notMem_canonAux_of_cycle _ ∅ rfl (fun _ _ ↦ Finset.notMem_empty _) ℓ₀ hcyc
    have hsub : Φ.canon.toFinset ⊂ Φ.labels := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun ℓ hℓ ↦ ?_, fun heq ↦ ?_⟩
      · exact Φ.mem_labels_of_mem_canon (List.mem_toFinset.mp hℓ)
      · exact hnot (List.mem_toFinset.mp (heq ▸ hℓ₀))
    have := Finset.card_lt_card hsub
    rw [List.toFinset_card_of_nodup Φ.canon_nodup] at this
    omega
  · intro hac
    have hsub : Φ.canon.toFinset = Φ.labels := by
      ext ℓ
      constructor
      · intro hℓ
        exact Φ.mem_labels_of_mem_canon (List.mem_toFinset.mp hℓ)
      · intro hℓ
        exact List.mem_toFinset.mpr
          (Φ.mem_canonAux_of_acyclic hac _ ∅ rfl ℓ hℓ (Finset.notMem_empty ℓ))
    rw [← List.toFinset_card_of_nodup Φ.canon_nodup, hsub]

/-- Theorem `thm:kg-canonical-order` (3): the canonical order is a function of the field set, so
two record types with equal field sets have syntactically identical canonical telescopes. -/
theorem canon_congr {Φ' : FieldSet L A} (h : Φ = Φ') : Φ.canon = Φ'.canon :=
  congrArg FieldSet.canon h

/-- The canonical telescope: the labels in canonical order with their types. -/
def canonTele : List (L × A) :=
  Φ.canon.map fun ℓ ↦ (ℓ, Φ.ty ℓ)

end FieldSet

end Eigenius.KG
