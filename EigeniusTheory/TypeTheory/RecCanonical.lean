module

public import EigeniusTheory.TypeTheory.Renaming
public import EigeniusTheory.TypeTheory.Generation
public import EigeniusTheory.KnowledgeGraphs.Canonical
public import Mathlib.Data.String.Basic

/-!
# Canonical record types

Chapter 5, Section 5.4 (`def:kg-canonical`, `thm:kg-canonical-order`, Rules `Rec-F` and
`Rec-Sub`).

A record type of the chapter is an unordered set of labelled fields, each type mentioning other
fields by their labels; a record type of the kernel is a telescope, `Term.mkRecTy`, each type
mentioning the fields before it by their positions. This file compiles the first to the second
through the canonical order of `KnowledgeGraphs/Canonical.lean`, types the result from the
fields, and shows that the order chosen is immaterial to the kernel.

## The canonical record type

A field type over named fields (`RecField`) is a term together with the list of the labels it
mentions: the term lives in the context extended by one variable for each of these labels. At
a position of a telescope it is the term renamed along `Term.embedRen`, which sends the variable
of a label to the variable of the field of that label and shifts the variables of the context
past the fields (`RecField.compile`). The canonical record type of a field set
(`KG.FieldSet.toRecTy`) lists the fields in the canonical order, each compiled at its position.

The canonical record type is a function of the field set (`KG.FieldSet.toRecTy_congr`), so two
presentations of one record type, lists of the same fields in two orders, compile to one term
(`KG.FieldSet.toRecTy_ofFields_perm`). Its labels are the labels in canonical order, distinct
(`recLabels_toRecTy`, `isRecTy_toRecTy`), and all the labels of the field set when the
dependencies are acyclic (`mem_recLabels_toRecTy`). Where a field set declares free the labels
its types name (`KG.FieldSet.Named`), every label a field names is the label of an earlier field
of the canonical order (`fl_subset_take_canon`), so the variable of a dependency compiles to the
variable of an earlier field (`compile_dep_lt`) and a compiled type has its free variables among
the earlier fields and the context (`compile_closedN`).

## Rule `Rec-F` from the fields

Rule `Rec-F`, iterated along a telescope, forms `Term.mkRecTy` when the labels are distinct and
each type is a type of a universe at most `w + 1` in the telescope of the fields before it
(`HasType.mkRecTy_sort`), and a typed record type has such fields (`HasType.mkRecTy_inv`). For
the canonical record type the labels are distinct by construction, which leaves the typing of
each compiled field after the fields canonically before it, a condition the typing of the
record type implies (`KG.FieldSet.toRecTy_hasType`, `toRecTy_hasType_iff`).

That condition follows from a typing of each field over its own dependencies alone
(`KG.FieldSet.toRecTy_hasType_of_fields`). The type of a field `ℓ` is typed in the telescope of
the fields it names, `recTel (Φ.recFieldsFrom [] (Φ.ty ℓ).deps) ++ Γ`. For this telescope to be
a context, the labels a type names are listed in a dependency order (`DepOrder`: each type names
only labels listed before it), so each comes after the labels its own type names; this is the
closure condition `DepsClosed`. The typing is transported to the position of the field along the
embedding of its dependencies into the fields before it (`DepOrder.ctxRen`), by the renaming
lemma of `Renaming.lean` (`CtxRen.hasType`). The same holds of the record type in any dependency
order of distinct labels (`recTyIn`, `DepOrder.recTyIn_hasType`).

The converse, from a typing of the record type to typings of the fields over their dependencies
alone, removes from the context of a field the earlier fields its type does not name. This is
strengthening, which the declarative system does not provide and renamings do not give, since a
renaming sends every variable somewhere. The converse holds where there is nothing to remove,
for a field set in which each field names all the fields before it
(`mkRecTy_hasType_iff_ofTele`).

## The order of the fields is immaterial

Rule `Rec-F` of the kernel accepts every telescope, canonical or not, and no side condition
restricts it to canonical ones, since canonicity read off the occurrences of the fields is not
stable under reduction. In `⟨z : Nat, a : (λ _. Nat) z⟩` the type of `a` mentions `z`, so the
order `z, a` is canonical; in its `β`-reduct `⟨z : Nat, a : Nat⟩` it does not, and the canonical
order is `a, z`. A side condition on the rule would break subject reduction and the conversion
rule.

The order is immaterial up to subsumption instead. The record types of one field set in two
dependency orders of the same labels lie below each other by Rule `Rec-Sub` when both are typed
(`DepOrder.recTyIn_sub`, `DepOrder.recTyIn_equiv`): the premise of the rule at a field is
reflexivity, since the type of the field compiled at either position is, in the telescope of the
subtype, the type compiled after all its labels. Under the hypotheses on the fields above, the
record type in every dependency order of the canonically ordered labels is typed, and it and the
canonical record type lie below each other (`DepOrder.recTyIn_hasType_equiv_toRecTy`).

In the other direction, every kernel telescope with distinct labels is canonical for the field
set it presents, in which each field names the fields before it (`ofTele`, `canon_ofTele`,
`toRecTy_ofTele`), so every typed kernel record type is a canonical record type
(`exists_toRecTy_eq_of_hasType`). It lies below and above the canonical record type of any
other field set that presents it in a dependency order, one whose types name fewer fields, when
that canonical record type is typed (`mkRecTy_equiv_toRecTy`).

That a record type typed in one dependency order is typed in every other, without the hypotheses
on the fields, is not proved: a field may come, in one order, after a field its type does not
name and that comes after it in the other, and removing that field from its context is again
strengthening.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat}

/-! ### Field types over named fields -/

/-- A field type over named fields: a type that mentions other fields of its record type by
their labels. -/
structure RecField where
  /-- The labels of the fields the type mentions, listed as a telescope, outermost first. -/
  deps : List Name
  /-- The type, in the context extended by the fields of `deps`: the variable `v` below
  `deps.length` stands for the field `deps[deps.length - 1 - v]`, and the variables from
  `deps.length` on are those of the context. -/
  body : Term
  deriving DecidableEq, Repr

instance : Inhabited RecField := ⟨⟨[], recEmpty .zero⟩⟩

/-- The field type at a position of a telescope whose earlier fields have the labels `pre`, the
first field first: the variable of a label goes to the variable of the field with that label,
and the variables of the context shift past the fields. -/
def RecField.compile (e : RecField) (pre : List Name) : Term :=
  e.body.rename (embedRen pre e.deps e.deps.length)

/-! ### Compiled types along renamings -/

/-- The position of an element of a list is its position in the list extended on the right. -/
private theorem idxOf?_append_of_mem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} (ys : List α) {x : α}, x ∈ xs → (xs ++ ys).idxOf? x = xs.idxOf? x
  | [], _, _, h => absurd h List.not_mem_nil
  | y :: xs, ys, x, h => by
    by_cases hxy : y = x
    · subst hxy
      simp [List.idxOf?, List.findIdx?_cons]
    · have hmem : x ∈ xs := (List.mem_cons.1 h).resolve_left (Ne.symm hxy)
      have ih := idxOf?_append_of_mem ys hmem
      have hbeq : (y == x) = false := beq_false_of_ne hxy
      simp only [List.idxOf?] at ih
      simp only [List.cons_append, List.idxOf?, List.findIdx?_cons, hbeq, Bool.false_eq_true,
        ↓reduceIte, ih]

/-- The embedding of the `j` earlier fields of a supertype reads only its first `j` labels. -/
theorem Term.embedRen_take (ls ls' : List Name) (j v : Nat) :
    embedRen ls (ls'.take j) j v = embedRen ls ls' j v := by
  by_cases hv : v < j
  · simp only [embedRen, hv, ↓reduceIte, List.getElem?_take_of_lt (show j - 1 - v < j by omega)]
  · rw [embedRen_ge (Nat.le_of_not_lt hv), embedRen_ge (Nat.le_of_not_lt hv)]

/-- A list of distinct labels embeds into itself by the identity. -/
theorem Term.embedRen_self {ls : List Name} (hnd : ls.Nodup) (v : Nat) :
    embedRen ls ls ls.length v = v := by
  by_cases hv : v < ls.length
  · have hlt : ls.length - 1 - v < ls.length := by omega
    obtain ⟨i, hi, hlt', hget⟩ := listIdxOf?_of_mem (List.getElem_mem hlt)
    obtain ⟨_, heq⟩ := List.getElem?_eq_some_iff.1 hget
    obtain rfl : i = ls.length - 1 - v := hnd.getElem_inj_iff.1 heq
    rw [embedRen_lt hv (List.getElem?_eq_getElem hlt) hi]
    omega
  · rw [embedRen_ge (Nat.le_of_not_lt hv)]
    omega

/-- The telescope of a field list lists its types, the last field first. -/
theorem Term.recTel_eq_reverse (fs : List (Name × Term)) :
    recTel fs = (fs.map Prod.snd).reverse := by
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    obtain ⟨l, A⟩ := p
    simp [recTel, ih]

/-- The telescope of a field list extended by a last field. -/
theorem Term.recTel_snoc (fs : List (Name × Term)) (l : Name) (A : Term) :
    recTel (fs ++ [(l, A)]) = A :: recTel fs := by
  simp [recTel_eq_reverse]

/-- A field type compiled after the labels `ls₂`, renamed along the embedding of `ls₂` into a
list `ls₁` with these labels, is the field type compiled after `ls₁`. -/
theorem RecField.compile_rename_embedRen (e : RecField) {ls₁ ls₂ : List Name}
    (hd : ∀ x ∈ e.deps, x ∈ ls₂) (h : ∀ x ∈ ls₂, x ∈ ls₁) :
    (e.compile ls₂).rename (embedRen ls₁ ls₂ ls₂.length) = e.compile ls₁ := by
  rw [RecField.compile, rename_rename]
  exact rename_ext _ (embedRen_comp
    (fun m hm ↦ ⟨ls₂[m], List.getElem?_eq_getElem hm, h _ (List.getElem_mem hm)⟩)
    (fun m hm ↦ ⟨e.deps[m], List.getElem?_eq_getElem hm, hd _ (List.getElem_mem hm)⟩))

/-- A field type compiled after the first `k` labels of a list, among them the labels it names,
and lifted over the remaining ones, is the field type compiled after the list. -/
theorem RecField.compile_take_liftN (e : RecField) {ls : List Name} {k : Nat}
    (hk : k ≤ ls.length) (hd : ∀ x ∈ e.deps, x ∈ ls.take k) :
    (e.compile (ls.take k)).liftN (ls.length - k) = e.compile ls := by
  rw [RecField.compile, liftN_eq_rename, rename_rename]
  apply rename_ext
  intro v
  simp only [Function.comp_apply, liftVar, Nat.not_lt_zero, ↓reduceIte]
  have hlen : (ls.take k).length = k := List.length_take_of_le hk
  by_cases hv : v < e.deps.length
  · have hlt : e.deps.length - 1 - v < e.deps.length := by omega
    have hmem := hd _ (List.getElem_mem hlt)
    obtain ⟨i, hi, hlt', -⟩ := listIdxOf?_of_mem hmem
    have hi' : ls.idxOf? e.deps[e.deps.length - 1 - v] = some i := by
      have := idxOf?_append_of_mem (ls.drop k) hmem
      rwa [List.take_append_drop, hi] at this
    rw [embedRen_lt hv (List.getElem?_eq_getElem hlt) hi,
      embedRen_lt hv (List.getElem?_eq_getElem hlt) hi', hlen]
    rw [hlen] at hlt'
    omega
  · rw [embedRen_ge (Nat.le_of_not_lt hv), embedRen_ge (Nat.le_of_not_lt hv), hlen]
    omega

/-! ### Rule `Rec-F` along a telescope -/

/-- Rule `Rec-F` iterated: a telescope of fields with distinct labels, each type a type of a
universe at most `w + 1` in the telescope of the fields before it, is a record type of
`Sort (w + 2)`. -/
theorem HasType.mkRecTy_sort {w : Level} (hw : w.WF U) :
    ∀ {fs : List (Name × Term)} {Γ : Ctx}, WfCtx E S U Γ → (fs.map Prod.fst).Nodup →
      (∀ (i : Nat) (hi : i < fs.length), ∃ u, u ≤ Level.succ w ∧
        HasType E S U (recTel (fs.take i) ++ Γ) fs[i].2 (Term.sort u)) →
      HasType E S U Γ (mkRecTy w fs) (Term.sort (.succ (.succ w)))
  | [], _, hΓ, _, _ => .recEmptyF hΓ hw
  | (l, A) :: fs, Γ, _, hnd, hty => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨u, hu, hA⟩ := hty 0 (Nat.zero_lt_succ _)
    have hA' : HasType E S U Γ A (Term.sort u) := by simpa using hA
    have hR : HasType E S U (A :: Γ) (mkRecTy w fs) (Term.sort (.succ (.succ w))) :=
      HasType.mkRecTy_sort hw (.ext hA') hnd.2 fun i hi ↦ by
        obtain ⟨u', hu', h⟩ := hty (i + 1) (Nat.succ_lt_succ hi)
        exact ⟨u', hu', by simpa [List.take_succ_cons, List.append_assoc] using h⟩
    exact .recConsF hA' hu hR (IsRecTy.mkRecTy_iff.2 hnd.2) (by rw [recLabels_mkRecTy]; exact hnd.1)

/-- Rule `Rec-F` inverted along a telescope: each type of a typed record type is a type of a
universe at most `w + 1` in the telescope of the fields before it. -/
theorem HasType.mkRecTy_inv {w : Level} :
    ∀ {fs : List (Name × Term)} {Γ : Ctx} {T : Term}, HasType E S U Γ (mkRecTy w fs) T →
      ∀ (i : Nat) (hi : i < fs.length), ∃ u, u ≤ Level.succ w ∧
        HasType E S U (recTel (fs.take i) ++ Γ) fs[i].2 (Term.sort u)
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | (l, A) :: fs, Γ, _, h, i, hi => by
    obtain ⟨u, w', hA, hu, hR, hrec, -⟩ :=
      HasType.recCons_inv (l := l) (A := A) (R := mkRecTy w fs) h
    obtain rfl : w' = w :=
      IsRecTy.unique_level hrec (IsRecTy.mkRecTy_iff.2 (by simpa using hrec.nodup))
    cases i with
    | zero => exact ⟨u, hu, by simpa using hA⟩
    | succ i =>
      obtain ⟨u', hu', h'⟩ := HasType.mkRecTy_inv hR i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨u', hu', by simpa [List.take_succ_cons, List.append_assoc] using h'⟩

namespace KG.FieldSet

/-! ### The canonical order -/

/-- Two field sets with the same labels, types, and free labels are equal. -/
theorem ext' {L A : Type} {Φ Φ' : FieldSet L A} (hl : Φ.labels = Φ'.labels)
    (ht : Φ.ty = Φ'.ty) (hf : Φ.fl = Φ'.fl) : Φ = Φ' := by
  cases Φ
  cases Φ'
  cases hl
  cases ht
  cases hf
  rfl

section Order

variable {L A : Type} [LinearOrder L] {Φ : FieldSet L A}

/-- Under acyclicity the canonical order lists exactly the labels (`thm:kg-canonical-order`
(1)). -/
theorem mem_canon_iff (hac : Φ.Acyclic) {ℓ : L} : ℓ ∈ Φ.canon ↔ ℓ ∈ Φ.labels :=
  ⟨Φ.mem_labels_of_mem_canon, fun h ↦
    Φ.mem_canonAux_of_acyclic hac _ ∅ rfl ℓ h (Finset.notMem_empty ℓ)⟩

/-- In a telescope after `sel`, a label free in the type of a field is in `sel` or is the label
of an earlier field. -/
theorem Telescope.mem_of_fl : ∀ {sel : Finset L} {ls : List L}, Φ.Telescope sel ls →
    ∀ {i : Nat} (hi : i < ls.length) {ℓ' : L}, ℓ' ∈ Φ.fl (Φ.ty ls[i]) →
      ℓ' ∈ sel ∨ ℓ' ∈ ls.take i
  | _, [], _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _, _ :: _, h, 0, _, _, hℓ' => Or.inl (h.1 hℓ')
  | sel, ℓ :: rest, h, i + 1, hi, ℓ', hℓ' => by
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    rw [List.take_succ_cons]
    rcases Telescope.mem_of_fl h.2 hi' (by simpa using hℓ') with hmem | hmem
    · rcases Finset.mem_insert.1 hmem with rfl | hsel
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl hsel
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

/-- A label free in the type of a field of the canonical order is the label of an earlier field
(`thm:kg-canonical-order` (2)). -/
theorem fl_subset_take_canon {i : Nat} (hi : i < Φ.canon.length) {ℓ' : L}
    (h : ℓ' ∈ Φ.fl (Φ.ty Φ.canon[i])) : ℓ' ∈ Φ.canon.take i :=
  (Φ.telescope_canon.mem_of_fl hi h).resolve_left (Finset.notMem_empty _)

end Order

/-! ### The canonical record type -/

variable (Φ : FieldSet Name RecField)

/-- The fields with the labels `ls` in this order, compiled after the fields with the labels
`pre`. -/
def recFieldsFrom : List Name → List Name → List (Name × Term)
  | _, [] => []
  | pre, ℓ :: rest => (ℓ, (Φ.ty ℓ).compile pre) :: recFieldsFrom (pre ++ [ℓ]) rest

/-- The fields of the canonical record type: the labels in canonical order, each with its type
compiled after the labels before it. -/
def recFields : List (Name × Term) :=
  Φ.recFieldsFrom [] Φ.canon

/-- The canonical record type of a field set at the level `w` (Rule `Rec-F` through
`def:kg-canonical`). -/
def toRecTy (w : Level) : Term :=
  mkRecTy w Φ.recFields

theorem recFieldsFrom_map_fst : ∀ pre ls : List Name,
    (Φ.recFieldsFrom pre ls).map Prod.fst = ls
  | _, [] => rfl
  | pre, ℓ :: rest => by
    rw [recFieldsFrom, List.map_cons, recFieldsFrom_map_fst (pre ++ [ℓ]) rest]

theorem recFieldsFrom_getElem? : ∀ (pre ls : List Name) (i : Nat),
    (Φ.recFieldsFrom pre ls)[i]? =
      ls[i]?.map fun ℓ ↦ (ℓ, (Φ.ty ℓ).compile (pre ++ ls.take i))
  | _, [], _ => by simp [recFieldsFrom]
  | _, _ :: _, 0 => by simp [recFieldsFrom]
  | pre, ℓ :: rest, i + 1 => by
    simp [recFieldsFrom, recFieldsFrom_getElem? (pre ++ [ℓ]) rest i, List.append_assoc]

/-- The labels of the fields of the canonical record type are the labels in canonical order. -/
theorem recFields_map_fst : Φ.recFields.map Prod.fst = Φ.canon :=
  Φ.recFieldsFrom_map_fst [] Φ.canon

@[simp] theorem recFields_length : Φ.recFields.length = Φ.canon.length := by
  simpa using congrArg List.length Φ.recFields_map_fst

/-- The field of the canonical record type at a position: the label there in the canonical
order, with its type compiled after the labels before it. -/
theorem recFields_getElem {i : Nat} (hi : i < Φ.canon.length) :
    Φ.recFields[i]'(by rw [recFields_length]; exact hi) =
      (Φ.canon[i], (Φ.ty Φ.canon[i]).compile (Φ.canon.take i)) := by
  have h := Φ.recFieldsFrom_getElem? [] Φ.canon i
  rw [List.getElem?_eq_getElem hi, Option.map_some, List.nil_append] at h
  obtain ⟨_, h'⟩ := List.getElem?_eq_some_iff.1 h
  exact h'

/-- The canonical record type is a function of the field set: record types with equal field
sets have one canonical record type (`thm:kg-canonical-order` (3), for the kernel's terms). -/
theorem toRecTy_congr {Φ Φ' : FieldSet Name RecField} (h : Φ = Φ') (w : Level) :
    Φ.toRecTy w = Φ'.toRecTy w :=
  congrArg (toRecTy · w) h

/-- The labels of the canonical record type are the labels in canonical order. -/
@[simp] theorem recLabels_toRecTy (w : Level) : (Φ.toRecTy w).recLabels = Φ.canon := by
  rw [toRecTy, recLabels_mkRecTy, recFields_map_fst]

/-- The canonical record type is a record type at its level, with distinct labels. -/
theorem isRecTy_toRecTy (w : Level) : (Φ.toRecTy w).IsRecTy w :=
  IsRecTy.mkRecTy_iff.2 (by rw [recFields_map_fst]; exact Φ.canon_nodup)

/-- Under acyclicity the canonical record type has exactly the labels of the field set. -/
theorem mem_recLabels_toRecTy (hac : Φ.Acyclic) (w : Level) {ℓ : Name} :
    ℓ ∈ (Φ.toRecTy w).recLabels ↔ ℓ ∈ Φ.labels := by
  rw [recLabels_toRecTy, mem_canon_iff hac]

/-! ### Dependencies compile to earlier fields -/

/-- The field set declares free, in the type of each field, the labels the type names. -/
def Named : Prop :=
  ∀ ℓ ∈ Φ.labels, ∀ ℓ' ∈ (Φ.ty ℓ).deps, ℓ' ∈ Φ.fl (Φ.ty ℓ)

variable {Φ}

/-- At a field of the canonical order, the variable of a dependency compiles to the variable of
an earlier field. -/
theorem compile_dep_lt (hΦ : Φ.Named) {i : Nat} (hi : i < Φ.canon.length) {v : Nat}
    (hv : v < (Φ.ty Φ.canon[i]).deps.length) :
    embedRen (Φ.canon.take i) (Φ.ty Φ.canon[i]).deps (Φ.ty Φ.canon[i]).deps.length v < i := by
  have hlen : (Φ.canon.take i).length = i := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have h := embedRen_lt_bound (ls := Φ.canon.take i) hv fun k hk ↦
    ⟨(Φ.ty Φ.canon[i]).deps[k], List.getElem?_eq_getElem hk,
      fl_subset_take_canon hi
        (hΦ _ (Φ.mem_labels_of_mem_canon (List.getElem_mem hi)) _ (List.getElem_mem hk))⟩
  rwa [hlen] at h

/-- A field of the canonical record type whose type has its free variables among its
dependencies and `n` variables of the context compiles to a term with its free variables among
the earlier fields and those `n` variables. -/
theorem compile_closedN (hΦ : Φ.Named) {i : Nat} (hi : i < Φ.canon.length) {n : Nat}
    (hcl : (Φ.ty Φ.canon[i]).body.ClosedN ((Φ.ty Φ.canon[i]).deps.length + n)) :
    ((Φ.ty Φ.canon[i]).compile (Φ.canon.take i)).ClosedN (i + n) := by
  have hlen : (Φ.canon.take i).length = i := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  refine ClosedN.rename hcl fun v hv ↦ ?_
  by_cases hvd : v < (Φ.ty Φ.canon[i]).deps.length
  · exact Nat.lt_of_lt_of_le (compile_dep_lt hΦ hi hvd) (Nat.le_add_right _ _)
  · rw [embedRen_ge (Nat.le_of_not_lt hvd), hlen]
    omega

/-! ### Rule `Rec-F` for the canonical record type -/

variable (Φ)

/-- Rule `Rec-F` for the canonical record type: it is a record type of `Sort (w + 2)` when the
type of each field, compiled at its position in the canonical order, is a type of a universe at
most `w + 1` in the telescope of the fields canonically before it. The labels are distinct by
the canonical order. -/
theorem toRecTy_hasType {Γ : Ctx} {w : Level} (hΓ : WfCtx E S U Γ) (hw : w.WF U)
    (hty : ∀ (i : Nat) (hi : i < Φ.canon.length), ∃ u, u ≤ Level.succ w ∧
      HasType E S U (recTel (Φ.recFields.take i) ++ Γ)
        ((Φ.ty Φ.canon[i]).compile (Φ.canon.take i)) (Term.sort u)) :
    HasType E S U Γ (Φ.toRecTy w) (Term.sort (.succ (.succ w))) := by
  refine HasType.mkRecTy_sort hw hΓ (by rw [recFields_map_fst]; exact Φ.canon_nodup)
    fun i hi ↦ ?_
  have hi' : i < Φ.canon.length := by rwa [recFields_length] at hi
  obtain ⟨u, hu, h⟩ := hty i hi'
  exact ⟨u, hu, by rw [recFields_getElem Φ hi']; exact h⟩

/-- The canonical record type is a record type of `Sort (w + 2)` exactly when each compiled
field type is a type of a universe at most `w + 1` after the fields canonically before it. -/
theorem toRecTy_hasType_iff {Γ : Ctx} {w : Level} (hΓ : WfCtx E S U Γ) (hw : w.WF U) :
    HasType E S U Γ (Φ.toRecTy w) (Term.sort (.succ (.succ w))) ↔
      ∀ (i : Nat) (hi : i < Φ.canon.length), ∃ u, u ≤ Level.succ w ∧
        HasType E S U (recTel (Φ.recFields.take i) ++ Γ)
          ((Φ.ty Φ.canon[i]).compile (Φ.canon.take i)) (Term.sort u) := by
  refine ⟨fun h i hi ↦ ?_, Φ.toRecTy_hasType hΓ hw⟩
  obtain ⟨u, hu, h'⟩ := HasType.mkRecTy_inv h i (by rwa [recFields_length])
  exact ⟨u, hu, by rwa [recFields_getElem Φ hi] at h'⟩

/-! ### Record types in a dependency order -/

/-- A dependency order of the field set: a list of labels in which the type of each field names
only labels listed before it. -/
def DepOrder (ls : List Name) : Prop :=
  ∀ (i : Nat) (hi : i < ls.length), ∀ ℓ' ∈ (Φ.ty ls[i]).deps, ℓ' ∈ ls.take i

/-- The record type of the field set with its fields in the order `ls`, the type of each
compiled after the labels before it. The canonical record type is the one in canonical order. -/
def recTyIn (w : Level) (ls : List Name) : Term :=
  mkRecTy w (Φ.recFieldsFrom [] ls)

/-- The field set is closed under dependencies: the labels the type of a field names are listed
in a dependency order, so each comes with the labels its own type names, listed before it. -/
def DepsClosed : Prop :=
  ∀ ℓ ∈ Φ.labels, Φ.DepOrder (Φ.ty ℓ).deps

/-- The canonical record type is the record type in canonical order. -/
theorem toRecTy_eq_recTyIn (w : Level) : Φ.toRecTy w = Φ.recTyIn w Φ.canon := rfl

/-- An order has one field for each of its labels. -/
@[simp] theorem recFieldsFrom_length (pre ls : List Name) :
    (Φ.recFieldsFrom pre ls).length = ls.length := by
  simpa using congrArg List.length (Φ.recFieldsFrom_map_fst pre ls)

/-- The field at a position of an order: the label there, with its type compiled after the
labels before it. -/
theorem recFieldsFrom_getElem {ls : List Name} {i : Nat} (hi : i < ls.length) :
    (Φ.recFieldsFrom [] ls)[i]'(by rw [recFieldsFrom_length]; exact hi) =
      (ls[i], (Φ.ty ls[i]).compile (ls.take i)) := by
  have h := Φ.recFieldsFrom_getElem? [] ls i
  rw [List.getElem?_eq_getElem hi, Option.map_some, List.nil_append] at h
  exact (List.getElem?_eq_some_iff.1 h).2

/-- The first fields of an order are the fields of the first labels. -/
theorem recFieldsFrom_take : ∀ (pre ls : List Name) (i : Nat),
    (Φ.recFieldsFrom pre ls).take i = Φ.recFieldsFrom pre (ls.take i)
  | _, [], _ => by simp [recFieldsFrom]
  | _, _ :: _, 0 => by simp [recFieldsFrom]
  | pre, ℓ :: rest, i + 1 => by
    simp [recFieldsFrom, recFieldsFrom_take (pre ++ [ℓ]) rest i]

/-- The fields of an order extended by a last label: its type is compiled after all the labels
before it. -/
theorem recFieldsFrom_snoc : ∀ (pre ls : List Name) (ℓ : Name),
    Φ.recFieldsFrom pre (ls ++ [ℓ]) =
      Φ.recFieldsFrom pre ls ++ [(ℓ, (Φ.ty ℓ).compile (pre ++ ls))]
  | pre, [], ℓ => by simp [recFieldsFrom]
  | pre, x :: ls, ℓ => by
    simp [recFieldsFrom, recFieldsFrom_snoc (pre ++ [x]) ls ℓ, List.append_assoc]

variable {Φ}

/-- A prefix of a dependency order is a dependency order. -/
theorem DepOrder.take {ls : List Name} (h : Φ.DepOrder ls) (k : Nat) :
    Φ.DepOrder (ls.take k) := by
  intro i hi ℓ' hℓ'
  have hi' : i < k ∧ i < ls.length := by simpa using hi
  rw [List.getElem_take] at hℓ'
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hi'.1)]
  exact h i hi'.2 ℓ' hℓ'

/-- A label the type of a field of a dependency order names is a label of the order. -/
theorem DepOrder.mem_of_dep {ls : List Name} (h : Φ.DepOrder ls) {i : Nat} (hi : i < ls.length)
    {ℓ' : Name} (hℓ' : ℓ' ∈ (Φ.ty ls[i]).deps) : ℓ' ∈ ls :=
  List.mem_of_mem_take (h i hi ℓ' hℓ')

/-- A telescope of labels of a field set that declares free the labels its types name is a
dependency order. -/
theorem Telescope.depOrder (hΦ : Φ.Named) {ls : List Name} (h : Φ.Telescope ∅ ls)
    (hmem : ∀ ℓ ∈ ls, ℓ ∈ Φ.labels) : Φ.DepOrder ls :=
  fun _ hi _ hℓ' ↦
    (Telescope.mem_of_fl h hi (hΦ _ (hmem _ (List.getElem_mem hi)) _ hℓ')).resolve_left
      (Finset.notMem_empty _)

/-- The canonical order is a dependency order. -/
theorem depOrder_canon (hΦ : Φ.Named) : Φ.DepOrder Φ.canon :=
  Telescope.depOrder hΦ Φ.telescope_canon fun _ ↦ Φ.mem_labels_of_mem_canon

/-- In the telescope of a dependency order, the variable of a field has the type of the field
compiled after all the labels of the order. -/
theorem DepOrder.lookup_recTel {ls : List Name} (h : Φ.DepOrder ls) (Γ : Ctx) {i : Nat}
    (hi : i < ls.length) :
    Ctx.Lookup (recTel (Φ.recFieldsFrom [] ls) ++ Γ) (ls.length - 1 - i)
      ((Φ.ty ls[i]).compile ls) := by
  have hlt : ls.length - 1 - i < (recTel (Φ.recFieldsFrom [] ls) ++ Γ).length := by
    simp only [List.length_append, recTel_length, recFieldsFrom_length]
    omega
  have hlk := Ctx.Lookup.of_getElem _ _ hlt
  have hget : (recTel (Φ.recFieldsFrom [] ls) ++ Γ)[ls.length - 1 - i] =
      (Φ.ty ls[i]).compile (ls.take i) := by
    have h1 : ls.length - 1 - i < (recTel (Φ.recFieldsFrom [] ls)).length := by
      simp only [recTel_length, recFieldsFrom_length]
      omega
    have h2 : ls.length - 1 - i < ((Φ.recFieldsFrom [] ls).map Prod.snd).length := by
      simp only [List.length_map, recFieldsFrom_length]
      omega
    rw [List.getElem_eq_iff, List.getElem?_append_left h1, recTel_eq_reverse,
      List.getElem?_reverse h2, List.getElem?_map, recFieldsFrom_getElem?, List.length_map,
      recFieldsFrom_length, show ls.length - 1 - (ls.length - 1 - i) = i by omega,
      List.getElem?_eq_getElem hi]
    rfl
  rw [hget, show ls.length - 1 - i + 1 = ls.length - i by omega,
    RecField.compile_take_liftN _ (Nat.le_of_lt hi) (h i hi)] at hlk
  exact hlk

/-- The telescope of a dependency order renames into the telescope of a dependency order that
has its labels, along the embedding of the labels: the variable of a field goes to the variable
of the field with its label, whose type is the renamed type. -/
theorem DepOrder.ctxRen (hE : E.ClosedTypes) {Γ : Ctx} {ls₁ ls₂ : List Name}
    (h₁ : Φ.DepOrder ls₁) (h₂ : Φ.DepOrder ls₂) (hsub : ∀ ℓ ∈ ls₂, ℓ ∈ ls₁)
    (hwf : WfCtx E S U (recTel (Φ.recFieldsFrom [] ls₁) ++ Γ)) :
    CtxRen E S U Γ (recTel (Φ.recFieldsFrom [] ls₁)) (recTel (Φ.recFieldsFrom [] ls₂))
      (embedRen ls₁ ls₂ ls₂.length) := by
  have hmem : ∀ m < ls₂.length, ∃ l, ls₂[m]? = some l ∧ l ∈ ls₁ := fun m hm ↦
    ⟨ls₂[m], List.getElem?_eq_getElem hm, hsub _ (List.getElem_mem hm)⟩
  refine CtxRen.of_lookup hE hwf (fun v hv ↦ ?_) (fun k ↦ ?_) (fun {i T} hi hlk ↦ ?_)
  · simp only [recTel_length, recFieldsFrom_length] at hv ⊢
    exact embedRen_lt_bound hv hmem
  · simp only [recTel_length, recFieldsFrom_length]
    rw [embedRen_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  · simp only [recTel_length, recFieldsFrom_length] at hi
    have hj : ls₂.length - 1 - i < ls₂.length := by omega
    have hlk₂ := h₂.lookup_recTel Γ hj
    rw [show ls₂.length - 1 - (ls₂.length - 1 - i) = i by omega] at hlk₂
    obtain ⟨_, rfl⟩ := hlk.eq_getElem
    obtain ⟨_, heq⟩ := hlk₂.eq_getElem
    rw [← heq, RecField.compile_rename_embedRen _ (fun x hx ↦ h₂.mem_of_dep hj hx) hsub]
    obtain ⟨i₁, hidx, hlt₁, hget₁⟩ := listIdxOf?_of_mem (hsub _ (List.getElem_mem hj))
    obtain ⟨_, hl⟩ := List.getElem?_eq_some_iff.1 hget₁
    rw [embedRen_lt hi (List.getElem?_eq_getElem hj) hidx, ← hl]
    exact h₁.lookup_recTel Γ hlt₁

/-! ### Rule `Rec-F` from the fields over their own dependencies -/

/-- Rule `Rec-F` for the record type in a dependency order, from the fields typed over their own
dependencies: the record type is a record type of `Sort (w + 2)` when the labels of the order
are distinct, the labels each type names are listed in a dependency order, and each type is a
type of a universe at most `w + 1` in the telescope of the fields it names alone. The typing of
a field is transported to its position along the embedding of its dependencies into the fields
before it (`CtxRen.hasType`). -/
theorem DepOrder.recTyIn_hasType (hE : E.ClosedTypes) {Γ : Ctx} {w : Level} {ls : List Name}
    (hls : Φ.DepOrder ls) (hΓ : WfCtx E S U Γ) (hw : w.WF U) (hnd : ls.Nodup)
    (hcl : ∀ ℓ ∈ ls, Φ.DepOrder (Φ.ty ℓ).deps)
    (hty : ∀ ℓ ∈ ls, ∃ u, u ≤ Level.succ w ∧
      HasType E S U (recTel (Φ.recFieldsFrom [] (Φ.ty ℓ).deps) ++ Γ) (Φ.ty ℓ).body
        (Term.sort u)) :
    HasType E S U Γ (Φ.recTyIn w ls) (Term.sort (.succ (.succ w))) := by
  have hfield : ∀ (i : Nat) (hi : i < ls.length),
      WfCtx E S U (recTel (Φ.recFieldsFrom [] (ls.take i)) ++ Γ) →
      ∃ u, u ≤ Level.succ w ∧ HasType E S U (recTel (Φ.recFieldsFrom [] (ls.take i)) ++ Γ)
        ((Φ.ty ls[i]).compile (ls.take i)) (Term.sort u) := by
    intro i hi hwf
    obtain ⟨u, hu, h⟩ := hty _ (List.getElem_mem hi)
    exact ⟨u, hu, ((hls.take i).ctxRen hE (hcl _ (List.getElem_mem hi)) (hls i hi) hwf).hasType
      hE hwf h⟩
  have hwf : ∀ k, k ≤ ls.length →
      WfCtx E S U (recTel (Φ.recFieldsFrom [] (ls.take k)) ++ Γ) := by
    intro k
    induction k with
    | zero => intro _; simpa [recFieldsFrom] using hΓ
    | succ k ih =>
      intro hk
      have hk' : k < ls.length := hk
      obtain ⟨u, -, h⟩ := hfield k hk' (ih (Nat.le_of_lt hk'))
      rw [List.take_succ_eq_append_getElem hk', recFieldsFrom_snoc, recTel_snoc,
        List.nil_append, List.cons_append]
      exact .ext h
  refine HasType.mkRecTy_sort hw hΓ (by rw [recFieldsFrom_map_fst]; exact hnd) fun i hi ↦ ?_
  have hi' : i < ls.length := by simpa using hi
  obtain ⟨u, hu, h⟩ := hfield i hi' (hwf i (Nat.le_of_lt hi'))
  refine ⟨u, hu, ?_⟩
  rw [recFieldsFrom_take, Φ.recFieldsFrom_getElem hi']
  exact h

/-- Rule `Rec-F` for the canonical record type, from the fields typed over their own
dependencies: for a field set that declares free the labels its types name and is closed under
dependencies, the canonical record type is a record type of `Sort (w + 2)` when the type of
each field is a type of a universe at most `w + 1` in the telescope of the fields it names
alone. -/
theorem toRecTy_hasType_of_fields (hE : E.ClosedTypes) {Γ : Ctx} {w : Level}
    (hΓ : WfCtx E S U Γ) (hw : w.WF U) (hΦ : Φ.Named) (hcl : Φ.DepsClosed)
    (hty : ∀ ℓ ∈ Φ.labels, ∃ u, u ≤ Level.succ w ∧
      HasType E S U (recTel (Φ.recFieldsFrom [] (Φ.ty ℓ).deps) ++ Γ) (Φ.ty ℓ).body
        (Term.sort u)) :
    HasType E S U Γ (Φ.toRecTy w) (Term.sort (.succ (.succ w))) :=
  (depOrder_canon hΦ).recTyIn_hasType hE hΓ hw Φ.canon_nodup
    (fun ℓ hℓ ↦ hcl ℓ (Φ.mem_labels_of_mem_canon hℓ))
    fun ℓ hℓ ↦ hty ℓ (Φ.mem_labels_of_mem_canon hℓ)

/-! ### The order of the fields is immaterial -/

/-- Rule `Rec-Sub` between two orders: the record type in a dependency order lies below the
record type, at a level at least as high, in a dependency order of some of its labels, when
both are typed. The premise of the rule at a field holds by reflexivity, since the type of the
field compiled at either position is, in the telescope of the subtype, the type compiled after
all its labels. -/
theorem DepOrder.recTyIn_sub (hE : E.ClosedTypes) {Γ : Ctx} {w w' : Level}
    {ls₁ ls₂ : List Name} (h₁ : Φ.DepOrder ls₁) (h₂ : Φ.DepOrder ls₂)
    (hsub : ∀ ℓ ∈ ls₂, ℓ ∈ ls₁) (hw : w ≤ w')
    (ht₁ : HasType E S U Γ (Φ.recTyIn w ls₁) (Term.sort (.succ (.succ w))))
    (ht₂ : HasType E S U Γ (Φ.recTyIn w' ls₂) (Term.sort (.succ (.succ w')))) :
    Sub E S U Γ (Φ.recTyIn w ls₁) (Φ.recTyIn w' ls₂) := by
  refine Derivable.subRec ht₁ ht₂ hw (fun j l A' hj ↦ ?_) (fun j l A' i A hj hi ↦ ?_)
  · rw [recFieldsFrom_map_fst]
    rw [recFieldsFrom_getElem?] at hj
    obtain ⟨ℓ, hℓ, heq⟩ := Option.map_eq_some_iff.1 hj
    cases heq
    exact hsub _ (List.mem_of_getElem? hℓ)
  · rw [recFieldsFrom_map_fst, recFieldsFrom_map_fst, recFieldsFrom_length]
    obtain ⟨u, hT⟩ := (HasType.recTel_wf hE ht₁).2 i l A hi
    rw [recFieldsFrom_length] at hT
    rw [recFieldsFrom_getElem?] at hj hi
    obtain ⟨ℓ₂, hℓ₂, heq₂⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨ℓ₁, hℓ₁, heq₁⟩ := Option.map_eq_some_iff.1 hi
    simp only [List.nil_append, Prod.mk.injEq] at heq₁ heq₂
    obtain ⟨rfl, rfl⟩ := heq₁
    obtain ⟨rfl, rfl⟩ := heq₂
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hℓ₁
    obtain ⟨hj', hjeq⟩ := List.getElem?_eq_some_iff.1 hℓ₂
    have hL : ((Φ.ty ls₁[i]).compile (ls₁.take i)).liftN (ls₁.length - i) =
        (Φ.ty ls₁[i]).compile ls₁ :=
      RecField.compile_take_liftN _ (Nat.le_of_lt hi') (h₁ i hi')
    have hR : ((Φ.ty ls₁[i]).compile (ls₂.take j)).rename (embedRen ls₁ ls₂ j) =
        (Φ.ty ls₁[i]).compile ls₁ := by
      have hlen : (ls₂.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj')
      have := RecField.compile_rename_embedRen (Φ.ty ls₁[i]) (ls₁ := ls₁) (ls₂ := ls₂.take j)
        (fun x hx ↦ h₂ j hj' x (hjeq ▸ hx)) (fun x hx ↦ hsub x (List.mem_of_mem_take hx))
      rw [hlen] at this
      rw [← this]
      exact rename_ext _ fun v ↦ (embedRen_take ls₁ ls₂ j v).symm
    rw [hL] at hT ⊢
    rw [hR]
    exact .subConv (RuleSet.DefEq.refl _) hT hT

/-- Two typed record types of one field set at one level, in two dependency orders of the same
labels, lie below each other: the kernel does not tell the orders apart. -/
theorem DepOrder.recTyIn_equiv (hE : E.ClosedTypes) {Γ : Ctx} {w : Level}
    {ls₁ ls₂ : List Name} (h₁ : Φ.DepOrder ls₁) (h₂ : Φ.DepOrder ls₂)
    (hmem : ∀ ℓ, ℓ ∈ ls₁ ↔ ℓ ∈ ls₂)
    (ht₁ : HasType E S U Γ (Φ.recTyIn w ls₁) (Term.sort (.succ (.succ w))))
    (ht₂ : HasType E S U Γ (Φ.recTyIn w ls₂) (Term.sort (.succ (.succ w)))) :
    Sub E S U Γ (Φ.recTyIn w ls₁) (Φ.recTyIn w ls₂) ∧
      Sub E S U Γ (Φ.recTyIn w ls₂) (Φ.recTyIn w ls₁) :=
  ⟨h₁.recTyIn_sub hE h₂ (fun ℓ h ↦ (hmem ℓ).2 h) (le_refl w) ht₁ ht₂,
    h₂.recTyIn_sub hE h₁ (fun ℓ h ↦ (hmem ℓ).1 h) (le_refl w) ht₂ ht₁⟩

/-- The canonical record type represents every order: for a field set that declares free the
labels its types name and is closed under dependencies, with each field typed over the fields it
names alone, the record type in any dependency order of the canonically ordered labels, each
listed once, is a record type of `Sort (w + 2)`, and it and the canonical record type lie below
each other. -/
theorem DepOrder.recTyIn_hasType_equiv_toRecTy (hE : E.ClosedTypes) {Γ : Ctx} {w : Level}
    {ls : List Name} (hls : Φ.DepOrder ls) (hΓ : WfCtx E S U Γ) (hw : w.WF U) (hΦ : Φ.Named)
    (hcl : Φ.DepsClosed) (hnd : ls.Nodup) (hmem : ∀ ℓ, ℓ ∈ ls ↔ ℓ ∈ Φ.canon)
    (hty : ∀ ℓ ∈ Φ.labels, ∃ u, u ≤ Level.succ w ∧
      HasType E S U (recTel (Φ.recFieldsFrom [] (Φ.ty ℓ).deps) ++ Γ) (Φ.ty ℓ).body
        (Term.sort u)) :
    HasType E S U Γ (Φ.recTyIn w ls) (Term.sort (.succ (.succ w))) ∧
      Sub E S U Γ (Φ.recTyIn w ls) (Φ.toRecTy w) ∧
      Sub E S U Γ (Φ.toRecTy w) (Φ.recTyIn w ls) := by
  have hlab : ∀ ℓ ∈ ls, ℓ ∈ Φ.labels := fun ℓ hℓ ↦ Φ.mem_labels_of_mem_canon ((hmem ℓ).1 hℓ)
  have ht := hls.recTyIn_hasType hE hΓ hw hnd (fun ℓ hℓ ↦ hcl ℓ (hlab ℓ hℓ))
    fun ℓ hℓ ↦ hty ℓ (hlab ℓ hℓ)
  have hc := toRecTy_hasType_of_fields hE hΓ hw hΦ hcl hty
  exact ⟨ht, hls.recTyIn_equiv hE (depOrder_canon hΦ) hmem ht hc⟩

variable (Φ)

/-! ### Presentations -/

private theorem exists_lookup {β : Type} : ∀ {fs : List (Name × β)} {ℓ : Name},
    ℓ ∈ fs.map Prod.fst → ∃ b, fs.lookup ℓ = some b ∧ (ℓ, b) ∈ fs
  | (k, b) :: fs, ℓ, h => by
    by_cases hk : ℓ = k
    · subst hk
      exact ⟨b, by simp [List.lookup], List.mem_cons_self ..⟩
    · rw [List.map_cons, List.mem_cons] at h
      obtain ⟨b', hb', hmem⟩ := exists_lookup (h.resolve_left hk)
      exact ⟨b', by simp [List.lookup, beq_false_of_ne hk, hb'],
        List.mem_cons_of_mem _ hmem⟩

private theorem lookup_eq_some_of_mem {β : Type} :
    ∀ {fs : List (Name × β)} {ℓ : Name} {b : β},
      (fs.map Prod.fst).Nodup → (ℓ, b) ∈ fs → fs.lookup ℓ = some b
  | (k, b') :: fs, ℓ, b, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 h with heq | hmem
    · cases heq
      simp [List.lookup]
    · have hℓ : ℓ ∈ fs.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hmem
      have hne : ℓ ≠ k := fun e ↦ hnd.1 (e ▸ hℓ)
      simp [List.lookup, beq_false_of_ne hne, lookup_eq_some_of_mem hnd.2 hmem]

private theorem lookup_eq_none_of_notMem {β : Type} : ∀ {fs : List (Name × β)} {ℓ : Name},
    ℓ ∉ fs.map Prod.fst → fs.lookup ℓ = none
  | [], _, _ => rfl
  | (k, b) :: fs, ℓ, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    have hk : ℓ ≠ k := h.1
    simp [List.lookup, beq_false_of_ne hk, lookup_eq_none_of_notMem h.2]

private theorem lookup_eq_of_perm {β : Type} {fs fs' : List (Name × β)} (hp : fs.Perm fs')
    (hnd : (fs.map Prod.fst).Nodup) (ℓ : Name) : fs.lookup ℓ = fs'.lookup ℓ := by
  have hnd' : (fs'.map Prod.fst).Nodup := (hp.map _).nodup_iff.1 hnd
  by_cases hℓ : ℓ ∈ fs.map Prod.fst
  · obtain ⟨b, -, hmem⟩ := exists_lookup hℓ
    rw [lookup_eq_some_of_mem hnd hmem, lookup_eq_some_of_mem hnd' (hp.subset hmem)]
  · rw [lookup_eq_none_of_notMem hℓ,
      lookup_eq_none_of_notMem fun h ↦ hℓ ((hp.map _).mem_iff.2 h)]

/-- A presentation of a record type, a list of labelled field types, is closed: each type names
only labels of the list other than its own. -/
def FieldsClosed (fs : List (Name × RecField)) : Prop :=
  ∀ p ∈ fs, ∀ ℓ' ∈ p.2.deps, ℓ' ∈ fs.map Prod.fst ∧ ℓ' ≠ p.1

/-- The field set of a closed presentation: its labels, the type listed at each, and as the
free labels of a type the labels it names. -/
def ofFields (fs : List (Name × RecField)) (h : FieldsClosed fs) : FieldSet Name RecField where
  labels := (fs.map Prod.fst).toFinset
  ty ℓ := (fs.lookup ℓ).getD default
  fl e := e.deps.toFinset
  fl_subset := by
    intro ℓ hℓ ℓ' hℓ'
    obtain ⟨e, he, hmem⟩ := exists_lookup (List.mem_toFinset.1 hℓ)
    rw [he, Option.getD_some] at hℓ'
    have := h (ℓ, e) hmem ℓ' (List.mem_toFinset.1 hℓ')
    exact ⟨List.mem_toFinset.2 this.1, this.2⟩

/-- The field set of a presentation declares free the labels its types name. -/
theorem named_ofFields {fs : List (Name × RecField)} (h : FieldsClosed fs) :
    (ofFields fs h).Named :=
  fun _ _ _ hℓ' ↦ List.mem_toFinset.2 hℓ'

/-- Two presentations of the same fields with distinct labels, in any two orders, have the same
field set. -/
theorem ofFields_perm {fs fs' : List (Name × RecField)} (h : FieldsClosed fs)
    (h' : FieldsClosed fs') (hp : fs.Perm fs') (hnd : (fs.map Prod.fst).Nodup) :
    ofFields fs h = ofFields fs' h' :=
  ext' (List.toFinset_eq_of_perm _ _ (hp.map _))
    (funext fun ℓ ↦ congrArg (·.getD default) (lookup_eq_of_perm hp hnd ℓ)) rfl

/-- Record types presented by the same fields in two orders have the same canonical record
type: the kernel's term does not depend on the order in which the fields are written. -/
theorem toRecTy_ofFields_perm {fs fs' : List (Name × RecField)} (h : FieldsClosed fs)
    (h' : FieldsClosed fs') (hp : fs.Perm fs') (hnd : (fs.map Prod.fst).Nodup) (w : Level) :
    (ofFields fs h).toRecTy w = (ofFields fs' h').toRecTy w :=
  toRecTy_congr (ofFields_perm h h' hp hnd) w

/-! ### Kernel telescopes -/

/-- The presentation of a kernel telescope: each field names the labels of the fields before
it, after the labels `pre`. -/
def teleFieldsFrom : List Name → List (Name × Term) → List (Name × RecField)
  | _, [] => []
  | pre, (l, A) :: fs => (l, ⟨pre, A⟩) :: teleFieldsFrom (pre ++ [l]) fs

/-- The presentation of a kernel telescope has the labels of the telescope, in its order. -/
theorem teleFieldsFrom_map_fst : ∀ (pre : List Name) (fs : List (Name × Term)),
    (teleFieldsFrom pre fs).map Prod.fst = fs.map Prod.fst
  | _, [] => rfl
  | pre, (l, A) :: fs => by
    rw [teleFieldsFrom, List.map_cons, teleFieldsFrom_map_fst (pre ++ [l]) fs, List.map_cons]

/-- The field at a position of the presentation of a kernel telescope: the field of the
telescope, naming the labels before it. -/
theorem teleFieldsFrom_getElem? : ∀ (pre : List Name) (fs : List (Name × Term)) (i : Nat),
    (teleFieldsFrom pre fs)[i]? =
      fs[i]?.map fun p ↦ (p.1, ⟨pre ++ (fs.map Prod.fst).take i, p.2⟩)
  | _, [], _ => by simp [teleFieldsFrom]
  | _, (_, _) :: _, 0 => by simp [teleFieldsFrom]
  | pre, (l, A) :: fs, i + 1 => by
    simp [teleFieldsFrom, teleFieldsFrom_getElem? (pre ++ [l]) fs i, List.append_assoc]

/-- In a list without repetitions, an element is among the first `k` exactly when its position
is below `k`. -/
private theorem getElem_mem_take_iff {α : Type} {ls : List α} (hnd : ls.Nodup) {i : Nat}
    (hi : i < ls.length) {k : Nat} : ls[i] ∈ ls.take k ↔ i < k := by
  constructor
  · intro h
    obtain ⟨m, hm, heq⟩ := List.mem_take_iff_getElem.1 h
    obtain rfl : m = i := hnd.getElem_inj_iff.1 heq
    omega
  · intro h
    exact List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩

/-- The presentation of a kernel telescope with distinct labels is closed. -/
theorem fieldsClosed_teleFieldsFrom {fs : List (Name × Term)} (hnd : (fs.map Prod.fst).Nodup) :
    FieldsClosed (teleFieldsFrom [] fs) := by
  intro p hp ℓ' hℓ'
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
  rw [teleFieldsFrom_getElem?] at hi
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hi
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hq
  simp only [List.nil_append] at hℓ'
  rw [teleFieldsFrom_map_fst]
  refine ⟨List.mem_of_mem_take hℓ', ?_⟩
  rintro rfl
  have hi'' : i < (fs.map Prod.fst).length := by simpa using hi'
  have := (getElem_mem_take_iff hnd hi'' (k := i)).1 (by simpa using hℓ')
  omega

/-- The field set a kernel telescope with distinct labels presents: its labels, the type of
each field with, as the labels it names, the labels of all the fields before it. -/
def ofTele (fs : List (Name × Term)) (hnd : (fs.map Prod.fst).Nodup) :
    FieldSet Name RecField :=
  ofFields (teleFieldsFrom [] fs) (fieldsClosed_teleFieldsFrom hnd)

/-- The labels of the field set of a kernel telescope are the labels of the telescope. -/
theorem mem_labels_ofTele {fs : List (Name × Term)} (hnd : (fs.map Prod.fst).Nodup) {ℓ : Name} :
    ℓ ∈ (ofTele fs hnd).labels ↔ ℓ ∈ fs.map Prod.fst := by
  have : (ofTele fs hnd).labels = (fs.map Prod.fst).toFinset :=
    congrArg List.toFinset (teleFieldsFrom_map_fst [] fs)
  rw [this, List.mem_toFinset]

/-- The type of a field of the field set of a kernel telescope: the type of the telescope, over
the labels before it. -/
theorem ofTele_ty {fs : List (Name × Term)} (hnd : (fs.map Prod.fst).Nodup) {i : Nat}
    (hi : i < (fs.map Prod.fst).length) :
    (ofTele fs hnd).ty (fs.map Prod.fst)[i] =
      ⟨(fs.map Prod.fst).take i, (fs[i]'(by simpa using hi)).2⟩ := by
  have hi' : i < fs.length := by simpa using hi
  have hget : (teleFieldsFrom [] fs)[i]? =
      some ((fs.map Prod.fst)[i], ⟨(fs.map Prod.fst).take i, fs[i].2⟩) := by
    rw [teleFieldsFrom_getElem?, List.getElem?_eq_getElem hi']
    simp
  show ((teleFieldsFrom [] fs).lookup (fs.map Prod.fst)[i]).getD default = _
  rw [lookup_eq_some_of_mem (by rw [teleFieldsFrom_map_fst]; exact hnd)
    (List.mem_of_getElem? hget), Option.getD_some]

/-- The field set of a kernel telescope declares free the labels its types name. -/
theorem named_ofTele {fs : List (Name × Term)} (hnd : (fs.map Prod.fst).Nodup) :
    (ofTele fs hnd).Named :=
  named_ofFields _

/-- The order of a kernel telescope is a dependency order of its field set. -/
theorem depOrder_ofTele {fs : List (Name × Term)} (hnd : (fs.map Prod.fst).Nodup) :
    (ofTele fs hnd).DepOrder (fs.map Prod.fst) := by
  intro i hi ℓ' hℓ'
  rw [ofTele_ty hnd hi] at hℓ'
  exact hℓ'

/-- The field set of a kernel telescope is closed under dependencies. -/
theorem depsClosed_ofTele {fs : List (Name × Term)} (hnd : (fs.map Prod.fst).Nodup) :
    (ofTele fs hnd).DepsClosed := by
  intro ℓ hℓ
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((mem_labels_ofTele hnd).1 hℓ)
  rw [ofTele_ty hnd hi]
  exact (depOrder_ofTele hnd).take i

/-- The fields of the field set of a kernel telescope, in the order of the telescope, are the
fields of the telescope: a type that names all the fields before it compiles to itself. -/
theorem recFieldsFrom_ofTele {fs : List (Name × Term)} (hnd : (fs.map Prod.fst).Nodup) :
    (ofTele fs hnd).recFieldsFrom [] (fs.map Prod.fst) = fs := by
  apply List.ext_getElem?
  intro i
  rw [recFieldsFrom_getElem?]
  by_cases hi : i < fs.length
  · have hi' : i < (fs.map Prod.fst).length := by simpa using hi
    have hlen : ((fs.map Prod.fst).take i).length = i :=
      List.length_take_of_le (Nat.le_of_lt hi')
    have hid : fs[i].2.rename
        (embedRen ((fs.map Prod.fst).take i) ((fs.map Prod.fst).take i) i) = fs[i].2 := by
      conv_rhs => rw [← rename_id fs[i].2]
      exact rename_ext _ fun v ↦ by
        have := embedRen_self (hnd.sublist (List.take_sublist i _)) v
        rwa [hlen] at this
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi, Option.map_some,
      ofTele_ty hnd hi']
    simp only [List.nil_append, RecField.compile, hlen, hid, List.getElem_map]
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by omega)]
    rfl

/-- A kernel telescope with distinct labels is the record type of its field set in its own
order. -/
theorem recTyIn_ofTele {fs : List (Name × Term)} (hnd : (fs.map Prod.fst).Nodup) (w : Level) :
    (ofTele fs hnd).recTyIn w (fs.map Prod.fst) = mkRecTy w fs := by
  rw [recTyIn, recFieldsFrom_ofTele]

/-- After the first `k` labels of a kernel telescope, the only field of its field set that is
selectable is the next one. -/
private theorem mem_avail_ofTele {fs : List (Name × Term)} (hnd : (fs.map Prod.fst).Nodup)
    {k : Nat} {ℓ : Name} :
    ℓ ∈ (ofTele fs hnd).avail ((fs.map Prod.fst).take k).toFinset ↔
      ∃ hk : k < (fs.map Prod.fst).length, ℓ = (fs.map Prod.fst)[k] := by
  have hfl : ∀ (j : Nat) (hj : j < (fs.map Prod.fst).length),
      (ofTele fs hnd).fl ((ofTele fs hnd).ty (fs.map Prod.fst)[j]) =
        ((fs.map Prod.fst).take j).toFinset := fun j hj ↦ by
    rw [ofTele_ty hnd hj]
    rfl
  rw [mem_avail, mem_labels_ofTele, List.mem_toFinset]
  constructor
  · rintro ⟨hℓ, hnot, hsub⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hℓ
    rw [getElem_mem_take_iff hnd hj] at hnot
    rw [hfl j hj] at hsub
    have hkj : ¬ k < j := fun hkj ↦ by
      have hk : k < (fs.map Prod.fst).length := by omega
      have h1 : (fs.map Prod.fst)[k] ∈ ((fs.map Prod.fst).take j).toFinset :=
        List.mem_toFinset.2 ((getElem_mem_take_iff hnd hk).2 hkj)
      have h2 := (getElem_mem_take_iff hnd hk).1 (List.mem_toFinset.1 (hsub h1))
      omega
    obtain rfl : j = k := by omega
    exact ⟨hj, rfl⟩
  · rintro ⟨hk, rfl⟩
    refine ⟨List.getElem_mem hk, ?_, ?_⟩
    · rw [getElem_mem_take_iff hnd hk]
      omega
    · rw [hfl k hk]

/-- The canonical order of the field set of a kernel telescope, from its first `k` labels on,
is the rest of the telescope. -/
private theorem canonAux_ofTele {fs : List (Name × Term)} (hnd : (fs.map Prod.fst).Nodup) :
    ∀ (m k : Nat), k + m = (fs.map Prod.fst).length →
      (ofTele fs hnd).canonAux ((fs.map Prod.fst).take k).toFinset = (fs.map Prod.fst).drop k
  | 0, k, hk => by
    rw [canonAux]
    split_ifs with h
    · obtain ⟨ℓ, hℓ⟩ := h
      obtain ⟨hlt, -⟩ := (mem_avail_ofTele hnd).1 hℓ
      omega
    · rw [List.drop_of_length_le (by omega)]
  | m + 1, k, hk => by
    have hlt : k < (fs.map Prod.fst).length := by omega
    rw [canonAux]
    split_ifs with h
    · obtain ⟨_, hmin⟩ := (mem_avail_ofTele hnd).1 (Finset.min'_mem _ h)
      have hins : insert (fs.map Prod.fst)[k] ((fs.map Prod.fst).take k).toFinset =
          ((fs.map Prod.fst).take (k + 1)).toFinset := by
        rw [List.take_succ_eq_append_getElem hlt]
        ext x
        simp [or_comm]
      rw [hmin, hins, canonAux_ofTele hnd m (k + 1) (by omega), ← List.drop_eq_getElem_cons hlt]
    · exact absurd ⟨_, (mem_avail_ofTele hnd).2 ⟨hlt, rfl⟩⟩ h

/-- The canonical order of the field set of a kernel telescope is the order of the telescope:
each field names all the fields before it, so no other order respects the dependencies. -/
theorem canon_ofTele {fs : List (Name × Term)} (hnd : (fs.map Prod.fst).Nodup) :
    (ofTele fs hnd).canon = fs.map Prod.fst := by
  have h := canonAux_ofTele hnd (fs.map Prod.fst).length 0 (Nat.zero_add _)
  simpa [canon] using h

/-- Every kernel record type with distinct labels is canonical: it is the canonical record type
of the field set it presents, in which each field names the fields before it. -/
theorem toRecTy_ofTele {fs : List (Name × Term)} (hnd : (fs.map Prod.fst).Nodup) (w : Level) :
    (ofTele fs hnd).toRecTy w = mkRecTy w fs := by
  rw [toRecTy, recFields, canon_ofTele, recFieldsFrom_ofTele]

/-- The fields of a typed kernel record type are typed over the fields they name in its field
set, the fields before them: the field set of a typed kernel record type meets the hypotheses of
`toRecTy_hasType_of_fields`. -/
theorem ofTele_fields_hasType {Γ : Ctx} {w : Level} {fs : List (Name × Term)} {T : Term}
    (hnd : (fs.map Prod.fst).Nodup) (h : HasType E S U Γ (mkRecTy w fs) T) :
    ∀ ℓ ∈ (ofTele fs hnd).labels, ∃ u, u ≤ Level.succ w ∧
      HasType E S U
        (recTel ((ofTele fs hnd).recFieldsFrom [] ((ofTele fs hnd).ty ℓ).deps) ++ Γ)
        ((ofTele fs hnd).ty ℓ).body (Term.sort u) := by
  intro ℓ hℓ
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((mem_labels_ofTele hnd).1 hℓ)
  obtain ⟨u, hu, hA⟩ := HasType.mkRecTy_inv h i (by simpa using hi)
  refine ⟨u, hu, ?_⟩
  rw [ofTele_ty hnd hi]
  show HasType E S U
    (recTel ((ofTele fs hnd).recFieldsFrom [] ((fs.map Prod.fst).take i)) ++ Γ) _ _
  rw [← recFieldsFrom_take, recFieldsFrom_ofTele]
  exact hA

/-- Rule `Rec-F` for a kernel telescope with distinct labels, read on its field set: it is a
record type of `Sort (w + 2)` exactly when each field is a type of a universe at most `w + 1`
over the fields it names. Each field names all the fields before it, so this converse of
`toRecTy_hasType_of_fields` removes no field from a context. -/
theorem mkRecTy_hasType_iff_ofTele (hE : E.ClosedTypes) {Γ : Ctx} {w : Level}
    {fs : List (Name × Term)} (hΓ : WfCtx E S U Γ) (hw : w.WF U)
    (hnd : (fs.map Prod.fst).Nodup) :
    HasType E S U Γ (mkRecTy w fs) (Term.sort (.succ (.succ w))) ↔
      ∀ ℓ ∈ (ofTele fs hnd).labels, ∃ u, u ≤ Level.succ w ∧
        HasType E S U
          (recTel ((ofTele fs hnd).recFieldsFrom [] ((ofTele fs hnd).ty ℓ).deps) ++ Γ)
          ((ofTele fs hnd).ty ℓ).body (Term.sort u) := by
  refine ⟨ofTele_fields_hasType hnd, fun hty ↦ ?_⟩
  rw [← toRecTy_ofTele hnd w]
  exact toRecTy_hasType_of_fields hE hΓ hw (named_ofTele hnd) (depsClosed_ofTele hnd) hty

/-- Every typed kernel record type is the canonical record type of a field set that declares
free the labels its types name and is closed under dependencies. -/
theorem exists_toRecTy_eq_of_hasType {Γ : Ctx} {w : Level} {fs : List (Name × Term)} {T : Term}
    (h : HasType E S U Γ (mkRecTy w fs) T) :
    ∃ Ψ : FieldSet Name RecField, Ψ.Named ∧ Ψ.DepsClosed ∧ Ψ.toRecTy w = mkRecTy w fs :=
  have hnd := IsRecTy.mkRecTy_iff.1 (HasType.mkRecTy_isRecTy h)
  ⟨ofTele fs hnd, named_ofTele hnd, depsClosed_ofTele hnd, toRecTy_ofTele hnd w⟩

variable {Φ}

/-- A typed kernel record type and the canonical record type of a field set that presents it,
in a dependency order of the canonically ordered labels, lie below each other, when the
canonical record type is typed. -/
theorem mkRecTy_equiv_toRecTy (hE : E.ClosedTypes) {Γ : Ctx} {w : Level}
    {fs : List (Name × Term)} {ls : List Name} (hΦ : Φ.Named) (hls : Φ.DepOrder ls)
    (hmem : ∀ ℓ, ℓ ∈ ls ↔ ℓ ∈ Φ.canon) (hfs : Φ.recFieldsFrom [] ls = fs)
    (ht : HasType E S U Γ (mkRecTy w fs) (Term.sort (.succ (.succ w))))
    (hc : HasType E S U Γ (Φ.toRecTy w) (Term.sort (.succ (.succ w)))) :
    Sub E S U Γ (mkRecTy w fs) (Φ.toRecTy w) ∧ Sub E S U Γ (Φ.toRecTy w) (mkRecTy w fs) := by
  subst hfs
  exact hls.recTyIn_equiv hE (depOrder_canon hΦ) hmem ht hc

end KG.FieldSet

end Eigenius
