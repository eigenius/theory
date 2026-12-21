module

public import Mathlib.Order.Basic

/-!
# Universe levels

Chapter 2, Section 2.3 (`def:mltt-levels`, `prop:mltt-levels`).

Level expressions are built from zero, successor, maximum, the impredicative maximum, and
parameters. A level assignment sends parameters to naturals; the order is pointwise over all
assignments and equivalence is the order both ways. `inst` substitutes a list of levels for the
parameters of a declaration, which is the prenex universe polymorphism of Section 2.3.

The decidability of the order, equivalence, and cumulativity (`prop:mltt-levels`) is formalized
by case-splitting each occurring parameter into zero or positive (`succ`), which eliminates
`imax` and reduces each branch to a finite offset maximum.
-/

@[expose] public section

namespace Eigenius

/-- Level expressions (`def:mltt-levels`): `param i` is the `i`-th level parameter. -/
inductive Level where
  | zero : Level
  | succ : Level → Level
  | max : Level → Level → Level
  | imax : Level → Level → Level
  | param : Nat → Level
  deriving DecidableEq, Repr

namespace Level

instance : Inhabited Level := ⟨.zero⟩

/-- The impredicative maximum on naturals: `0` when the second argument is `0`, else the
maximum. -/
def natImax (a b : Nat) : Nat :=
  if b = 0 then 0 else Nat.max a b

@[simp] theorem natImax_zero (a : Nat) : natImax a 0 = 0 := rfl

@[simp] theorem natImax_succ (a b : Nat) : natImax a (b + 1) = Nat.max a (b + 1) := rfl

/-- The value `⟦ℓ⟧_ρ` under a level assignment `ρ` (`def:mltt-levels`). -/
def eval (ρ : Nat → Nat) : Level → Nat
  | zero => 0
  | succ l => l.eval ρ + 1
  | max l₁ l₂ => Nat.max (l₁.eval ρ) (l₂.eval ρ)
  | imax l₁ l₂ => natImax (l₁.eval ρ) (l₂.eval ρ)
  | param i => ρ i

/-- Well-formedness: every parameter is among the `n` in scope. -/
def WF (n : Nat) : Level → Prop
  | zero => True
  | succ l => l.WF n
  | max l₁ l₂ => l₁.WF n ∧ l₂.WF n
  | imax l₁ l₂ => l₁.WF n ∧ l₂.WF n
  | param i => i < n

instance decidableWF (n : Nat) : (l : Level) → Decidable (WF n l)
  | zero => inferInstanceAs (Decidable True)
  | succ l => decidableWF n l
  | max l₁ l₂ => @instDecidableAnd _ _ (decidableWF n l₁) (decidableWF n l₂)
  | imax l₁ l₂ => @instDecidableAnd _ _ (decidableWF n l₁) (decidableWF n l₂)
  | param i => inferInstanceAs (Decidable (i < n))

/-- The order on levels: pointwise under every assignment (`def:mltt-levels`). -/
protected def LE (a b : Level) : Prop :=
  ∀ ρ, a.eval ρ ≤ b.eval ρ

/-- `≤` is a preorder (`prop:mltt-levels`). -/
instance : Preorder Level where
  le := Level.LE
  le_refl _ _ := Nat.le_refl _
  le_trans _ _ _ h₁ h₂ ρ := Nat.le_trans (h₁ ρ) (h₂ ρ)

theorem le_def {a b : Level} : a ≤ b ↔ ∀ ρ, a.eval ρ ≤ b.eval ρ :=
  Iff.rfl

/-- Equivalence of levels: equal value under every assignment, which is the order both ways. -/
protected def Equiv (a b : Level) : Prop :=
  ∀ ρ, a.eval ρ = b.eval ρ

instance : Setoid Level where
  r := Level.Equiv
  iseqv := ⟨fun _ _ ↦ rfl, fun h ρ ↦ (h ρ).symm, fun h₁ h₂ ρ ↦ (h₁ ρ).trans (h₂ ρ)⟩

theorem equiv_def {a b : Level} : a ≈ b ↔ ∀ ρ, a.eval ρ = b.eval ρ :=
  Iff.rfl

theorem equiv_iff_le {a b : Level} : a ≈ b ↔ a ≤ b ∧ b ≤ a := by
  simp only [equiv_def, le_def, Nat.le_antisymm_iff, forall_and]

theorem Equiv.le {a b : Level} (h : a ≈ b) : a ≤ b :=
  (equiv_iff_le.mp h).1

theorem Equiv.ge {a b : Level} (h : a ≈ b) : b ≤ a :=
  (equiv_iff_le.mp h).2

theorem zero_le (a : Level) : zero ≤ a :=
  fun _ ↦ Nat.zero_le _

theorem le_succ (a : Level) : a ≤ succ a :=
  fun _ ↦ Nat.le_succ _

theorem succ_le_succ {a b : Level} (h : a ≤ b) : succ a ≤ succ b :=
  fun ρ ↦ Nat.succ_le_succ (h ρ)

theorem le_max_left (a b : Level) : a ≤ max a b :=
  fun _ ↦ Nat.le_max_left _ _

theorem le_max_right (a b : Level) : b ≤ max a b :=
  fun _ ↦ Nat.le_max_right _ _

theorem max_le {a b c : Level} (h₁ : a ≤ c) (h₂ : b ≤ c) : max a b ≤ c :=
  fun ρ ↦ Nat.max_le.mpr ⟨h₁ ρ, h₂ ρ⟩

theorem imax_le_imax {a₁ a₂ b₁ b₂ : Level} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    imax a₁ a₂ ≤ imax b₁ b₂ := by
  intro ρ
  have h₁ := h₁ ρ
  have h₂ := h₂ ρ
  simp only [eval, natImax]
  split <;> split
  all_goals first
    | omega
    | (simp only [Nat.max_def]; split <;> split <;> omega)

/-- A level below `zero` is equivalent to it. -/
theorem equiv_zero_of_le_zero {a : Level} (h : a ≤ zero) : a ≈ zero :=
  fun ρ ↦ Nat.le_zero.mp (h ρ)

theorem max_le_max {a₁ a₂ b₁ b₂ : Level} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    max a₁ a₂ ≤ max b₁ b₂ :=
  max_le (le_trans h₁ (le_max_left _ _)) (le_trans h₂ (le_max_right _ _))

/-- `∼` is a congruence for `succ` (`prop:mltt-levels`). -/
theorem succ_congr {a b : Level} (h : a ≈ b) : succ a ≈ succ b := by
  simpa [equiv_def, eval] using h

theorem succ_congr_iff {a b : Level} : succ a ≈ succ b ↔ a ≈ b := by
  simp [equiv_def, eval]

/-- `∼` is a congruence for `max` (`prop:mltt-levels`). -/
theorem max_congr {a₁ a₂ b₁ b₂ : Level} (h₁ : a₁ ≈ b₁) (h₂ : a₂ ≈ b₂) :
    max a₁ a₂ ≈ max b₁ b₂ := by
  simp_all [equiv_def, eval]

/-- `∼` is a congruence for `imax` (`prop:mltt-levels`). -/
theorem imax_congr {a₁ a₂ b₁ b₂ : Level} (h₁ : a₁ ≈ b₁) (h₂ : a₂ ≈ b₂) :
    imax a₁ a₂ ≈ imax b₁ b₂ := by
  simp_all [equiv_def, eval]

theorem max_comm (a b : Level) : max a b ≈ max b a := by
  simp [equiv_def, eval, Nat.max_comm]

theorem max_self (a : Level) : max a a ≈ a := by
  simp [equiv_def, eval]

/-- `imax ℓ 0 ∼ 0` (`prop:mltt-levels`). -/
theorem imax_zero (a : Level) : imax a zero ≈ zero := by
  simp [equiv_def, eval]

/-- `imax ℓ (succ m) ∼ max ℓ (succ m)` (`prop:mltt-levels`). -/
theorem imax_succ (a b : Level) : imax a (succ b) ≈ max a (succ b) := by
  simp [equiv_def, eval]

theorem zero_imax (a : Level) : imax zero a ≈ a := by
  intro ρ
  simp only [eval, natImax]
  split_ifs with h <;> simp [h]

theorem imax_self (a : Level) : imax a a ≈ a := by
  intro ρ
  simp only [eval, natImax]
  split_ifs with h <;> simp [h]

/-- A level that is never zero makes `imax` an ordinary maximum. -/
def IsNeverZero (a : Level) : Prop :=
  ∀ ρ, a.eval ρ ≠ 0

theorem IsNeverZero.imax_eq_max {a b : Level} (h : IsNeverZero b) : imax a b ≈ max a b := by
  intro ρ
  simp [eval, natImax, h ρ]

/-! ### Level substitution -/

/-- Substitution of the levels `ls` for the parameters, `ℓ[ℓ̄/ū]` (`def:mltt-substitution`). -/
def inst (ls : List Level) : Level → Level
  | zero => zero
  | succ l => succ (l.inst ls)
  | max l₁ l₂ => max (l₁.inst ls) (l₂.inst ls)
  | imax l₁ l₂ => imax (l₁.inst ls) (l₂.inst ls)
  | param i => ls[i]?.getD zero

/-- Evaluating a substituted level evaluates the substituted levels first
(`prop:mltt-levels`, compatibility with level substitution). -/
theorem eval_inst (ls : List Level) (ρ : Nat → Nat) (l : Level) :
    (l.inst ls).eval ρ = l.eval fun i ↦ (ls[i]?.getD zero).eval ρ := by
  induction l <;> simp [eval, inst, *]

theorem inst_inst (ls ls' : List Level) (l : Level) :
    (l.inst ls).inst ls' = l.inst (ls.map (inst ls')) := by
  induction l with
  | zero => rfl
  | succ l ih => simp [inst, ih]
  | max l₁ l₂ ih₁ ih₂ => simp [inst, ih₁, ih₂]
  | imax l₁ l₂ ih₁ ih₂ => simp [inst, ih₁, ih₂]
  | param i =>
    simp only [inst, List.getElem?_map]
    cases ls[i]? <;> simp [inst]

/-- The order is compatible with level substitution (`prop:mltt-levels`). -/
theorem inst_le_inst {a b : Level} (h : a ≤ b) (ls : List Level) : a.inst ls ≤ b.inst ls := by
  intro ρ
  rw [eval_inst, eval_inst]
  exact h _

/-- Equivalence is a congruence for level substitution (`prop:mltt-levels`). -/
theorem inst_congr {a b : Level} (h : a ≈ b) (ls : List Level) : a.inst ls ≈ b.inst ls :=
  equiv_iff_le.mpr ⟨inst_le_inst (Equiv.le h) ls, inst_le_inst (Equiv.ge h) ls⟩

/-! ### The cumulativity order -/

/-- The order of cumulativity (Rule `S-Cum`, `def:mltt-levels`): `a` is below `b` and `b` is
`zero` wherever `a` is, under every assignment. `Prop` lies below no type universe, and the type
universes are ordered by `≤`. -/
def CumLe (a b : Level) : Prop :=
  ∀ ρ, a.eval ρ ≤ b.eval ρ ∧ (a.eval ρ = 0 → b.eval ρ = 0)

theorem CumLe.le {a b : Level} (h : a.CumLe b) : a ≤ b :=
  fun ρ ↦ (h ρ).1

theorem CumLe.refl (a : Level) : a.CumLe a :=
  fun _ ↦ ⟨Nat.le_refl _, id⟩

theorem CumLe.trans {a b c : Level} (h₁ : a.CumLe b) (h₂ : b.CumLe c) : a.CumLe c :=
  fun ρ ↦ ⟨Nat.le_trans (h₁ ρ).1 (h₂ ρ).1, fun h ↦ (h₂ ρ).2 ((h₁ ρ).2 h)⟩

theorem CumLe.of_equiv {a b : Level} (h : a ≈ b) : a.CumLe b :=
  fun ρ ↦ ⟨Nat.le_of_eq (h ρ), fun h₀ ↦ (h ρ) ▸ h₀⟩

/-- Below a level that is never zero, the order of cumulativity is the order `≤`. -/
theorem CumLe.of_le {a b : Level} (ha : IsNeverZero a) (h : a ≤ b) : a.CumLe b :=
  fun ρ ↦ ⟨h ρ, fun h₀ ↦ absurd h₀ (ha ρ)⟩

theorem CumLe.succ {a b : Level} (h : a ≤ b) : (succ a).CumLe (succ b) :=
  CumLe.of_le (fun _ ↦ Nat.succ_ne_zero _) (succ_le_succ h)

/-- The order of cumulativity is compatible with level substitution. -/
theorem CumLe.inst {a b : Level} (h : a.CumLe b) (ls : List Level) :
    (a.inst ls).CumLe (b.inst ls) := by
  intro ρ
  rw [eval_inst, eval_inst]
  exact h _

/-- The level order `≤` is compatible with level substitution. -/
theorem LE.inst {a b : Level} (h : a ≤ b) (ls : List Level) : a.inst ls ≤ b.inst ls := by
  intro ρ
  rw [eval_inst, eval_inst]
  exact h _

/-- `imax` is monotone in the order of cumulativity in its second argument, which decides whether
it is `zero`. -/
theorem CumLe.imax {a₁ a₂ b₁ b₂ : Level} (h₁ : a₁ ≤ b₁) (h₂ : a₂.CumLe b₂) :
    (imax a₁ a₂).CumLe (imax b₁ b₂) := by
  intro ρ
  refine ⟨imax_le_imax h₁ h₂.le ρ, fun h₀ ↦ ?_⟩
  have hb : b₂.eval ρ = 0 := by
    by_cases ha : a₂.eval ρ = 0
    · exact (h₂ ρ).2 ha
    · exfalso
      simp only [eval, natImax, ha, ↓reduceIte, Nat.max_def] at h₀
      split at h₀ <;> omega
  simp [eval, natImax, hb]

theorem CumLe.max {a₁ a₂ b₁ b₂ : Level} (h₁ : a₁.CumLe b₁) (h₂ : a₂.CumLe b₂) :
    (max a₁ a₂).CumLe (max b₁ b₂) := by
  intro ρ
  refine ⟨max_le_max h₁.le h₂.le ρ, fun h₀ ↦ ?_⟩
  simp only [eval, Nat.max_def] at h₀ ⊢
  have ha₁ : a₁.eval ρ = 0 := by split at h₀ <;> omega
  have ha₂ : a₂.eval ρ = 0 := by split at h₀ <;> omega
  rw [(h₁ ρ).2 ha₁, (h₂ ρ).2 ha₂]
  simp

/-- `Prop` lies below no type universe: `zero` is not below a successor. -/
theorem not_cumLe_zero_succ (a : Level) : ¬ zero.CumLe (succ a) :=
  fun h ↦ Nat.succ_ne_zero _ ((h fun _ ↦ 0).2 rfl)

/-- `zero` lies below exactly the levels equivalent to it. -/
theorem cumLe_zero_iff {b : Level} : zero.CumLe b ↔ b ≈ zero :=
  ⟨fun h ρ ↦ (h ρ).2 rfl, fun h ρ ↦ ⟨Nat.zero_le _, fun _ ↦ h ρ⟩⟩

/-- Level substitution is a congruence in the substituted levels: lists of equivalent levels of
the same length substitute to equivalent levels (`prop:mltt-levels`). -/
theorem inst_congr_subst {ls ls' : List Level} (hlen : ls.length = ls'.length)
    (h : ∀ i (hi : i < ls.length), ls[i] ≈ ls'[i]'(hlen ▸ hi)) (l : Level) :
    l.inst ls ≈ l.inst ls' := by
  intro ρ
  rw [eval_inst, eval_inst]
  congr 1
  funext i
  by_cases hi : i < ls.length
  · simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi),
      Option.getD_some]
    exact equiv_def.mp (h i hi) ρ
  · simp only [List.getElem?_eq_none (Nat.le_of_not_lt hi),
      List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hi), Option.getD_none]

/-- The parameters `u₀, …, uₙ₋₁` as levels. -/
def params (n : Nat) : List Level :=
  (List.range n).map param

@[simp] theorem params_length (n : Nat) : (params n).length = n := by simp [params]

theorem params_wf (n : Nat) : ∀ l ∈ params n, l.WF n := by
  simp [params, WF]

theorem WF.inst {n : Nat} {ls : List Level} (H : ∀ l ∈ ls, l.WF n) {l : Level} :
    (l.inst ls).WF n := by
  induction l with
  | zero => trivial
  | succ _ ih => exact ih
  | max _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | imax _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | param i =>
    simp only [Level.inst]
    cases e : ls[i]? with
    | none => trivial
    | some l => exact H _ (List.mem_of_getElem? e)

/-- Substituting the parameters for themselves is the identity on well-formed levels. -/
theorem inst_id {n : Nat} {l : Level} (h : l.WF n) : l.inst (params n) = l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [inst, ih h]
  | max l₁ l₂ ih₁ ih₂ => simp [inst, ih₁ h.1, ih₂ h.2]
  | imax l₁ l₂ ih₁ ih₂ => simp [inst, ih₁ h.1, ih₂ h.2]
  | param i =>
    simp only [WF] at h
    simp [inst, params, List.getElem?_range h]

/-! ### Decidability of the orders on levels (`prop:mltt-levels`) -/

/-- Normal form of an `imax`-free level expression after substituting `0` or `u'ᵢ + 1` for each
parameter: `max(const, max_{(i, k) ∈ offsets} (ρ' i + k))`. -/
structure NF where
  const : Nat
  offsets : List (Nat × Nat)

namespace NF

/-- Maximum of the parameter offsets `ρ i + k` in a list. -/
def evalOffsets (ρ : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, k) :: ps => Nat.max (ρ i + k) (evalOffsets ρ ps)

/-- Semantic value of a normal form under an assignment `ρ`. -/
def eval (ρ : Nat → Nat) (nf : NF) : Nat :=
  Nat.max nf.const (evalOffsets ρ nf.offsets)

/-- All parameter offsets in a normal form are positive (true when every positive parameter is
substituted by `u'ᵢ + 1`). -/
def PosOffsets (nf : NF) : Prop :=
  ∀ p ∈ nf.offsets, 0 < p.2

/-- The constant zero normal form. -/
def zero : NF :=
  ⟨0, []⟩

/-- Successor of a normal form. -/
def succ (nf : NF) : NF :=
  ⟨nf.const + 1, nf.offsets.map fun (i, k) ↦ (i, k + 1)⟩

/-- Maximum of two normal forms. -/
def max (nf₁ nf₂ : NF) : NF :=
  ⟨Nat.max nf₁.const nf₂.const, nf₁.offsets ++ nf₂.offsets⟩

/-- Impredicative maximum of two normal forms with positive offsets: `0` when the second is
identically zero, else ordinary maximum. -/
def imax (nf₁ nf₂ : NF) : NF :=
  if nf₂.const = 0 ∧ nf₂.offsets.isEmpty then zero else max nf₁ nf₂

/-- Normalize a level under a sign assignment `σ`: `σ i = false` substitutes `0` for `param i`
and `σ i = true` substitutes `succ (param i)`. -/
def ofLevel (σ : Nat → Bool) : Level → NF
  | .zero => zero
  | .succ l => (ofLevel σ l).succ
  | .max l₁ l₂ => max (ofLevel σ l₁) (ofLevel σ l₂)
  | .imax l₁ l₂ => imax (ofLevel σ l₁) (ofLevel σ l₂)
  | .param i => if σ i then ⟨0, [(i, 1)]⟩ else zero

/-- The valuation induced by a sign assignment `σ` and a residual assignment `ρ'`:
`0` when `σ i = false`, and `ρ' i + 1` when `σ i = true`. -/
def signVal (σ : Nat → Bool) (ρ' : Nat → Nat) (i : Nat) : Nat :=
  if σ i then ρ' i + 1 else 0

theorem evalOffsets_append (ρ : Nat → Nat) (ps qs : List (Nat × Nat)) :
    evalOffsets ρ (ps ++ qs) = Nat.max (evalOffsets ρ ps) (evalOffsets ρ qs) := by
  induction ps with
  | nil => simp [evalOffsets]
  | cons p ps ih =>
    simp only [List.cons_append, evalOffsets, ih, Nat.max_def]
    split_ifs <;> omega

theorem max_evalOffsets_map_succ (ρ : Nat → Nat) (ps : List (Nat × Nat)) (c : Nat) :
    Nat.max (c + 1) (evalOffsets ρ (ps.map fun (i, k) ↦ (i, k + 1))) =
      Nat.max c (evalOffsets ρ ps) + 1 := by
  induction ps generalizing c with
  | nil => simp [evalOffsets]
  | cons p ps ih =>
    simp only [List.map_cons, evalOffsets]
    have h1 : Nat.max (c + 1) (Nat.max (ρ p.1 + (p.2 + 1))
        (evalOffsets ρ (ps.map fun (i, k) ↦ (i, k + 1)))) =
        Nat.max (Nat.max c (ρ p.1 + p.2) + 1)
        (evalOffsets ρ (ps.map fun (i, k) ↦ (i, k + 1))) := by
      simp only [Nat.max_def]; split_ifs <;> omega
    rw [h1, ih (Nat.max c (ρ p.1 + p.2))]
    simp only [Nat.max_def]; split_ifs <;> omega

theorem evalOffsets_pos {ρ : Nat → Nat} {ps : List (Nat × Nat)} (hne : ps ≠ [])
    (hpos : ∀ p ∈ ps, 0 < p.2) : 0 < evalOffsets ρ ps := by
  cases ps with
  | nil => exact absurd rfl hne
  | cons p ps =>
    have hp : 0 < p.2 := hpos p (List.mem_cons_self ..)
    simp only [evalOffsets, Nat.max_def]
    split_ifs <;> omega

theorem evalOffsets_mono {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i ≤ ρ₂ i) (ps : List (Nat × Nat)) :
    evalOffsets ρ₁ ps ≤ evalOffsets ρ₂ ps := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    have hp := h p.1
    simp only [evalOffsets, Nat.max_def]
    split_ifs <;> omega

theorem le_evalOffsets_of_mem {ρ : Nat → Nat} {ps : List (Nat × Nat)} {p : Nat × Nat}
    (hp : p ∈ ps) : ρ p.1 + p.2 ≤ evalOffsets ρ ps := by
  induction ps with
  | nil => cases hp
  | cons q ps ih =>
    simp only [evalOffsets]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

theorem evalOffsets_le_iff {ρ : Nat → Nat} {ps : List (Nat × Nat)} {n : Nat} :
    evalOffsets ρ ps ≤ n ↔ ∀ p ∈ ps, ρ p.1 + p.2 ≤ n := by
  induction ps with
  | nil => simp [evalOffsets]
  | cons q ps ih => simp [evalOffsets, Nat.max_le, ih]

theorem exists_mem_of_pos_le_evalOffsets {ρ : Nat → Nat} {ps : List (Nat × Nat)} {n : Nat}
    (hpos : 0 < n) (hle : n ≤ evalOffsets ρ ps) : ∃ p ∈ ps, n ≤ ρ p.1 + p.2 := by
  induction ps with
  | nil => simp only [evalOffsets] at hle; omega
  | cons q ps ih =>
    simp only [evalOffsets, Nat.max_def] at hle
    by_cases hq : n ≤ ρ q.1 + q.2
    · exact ⟨q, List.mem_cons_self .., hq⟩
    · have hps : n ≤ evalOffsets ρ ps := by split_ifs at hle <;> omega
      obtain ⟨p, hp, hnp⟩ := ih hps
      exact ⟨p, List.mem_cons_of_mem _ hp, hnp⟩

theorem ofLevel_posOffsets (σ : Nat → Bool) (l : Level) : (ofLevel σ l).PosOffsets := by
  induction l with
  | zero => intro p hp; cases hp
  | succ l ih =>
    intro p hp
    simp only [ofLevel, succ, List.mem_map] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact Nat.succ_pos _
  | max l₁ l₂ ih₁ ih₂ =>
    intro p hp
    simp only [ofLevel, max, List.mem_append] at hp
    exact hp.elim (ih₁ p) (ih₂ p)
  | imax l₁ l₂ ih₁ ih₂ =>
    simp only [ofLevel, imax]
    split
    · intro p hp; cases hp
    · intro p hp
      simp only [max, List.mem_append] at hp
      exact hp.elim (ih₁ p) (ih₂ p)
  | param i =>
    simp only [ofLevel]
    split
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact Nat.zero_lt_one
    · intro p hp; cases hp

/-- Normalizing under a sign assignment `σ` evaluates to the same value as evaluating the level
under `signVal σ ρ'`. -/
theorem eval_ofLevel (σ : Nat → Bool) (ρ' : Nat → Nat) (l : Level) :
    (ofLevel σ l).eval ρ' = l.eval (signVal σ ρ') := by
  induction l with
  | zero => simp [ofLevel, zero, eval, evalOffsets, Level.eval]
  | succ l ih =>
    simp only [ofLevel, succ, eval, Level.eval, ← ih]
    exact max_evalOffsets_map_succ ρ' _ _
  | max l₁ l₂ ih₁ ih₂ =>
    simp only [ofLevel, max, eval, Level.eval, ← ih₁, ← ih₂, evalOffsets_append, Nat.max_def]
    split_ifs <;> omega
  | imax l₁ l₂ ih₁ ih₂ =>
    simp only [ofLevel, imax, Level.eval, ← ih₁, ← ih₂]
    split
    · rename_i h
      obtain ⟨hc, ho⟩ := h
      have ho' : (ofLevel σ l₂).offsets = [] := List.isEmpty_iff.mp ho
      have hz : (ofLevel σ l₂).eval ρ' = 0 := by simp [eval, hc, ho', evalOffsets]
      rw [hz]
      simp [zero, eval, evalOffsets]
    · rename_i h
      have hne : (ofLevel σ l₂).eval ρ' ≠ 0 := by
        intro hz
        apply h
        simp only [eval, Nat.max_def] at hz
        have hc : (ofLevel σ l₂).const = 0 := by split_ifs at hz <;> omega
        have ho : evalOffsets ρ' (ofLevel σ l₂).offsets = 0 := by split_ifs at hz <;> omega
        refine ⟨hc, List.isEmpty_iff.mpr ?_⟩
        by_cases hnil : (ofLevel σ l₂).offsets = []
        · exact hnil
        · have := evalOffsets_pos (ρ := ρ') hnil (ofLevel_posOffsets σ l₂)
          omega
      rw [natImax, ite_eq_right hne]
      simp only [max, eval, evalOffsets_append, Nat.max_def]
      split_ifs <;> omega
  | param i =>
    simp only [ofLevel, signVal, Level.eval]
    split <;> simp [zero, eval, evalOffsets]

/-- Boolean decision test for `∀ ρ, nf₁.eval ρ ≤ nf₂.eval ρ`. -/
def leBool (nf₁ nf₂ : NF) : Bool :=
  decide (nf₁.const ≤ nf₂.eval fun _ ↦ 0) &&
    nf₁.offsets.all fun p ↦ nf₂.offsets.any fun q ↦ q.1 == p.1 && decide (p.2 ≤ q.2)

/-- Characterization of pointwise ordering of normal forms (`prop:mltt-levels`). -/
theorem leBool_eq_true {nf₁ nf₂ : NF} :
    nf₁.leBool nf₂ = true ↔ ∀ ρ, nf₁.eval ρ ≤ nf₂.eval ρ := by
  simp only [leBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨hc, ho⟩ ρ
    simp only [eval, Nat.max_le, evalOffsets_le_iff]
    have h0 : nf₂.eval (fun _ ↦ 0) ≤ Nat.max nf₂.const (evalOffsets ρ nf₂.offsets) := by
      have hm := evalOffsets_mono (ρ₁ := fun _ ↦ 0) (ρ₂ := ρ) (fun _ ↦ Nat.zero_le _) nf₂.offsets
      simp only [eval, Nat.max_def] at hm ⊢
      split_ifs <;> omega
    refine ⟨Nat.le_trans hc h0, fun p hp ↦ ?_⟩
    obtain ⟨q, hq, hqi, hqk⟩ := ho p hp
    have hle : ρ q.1 + q.2 ≤ evalOffsets ρ nf₂.offsets := le_evalOffsets_of_mem hq
    rw [hqi] at hle
    exact Nat.le_trans (Nat.add_le_add_left hqk (ρ p.1)) (Nat.le_trans hle (Nat.le_max_right _ _))
  · intro h
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) (h fun _ ↦ 0), fun p hp ↦ ?_⟩
    let M : Nat := nf₂.eval (fun _ ↦ 0) + 1
    let ρ : Nat → Nat := fun j ↦ if j = p.1 then M else 0
    have hMp : M + p.2 ≤ nf₂.eval ρ := by
      have h1 : ρ p.1 + p.2 ≤ nf₁.eval ρ :=
        Nat.le_trans (le_evalOffsets_of_mem hp) (Nat.le_max_right _ _)
      have h2 : ρ p.1 = M := by simp [ρ]
      rw [h2] at h1
      exact Nat.le_trans h1 (h ρ)
    have hc2 : nf₂.const < M := Nat.lt_succ_of_le (Nat.le_max_left _ _)
    have hMoff : M + p.2 ≤ evalOffsets ρ nf₂.offsets := by
      simp only [eval, Nat.max_def] at hMp
      split_ifs at hMp <;> omega
    obtain ⟨q, hq, hMq⟩ := exists_mem_of_pos_le_evalOffsets (by omega) hMoff
    by_cases hqi : q.1 = p.1
    · refine ⟨q, hq, hqi, ?_⟩
      have : ρ q.1 = M := by simp [ρ, hqi]
      omega
    · have hq0 : ρ q.1 = 0 := by simp [ρ, hqi]
      have hqle : q.2 ≤ nf₂.eval (fun _ ↦ 0) := by
        have := le_evalOffsets_of_mem (ρ := fun _ ↦ 0) hq
        simp only [Nat.zero_add] at this
        exact Nat.le_trans this (Nat.le_max_right _ _)
      omega

end NF

/-- Collect the distinct parameter indices occurring in a level into `acc`. -/
def addParams (acc : List Nat) : Level → List Nat
  | zero => acc
  | succ l => addParams acc l
  | max l₁ l₂ | imax l₁ l₂ => addParams (addParams acc l₁) l₂
  | param i => if i ∈ acc then acc else i :: acc

theorem mem_addParams_of_mem {acc : List Nat} {l : Level} {i : Nat} (h : i ∈ acc) :
    i ∈ addParams acc l := by
  induction l generalizing acc with
  | zero => exact h
  | succ l ih => exact ih h
  | max l₁ l₂ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | imax l₁ l₂ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | param j =>
    simp only [addParams]
    split
    · exact h
    · exact List.mem_cons_of_mem _ h

theorem NF.ofLevel_congr {σ₁ σ₂ : Nat → Bool} {acc : List Nat} {l : Level}
    (h : ∀ i ∈ addParams acc l, σ₁ i = σ₂ i) : NF.ofLevel σ₁ l = NF.ofLevel σ₂ l := by
  induction l generalizing acc with
  | zero => rfl
  | succ l ih => exact congrArg NF.succ (ih h)
  | max l₁ l₂ ih₁ ih₂ =>
    exact congrArg₂ NF.max (ih₁ fun i hi ↦ h i (mem_addParams_of_mem (l := l₂) hi)) (ih₂ h)
  | imax l₁ l₂ ih₁ ih₂ =>
    exact congrArg₂ NF.imax (ih₁ fun i hi ↦ h i (mem_addParams_of_mem (l := l₂) hi)) (ih₂ h)
  | param j =>
    have hj : j ∈ addParams acc (param j) := by
      simp only [addParams]
      split
      · assumption
      · exact List.mem_cons_self ..
    simp [NF.ofLevel, h j hj]

/-- Test a boolean predicate over all `2^k` sign assignments to the parameters in `vs`, keeping
`σ` fixed outside `vs`. -/
def allSigns : List Nat → (Nat → Bool) → ((Nat → Bool) → Bool) → Bool
  | [], σ, P => P σ
  | v :: vs, σ, P =>
    allSigns vs (fun i ↦ if i = v then false else σ i) P &&
      allSigns vs (fun i ↦ if i = v then true else σ i) P

theorem allSigns_eq_true {vs : List Nat} {σ₀ : Nat → Bool} {P : (Nat → Bool) → Bool} :
    allSigns vs σ₀ P = true ↔ ∀ σ : Nat → Bool, (∀ i, i ∉ vs → σ i = σ₀ i) → P σ = true := by
  induction vs generalizing σ₀ with
  | nil =>
    simp only [allSigns, List.not_mem_nil, not_false_eq_true, forall_const]
    exact ⟨fun h σ hσ ↦ (funext hσ) ▸ h, fun h ↦ h σ₀ fun _ ↦ rfl⟩
  | cons v vs ih =>
    simp only [allSigns, Bool.and_eq_true, ih]
    have agree : ∀ {b : Bool} {σ : Nat → Bool}, σ v = b → (∀ i, i ∉ v :: vs → σ i = σ₀ i) →
        ∀ i, i ∉ vs → σ i = if i = v then b else σ₀ i := by
      intro b σ hv hσ i hi
      by_cases hiv : i = v
      · subst hiv; simp [hv]
      · simp [hiv, hσ i (by simp [hiv, hi])]
    constructor
    · rintro ⟨hF, hT⟩ σ hσ
      cases hv : σ v with
      | false => exact hF σ (agree hv hσ)
      | true => exact hT σ (agree hv hσ)
    · intro h
      constructor <;> exact fun σ hσ ↦ h σ fun i hi ↦ by
        simp only [List.mem_cons, not_or] at hi
        simpa [hi.1] using hσ i hi.2

/-- Decision procedure for `a ≤ b` by `2^k` zero/positive sign splits (`prop:mltt-levels`). -/
def leBool (a b : Level) : Bool :=
  allSigns (addParams (addParams [] a) b) (fun _ ↦ false) fun σ ↦
    (NF.ofLevel σ a).leBool (NF.ofLevel σ b)

theorem leBool_eq_true {a b : Level} : leBool a b = true ↔ a ≤ b := by
  let vs := addParams (addParams [] a) b
  change allSigns vs (fun _ ↦ false) (fun σ ↦ (NF.ofLevel σ a).leBool (NF.ofLevel σ b)) = true ↔ _
  rw [allSigns_eq_true]
  constructor
  · intro h ρ
    let σ : Nat → Bool := fun i ↦ decide (ρ i ≠ 0)
    let σ' : Nat → Bool := fun i ↦ if i ∈ vs then σ i else false
    have hσ' : ∀ i, i ∉ vs → σ' i = false := fun i hi ↦ by simp [σ', hi]
    have ha : NF.ofLevel σ' a = NF.ofLevel σ a :=
      NF.ofLevel_congr (acc := []) fun i hi ↦ by
        have hmem : i ∈ vs := mem_addParams_of_mem (l := b) hi
        simp [σ', hmem]
    have hb : NF.ofLevel σ' b = NF.ofLevel σ b :=
      NF.ofLevel_congr (acc := addParams [] a) fun i hi ↦ by simp [σ', vs, hi]
    have hle := h σ' hσ'
    rw [ha, hb, NF.leBool_eq_true] at hle
    have hval : NF.signVal σ (fun i ↦ ρ i - 1) = ρ := by
      funext i
      cases h0 : ρ i with
      | zero => simp [NF.signVal, σ, h0]
      | succ n => simp [NF.signVal, σ, h0]
    have hstep := hle (fun i ↦ ρ i - 1)
    rwa [NF.eval_ofLevel, NF.eval_ofLevel, hval] at hstep
  · intro h σ _
    rw [NF.leBool_eq_true]
    intro ρ'
    rw [NF.eval_ofLevel, NF.eval_ofLevel]
    exact h (NF.signVal σ ρ')

/-- `prop:mltt-levels`: the level order `Level.LE` is decidable. -/
instance decidableLE : DecidableRel Level.LE :=
  fun a b ↦ decidable_of_iff (leBool a b = true) leBool_eq_true

/-- `prop:mltt-levels`: the preorder `≤` on levels is decidable. -/
instance (a b : Level) : Decidable (a ≤ b) :=
  decidableLE a b

/-- `prop:mltt-levels`: level equivalence `Level.Equiv` is decidable. -/
instance decidableEquiv : DecidableRel Level.Equiv :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ b ≤ a) equiv_iff_le.symm

/-- `prop:mltt-levels`: the setoid equivalence `≈` on levels is decidable. -/
instance (a b : Level) : Decidable (a ≈ b) :=
  decidableEquiv a b

/-- Cumulativity reduces to two level inequalities: `a ≤ b` and `b ≤ imax b a`. -/
theorem cumLe_iff_le_and_le_imax {a b : Level} : a.CumLe b ↔ a ≤ b ∧ b ≤ imax b a := by
  constructor
  · intro h
    refine ⟨h.le, fun ρ ↦ ?_⟩
    simp only [eval, natImax]
    split
    · rename_i h0
      exact Nat.le_of_eq ((h ρ).2 h0)
    · exact Nat.le_max_left _ _
  · rintro ⟨hab, hba⟩ ρ
    refine ⟨hab ρ, fun h0 ↦ ?_⟩
    have := hba ρ
    simp only [eval, natImax, h0, ↓reduceIte] at this
    exact Nat.le_zero.mp this

/-- `prop:mltt-levels`: the cumulativity order `Level.CumLe` is decidable. -/
instance decidableCumLe : DecidableRel CumLe :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ b ≤ imax b a) cumLe_iff_le_and_le_imax.symm

/-- A level is never zero if and only if it is at least `succ zero`. -/
theorem isNeverZero_iff_succ_zero_le {a : Level} : a.IsNeverZero ↔ succ zero ≤ a := by
  simp only [IsNeverZero, le_def, eval, Nat.zero_add]
  exact ⟨fun h ρ ↦ Nat.pos_of_ne_zero (h ρ), fun h ρ ↦ Nat.ne_of_gt (h ρ)⟩

/-- Whether a level is never zero is decidable. -/
instance decidableIsNeverZero (a : Level) : Decidable a.IsNeverZero :=
  decidable_of_iff (succ zero ≤ a) isNeverZero_iff_succ_zero_le.symm

end Level

end Eigenius
