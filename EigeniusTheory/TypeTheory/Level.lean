module

public import Mathlib.Order.Basic

/-!
# Universe levels

Chapter 2, Section 2.3 (`def:mltt-levels`, `prop:mltt-levels`).

Level expressions are built from zero, successor, maximum, the impredicative maximum, and
parameters. A level assignment sends parameters to naturals; the order is pointwise over all
assignments and equivalence is the order both ways. `inst` substitutes a list of levels for the
parameters of a declaration, which is the prenex universe polymorphism of Section 2.3.

The decidability of the order, stated in `prop:mltt-levels`, is not formalized here.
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

end Level

end Eigenius
