module

public import EigeniusTheory.TypeTheory.ModelStructure
public import EigeniusTheory.TypeTheory.DefEq
public import EigeniusTheory.TypeTheory.Erasure

/-!
# The term-directed interpretation

Chapter 2, Section 2.9.3 (the model of a typed equality in the remark on the typed-equality route
after `thm:mltt-k0-consistency`).

A term denotes a value by recursion on the term, relative to a valuation of the level parameters,
an environment assigning values to the de Bruijn indices, and a valuation of the constants. A
variable denotes its environment entry, a universe the semantic universe at the value of its
level, a `Π`-type or `Σ`-type the semantic former applied to the interpretation of the domain and
the function of the codomain over the extended environment, an abstraction the code of that
function on the elements of its domain, an annotation the term it annotates, `refl` the value
`∅`, and `J` its minor premise. The interpretation commutes with lifting and substitution
(the substitution lemma), with level substitution, and respects level equivalence and
erasure. The value of a term is a function of the term and the environment, so a term and its
erasure have one value.
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-! ### Environments -/

namespace SemEnv

variable {α : Type u}

/-- The environment extended at index `0`. -/
def push (ρ : Nat → α) (v : α) : Nat → α
  | 0 => v
  | i + 1 => ρ i

@[simp] theorem push_zero (ρ : Nat → α) (v : α) : push ρ v 0 = v := rfl
@[simp] theorem push_succ (ρ : Nat → α) (v : α) (i : Nat) : push ρ v (i + 1) = ρ i := rfl

/-- The environment read through a lift of the indices at or above `k` by `n`. -/
def liftEnv (n k : Nat) (ρ : Nat → α) : Nat → α :=
  fun i ↦ if i < k then ρ i else ρ (n + i)

/-- The environment read through the substitution of `w` at index `k`. -/
def instEnv (ρ : Nat → α) (k : Nat) (w : α) : Nat → α :=
  fun i ↦ if i < k then ρ i else if i = k then w else ρ (i - 1)

/-- The environment below `k` binders. -/
def dropEnv (k : Nat) (ρ : Nat → α) : Nat → α :=
  fun i ↦ ρ (k + i)

theorem liftEnv_push (n k : Nat) (ρ : Nat → α) (v : α) :
    liftEnv n (k + 1) (push ρ v) = push (liftEnv n k ρ) v := by
  funext i
  cases i with
  | zero => simp [liftEnv]
  | succ i =>
    simp only [liftEnv, push_succ]
    by_cases h : i < k
    · simp [h, Nat.succ_lt_succ h]
    · have h' : ¬ i + 1 < k + 1 := fun h'' ↦ h (Nat.lt_of_succ_lt_succ h'')
      simp only [h, h', ite_false]
      rw [show n + (i + 1) = n + i + 1 from rfl]
      rfl

theorem liftEnv_zero_eq_dropEnv (k : Nat) (ρ : Nat → α) : liftEnv k 0 ρ = dropEnv k ρ := by
  funext i
  simp [liftEnv, dropEnv]

theorem dropEnv_zero (ρ : Nat → α) : dropEnv 0 ρ = ρ := by
  funext i
  simp [dropEnv]

theorem dropEnv_succ_push (k : Nat) (ρ : Nat → α) (v : α) :
    dropEnv (k + 1) (push ρ v) = dropEnv k ρ := by
  funext i
  simp only [dropEnv]
  rw [show k + 1 + i = k + i + 1 by omega]
  rfl

theorem instEnv_push (ρ : Nat → α) (k : Nat) (w v : α) :
    instEnv (push ρ v) (k + 1) w = push (instEnv ρ k w) v := by
  funext i
  cases i with
  | zero => simp [instEnv]
  | succ i =>
    simp only [instEnv, push_succ]
    by_cases h1 : i < k
    · simp [h1, Nat.succ_lt_succ h1]
    · have h1' : ¬ i + 1 < k + 1 := fun h ↦ h1 (Nat.lt_of_succ_lt_succ h)
      by_cases h2 : i = k
      · simp [h2]
      · have h2' : i + 1 ≠ k + 1 := fun h ↦ h2 (Nat.succ.inj h)
        simp only [h1, h1', h2, h2', ite_false]
        have : i + 1 - 1 = (i - 1) + 1 := by omega
        rw [this]
        rfl

theorem instEnv_zero (ρ : Nat → α) (w : α) : instEnv ρ 0 w = push ρ w := by
  funext i
  cases i with
  | zero => simp [instEnv]
  | succ i => simp [instEnv]

theorem liftEnv_one_zero_push (ρ : Nat → α) (v : α) : liftEnv 1 0 (push ρ v) = ρ := by
  funext i
  simp only [liftEnv, Nat.not_lt_zero, ite_false]
  rw [Nat.add_comm]
  rfl

end SemEnv

/-! ### The interpretation -/

namespace ModelStructure

variable (M : ModelStructure.{u})

/-- The level valuation of the parameters of a constant applied to the levels `ls`, under the
valuation `lv` of the ambient parameters. -/
def levelsVal (lv : Nat → Nat) (ls : List Level) : Nat → Nat :=
  fun i ↦ (ls[i]?.getD .zero).eval lv

/-- The interpretation `⟦t⟧ρ` in a model structure, relative to the valuation `cv` of the
constants, the level valuation `lv`, and the environment `ρ`. -/
def interp (cv : Name → (Nat → Nat) → M.Val) (lv : Nat → Nat) : Term → (Nat → M.Val) → M.Val
  | .bvar i, ρ => ρ i
  | .sort ℓ, _ => M.sortVal (ℓ.eval lv)
  | .const c ls, _ => cv c (levelsVal lv ls)
  | .pi A B, ρ => M.pi (interp cv lv A ρ) fun v ↦ interp cv lv B (SemEnv.push ρ v)
  | .lam A b, ρ => M.lam (interp cv lv A ρ) fun v ↦ interp cv lv b (SemEnv.push ρ v)
  | .app f a, ρ => M.app (interp cv lv f ρ) (interp cv lv a ρ)
  | .sigma A B, ρ => M.sigma (interp cv lv A ρ) fun v ↦ interp cv lv B (SemEnv.push ρ v)
  | .pair a b, ρ => M.pair (interp cv lv a ρ) (interp cv lv b ρ)
  | .fst p, ρ => M.fst (interp cv lv p ρ)
  | .snd p, ρ => M.snd (interp cv lv p ρ)
  | .ident _ a b, ρ => M.ident (interp cv lv a ρ) (interp cv lv b ρ)
  | .refl _, _ => M.empty
  | .jelim _ _ d _ _, ρ => interp cv lv d ρ
  | .ann a _, ρ => interp cv lv a ρ
  | .recEmpty w, _ => M.recEmpty (w.eval lv)
  | .recCons l A R, ρ => M.recCons l (interp cv lv A ρ) fun v ↦ interp cv lv R (SemEnv.push ρ v)
  | .rvalEmpty, _ => M.rvalEmpty
  | .rvalCons l a r, ρ => M.rvalCons l (interp cv lv a ρ) (interp cv lv r ρ)
  | .proj r l, ρ => M.proj (interp cv lv r ρ) l

variable (cv : Name → (Nat → Nat) → M.Val) (lv : Nat → Nat)

/-- The interpretation reads a lifted term through the lifted environment. -/
theorem interp_liftN (n : Nat) :
    ∀ (t : Term) (k : Nat) (ρ : Nat → M.Val),
      M.interp cv lv (liftN n t k) ρ = M.interp cv lv t (SemEnv.liftEnv n k ρ)
  | .bvar i, k, ρ => by
    simp only [liftN, interp, liftVar, SemEnv.liftEnv]
    split_ifs <;> rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .pi A B, k, ρ => by
    simp only [liftN, interp]
    rw [interp_liftN n A k ρ]
    congr 1
    funext v
    rw [interp_liftN n B (k + 1) (SemEnv.push ρ v), SemEnv.liftEnv_push]
  | .lam A b, k, ρ => by
    simp only [liftN, interp]
    rw [interp_liftN n A k ρ]
    congr 1
    funext v
    rw [interp_liftN n b (k + 1) (SemEnv.push ρ v), SemEnv.liftEnv_push]
  | .app f a, k, ρ => by
    simp only [liftN, interp]
    rw [interp_liftN n f k ρ, interp_liftN n a k ρ]
  | .sigma A B, k, ρ => by
    simp only [liftN, interp]
    rw [interp_liftN n A k ρ]
    congr 1
    funext v
    rw [interp_liftN n B (k + 1) (SemEnv.push ρ v), SemEnv.liftEnv_push]
  | .pair a b, k, ρ => by
    simp only [liftN, interp]
    rw [interp_liftN n a k ρ, interp_liftN n b k ρ]
  | .fst p, k, ρ => by
    simp only [liftN, interp]
    rw [interp_liftN n p k ρ]
  | .snd p, k, ρ => by
    simp only [liftN, interp]
    rw [interp_liftN n p k ρ]
  | .ident A a b, k, ρ => by
    simp only [liftN, interp]
    rw [interp_liftN n a k ρ, interp_liftN n b k ρ]
  | .refl _, _, _ => rfl
  | .jelim _ C d b p, k, ρ => by
    simp only [liftN, interp]
    rw [interp_liftN n d k ρ]
  | .ann a A, k, ρ => by
    simp only [liftN, interp]
    rw [interp_liftN n a k ρ]
  | .recEmpty _, _, _ => rfl
  | .recCons _ A R, k, ρ => by
    simp only [liftN, interp]
    rw [interp_liftN n A k ρ]
    congr 1
    funext v
    rw [interp_liftN n R (k + 1) (SemEnv.push ρ v), SemEnv.liftEnv_push]
  | .rvalEmpty, _, _ => rfl
  | .rvalCons _ a r, k, ρ => by
    simp only [liftN, interp]
    rw [interp_liftN n a k ρ, interp_liftN n r k ρ]
  | .proj r _, k, ρ => by
    simp only [liftN, interp]
    rw [interp_liftN n r k ρ]

/-- The value of a term lifted by one over an extended environment is its value in the
original environment. -/
theorem interp_lift_push (t : Term) (ρ : Nat → M.Val) (v : M.Val) :
    M.interp cv lv t.lift (SemEnv.push ρ v) = M.interp cv lv t ρ := by
  rw [lift, interp_liftN, SemEnv.liftEnv_one_zero_push]

/-- The substitution lemma: the interpretation of `t[e/x]` at
depth `k` is the interpretation of `t` in the environment with the value of `e` inserted at
`k`. -/
theorem interp_inst (e : Term) :
    ∀ (t : Term) (k : Nat) (ρ : Nat → M.Val),
      M.interp cv lv (t.inst e k) ρ =
        M.interp cv lv t (SemEnv.instEnv ρ k (M.interp cv lv e (SemEnv.dropEnv k ρ)))
  | .bvar i, k, ρ => by
    simp only [inst, instVar, interp, SemEnv.instEnv]
    split_ifs with h₁ h₂
    · rfl
    · rw [interp_liftN, SemEnv.liftEnv_zero_eq_dropEnv]
    · rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .pi A B, k, ρ => by
    simp only [inst, interp]
    rw [interp_inst e A k ρ]
    congr 1
    funext v
    rw [interp_inst e B (k + 1) (SemEnv.push ρ v), SemEnv.dropEnv_succ_push, SemEnv.instEnv_push]
  | .lam A b, k, ρ => by
    simp only [inst, interp]
    rw [interp_inst e A k ρ]
    congr 1
    funext v
    rw [interp_inst e b (k + 1) (SemEnv.push ρ v), SemEnv.dropEnv_succ_push, SemEnv.instEnv_push]
  | .app f a, k, ρ => by
    simp only [inst, interp]
    rw [interp_inst e f k ρ, interp_inst e a k ρ]
  | .sigma A B, k, ρ => by
    simp only [inst, interp]
    rw [interp_inst e A k ρ]
    congr 1
    funext v
    rw [interp_inst e B (k + 1) (SemEnv.push ρ v), SemEnv.dropEnv_succ_push, SemEnv.instEnv_push]
  | .pair a b, k, ρ => by
    simp only [inst, interp]
    rw [interp_inst e a k ρ, interp_inst e b k ρ]
  | .fst p, k, ρ => by
    simp only [inst, interp]
    rw [interp_inst e p k ρ]
  | .snd p, k, ρ => by
    simp only [inst, interp]
    rw [interp_inst e p k ρ]
  | .ident A a b, k, ρ => by
    simp only [inst, interp]
    rw [interp_inst e a k ρ, interp_inst e b k ρ]
  | .refl _, _, _ => rfl
  | .jelim _ C d b p, k, ρ => by
    simp only [inst, interp]
    rw [interp_inst e d k ρ]
  | .ann a A, k, ρ => by
    simp only [inst, interp]
    rw [interp_inst e a k ρ]
  | .recEmpty _, _, _ => rfl
  | .recCons _ A R, k, ρ => by
    simp only [inst, interp]
    rw [interp_inst e A k ρ]
    congr 1
    funext v
    rw [interp_inst e R (k + 1) (SemEnv.push ρ v), SemEnv.dropEnv_succ_push, SemEnv.instEnv_push]
  | .rvalEmpty, _, _ => rfl
  | .rvalCons _ a r, k, ρ => by
    simp only [inst, interp]
    rw [interp_inst e a k ρ, interp_inst e r k ρ]
  | .proj r _, k, ρ => by
    simp only [inst, interp]
    rw [interp_inst e r k ρ]

/-- The substitution lemma at the outermost binder: `⟦b[a/x]⟧ρ = ⟦b⟧ρ[x ↦ ⟦a⟧ρ]`. -/
theorem interp_inst₀ (b a : Term) (ρ : Nat → M.Val) :
    M.interp cv lv (b.inst a) ρ = M.interp cv lv b (SemEnv.push ρ (M.interp cv lv a ρ)) := by
  rw [interp_inst, SemEnv.dropEnv_zero, SemEnv.instEnv_zero]

/-- Level substitution in the term is evaluation of the substituted levels first. -/
theorem interp_instL (ls : List Level) :
    ∀ (t : Term) (ρ : Nat → M.Val),
      M.interp cv lv (t.instL ls) ρ = M.interp cv (levelsVal lv ls) t ρ
  | .bvar _, _ => rfl
  | .sort ℓ, _ => by
    simp only [instL, interp]
    rw [Level.eval_inst]
    rfl
  | .const c us, _ => by
    simp only [instL, interp]
    congr 1
    funext i
    simp only [levelsVal, List.getElem?_map]
    cases us[i]? with
    | none => rfl
    | some u =>
      simp only [Option.map_some, Option.getD_some]
      exact Level.eval_inst ls lv u
  | .pi A B, ρ => by
    simp only [instL, interp]
    rw [interp_instL ls A ρ]
    congr 1
    funext v
    rw [interp_instL ls B]
  | .lam A b, ρ => by
    simp only [instL, interp]
    rw [interp_instL ls A ρ]
    congr 1
    funext v
    rw [interp_instL ls b]
  | .app f a, ρ => by
    simp only [instL, interp]
    rw [interp_instL ls f ρ, interp_instL ls a ρ]
  | .sigma A B, ρ => by
    simp only [instL, interp]
    rw [interp_instL ls A ρ]
    congr 1
    funext v
    rw [interp_instL ls B]
  | .pair a b, ρ => by
    simp only [instL, interp]
    rw [interp_instL ls a ρ, interp_instL ls b ρ]
  | .fst p, ρ => by
    simp only [instL, interp]
    rw [interp_instL ls p ρ]
  | .snd p, ρ => by
    simp only [instL, interp]
    rw [interp_instL ls p ρ]
  | .ident A a b, ρ => by
    simp only [instL, interp]
    rw [interp_instL ls a ρ, interp_instL ls b ρ]
  | .refl _, _ => rfl
  | .jelim _ C d b p, ρ => by
    simp only [instL, interp]
    rw [interp_instL ls d ρ]
  | .ann a A, ρ => by
    simp only [instL, interp]
    rw [interp_instL ls a ρ]
  | .recEmpty w, _ => by
    simp only [instL, interp]
    rw [Level.eval_inst]
    rfl
  | .recCons _ A R, ρ => by
    simp only [instL, interp]
    rw [interp_instL ls A ρ]
    congr 1
    funext v
    rw [interp_instL ls R]
  | .rvalEmpty, _ => rfl
  | .rvalCons _ a r, ρ => by
    simp only [instL, interp]
    rw [interp_instL ls a ρ, interp_instL ls r ρ]
  | .proj r _, ρ => by
    simp only [instL, interp]
    rw [interp_instL ls r ρ]

/-- Level-equivalent lists of levels have one valuation. -/
theorem levelsVal_congr {ls ls' : List Level} (h : Pointwise (· ≈ ·) ls ls') :
    levelsVal lv ls = levelsVal lv ls' := by
  obtain ⟨hlen, h⟩ := h
  funext i
  simp only [levelsVal]
  by_cases hi : i < ls.length
  · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi)]
    simp only [Option.getD_some]
    exact Level.equiv_def.mp (h i hi) lv
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi),
      List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hi)]

/-- Level-equivalent terms have one value. -/
theorem interp_lequiv {t t' : Term} (h : LEquiv t t') (ρ : Nat → M.Val) :
    M.interp cv lv t ρ = M.interp cv lv t' ρ := by
  induction h generalizing ρ with
  | bvar i => rfl
  | sort hℓ =>
    simp only [interp]
    rw [Level.equiv_def.mp hℓ lv]
  | const c hls =>
    simp only [interp]
    rw [levelsVal_congr lv hls]
  | pi _ _ ihA ihB =>
    simp only [interp]
    rw [ihA ρ]
    congr 1
    funext v
    exact ihB _
  | lam _ _ ihA ihb =>
    simp only [interp]
    rw [ihA ρ]
    congr 1
    funext v
    exact ihb _
  | app _ _ ihf iha =>
    simp only [interp]
    rw [ihf ρ, iha ρ]
  | sigma _ _ ihA ihB =>
    simp only [interp]
    rw [ihA ρ]
    congr 1
    funext v
    exact ihB _
  | pair _ _ iha ihb =>
    simp only [interp]
    rw [iha ρ, ihb ρ]
  | fst _ ih =>
    simp only [interp]
    rw [ih ρ]
  | snd _ ih =>
    simp only [interp]
    rw [ih ρ]
  | ident _ _ _ _ iha ihb =>
    simp only [interp]
    rw [iha ρ, ihb ρ]
  | reflC _ _ => rfl
  | jelim _ _ _ _ _ _ _ ihd _ _ =>
    simp only [interp]
    exact ihd ρ
  | ann _ _ iha _ =>
    simp only [interp]
    exact iha ρ
  | recEmpty hw =>
    simp only [interp]
    rw [Level.equiv_def.mp hw lv]
  | recCons _ _ _ ihA ihR =>
    simp only [interp]
    rw [ihA ρ]
    congr 1
    funext v
    exact ihR _
  | rvalEmpty => rfl
  | rvalCons _ _ _ iha ihr =>
    simp only [interp]
    rw [iha ρ, ihr ρ]
  | proj _ _ ihr =>
    simp only [interp]
    rw [ihr ρ]

/-- A term and its erasure have one value. -/
theorem interp_erase : ∀ (t : Term) (ρ : Nat → M.Val), M.interp cv lv t.erase ρ = M.interp cv lv t ρ
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .pi A B, ρ => by
    simp only [erase, interp]
    rw [interp_erase A ρ]
    congr 1
    funext v
    rw [interp_erase B]
  | .lam A b, ρ => by
    simp only [erase, interp]
    rw [interp_erase A ρ]
    congr 1
    funext v
    rw [interp_erase b]
  | .app f a, ρ => by
    simp only [erase, interp]
    rw [interp_erase f ρ, interp_erase a ρ]
  | .sigma A B, ρ => by
    simp only [erase, interp]
    rw [interp_erase A ρ]
    congr 1
    funext v
    rw [interp_erase B]
  | .pair a b, ρ => by
    simp only [erase, interp]
    rw [interp_erase a ρ, interp_erase b ρ]
  | .fst p, ρ => by
    simp only [erase, interp]
    rw [interp_erase p ρ]
  | .snd p, ρ => by
    simp only [erase, interp]
    rw [interp_erase p ρ]
  | .ident A a b, ρ => by
    simp only [erase, interp]
    rw [interp_erase a ρ, interp_erase b ρ]
  | .refl _, _ => rfl
  | .jelim _ C d b p, ρ => by
    simp only [erase, interp]
    rw [interp_erase d ρ]
  | .ann a A, ρ => by
    simp only [erase, interp]
    rw [interp_erase a ρ]
  | .recEmpty _, _ => rfl
  | .recCons _ A R, ρ => by
    simp only [erase, interp]
    rw [interp_erase A ρ]
    congr 1
    funext v
    rw [interp_erase R]
  | .rvalEmpty, _ => rfl
  | .rvalCons _ a r, ρ => by
    simp only [erase, interp]
    rw [interp_erase a ρ, interp_erase r ρ]
  | .proj r _, ρ => by
    simp only [erase, interp]
    rw [interp_erase r ρ]

end ModelStructure

end Eigenius
