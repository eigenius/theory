module

public import EigeniusTheory.TypeTheory.Term

/-!
# Renamings and simultaneous substitutions

Chapter 6, Section 6.4 (the proof of `thm:checking-nbe`).

A value of normalization by evaluation stands for a term, and a closure for its body under the
substitution of the terms its environment stands for. Renamings (`Term.rename`) and simultaneous
substitutions of a term for every variable (`Term.subst`) are pushed under a binder by `upR` and
`up`. They compose (`rename_rename`, `subst_rename`, `rename_subst`, `subst_subst`), the identity
substitution leaves a term unchanged (`subst_bvar`), and lifting and the substitution of
`def:mltt-substitution` are instances (`liftN_eq_rename`, `lift_eq_rename`, `inst_eq_subst`). So
`β` on the term a closure stands for is the substitution of the extended environment
(`subst_up_inst`), and lifting a closure lifts the terms of its environment (`liftN_subst_up`).
-/

@[expose] public section

namespace Eigenius

namespace Term

/-- A renaming pushed under a binder. -/
def upR (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ξ i + 1

/-- The renaming of the free variables of a term. -/
def rename (ξ : Nat → Nat) : Term → Term
  | bvar i => bvar (ξ i)
  | sort ℓ => sort ℓ
  | const c ls => const c ls
  | pi A B => pi (A.rename ξ) (B.rename (upR ξ))
  | lam A b => lam (A.rename ξ) (b.rename (upR ξ))
  | app f a => app (f.rename ξ) (a.rename ξ)
  | sigma A B => sigma (A.rename ξ) (B.rename (upR ξ))
  | pair a b => pair (a.rename ξ) (b.rename ξ)
  | fst p => fst (p.rename ξ)
  | snd p => snd (p.rename ξ)
  | ident A a b => ident (A.rename ξ) (a.rename ξ) (b.rename ξ)
  | refl a => refl (a.rename ξ)
  | jelim a C d b p => jelim (a.rename ξ) (C.rename ξ) (d.rename ξ) (b.rename ξ) (p.rename ξ)
  | ann a A => ann (a.rename ξ) (A.rename ξ)
  | recEmpty w => recEmpty w
  | recCons l A R => recCons l (A.rename ξ) (R.rename (upR ξ))
  | rvalEmpty => rvalEmpty
  | rvalCons l a r => rvalCons l (a.rename ξ) (r.rename ξ)
  | proj r l => proj (r.rename ξ) l

/-- The substitution `σ` extended by `t` at the variable `0`. -/
def scons (t : Term) (σ : Nat → Term) : Nat → Term
  | 0 => t
  | i + 1 => σ i

/-- A substitution pushed under a binder. -/
def up (σ : Nat → Term) : Nat → Term :=
  scons (bvar 0) fun i ↦ (σ i).rename Nat.succ

/-- The simultaneous substitution of `σ i` for every free variable `i` of a term. -/
def subst (σ : Nat → Term) : Term → Term
  | bvar i => σ i
  | sort ℓ => sort ℓ
  | const c ls => const c ls
  | pi A B => pi (A.subst σ) (B.subst (up σ))
  | lam A b => lam (A.subst σ) (b.subst (up σ))
  | app f a => app (f.subst σ) (a.subst σ)
  | sigma A B => sigma (A.subst σ) (B.subst (up σ))
  | pair a b => pair (a.subst σ) (b.subst σ)
  | fst p => fst (p.subst σ)
  | snd p => snd (p.subst σ)
  | ident A a b => ident (A.subst σ) (a.subst σ) (b.subst σ)
  | refl a => refl (a.subst σ)
  | jelim a C d b p => jelim (a.subst σ) (C.subst σ) (d.subst σ) (b.subst σ) (p.subst σ)
  | ann a A => ann (a.subst σ) (A.subst σ)
  | recEmpty w => recEmpty w
  | recCons l A R => recCons l (A.subst σ) (R.subst (up σ))
  | rvalEmpty => rvalEmpty
  | rvalCons l a r => rvalCons l (a.subst σ) (r.subst σ)
  | proj r l => proj (r.subst σ) l

theorem upR_comp (ξ ζ : Nat → Nat) : upR ξ ∘ upR ζ = upR (ξ ∘ ζ) := by
  funext i; cases i <;> rfl

theorem rename_rename (t : Term) :
    ∀ (ξ ζ : Nat → Nat), (t.rename ζ).rename ξ = t.rename (ξ ∘ ζ) := by
  induction t with
  | bvar | sort | const => intro _ _; rfl
  | _ => intro ξ ζ; simp only [rename, upR_comp, *]

theorem up_comp_upR (σ : Nat → Term) (ξ : Nat → Nat) : up σ ∘ upR ξ = up (σ ∘ ξ) := by
  funext i; cases i <;> rfl

theorem subst_rename (t : Term) : ∀ (σ : Nat → Term) (ξ : Nat → Nat),
    (t.rename ξ).subst σ = t.subst (σ ∘ ξ) := by
  induction t with
  | bvar | sort | const => intro _ _; rfl
  | _ => intro σ ξ; simp only [rename, subst, up_comp_upR, *]

theorem rename_up (σ : Nat → Term) (ξ : Nat → Nat) :
    (fun i ↦ (up σ i).rename (upR ξ)) = up fun i ↦ (σ i).rename ξ := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ((σ i).rename Nat.succ).rename (upR ξ) = ((σ i).rename ξ).rename Nat.succ
    rw [rename_rename, rename_rename]; rfl

theorem rename_subst (t : Term) : ∀ (ξ : Nat → Nat) (σ : Nat → Term),
    (t.subst σ).rename ξ = t.subst fun i ↦ (σ i).rename ξ := by
  induction t with
  | bvar | sort | const => intro _ _; rfl
  | _ => intro ξ σ; simp only [rename, subst, rename_up, *]

theorem subst_up (σ τ : Nat → Term) :
    (fun i ↦ (up σ i).subst (up τ)) = up fun i ↦ (σ i).subst τ := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ((σ i).rename Nat.succ).subst (up τ) = ((σ i).subst τ).rename Nat.succ
    rw [subst_rename, rename_subst]; rfl

theorem subst_subst (t : Term) : ∀ (σ τ : Nat → Term),
    (t.subst σ).subst τ = t.subst fun i ↦ (σ i).subst τ := by
  induction t with
  | bvar | sort | const => intro _ _; rfl
  | _ => intro σ τ; simp only [subst, subst_up, *]

theorem up_bvar : up bvar = bvar := by
  funext i; cases i <;> rfl

theorem subst_bvar (t : Term) : t.subst bvar = t := by
  induction t with
  | bvar | sort | const => rfl
  | _ => simp only [subst, up_bvar, *]

theorem upR_liftVar (n k : Nat) : upR (fun i ↦ liftVar n i k) = fun i ↦ liftVar n i (k + 1) := by
  funext i; cases i <;> simp [upR]

theorem liftN_eq_rename (n : Nat) (t : Term) :
    ∀ k : Nat, t.liftN n k = t.rename fun i ↦ liftVar n i k := by
  induction t with
  | bvar | sort | const => intro _; rfl
  | _ => intro k; simp only [liftN, rename, upR_liftVar, *]

theorem lift_eq_rename (t : Term) : t.lift = t.rename Nat.succ := by
  rw [lift, liftN_eq_rename]
  congr 1
  funext i
  simp [liftVar, Nat.add_comm]

theorem up_instVar (a : Term) (k : Nat) :
    up (fun i ↦ instVar i a k) = fun i ↦ instVar i a (k + 1) := by
  funext i
  cases i with
  | zero => exact instVar_lower.symm
  | succ i => exact (lift_eq_rename _).symm.trans instVar_succ.symm

theorem inst_eq_subst (t a : Term) : ∀ k : Nat, t.inst a k = t.subst fun i ↦ instVar i a k := by
  induction t with
  | bvar | sort | const => intro _; rfl
  | _ => intro k; simp only [inst, subst, up_instVar, *]

/-- `β` on the term a closure stands for: substitution under the binder followed by the
substitution of the argument is the substitution of the extended environment. -/
theorem subst_up_inst (σ : Nat → Term) (b a : Term) :
    (b.subst (up σ)).inst a = b.subst (scons a σ) := by
  rw [inst_eq_subst, subst_subst]
  congr 1
  funext i
  cases i with
  | zero => exact instVar_zero
  | succ i =>
    change ((σ i).rename Nat.succ).subst (fun j ↦ instVar j a 0) = σ i
    rw [subst_rename]
    exact subst_bvar _

/-- Lifting the term a closure stands for lifts the terms of its environment. -/
theorem liftN_subst_up (σ : Nat → Term) (b : Term) :
    (b.subst (up σ)).liftN 1 1 = b.subst (up fun i ↦ (σ i).lift) := by
  have hξ : (fun i ↦ liftVar 1 i 1) = upR Nat.succ := by
    funext i; cases i <;> simp [upR, liftVar]; omega
  rw [liftN_eq_rename, hξ, rename_subst, rename_up]
  simp only [lift_eq_rename]

theorem subst_scons_up (σ : Nat → Term) : scons (bvar 0) (fun i ↦ (σ i).lift) = up σ := by
  funext i; cases i with
  | zero => rfl
  | succ i => exact lift_eq_rename _

end Term

end Eigenius
