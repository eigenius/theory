module

public import EigeniusTheory.TypeTheory.Level

/-!
# Terms

Chapter 2, Section 2.1 (`def:mltt-terms`, `def:mltt-substitution`).

Terms and types form one syntactic category, with variables as de Bruijn indices. The binders
`Π`, `λ`, and `Σ` bind one variable in their second argument and none in the domain, so an
abstraction carries its domain as the text requires. Constants of the global environment carry
the levels at which they are instantiated; inductive types, constructors, and recursors are
such constants (Section 2.6). The eliminator `J C d b p` and the annotation `(a : A)` are
primitive formers.

The operations are lifting of indices (`liftN`), instantiation of the variable at index `k` by
a term (`inst`), which is the substitution `b[a/x]` of the text, and level substitution
(`instL`). The lemmas relate them in the forms the later metatheory uses; their proofs follow
the expression layer of the lean4lean development.
-/

@[expose] public section

namespace Eigenius

/-- Names of constants in the global environment. -/
abbrev Name : Type := String

/-- Terms (`def:mltt-terms`), with de Bruijn indices for variables. -/
inductive Term where
  /-- A variable, by de Bruijn index. -/
  | bvar (i : Nat)
  /-- A universe, `Sort ℓ`. -/
  | sort (ℓ : Level)
  /-- A constant of the global environment at the levels `ls`, `c.{ℓ̄}`. -/
  | const (c : Name) (ls : List Level)
  /-- `Π x:A. B`, with `x` bound in `B`. -/
  | pi (A B : Term)
  /-- `λ x:A. b`, with `x` bound in `b`. -/
  | lam (A b : Term)
  /-- Application `f a`. -/
  | app (f a : Term)
  /-- `Σ x:A. B`, with `x` bound in `B`. -/
  | sigma (A B : Term)
  /-- The pair `⟨a, b⟩`. -/
  | pair (a b : Term)
  /-- The first projection. -/
  | fst (p : Term)
  /-- The second projection. -/
  | snd (p : Term)
  /-- The identity type `Id A a b`. -/
  | ident (A a b : Term)
  /-- `refl a`. -/
  | refl (a : Term)
  /-- The eliminator `J a C d b p`, with its base point `a`. -/
  | jelim (a C d b p : Term)
  /-- The annotation `(a : A)`. -/
  | ann (a A : Term)
  /-- The empty record type at level `w` (fields in `Sort (w + 1)`, record type in
  `Sort (w + 2)`). -/
  | recEmpty (w : Level)
  /-- Dependent record type extension `⟨l : A, R⟩`, with `l` bound as `bvar 0` in `R`. -/
  | recCons (l : Name) (A R : Term)
  /-- The empty record literal `⟨⟩`. -/
  | rvalEmpty
  /-- Record literal extension `⟨l = a, r⟩`. -/
  | rvalCons (l : Name) (a r : Term)
  /-- Record projection `r.l`. -/
  | proj (r : Term) (l : Name)
  deriving DecidableEq, Repr

instance : Inhabited Term := ⟨.sort .zero⟩

/-- Lift the index `i` by `n` if it is at least `k`. -/
def liftVar (n i : Nat) (k := 0) : Nat :=
  if i < k then i else n + i

theorem liftVar_lt {n i k : Nat} (h : i < k) : liftVar n i k = i := ite_eq_left h

theorem liftVar_le {n i k : Nat} (h : k ≤ i) : liftVar n i k = n + i :=
  ite_eq_right (Nat.not_lt.2 h)

theorem liftVar_base {n i : Nat} : liftVar n i = n + i := liftVar_le (Nat.zero_le _)

@[simp] theorem liftVar_base' {n i : Nat} : liftVar n i = i + n :=
  Nat.add_comm .. ▸ liftVar_le (Nat.zero_le _)

@[simp] theorem liftVar_zero {n k : Nat} : liftVar n 0 (k + 1) = 0 := by simp [liftVar]

@[simp] theorem liftVar_succ {n i k : Nat} : liftVar n (i + 1) (k + 1) = liftVar n i k + 1 := by
  simp [liftVar, Nat.succ_lt_succ_iff]
  split <;> simp [Nat.add_assoc]

theorem liftVar_lt_add {n i j k : Nat} (self : i < k) : liftVar n i j < k + n := by
  simp [liftVar]
  split <;> rename_i h
  · exact Nat.lt_of_lt_of_le self (Nat.le_add_right ..)
  · rw [Nat.add_comm]; exact Nat.add_lt_add_right self _

namespace Term

/-- Lift the free variables at index `k` and above by `n`. -/
def liftN (n : Nat) : Term → (k : Nat := 0) → Term
  | bvar i, k => bvar (liftVar n i k)
  | sort ℓ, _ => sort ℓ
  | const c ls, _ => const c ls
  | pi A B, k => pi (A.liftN n k) (B.liftN n (k + 1))
  | lam A b, k => lam (A.liftN n k) (b.liftN n (k + 1))
  | app f a, k => app (f.liftN n k) (a.liftN n k)
  | sigma A B, k => sigma (A.liftN n k) (B.liftN n (k + 1))
  | pair a b, k => pair (a.liftN n k) (b.liftN n k)
  | fst p, k => fst (p.liftN n k)
  | snd p, k => snd (p.liftN n k)
  | ident A a b, k => ident (A.liftN n k) (a.liftN n k) (b.liftN n k)
  | refl a, k => refl (a.liftN n k)
  | jelim a C d b p, k =>
    jelim (a.liftN n k) (C.liftN n k) (d.liftN n k) (b.liftN n k) (p.liftN n k)
  | ann a A, k => ann (a.liftN n k) (A.liftN n k)
  | recEmpty w, _ => recEmpty w
  | recCons l A R, k => recCons l (A.liftN n k) (R.liftN n (k + 1))
  | rvalEmpty, _ => rvalEmpty
  | rvalCons l a r, k => rvalCons l (a.liftN n k) (r.liftN n k)
  | proj r l, k => proj (r.liftN n k) l

/-- Lift the free variables by one. -/
abbrev lift : Term → Term :=
  liftN 1

@[simp] theorem liftN_zero (e : Term) (k : Nat) : liftN 0 e k = e := by
  induction e generalizing k <;> simp [liftN, liftVar, *]

theorem liftN'_liftN' {e : Term} {n1 n2 k1 k2 : Nat} (h1 : k1 ≤ k2) (h2 : k2 ≤ n1 + k1) :
    liftN n2 (liftN n1 e k1) k2 = liftN (n1 + n2) e k1 := by
  induction e generalizing k1 k2 with simp [liftN, liftVar, Nat.add_assoc, *]
  | bvar i =>
    split <;> rename_i h
    · rw [ite_eq_left (Nat.lt_of_lt_of_le h h1)]
    · rw [ite_eq_right (mt (fun h => ?_) h), Nat.add_left_comm]
      exact (Nat.add_lt_add_iff_left ..).1 (Nat.lt_of_lt_of_le h h2)
  | pi _ _ _ IH2 | lam _ _ _ IH2 | sigma _ _ _ IH2 | recCons _ _ _ _ IH2 =>
    rw [IH2 (Nat.succ_le_succ h1) (Nat.succ_le_succ h2)]

theorem liftN'_liftN_lo (e : Term) (n k : Nat) : liftN n (liftN k e) k = liftN (n + k) e := by
  simpa [Nat.add_comm] using
    liftN'_liftN' (e := e) (n1 := k) (n2 := n) (Nat.zero_le _) (Nat.le_refl _)

theorem liftN'_liftN_hi (e : Term) (n1 n2 k : Nat) :
    liftN n2 (liftN n1 e k) k = liftN (n1 + n2) e k :=
  liftN'_liftN' (Nat.le_refl _) (Nat.le_add_left ..)

theorem liftN_liftN (e : Term) (n1 n2 : Nat) : liftN n2 (liftN n1 e) = liftN (n1 + n2) e := by
  simpa using liftN'_liftN' (e := e) (n1 := n1) (n2 := n2) (Nat.zero_le _) (Nat.zero_le _)

theorem liftN_succ (e : Term) (n : Nat) : liftN (n + 1) e = lift (liftN n e) :=
  (liftN_liftN ..).symm

theorem liftN'_comm (e : Term) (n1 n2 k1 k2 : Nat) (h : k2 ≤ k1) :
    liftN n2 (liftN n1 e k1) k2 = liftN n1 (liftN n2 e k2) (n2 + k1) := by
  induction e generalizing k1 k2 with
    simp [liftN, liftVar, Nat.add_assoc, Nat.succ_le_succ, *]
  | bvar i =>
    split <;> rename_i h'
    · rw [ite_eq_left (c := _ < n2 + k1)]; split
      · exact Nat.lt_add_left _ h'
      · exact Nat.add_lt_add_left h' _
    · have := mt (Nat.lt_of_lt_of_le · h) h'
      rw [ite_eq_right (mt (Nat.lt_of_le_of_lt (Nat.le_add_left _ n1)) this),
        ite_eq_right this, ite_eq_right (mt (Nat.add_lt_add_iff_left ..).1 h'), Nat.add_left_comm]

theorem lift_liftN' (e : Term) (n k : Nat) : lift (liftN n e k) = liftN n (lift e) (k + 1) :=
  Nat.add_comm .. ▸ liftN'_comm (h := Nat.zero_le _) ..

/-! ### Closed terms -/

/-- `ClosedN e k`: the free variables of `e` are below `k`. -/
def ClosedN : Term → (k : Nat := 0) → Prop
  | bvar i, k => i < k
  | sort _, _ | const _ _, _ | recEmpty _, _ | rvalEmpty, _ => True
  | pi A B, k | lam A B, k | sigma A B, k | recCons _ A B, k => A.ClosedN k ∧ B.ClosedN (k + 1)
  | app f a, k | pair f a, k | ann f a, k | rvalCons _ f a, k => f.ClosedN k ∧ a.ClosedN k
  | fst p, k | snd p, k | refl p, k | proj p _, k => p.ClosedN k
  | ident A a b, k => A.ClosedN k ∧ a.ClosedN k ∧ b.ClosedN k
  | jelim a C d b p, k => a.ClosedN k ∧ C.ClosedN k ∧ d.ClosedN k ∧ b.ClosedN k ∧ p.ClosedN k

/-- A closed term. -/
abbrev Closed : Term → Prop :=
  ClosedN

theorem ClosedN.mono {e : Term} {k k' : Nat} (h : k ≤ k') (self : ClosedN e k) : ClosedN e k' := by
  induction e generalizing k k' with simp only [ClosedN] at self ⊢
  | bvar i => exact Nat.lt_of_lt_of_le self h
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | sigma _ _ ih1 ih2 | recCons _ _ _ ih1 ih2 =>
    exact ⟨ih1 h self.1, ih2 (Nat.succ_le_succ h) self.2⟩
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | ann _ _ ih1 ih2 | rvalCons _ _ _ ih1 ih2 =>
    exact ⟨ih1 h self.1, ih2 h self.2⟩
  | fst _ ih | snd _ ih | refl _ ih | proj _ _ ih => exact ih h self
  | ident _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h self.1, ih2 h self.2.1, ih3 h self.2.2⟩
  | jelim _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 =>
    exact ⟨ih0 h self.1, ih1 h self.2.1, ih2 h self.2.2.1, ih3 h self.2.2.2.1,
      ih4 h self.2.2.2.2⟩

theorem ClosedN.liftN_eq {e : Term} {k j n : Nat} (self : ClosedN e k) (h : k ≤ j) :
    liftN n e j = e := by
  induction e generalizing k j with (simp [ClosedN] at self; simp [liftN, *])
  | bvar i => exact liftVar_lt (Nat.lt_of_lt_of_le self h)
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | sigma _ _ ih1 ih2 | recCons _ _ _ ih1 ih2 =>
    exact ⟨ih1 self.1 h, ih2 self.2 (Nat.succ_le_succ h)⟩
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | ann _ _ ih1 ih2 | rvalCons _ _ _ ih1 ih2 =>
    exact ⟨ih1 self.1 h, ih2 self.2 h⟩
  | fst _ ih | snd _ ih | refl _ ih | proj _ _ ih => exact ih self h
  | ident _ _ _ ih1 ih2 ih3 => exact ⟨ih1 self.1 h, ih2 self.2.1 h, ih3 self.2.2 h⟩
  | jelim _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 =>
    exact ⟨ih0 self.1 h, ih1 self.2.1 h, ih2 self.2.2.1 h, ih3 self.2.2.2.1 h,
      ih4 self.2.2.2.2 h⟩

theorem ClosedN.lift_eq {e : Term} (self : ClosedN e) : lift e = e :=
  self.liftN_eq (Nat.zero_le _)

protected theorem ClosedN.liftN {e : Term} {k j n : Nat} (self : ClosedN e k) :
    ClosedN (e.liftN n j) (k + n) := by
  induction e generalizing k j with (simp [ClosedN] at self; simp [Term.liftN, ClosedN, *])
  | bvar i => exact liftVar_lt_add self
  | pi _ _ _ ih2 | lam _ _ _ ih2 | sigma _ _ _ ih2 | recCons _ _ _ _ ih2 =>
    exact Nat.add_right_comm .. ▸ ih2 self.2

/-! ### Level substitution in terms -/

/-- Level substitution `b[ℓ̄/ū]` (`def:mltt-substitution`). -/
def instL (ls : List Level) : Term → Term
  | bvar i => bvar i
  | sort ℓ => sort (ℓ.inst ls)
  | const c us => const c (us.map (Level.inst ls))
  | pi A B => pi (A.instL ls) (B.instL ls)
  | lam A b => lam (A.instL ls) (b.instL ls)
  | app f a => app (f.instL ls) (a.instL ls)
  | sigma A B => sigma (A.instL ls) (B.instL ls)
  | pair a b => pair (a.instL ls) (b.instL ls)
  | fst p => fst (p.instL ls)
  | snd p => snd (p.instL ls)
  | ident A a b => ident (A.instL ls) (a.instL ls) (b.instL ls)
  | refl a => refl (a.instL ls)
  | jelim a C d b p =>
    jelim (a.instL ls) (C.instL ls) (d.instL ls) (b.instL ls) (p.instL ls)
  | ann a A => ann (a.instL ls) (A.instL ls)
  | recEmpty w => recEmpty (w.inst ls)
  | recCons l A R => recCons l (A.instL ls) (R.instL ls)
  | rvalEmpty => rvalEmpty
  | rvalCons l a r => rvalCons l (a.instL ls) (r.instL ls)
  | proj r l => proj (r.instL ls) l

theorem ClosedN.instL {ls : List Level} {k : Nat} {e : Term} (h : ClosedN e k) :
    ClosedN (e.instL ls) k := by
  induction e generalizing k <;> simp_all [ClosedN, Term.instL]

@[simp] theorem instL_liftN {ls : List Level} {n k : Nat} {e : Term} :
    (liftN n e k).instL ls = liftN n (e.instL ls) k := by
  induction e generalizing k <;> simp [liftN, instL, *]

theorem instL_instL {ls ls' : List Level} {e : Term} :
    (e.instL ls).instL ls' = e.instL (ls.map (Level.inst ls')) := by
  induction e <;> simp [instL, *, Function.comp_def, Level.inst_inst]

/-- The level parameters of a term are among the `U` in scope. -/
def LevelWF (U : Nat) : Term → Prop
  | bvar _ | rvalEmpty => True
  | sort ℓ | recEmpty ℓ => ℓ.WF U
  | const _ ls => ∀ l ∈ ls, l.WF U
  | pi e1 e2 | lam e1 e2 | sigma e1 e2 | app e1 e2 | pair e1 e2 | ann e1 e2
  | recCons _ e1 e2 | rvalCons _ e1 e2 =>
    e1.LevelWF U ∧ e2.LevelWF U
  | fst p | snd p | refl p | proj p _ => p.LevelWF U
  | ident A a b => A.LevelWF U ∧ a.LevelWF U ∧ b.LevelWF U
  | jelim a C d b p =>
    a.LevelWF U ∧ C.LevelWF U ∧ d.LevelWF U ∧ b.LevelWF U ∧ p.LevelWF U

theorem levelWF_liftN {U n k : Nat} {e : Term} : (liftN n e k).LevelWF U ↔ e.LevelWF U := by
  induction e generalizing k <;> simp [liftN, LevelWF, *]

theorem LevelWF.instL {U : Nat} {ls : List Level} (h : ∀ l ∈ ls, l.WF U) {e : Term} :
    (instL ls e).LevelWF U := by
  induction e <;> simp [Term.instL, Level.WF.inst h, LevelWF, *]

/-! ### Instantiation -/

/-- Instantiate the variable at index `k` by `e`, lowering the indices above `k`. -/
def instVar (i : Nat) (e : Term) (k := 0) : Term :=
  if i < k then bvar i else if i = k then liftN k e else bvar (i - 1)

@[simp] theorem instVar_zero {e : Term} : instVar 0 e = e := liftN_zero ..

@[simp] theorem instVar_upper {i : Nat} {e : Term} : instVar (i + 1) e = bvar i := rfl

@[simp] theorem instVar_lower {e : Term} {k : Nat} : instVar 0 e (k + 1) = bvar 0 := by
  simp [instVar]

@[simp] theorem instVar_succ {i : Nat} {e : Term} {k : Nat} :
    instVar (i + 1) e (k + 1) = (instVar i e k).lift := by
  simp [instVar, Nat.succ_lt_succ_iff]; split <;> simp [lift, liftN]
  split <;> simp [liftN_liftN, liftN]
  have := Nat.lt_of_le_of_ne (Nat.not_lt.1 ‹_›) (Ne.symm ‹_›)
  let i+1 := i; rfl

theorem liftN_instVar_lo {i : Nat} (n : Nat) (e : Term) (j k : Nat) (hj : k ≤ j) :
    liftN n (instVar i e j) k = instVar (liftVar n i k) e (n + j) := by
  simp [instVar]; split <;> rename_i h
  · rw [ite_eq_left]; · rfl
    simp only [liftVar]; split <;> rename_i hk
    · exact Nat.lt_add_left _ h
    · exact Nat.add_lt_add_left h _
  split <;> rename_i h'
  · subst i
    rw [liftN'_liftN' (h1 := Nat.zero_le _) (h2 := hj), liftVar_le hj,
      ite_eq_right (by simp), ite_eq_left rfl, Nat.add_comm]
  · rw [Nat.not_lt] at h; rw [liftVar_le (Nat.le_trans hj h)]
    have hk := Nat.lt_of_le_of_ne h (Ne.symm h')
    let i+1 := i
    have := Nat.add_lt_add_left hk n
    rw [ite_eq_right (Nat.lt_asymm this), ite_eq_right (Nat.ne_of_gt this)]
    simp only [liftN]
    rw [liftVar_le (Nat.le_trans hj <| by exact Nat.le_of_lt_succ hk)]; rfl

theorem liftN_instVar_hi (i : Nat) (e2 : Term) (n k j : Nat) :
    liftN n (instVar i e2 j) (k + j) = instVar (liftVar n i (k + j + 1)) (liftN n e2 k) j := by
  simp [instVar]; split <;> rename_i h
  · have := Nat.lt_add_left k h
    rw [liftVar_lt <| Nat.lt_succ_of_lt this, ite_eq_left h]
    simp [liftN, liftVar_lt this]
  split <;> rename_i h'
  · subst i
    have := Nat.le_add_left j k
    simp [liftVar_lt (by exact Nat.lt_succ_of_le this)]
    rw [liftN'_comm (h := Nat.zero_le _), Nat.add_comm]
  · have hk := Nat.lt_of_le_of_ne (Nat.not_lt.1 h) (Ne.symm h')
    let i+1 := i
    simp [liftVar, Nat.succ_lt_succ_iff]; split <;> rename_i hi
    · simp [liftN, liftVar_lt hi]
    · have := Nat.lt_add_left n hk
      rw [ite_eq_right (Nat.lt_asymm this), ite_eq_right (Nat.ne_of_gt this)]
      simp [liftN]; rw [liftVar_le (Nat.not_lt.1 hi)]

@[simp] theorem instL_instVar {ls : List Level} {i : Nat} {e : Term} {k : Nat} :
    (instVar i e k).instL ls = instVar i (e.instL ls) k := by
  simp [instVar]; split <;> [skip; split] <;> simp [instL, instL_liftN]

/-- Substitution `b[a/x]`: instantiate the variable at index `k` of `b` by `a`
(`def:mltt-substitution`). -/
def inst : Term → Term → (k : Nat := 0) → Term
  | bvar i, e, k => instVar i e k
  | sort ℓ, _, _ => sort ℓ
  | const c ls, _, _ => const c ls
  | pi A B, e, k => pi (A.inst e k) (B.inst e (k + 1))
  | lam A b, e, k => lam (A.inst e k) (b.inst e (k + 1))
  | app f a, e, k => app (f.inst e k) (a.inst e k)
  | sigma A B, e, k => sigma (A.inst e k) (B.inst e (k + 1))
  | pair a b, e, k => pair (a.inst e k) (b.inst e k)
  | fst p, e, k => fst (p.inst e k)
  | snd p, e, k => snd (p.inst e k)
  | ident A a b, e, k => ident (A.inst e k) (a.inst e k) (b.inst e k)
  | refl a, e, k => refl (a.inst e k)
  | jelim a C d b p, e, k =>
    jelim (a.inst e k) (C.inst e k) (d.inst e k) (b.inst e k) (p.inst e k)
  | ann a A, e, k => ann (a.inst e k) (A.inst e k)
  | recEmpty w, _, _ => recEmpty w
  | recCons l A R, e, k => recCons l (A.inst e k) (R.inst e (k + 1))
  | rvalEmpty, _, _ => rvalEmpty
  | rvalCons l a r, e, k => rvalCons l (a.inst e k) (r.inst e k)
  | proj r l, e, k => proj (r.inst e k) l

theorem liftN_instN_lo (n : Nat) (e1 e2 : Term) (j k : Nat) (hj : k ≤ j) :
    liftN n (e1.inst e2 j) k = (liftN n e1 k).inst e2 (n + j) := by
  induction e1 generalizing k j with simp [liftN, inst, instVar, Nat.add_le_add_iff_right, *]
  | bvar i => apply liftN_instVar_lo (hj := hj)
  | _ => rfl

theorem liftN_instN_hi (e1 e2 : Term) (n k j : Nat) :
    liftN n (e1.inst e2 j) (k + j) = (liftN n e1 (k + j + 1)).inst (liftN n e2 k) j := by
  induction e1 generalizing j with simp [liftN, inst, instVar, *]
  | bvar i => apply liftN_instVar_hi
  | _ => rename_i IH; apply IH

theorem liftN_inst_hi (e1 e2 : Term) (n k : Nat) :
    liftN n (e1.inst e2) k = (liftN n e1 (k + 1)).inst (liftN n e2 k) :=
  liftN_instN_hi ..

theorem lift_instN_lo (e1 e2 : Term) (k : Nat) :
    lift (e1.inst e2 k) = (lift e1).inst e2 (k + 1) :=
  Nat.add_comm .. ▸ liftN_instN_lo (hj := Nat.zero_le _) ..

theorem lift_inst_hi (e1 e2 : Term) : lift (e1.inst e2) = (liftN 1 e1 1).inst (lift e2) :=
  liftN_instN_hi ..

theorem inst_liftN (e1 e2 : Term) (k : Nat) : (liftN 1 e1 k).inst e2 k = e1 := by
  induction e1 generalizing k with simp [liftN, inst, *]
  | bvar i =>
    simp only [liftVar, instVar, Nat.add_comm 1]; split <;> [rfl; rename_i h]
    rw [ite_eq_right (mt (Nat.lt_of_le_of_lt (Nat.le_succ _)) h),
      ite_eq_right (mt (by rintro rfl; apply Nat.lt_succ_self) h)]; rfl

theorem inst_liftN' (e1 e2 : Term) (n k : Nat) : (liftN (n + 1) e1 k).inst e2 k = liftN n e1 k := by
  rw [← liftN'_liftN_hi, inst_liftN]

theorem inst_lift (e1 e2 : Term) : (lift e1).inst e2 = e1 :=
  inst_liftN ..

@[simp] theorem instL_instN {ls : List Level} {e1 e2 : Term} {k : Nat} :
    (e1.inst e2 k).instL ls = (e1.instL ls).inst (e2.instL ls) k := by
  induction e1 generalizing k <;> simp [instL, inst, *]

theorem ClosedN.instN_eq {e1 e2 : Term} {k j : Nat} (self : ClosedN e1 k) (h : k ≤ j) :
    e1.inst e2 j = e1 := by
  conv => lhs; rw [← self.liftN_eq (n := 1) h]
  rw [inst_liftN]

/-- Instantiating the variable `j` of a term whose free variables are below `k + j + 1` by a term
whose free variables are below `k` gives a term whose free variables are below `k + j`. -/
theorem ClosedN.instN {e a : Term} {k : Nat} : ∀ {j : Nat}, ClosedN e (k + j + 1) → ClosedN a k →
    ClosedN (e.inst a j) (k + j) := by
  induction e with
  | bvar i =>
    intro j he ha
    simp only [ClosedN] at he
    simp only [inst, instVar]
    split_ifs with h1 h2
    · simp only [ClosedN]; omega
    · exact ha.liftN
    · simp only [ClosedN]; omega
  | sort _ | const _ _ | recEmpty _ | rvalEmpty => intro j _ _; trivial
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | sigma _ _ ih1 ih2 | recCons _ _ _ ih1 ih2 =>
    intro j he ha
    exact ⟨ih1 he.1 ha, ih2 (j := j + 1) he.2 ha⟩
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | ann _ _ ih1 ih2 | rvalCons _ _ _ ih1 ih2 =>
    intro j he ha
    exact ⟨ih1 he.1 ha, ih2 he.2 ha⟩
  | fst _ ih | snd _ ih | refl _ ih | proj _ _ ih =>
    intro j he ha
    exact ih he ha
  | ident _ _ _ ih1 ih2 ih3 =>
    intro j he ha
    exact ⟨ih1 he.1 ha, ih2 he.2.1 ha, ih3 he.2.2 ha⟩
  | jelim _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 =>
    intro j he ha
    exact ⟨ih0 he.1 ha, ih1 he.2.1 ha, ih2 he.2.2.1 ha, ih3 he.2.2.2.1 ha, ih4 he.2.2.2.2 ha⟩

/-- `b[a/x]` is closed below `k` when `b` is closed below `k + 1` and `a` below `k`. -/
theorem ClosedN.inst {e a : Term} {k : Nat} (he : ClosedN e (k + 1)) (ha : ClosedN a k) :
    ClosedN (e.inst a) k :=
  ClosedN.instN (j := 0) he ha

theorem inst_instVar_hi (i : Nat) (e2 e3 : Term) (k j : Nat) :
    inst (instVar i e2 k) e3 (j + k) = (instVar i e3 (j + k + 1)).inst (e2.inst e3 j) k := by
  simp [instVar]; split <;> rename_i h
  · simp [Nat.lt_succ_of_lt, inst, instVar, h, Nat.lt_of_lt_of_le h (Nat.le_add_left k j)]
  split <;> rename_i h'
  · subst i
    simp [Nat.lt_succ_of_le, Nat.le_add_left, inst, instVar]
    rw [liftN_instN_lo k e2 e3 j _ (Nat.zero_le _), Nat.add_comm]
  · have hk := Nat.lt_of_le_of_ne (Nat.not_lt.1 h) (Ne.symm h')
    let i+1 := i
    simp [inst, instVar]; split <;> rename_i hi
    · simp [inst, instVar, h, h']
    split <;> rename_i hi'
    · subst i
      suffices liftN (j + k + 1) .. = _ by rw [this]; exact (inst_liftN ..).symm
      exact (liftN'_liftN' (Nat.zero_le _) (Nat.le_add_left k j)).symm
    · have hk := Nat.lt_of_le_of_ne (Nat.not_lt.1 hi) (Ne.symm hi')
      let i+1 := i
      simp [inst, instVar]
      have := Nat.lt_of_le_of_lt (Nat.le_add_left ..) hk
      rw [ite_eq_right (Nat.lt_asymm this), ite_eq_right (Nat.ne_of_gt this)]

/-- The substitution lemma, `(b[a/x])[c/y] = (b[c/y])[a[c/y]/x]` for `x` below `y`. -/
theorem inst_inst_hi (e1 e2 e3 : Term) (k j : Nat) :
    inst (e1.inst e2 k) e3 (j + k) = (e1.inst e3 (j + k + 1)).inst (e2.inst e3 j) k := by
  induction e1 generalizing k with simp [inst, instVar, *]
  | bvar i => apply inst_instVar_hi
  | _ => rename_i IH; apply IH

theorem inst0_inst_hi (e1 e2 e3 : Term) (j : Nat) :
    inst (e1.inst e2) e3 j = (e1.inst e3 (j + 1)).inst (e2.inst e3 j) :=
  inst_inst_hi ..

theorem instN_bvar0 (e : Term) (k : Nat) : inst (e.liftN 1 (k + 1)) (bvar 0) k = e := by
  induction e generalizing k with simp [liftN, inst, *]
  | bvar i => induction i generalizing k <;> cases k <;> simp [*, lift, liftN]

/-! ### Record helpers -/

/-- Build a record type telescope `⟨ℓ₁ : A₁, …, ℓₙ : Aₙ⟩_w` from its fields in order. -/
def mkRecTy (w : Level) : List (Name × Term) → Term
  | [] => recEmpty w
  | (l, A) :: rest => recCons l A (mkRecTy w rest)

/-- Build a record literal `⟨k₁ = a₁, …, kₙ = aₙ⟩` from its fields in order. -/
def mkRecVal : List (Name × Term) → Term
  | [] => rvalEmpty
  | (l, a) :: rest => rvalCons l a (mkRecVal rest)

/-- The labels bound by a record type telescope. -/
def recLabels : Term → List Name
  | recCons l _ R => l :: R.recLabels
  | _ => []

/-- Decompose a record type into its level and field telescope, if it is one. -/
def recFields? : Term → Option (Level × List (Name × Term))
  | recEmpty w => some (w, [])
  | recCons l A R => (recFields? R).map fun (w, fs) ↦ (w, (l, A) :: fs)
  | _ => none

/-- Decompose a record literal into its field list, if it is one. -/
def rvalFields? : Term → Option (List (Name × Term))
  | rvalEmpty => some []
  | rvalCons l a r => (rvalFields? r).map fun fs ↦ (l, a) :: fs
  | _ => none

/-- Look up the value of label `ℓ` in a record literal. -/
def rvalLookup? (ℓ : Name) : Term → Option Term
  | rvalCons k a r => if k = ℓ then some a else rvalLookup? ℓ r
  | _ => none

@[simp] theorem recFields?_mkRecTy (w : Level) (fs : List (Name × Term)) :
    recFields? (mkRecTy w fs) = some (w, fs) := by
  induction fs with
  | nil => rfl
  | cons p fs ih => simp [mkRecTy, recFields?, ih]

@[simp] theorem rvalFields?_mkRecVal (fs : List (Name × Term)) :
    rvalFields? (mkRecVal fs) = some fs := by
  induction fs with
  | nil => rfl
  | cons p fs ih => simp [mkRecVal, rvalFields?, ih]

theorem eq_mkRecTy_of_recFields? {t : Term} {w : Level} {fs : List (Name × Term)}
    (h : recFields? t = some (w, fs)) : t = mkRecTy w fs := by
  induction t generalizing fs with
  | recEmpty w' =>
    simp only [recFields?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | recCons l A R _ ihR =>
    simp only [recFields?, Option.map_eq_some_iff] at h
    obtain ⟨⟨w', fs'⟩, hR, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [ihR hR]; rfl
  | _ => simp [recFields?] at h

theorem eq_mkRecVal_of_rvalFields? {t : Term} {fs : List (Name × Term)}
    (h : rvalFields? t = some fs) : t = mkRecVal fs := by
  induction t generalizing fs with
  | rvalEmpty =>
    simp only [rvalFields?, Option.some.injEq] at h
    subst h; rfl
  | rvalCons l a r _ ihr =>
    simp only [rvalFields?, Option.map_eq_some_iff] at h
    obtain ⟨fs', hr, rfl⟩ := h
    rw [ihr hr]; rfl
  | _ => simp [rvalFields?] at h

@[simp] theorem recLabels_mkRecTy (w : Level) (fs : List (Name × Term)) :
    (mkRecTy w fs).recLabels = fs.map Prod.fst := by
  induction fs with
  | nil => rfl
  | cons p fs ih => simp [mkRecTy, recLabels, ih]

end Term

end Eigenius
