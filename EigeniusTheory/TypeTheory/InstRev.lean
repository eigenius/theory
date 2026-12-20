module

public import EigeniusTheory.TypeTheory.DefEq

/-!
# Simultaneous substitution

Chapter 2, Section 2.6 (the right-hand side of Rule `ι`, `def:mltt-recursor`).

The right-hand side of an `ι`-rule is built from the arguments of its left-hand side: the
parameters, the motive, the minor premises, and the fields of the constructor term. It is
the instance of a template, a term over these as de Bruijn variables, under the simultaneous
substitution of the arguments. `instRev t as` substitutes the terms of `as`, outermost first,
for the variables `as.length - 1` down to `0`, each by the single substitution `inst`, which
lifts the substituted term under the variables that remain. The lemmas state that the
substitution commutes with lifting, substitution, and level substitution, and that parallel
reduction and level equivalence are congruences for it, which the `ι`-rules need to be closed
under these operations, stable, and compatible with level equivalence.
-/

@[expose] public section

namespace Eigenius

open Term

namespace Term

/-- Simultaneous substitution of `as`, outermost first, for the variables `as.length - 1`
down to `0`. -/
def instRev : Term → List Term → Term
  | t, [] => t
  | t, a :: as => instRev (t.inst a as.length) as

@[simp] theorem instRev_nil (t : Term) : instRev t [] = t := rfl

@[simp] theorem instRev_cons (t a : Term) (as : List Term) :
    instRev t (a :: as) = instRev (t.inst a as.length) as := rfl

theorem instRev_liftN (n k : Nat) : ∀ (as : List Term) (t : Term),
    (instRev t as).liftN n k = instRev (t.liftN n (k + as.length)) (as.map (liftN n · k))
  | [], t => by simp
  | a :: as, t => by
    rw [instRev_cons, instRev_liftN n k as, List.map_cons, List.length_cons, instRev_cons,
      List.length_map, liftN_instN_hi, ← Nat.add_assoc]

theorem instRev_inst (e : Term) (k : Nat) : ∀ (as : List Term) (t : Term),
    (instRev t as).inst e k = instRev (t.inst e (k + as.length)) (as.map (inst · e k))
  | [], t => by simp
  | a :: as, t => by
    rw [instRev_cons, instRev_inst e k as, List.map_cons, List.length_cons, instRev_cons,
      List.length_map, inst_inst_hi, ← Nat.add_assoc]

theorem instRev_instL (ls : List Level) : ∀ (as : List Term) (t : Term),
    (instRev t as).instL ls = instRev (t.instL ls) (as.map (instL ls))
  | [], t => by simp
  | a :: as, t => by
    rw [instRev_cons, instRev_instL ls as, List.map_cons, instRev_cons, List.length_map,
      instL_instN]

/-- A term closed under the substituted variables is unchanged by lifting above them, so the
lifting of an instance is the instance of the lifted arguments. -/
theorem instRev_liftN_of_closed {t : Term} {as : List Term} (h : ClosedN t as.length)
    (n k : Nat) : (instRev t as).liftN n k = instRev t (as.map (liftN n · k)) := by
  rw [instRev_liftN, h.liftN_eq (Nat.le_add_left _ _)]

theorem instRev_inst_of_closed {t : Term} {as : List Term} (h : ClosedN t as.length)
    (e : Term) (k : Nat) : (instRev t as).inst e k = instRev t (as.map (inst · e k)) := by
  rw [instRev_inst, h.instN_eq (Nat.le_add_left _ _)]

/-- Level equivalence is a congruence for simultaneous substitution. -/
theorem LEquiv.instRev {t t' : Term} (h : LEquiv t t') : ∀ {as as' : List Term}
    (hlen : as.length = as'.length),
    (∀ i (hi : i < as.length), LEquiv as[i] (as'[i]'(hlen ▸ hi))) →
    LEquiv (t.instRev as) (t'.instRev as')
  | [], [], _, _ => h
  | a :: as, a' :: as', hlen, hall => by
    have hlen' : as.length = as'.length := by simpa using hlen
    rw [instRev_cons, instRev_cons, hlen']
    exact LEquiv.instRev (LEquiv.inst h (hall 0 (by simp)) _) hlen'
      fun i hi ↦ hall (i + 1) (by simpa using hi)

/-! ### Substitution at a depth -/

/-- Simultaneous substitution of `as`, outermost first, for the variables `k + as.length - 1`
down to `k`, under `k` binders; `instRev` is the case `k = 0`. -/
def instRevAt : Term → List Term → Nat → Term
  | t, [], _ => t
  | t, a :: as, k => instRevAt (t.inst a (k + as.length)) as k

@[simp] theorem instRevAt_nil (t : Term) (k : Nat) : instRevAt t [] k = t := rfl

@[simp] theorem instRevAt_cons (t a : Term) (as : List Term) (k : Nat) :
    instRevAt t (a :: as) k = instRevAt (t.inst a (k + as.length)) as k := rfl

theorem instRev_eq_instRevAt : ∀ (as : List Term) (t : Term), instRev t as = instRevAt t as 0
  | [], _ => rfl
  | a :: as, t => by rw [instRev_cons, instRevAt_cons, Nat.zero_add, instRev_eq_instRevAt]

theorem instRevAt_append (t : Term) : ∀ (as bs : List Term) (k : Nat),
    instRevAt t (as ++ bs) k = instRevAt (instRevAt t as (k + bs.length)) bs k
  | [], bs, k => rfl
  | a :: as, bs, k => by
    rw [List.cons_append, instRevAt_cons, instRevAt_cons, List.length_append,
      instRevAt_append _ as bs k, Nat.add_assoc, Nat.add_comm as.length]

/-- Substituting the last term of the list is a single substitution at the depth. -/
theorem instRevAt_append_singleton (t a : Term) (as : List Term) (k : Nat) :
    instRevAt t (as ++ [a]) k = (instRevAt t as (k + 1)).inst a k := by
  rw [instRevAt_append]; rfl

theorem instRevAt_pi : ∀ (as : List Term) (A B : Term) (k : Nat),
    instRevAt (pi A B) as k = pi (instRevAt A as k) (instRevAt B as (k + 1))
  | [], _, _, _ => rfl
  | a :: as, A, B, k => by
    simp only [instRevAt_cons, Term.inst, Nat.add_right_comm k]
    exact instRevAt_pi as _ _ k

theorem instRevAt_app : ∀ (as : List Term) (f a : Term) (k : Nat),
    instRevAt (app f a) as k = app (instRevAt f as k) (instRevAt a as k)
  | [], _, _, _ => rfl
  | b :: as, f, a, k => by
    simp only [instRevAt_cons, Term.inst]
    exact instRevAt_app as _ _ k

theorem instRevAt_sort (ℓ : Level) : ∀ (as : List Term) (k : Nat),
    instRevAt (sort ℓ) as k = sort ℓ
  | [], _ => rfl
  | a :: as, k => by simp only [instRevAt_cons, Term.inst, instRevAt_sort ℓ as]

theorem instRevAt_const (c : Name) (ls : List Level) : ∀ (as : List Term) (k : Nat),
    instRevAt (const c ls) as k = const c ls
  | [], _ => rfl
  | a :: as, k => by simp only [instRevAt_cons, Term.inst, instRevAt_const c ls as]

theorem instRevAt_mkApp : ∀ (f : Term) (args as : List Term) (k : Nat),
    instRevAt (mkApp f args) as k = mkApp (instRevAt f as k) (args.map (instRevAt · as k))
  | _, [], _, _ => rfl
  | f, b :: args, as, k => by
    rw [mkApp, instRevAt_mkApp (app f b) args as k, instRevAt_app, List.map_cons, mkApp]

theorem instRev_pi (A B : Term) (as : List Term) :
    instRev (pi A B) as = pi (instRev A as) (instRevAt B as 1) := by
  rw [instRev_eq_instRevAt, instRevAt_pi, instRev_eq_instRevAt]

theorem instRev_mkApp (f : Term) (args as : List Term) :
    instRev (mkApp f args) as = mkApp (instRev f as) (args.map (instRev · as)) := by
  simp only [instRev_eq_instRevAt, instRevAt_mkApp]

theorem instRev_const (c : Name) (ls : List Level) (as : List Term) :
    instRev (const c ls) as = const c ls := by
  rw [instRev_eq_instRevAt, instRevAt_const]

theorem instRev_sort (ℓ : Level) (as : List Term) : instRev (sort ℓ) as = sort ℓ := by
  rw [instRev_eq_instRevAt, instRevAt_sort]

/-- A variable below the substituted range is unchanged. -/
theorem instRevAt_bvar_lt {v k : Nat} (h : v < k) : ∀ (as : List Term),
    instRevAt (bvar v) as k = bvar v
  | [] => rfl
  | a :: as => by
    rw [instRevAt_cons]
    simp only [Term.inst, instVar, ite_eq_left (show v < k + as.length by omega)]
    exact instRevAt_bvar_lt h as

/-- A variable above the substituted range is lowered by the number of substituted terms. -/
theorem instRevAt_bvar_ge {v k : Nat} : ∀ (as : List Term), k + as.length ≤ v →
    instRevAt (bvar v) as k = bvar (v - as.length)
  | [], _ => by simp
  | a :: as, h => by
    rw [List.length_cons] at h
    rw [instRevAt_cons]
    simp only [Term.inst, instVar, ite_eq_right (show ¬ v < k + as.length by omega),
      ite_eq_right (show ¬ v = k + as.length by omega)]
    rw [instRevAt_bvar_ge as (by omega), List.length_cons]
    congr 1
    omega

/-- Substitution under a lifting by the depth and the number of terms cancels the lifting by
the number of terms. -/
theorem instRevAt_liftN_cancel (t : Term) : ∀ (as : List Term) (k : Nat),
    instRevAt (t.liftN (k + as.length)) as k = t.liftN k
  | [], k => by simp
  | a :: as, k => by
    rw [instRevAt_cons, List.length_cons, ← Nat.add_assoc,
      ← liftN'_liftN' (e := t) (n1 := k + as.length) (n2 := 1) (k1 := 0) (k2 := k + as.length)
        (Nat.zero_le _) (by omega), inst_liftN]
    exact instRevAt_liftN_cancel t as k

/-- A variable in the substituted range becomes the corresponding term, lifted by the depth. -/
theorem instRevAt_bvar_mem {v k : Nat} : ∀ (as : List Term) (h₁ : k ≤ v)
    (h₂ : v < k + as.length),
    instRevAt (bvar v) as k = (as[k + as.length - 1 - v]'(by omega)).liftN k
  | [], h₁, h₂ => by simp at h₂; omega
  | a :: as, h₁, h₂ => by
    rw [List.length_cons] at h₂
    rw [instRevAt_cons]
    by_cases hv : v < k + as.length
    · simp only [Term.inst, instVar, ite_eq_left hv]
      rw [instRevAt_bvar_mem as h₁ hv]
      have : k + (a :: as).length - 1 - v = (k + as.length - 1 - v) + 1 := by
        rw [List.length_cons]; omega
      simp only [this, List.getElem_cons_succ]
    · have hv' : v = k + as.length := by omega
      simp only [Term.inst, instVar, ite_eq_right hv, ite_eq_left hv']
      rw [instRevAt_liftN_cancel]
      have : k + (a :: as).length - 1 - v = 0 := by rw [List.length_cons]; omega
      simp only [this, List.getElem_cons_zero]

/-- Instantiating the variable at depth `k` of a term lifted by `L + 1` above it by the
variable `L` lifts by `L` instead. -/
theorem inst_liftN_succ_bvar (t : Term) (L : Nat) : ∀ (k : Nat),
    (t.liftN (L + 1) (k + 1)).inst (bvar L) k = t.liftN L k := by
  induction t with
  | bvar v =>
    intro k
    simp only [Term.liftN, Term.inst, liftVar, instVar]
    split_ifs <;> simp only [Term.bvar.injEq] <;> omega
  | sort _ => intro k; rfl
  | const _ _ => intro k; rfl
  | pi A B ihA ihB => intro k; simp only [Term.liftN, Term.inst, ihA, ihB]
  | lam A b ihA ihb => intro k; simp only [Term.liftN, Term.inst, ihA, ihb]
  | app f a ihf iha => intro k; simp only [Term.liftN, Term.inst, ihf, iha]
  | sigma A B ihA ihB => intro k; simp only [Term.liftN, Term.inst, ihA, ihB]
  | pair a b iha ihb => intro k; simp only [Term.liftN, Term.inst, iha, ihb]
  | fst p ih => intro k; simp only [Term.liftN, Term.inst, ih]
  | snd p ih => intro k; simp only [Term.liftN, Term.inst, ih]
  | ident A a b ihA iha ihb => intro k; simp only [Term.liftN, Term.inst, ihA, iha, ihb]
  | refl a ih => intro k; simp only [Term.liftN, Term.inst, ih]
  | jelim x C d b p ihx ihC ihd ihb ihp =>
    intro k; simp only [Term.liftN, Term.inst, ihx, ihC, ihd, ihb, ihp]
  | ann a A iha ihA => intro k; simp only [Term.liftN, Term.inst, iha, ihA]
  | recEmpty _ => intro k; rfl
  | recCons _ A R ihA ihR => intro k; simp only [Term.liftN, Term.inst, ihA, ihR]
  | rvalEmpty => intro k; rfl
  | rvalCons _ a r iha ihr => intro k; simp only [Term.liftN, Term.inst, iha, ihr]
  | proj r _ ihr => intro k; simp only [Term.liftN, Term.inst, ihr]

/-! ### Instantiating a telescope -/

/-- A telescope, innermost first, instantiated by `a` at its base: each entry at its depth. -/
def instTele (a : Term) : List Term → List Term
  | [] => []
  | B :: Γ => B.inst a Γ.length :: instTele a Γ

@[simp] theorem instTele_nil (a : Term) : instTele a [] = [] := rfl
@[simp] theorem instTele_cons (a B : Term) (Γ : List Term) :
    instTele a (B :: Γ) = B.inst a Γ.length :: instTele a Γ := rfl
@[simp] theorem instTele_length (a : Term) : ∀ Γ : List Term, (instTele a Γ).length = Γ.length
  | [] => rfl
  | _ :: Γ => by simp [instTele_length a Γ]

theorem instTele_getElem (a : Term) : ∀ (Γ : List Term) (i : Nat) (hi : i < Γ.length),
    (instTele a Γ)[i]'(by simp [hi]) = Γ[i].inst a (Γ.length - 1 - i)
  | B :: Γ, 0, _ => by simp
  | B :: Γ, i + 1, hi => by
    have hi' : i < Γ.length := by simpa using hi
    have e : (B :: Γ).length - 1 - (i + 1) = Γ.length - 1 - i := by simp; omega
    simp only [instTele_cons, List.getElem_cons_succ, e]
    exact instTele_getElem a Γ i hi'

end Term

namespace RuleSet

variable {S : RuleSet}

/-- Parallel reduction is a congruence for simultaneous substitution. -/
theorem Par.instRev {t t' : Term} (h : S.Par t t') : ∀ {as as' : List Term}
    (hlen : as.length = as'.length),
    (∀ i (hi : i < as.length), S.Par as[i] (as'[i]'(hlen ▸ hi))) →
    S.Par (t.instRev as) (t'.instRev as')
  | [], [], _, _ => h
  | a :: as, a' :: as', hlen, hall => by
    have hlen' : as.length = as'.length := by simpa using hlen
    rw [instRev_cons, instRev_cons, hlen']
    exact Par.instRev (Par.inst h (hall 0 (by simp)) _) hlen'
      fun i hi ↦ hall (i + 1) (by simpa using hi)

end RuleSet

end Eigenius
