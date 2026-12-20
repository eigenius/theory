module

public import EigeniusTheory.TypeTheory.Confluence

/-!
# Definitional equality

Chapter 2, Section 2.1 (`def:mltt-defeq`, Rule `Sort-≡`), Section 2.9.3 (`lem:mltt-confluence`,
the clauses after confluence), and `lem:mltt-substitution` (3).

Two terms are joinable when they reduce to terms that are identical up to the replacement of
level expressions by equivalent ones; definitional equality `≡` is joinability. Level equivalence
on terms, `Term.LEquiv`, is the congruence closure of level equivalence. It commutes with
reduction once the rules of the environment commute with it (`RuleSet.LevelCompat`), which `δ`
and `ι` do, since their right-hand sides are built from the levels and the arguments of their
left-hand sides. Confluence then makes `≡` an equivalence relation; it is a congruence and closed
under substitution and reduction by construction; and the inversion lemmas for reduction give
the injectivity of `Π`, `Σ`, `Id`, applied families, and abstractions, and the separation of head
formers.
-/

@[expose] public section

namespace Eigenius

open Term

/-! ### Pointwise relations on lists -/

/-- `R` holds between the elements of two lists of the same length at every position, in the
form the rule step of `RuleSet.Par` uses. -/
def Pointwise {α : Type} (R : α → α → Prop) (l l' : List α) : Prop :=
  ∃ hlen : l.length = l'.length, ∀ i (hi : i < l.length), R l[i] (l'[i]'(hlen ▸ hi))

namespace Pointwise

variable {α : Type} {R : α → α → Prop}

theorem nil : Pointwise R [] [] :=
  ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

theorem length_eq {l l' : List α} (h : Pointwise R l l') : l.length = l'.length :=
  h.1

theorem refl (hR : ∀ a, R a a) (l : List α) : Pointwise R l l :=
  ⟨rfl, fun _ _ ↦ hR _⟩

theorem symm (hR : ∀ {a b}, R a b → R b a) {l l' : List α} (h : Pointwise R l l') :
    Pointwise R l' l := by
  obtain ⟨hlen, h⟩ := h
  exact ⟨hlen.symm, fun i hi ↦ hR (h i (by omega))⟩

theorem trans (hR : ∀ {a b c}, R a b → R b c → R a c) {l₁ l₂ l₃ : List α}
    (h₁ : Pointwise R l₁ l₂) (h₂ : Pointwise R l₂ l₃) : Pointwise R l₁ l₃ := by
  obtain ⟨hlen₁, h₁⟩ := h₁
  obtain ⟨hlen₂, h₂⟩ := h₂
  exact ⟨hlen₁.trans hlen₂, fun i hi ↦ hR (h₁ i hi) (h₂ i (by omega))⟩

theorem mono {R' : α → α → Prop} (hR : ∀ {a b}, R a b → R' a b) {l l' : List α}
    (h : Pointwise R l l') : Pointwise R' l l' := by
  obtain ⟨hlen, h⟩ := h
  exact ⟨hlen, fun i hi ↦ hR (h i hi)⟩

theorem map {β : Type} {R' : β → β → Prop} (f : α → β) (hf : ∀ {a b}, R a b → R' (f a) (f b))
    {l l' : List α} (h : Pointwise R l l') : Pointwise R' (l.map f) (l'.map f) := by
  obtain ⟨hlen, h⟩ := h
  refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
  simp only [List.getElem_map]
  exact hf (h i (by simpa using hi))

theorem append_singleton {l l' : List α} {a a' : α} (h : Pointwise R l l') (ha : R a a') :
    Pointwise R (l ++ [a]) (l' ++ [a']) := by
  obtain ⟨hlen, h⟩ := h
  refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
  by_cases hlt : i < l.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left (hlen ▸ hlt)]
    exact h i hlt
  · have hi' : i = l.length := by simp at hi; omega
    subst hi'
    simp [hlen, ha]

theorem of_append_singleton {l : List α} {a : α} {m : List α} (h : Pointwise R (l ++ [a]) m) :
    ∃ l' a', m = l' ++ [a'] ∧ Pointwise R l l' ∧ R a a' := by
  obtain ⟨hlen, h⟩ := h
  induction m using List.reverseRecOn with
  | nil => simp at hlen
  | append_singleton l' a' _ =>
    have hlen' : l.length = l'.length := by simpa using hlen
    refine ⟨l', a', rfl, ⟨hlen', fun i hi ↦ ?_⟩, ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi, List.getElem_append_left (hlen' ▸ hi)] at this
    · have := h l.length (by simp)
      simpa [hlen'] using this

theorem cons_iff {a b : α} {as bs : List α} :
    Pointwise R (a :: as) (b :: bs) ↔ R a b ∧ Pointwise R as bs := by
  constructor
  · rintro ⟨hlen, h⟩
    exact ⟨h 0 (Nat.zero_lt_succ _), Nat.succ.inj hlen,
      fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨hab, hlen, has⟩
    refine ⟨congrArg Nat.succ hlen, fun i hi ↦ ?_⟩
    cases i with
    | zero => exact hab
    | succ i => exact has i (Nat.lt_of_succ_lt_succ hi)

/-- Pointwise lifting of a decidable relation on lists is decidable. -/
instance decidable [∀ a b, Decidable (R a b)] : DecidableRel (Pointwise R)
  | [], [] => isTrue nil
  | [], _ :: _ => isFalse fun h ↦ Nat.noConfusion h.1
  | _ :: _, [] => isFalse fun h ↦ Nat.noConfusion h.1
  | a :: as, b :: bs =>
    letI := decidable as bs
    decidable_of_iff (R a b ∧ Pointwise R as bs) cons_iff.symm

end Pointwise

namespace Term

/-! ### Identity up to level equivalence -/

/-- Identity up to the replacement of level expressions by equivalent ones (`def:mltt-defeq`):
the congruence closure of level equivalence `∼` of `def:mltt-levels`. -/
inductive LEquiv : Term → Term → Prop
  | bvar (i : Nat) : LEquiv (bvar i) (bvar i)
  /-- Rule `Sort-≡`. -/
  | sort {ℓ ℓ' : Level} : ℓ ≈ ℓ' → LEquiv (sort ℓ) (sort ℓ')
  | const (c : Name) {ls ls' : List Level} :
      Pointwise (· ≈ ·) ls ls' → LEquiv (const c ls) (const c ls')
  | pi {A A' B B'} : LEquiv A A' → LEquiv B B' → LEquiv (pi A B) (pi A' B')
  | lam {A A' b b'} : LEquiv A A' → LEquiv b b' → LEquiv (lam A b) (lam A' b')
  | app {f f' a a'} : LEquiv f f' → LEquiv a a' → LEquiv (app f a) (app f' a')
  | sigma {A A' B B'} : LEquiv A A' → LEquiv B B' → LEquiv (sigma A B) (sigma A' B')
  | pair {a a' b b'} : LEquiv a a' → LEquiv b b' → LEquiv (pair a b) (pair a' b')
  | fst {p p'} : LEquiv p p' → LEquiv (fst p) (fst p')
  | snd {p p'} : LEquiv p p' → LEquiv (snd p) (snd p')
  | ident {A A' a a' b b'} :
      LEquiv A A' → LEquiv a a' → LEquiv b b' → LEquiv (ident A a b) (ident A' a' b')
  | reflC {a a'} : LEquiv a a' → LEquiv (refl a) (refl a')
  | jelim {a a' C C' d d' b b' p p'} : LEquiv a a' → LEquiv C C' → LEquiv d d' →
      LEquiv b b' → LEquiv p p' → LEquiv (jelim a C d b p) (jelim a' C' d' b' p')
  | ann {a a' A A'} : LEquiv a a' → LEquiv A A' → LEquiv (ann a A) (ann a' A')
  | recEmpty {w w' : Level} : w ≈ w' → LEquiv (recEmpty w) (recEmpty w')
  | recCons (l : Name) {A A' R R'} : LEquiv A A' → LEquiv R R' →
      LEquiv (recCons l A R) (recCons l A' R')
  | rvalEmpty : LEquiv rvalEmpty rvalEmpty
  | rvalCons (l : Name) {a a' r r'} : LEquiv a a' → LEquiv r r' →
      LEquiv (rvalCons l a r) (rvalCons l a' r')
  | proj {r r'} (l : Name) : LEquiv r r' → LEquiv (proj r l) (proj r' l)

namespace LEquiv

theorem refl : ∀ t : Term, LEquiv t t
  | .bvar i => .bvar i
  | .sort ℓ => .sort (Setoid.refl ℓ)
  | .const c ls => .const c (Pointwise.refl (fun l ↦ Setoid.refl l) ls)
  | .pi A B => .pi (refl A) (refl B)
  | .lam A b => .lam (refl A) (refl b)
  | .app f a => .app (refl f) (refl a)
  | .sigma A B => .sigma (refl A) (refl B)
  | .pair a b => .pair (refl a) (refl b)
  | .fst p => .fst (refl p)
  | .snd p => .snd (refl p)
  | .ident A a b => .ident (refl A) (refl a) (refl b)
  | .refl a => .reflC (refl a)
  | .jelim a C d b p => .jelim (refl a) (refl C) (refl d) (refl b) (refl p)
  | .ann a A => .ann (refl a) (refl A)
  | .recEmpty w => .recEmpty (Setoid.refl w)
  | .recCons l A R => .recCons l (refl A) (refl R)
  | .rvalEmpty => .rvalEmpty
  | .rvalCons l a r => .rvalCons l (refl a) (refl r)
  | .proj r l => .proj l (refl r)

theorem symm {t t' : Term} (h : LEquiv t t') : LEquiv t' t := by
  induction h with
  | bvar i => exact .bvar i
  | sort h => exact .sort (Setoid.symm h)
  | const c h => exact .const c (h.symm fun h ↦ Setoid.symm h)
  | pi _ _ ih₁ ih₂ => exact .pi ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | sigma _ _ ih₁ ih₂ => exact .sigma ih₁ ih₂
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | ident _ _ _ ih₁ ih₂ ih₃ => exact .ident ih₁ ih₂ ih₃
  | reflC _ ih => exact .reflC ih
  | jelim _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ ih₄ => exact .jelim ih₀ ih₁ ih₂ ih₃ ih₄
  | ann _ _ ih₁ ih₂ => exact .ann ih₁ ih₂
  | recEmpty h => exact .recEmpty (Setoid.symm h)
  | recCons l _ _ ih₁ ih₂ => exact .recCons l ih₁ ih₂
  | rvalEmpty => exact .rvalEmpty
  | rvalCons l _ _ ih₁ ih₂ => exact .rvalCons l ih₁ ih₂
  | proj l _ ih => exact .proj l ih

theorem trans {t₁ t₂ t₃ : Term} (h₁ : LEquiv t₁ t₂) (h₂ : LEquiv t₂ t₃) : LEquiv t₁ t₃ := by
  induction h₁ generalizing t₃ with
  | bvar i => exact h₂
  | sort h => cases h₂ with | sort h' => exact .sort (Setoid.trans h h')
  | const c h =>
    cases h₂ with
    | const _ h' => exact .const c (h.trans (R := (· ≈ ·)) (fun h h' ↦ Setoid.trans h h') h')
  | pi _ _ ih₁ ih₂ => cases h₂ with | pi hA hB => exact .pi (ih₁ hA) (ih₂ hB)
  | lam _ _ ih₁ ih₂ => cases h₂ with | lam hA hb => exact .lam (ih₁ hA) (ih₂ hb)
  | app _ _ ih₁ ih₂ => cases h₂ with | app hf ha => exact .app (ih₁ hf) (ih₂ ha)
  | sigma _ _ ih₁ ih₂ => cases h₂ with | sigma hA hB => exact .sigma (ih₁ hA) (ih₂ hB)
  | pair _ _ ih₁ ih₂ => cases h₂ with | pair ha hb => exact .pair (ih₁ ha) (ih₂ hb)
  | fst _ ih => cases h₂ with | fst hp => exact .fst (ih hp)
  | snd _ ih => cases h₂ with | snd hp => exact .snd (ih hp)
  | ident _ _ _ ih₁ ih₂ ih₃ =>
    cases h₂ with | ident hA ha hb => exact .ident (ih₁ hA) (ih₂ ha) (ih₃ hb)
  | reflC _ ih => cases h₂ with | reflC ha => exact .reflC (ih ha)
  | jelim _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ ih₄ =>
    cases h₂ with
    | jelim ha hC hd hb hp => exact .jelim (ih₀ ha) (ih₁ hC) (ih₂ hd) (ih₃ hb) (ih₄ hp)
  | ann _ _ ih₁ ih₂ => cases h₂ with | ann ha hA => exact .ann (ih₁ ha) (ih₂ hA)
  | recEmpty h => cases h₂ with | recEmpty h' => exact .recEmpty (Setoid.trans h h')
  | recCons l _ _ ih₁ ih₂ => cases h₂ with | recCons _ hA hR => exact .recCons l (ih₁ hA) (ih₂ hR)
  | rvalEmpty => exact h₂
  | rvalCons l _ _ ih₁ ih₂ => cases h₂ with | rvalCons _ ha hr => exact .rvalCons l (ih₁ ha) (ih₂ hr)
  | proj l _ ih => cases h₂ with | proj _ hr => exact .proj l (ih hr)

theorem equivalence : Equivalence LEquiv :=
  ⟨refl, symm, trans⟩

/-- Level equivalence is closed under lifting. -/
theorem liftN {t t' : Term} (h : LEquiv t t') (n k : Nat) :
    LEquiv (t.liftN n k) (t'.liftN n k) := by
  induction h generalizing k with
  | bvar i => exact .bvar _
  | sort h => exact .sort h
  | const c h => exact .const c h
  | pi _ _ ih₁ ih₂ => exact .pi (ih₁ k) (ih₂ (k + 1))
  | lam _ _ ih₁ ih₂ => exact .lam (ih₁ k) (ih₂ (k + 1))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ k) (ih₂ k)
  | sigma _ _ ih₁ ih₂ => exact .sigma (ih₁ k) (ih₂ (k + 1))
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ k) (ih₂ k)
  | fst _ ih => exact .fst (ih k)
  | snd _ ih => exact .snd (ih k)
  | ident _ _ _ ih₁ ih₂ ih₃ => exact .ident (ih₁ k) (ih₂ k) (ih₃ k)
  | reflC _ ih => exact .reflC (ih k)
  | jelim _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ ih₄ => exact .jelim (ih₀ k) (ih₁ k) (ih₂ k) (ih₃ k) (ih₄ k)
  | ann _ _ ih₁ ih₂ => exact .ann (ih₁ k) (ih₂ k)
  | recEmpty h => exact .recEmpty h
  | recCons l _ _ ih₁ ih₂ => exact .recCons l (ih₁ k) (ih₂ (k + 1))
  | rvalEmpty => exact .rvalEmpty
  | rvalCons l _ _ ih₁ ih₂ => exact .rvalCons l (ih₁ k) (ih₂ k)
  | proj l _ ih => exact .proj l (ih k)

/-- Level equivalence is closed under substitution. -/
theorem inst {t t' a a' : Term} (h : LEquiv t t') (ha : LEquiv a a') (k : Nat) :
    LEquiv (t.inst a k) (t'.inst a' k) := by
  induction h generalizing k with
  | bvar i =>
    simp only [Term.inst, instVar]
    split_ifs
    · exact LEquiv.refl _
    · exact ha.liftN k 0
    · exact LEquiv.refl _
  | sort h => exact .sort h
  | const c h => exact .const c h
  | pi _ _ ih₁ ih₂ => exact .pi (ih₁ k) (ih₂ (k + 1))
  | lam _ _ ih₁ ih₂ => exact .lam (ih₁ k) (ih₂ (k + 1))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ k) (ih₂ k)
  | sigma _ _ ih₁ ih₂ => exact .sigma (ih₁ k) (ih₂ (k + 1))
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ k) (ih₂ k)
  | fst _ ih => exact .fst (ih k)
  | snd _ ih => exact .snd (ih k)
  | ident _ _ _ ih₁ ih₂ ih₃ => exact .ident (ih₁ k) (ih₂ k) (ih₃ k)
  | reflC _ ih => exact .reflC (ih k)
  | jelim _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ ih₄ => exact .jelim (ih₀ k) (ih₁ k) (ih₂ k) (ih₃ k) (ih₄ k)
  | ann _ _ ih₁ ih₂ => exact .ann (ih₁ k) (ih₂ k)
  | recEmpty h => exact .recEmpty h
  | recCons l _ _ ih₁ ih₂ => exact .recCons l (ih₁ k) (ih₂ (k + 1))
  | rvalEmpty => exact .rvalEmpty
  | rvalCons l _ _ ih₁ ih₂ => exact .rvalCons l (ih₁ k) (ih₂ k)
  | proj l _ ih => exact .proj l (ih k)

/-- Level equivalence is closed under level substitution. -/
theorem instL {t t' : Term} (h : LEquiv t t') (ls : List Level) :
    LEquiv (t.instL ls) (t'.instL ls) := by
  induction h with
  | bvar i => exact .bvar i
  | sort h => exact .sort (Level.inst_congr h ls)
  | const c h => exact .const c (h.map (Level.inst ls) fun h ↦ Level.inst_congr h ls)
  | pi _ _ ih₁ ih₂ => exact .pi ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | sigma _ _ ih₁ ih₂ => exact .sigma ih₁ ih₂
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | ident _ _ _ ih₁ ih₂ ih₃ => exact .ident ih₁ ih₂ ih₃
  | reflC _ ih => exact .reflC ih
  | jelim _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ ih₄ => exact .jelim ih₀ ih₁ ih₂ ih₃ ih₄
  | ann _ _ ih₁ ih₂ => exact .ann ih₁ ih₂
  | recEmpty h => exact .recEmpty (Level.inst_congr h ls)
  | recCons l _ _ ih₁ ih₂ => exact .recCons l ih₁ ih₂
  | rvalEmpty => exact .rvalEmpty
  | rvalCons l _ _ ih₁ ih₂ => exact .rvalCons l ih₁ ih₂
  | proj l _ ih => exact .proj l ih

/-- Level equivalence is a congruence in the substituted levels. -/
theorem instL_congr_subst {ls ls' : List Level} (h : Pointwise (· ≈ ·) ls ls') :
    ∀ t : Term, LEquiv (t.instL ls) (t.instL ls')
  | .bvar i => .bvar i
  | .sort ℓ => .sort (Level.inst_congr_subst h.1 h.2 ℓ)
  | .const c us => .const c ⟨by simp, fun i hi ↦ by
      simp only [List.getElem_map]; exact Level.inst_congr_subst h.1 h.2 _⟩
  | .pi A B => .pi (instL_congr_subst h A) (instL_congr_subst h B)
  | .lam A b => .lam (instL_congr_subst h A) (instL_congr_subst h b)
  | .app f a => .app (instL_congr_subst h f) (instL_congr_subst h a)
  | .sigma A B => .sigma (instL_congr_subst h A) (instL_congr_subst h B)
  | .pair a b => .pair (instL_congr_subst h a) (instL_congr_subst h b)
  | .fst p => .fst (instL_congr_subst h p)
  | .snd p => .snd (instL_congr_subst h p)
  | .ident A a b =>
    .ident (instL_congr_subst h A) (instL_congr_subst h a) (instL_congr_subst h b)
  | .refl a => .reflC (instL_congr_subst h a)
  | .jelim a C d b p => .jelim (instL_congr_subst h a) (instL_congr_subst h C)
      (instL_congr_subst h d) (instL_congr_subst h b) (instL_congr_subst h p)
  | .ann a A => .ann (instL_congr_subst h a) (instL_congr_subst h A)
  | .recEmpty w => .recEmpty (Level.inst_congr_subst h.1 h.2 w)
  | .recCons l A R => .recCons l (instL_congr_subst h A) (instL_congr_subst h R)
  | .rvalEmpty => .rvalEmpty
  | .rvalCons l a r => .rvalCons l (instL_congr_subst h a) (instL_congr_subst h r)
  | .proj r l => .proj l (instL_congr_subst h r)

/-- Level equivalence is a congruence for level substitution in both arguments. -/
theorem instL_congr {t t' : Term} (h : LEquiv t t') {ls ls' : List Level}
    (hls : Pointwise (· ≈ ·) ls ls') : LEquiv (t.instL ls) (t'.instL ls') :=
  (h.instL ls).trans (instL_congr_subst hls t')

/-- A term equivalent to a constant application is one, with equivalent levels and arguments. -/
theorem mkApp_const_inv {c : Name} {ls : List Level} : ∀ {as : List Term} {t' : Term},
    LEquiv (mkApp (Term.const c ls) as) t' →
    ∃ ls' as', t' = mkApp (Term.const c ls') as' ∧ Pointwise (· ≈ ·) ls ls' ∧
      Pointwise LEquiv as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro t' h
    rw [mkApp_nil] at h
    cases h with
    | const _ hls => exact ⟨_, [], rfl, hls, Pointwise.nil⟩
  | append_singleton as a ih =>
    intro t' h
    rw [mkApp_concat] at h
    cases h with
    | app hf ha =>
      obtain ⟨ls', as', rfl, hls, has⟩ := ih hf
      exact ⟨ls', as' ++ [_], (mkApp_concat ..).symm, hls, has.append_singleton ha⟩

end LEquiv

/-- Boolean decision procedure for raw-term level equivalence (`prop:mltt-levels`). -/
def lequivBool : Term → Term → Bool
  | .bvar i, .bvar j => decide (i = j)
  | .sort ℓ, .sort ℓ' => decide (ℓ ≈ ℓ')
  | .const c ls, .const c' ls' =>
    decide (c = c') && decide (Pointwise (· ≈ · : Level → Level → Prop) ls ls')
  | .pi A B, .pi A' B' => lequivBool A A' && lequivBool B B'
  | .lam A b, .lam A' b' => lequivBool A A' && lequivBool b b'
  | .app f a, .app f' a' => lequivBool f f' && lequivBool a a'
  | .sigma A B, .sigma A' B' => lequivBool A A' && lequivBool B B'
  | .pair a b, .pair a' b' => lequivBool a a' && lequivBool b b'
  | .fst p, .fst p' => lequivBool p p'
  | .snd p, .snd p' => lequivBool p p'
  | .ident A a b, .ident A' a' b' => lequivBool A A' && lequivBool a a' && lequivBool b b'
  | .refl a, .refl a' => lequivBool a a'
  | .jelim a C d b p, .jelim a' C' d' b' p' =>
    lequivBool a a' && lequivBool C C' && lequivBool d d' && lequivBool b b' && lequivBool p p'
  | .ann a A, .ann a' A' => lequivBool a a' && lequivBool A A'
  | .recEmpty w, .recEmpty w' => decide (w ≈ w')
  | .recCons l A R, .recCons l' A' R' =>
    decide (l = l') && lequivBool A A' && lequivBool R R'
  | .rvalEmpty, .rvalEmpty => true
  | .rvalCons l a r, .rvalCons l' a' r' =>
    decide (l = l') && lequivBool a a' && lequivBool r r'
  | .proj r l, .proj r' l' => decide (l = l') && lequivBool r r'
  | _, _ => false

theorem lequiv_of_lequivBool {t t' : Term} (h : lequivBool t t' = true) : LEquiv t t' := by
  induction t generalizing t' with
  | bvar i =>
    cases t' <;> simp only [lequivBool, decide_eq_true_eq, Bool.false_eq_true] at h
    exact h ▸ .bvar i
  | sort ℓ =>
    cases t' <;> simp only [lequivBool, decide_eq_true_eq, Bool.false_eq_true] at h
    exact .sort h
  | const c ls =>
    cases t' <;> simp only [lequivBool, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_eq_true] at h
    exact h.1 ▸ .const c h.2
  | pi A B ihA ihB =>
    cases t' <;> simp only [lequivBool, Bool.and_eq_true, Bool.false_eq_true] at h
    exact .pi (ihA h.1) (ihB h.2)
  | lam A b ihA ihb =>
    cases t' <;> simp only [lequivBool, Bool.and_eq_true, Bool.false_eq_true] at h
    exact .lam (ihA h.1) (ihb h.2)
  | app f a ihf iha =>
    cases t' <;> simp only [lequivBool, Bool.and_eq_true, Bool.false_eq_true] at h
    exact .app (ihf h.1) (iha h.2)
  | sigma A B ihA ihB =>
    cases t' <;> simp only [lequivBool, Bool.and_eq_true, Bool.false_eq_true] at h
    exact .sigma (ihA h.1) (ihB h.2)
  | pair a b iha ihb =>
    cases t' <;> simp only [lequivBool, Bool.and_eq_true, Bool.false_eq_true] at h
    exact .pair (iha h.1) (ihb h.2)
  | fst p ihp =>
    cases t' <;> simp only [lequivBool, Bool.false_eq_true] at h
    exact .fst (ihp h)
  | snd p ihp =>
    cases t' <;> simp only [lequivBool, Bool.false_eq_true] at h
    exact .snd (ihp h)
  | ident A a b ihA iha ihb =>
    cases t' <;> simp only [lequivBool, Bool.and_eq_true, Bool.false_eq_true] at h
    exact .ident (ihA h.1.1) (iha h.1.2) (ihb h.2)
  | refl a iha =>
    cases t' <;> simp only [lequivBool, Bool.false_eq_true] at h
    exact .reflC (iha h)
  | jelim a C d b p iha ihC ihd ihb ihp =>
    cases t' <;> simp only [lequivBool, Bool.and_eq_true, Bool.false_eq_true] at h
    exact .jelim (iha h.1.1.1.1) (ihC h.1.1.1.2) (ihd h.1.1.2) (ihb h.1.2) (ihp h.2)
  | ann a A iha ihA =>
    cases t' <;> simp only [lequivBool, Bool.and_eq_true, Bool.false_eq_true] at h
    exact .ann (iha h.1) (ihA h.2)
  | recEmpty w =>
    cases t' <;> simp only [lequivBool, decide_eq_true_eq, Bool.false_eq_true] at h
    exact .recEmpty h
  | recCons l A R ihA ihR =>
    cases t' <;> simp only [lequivBool, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_eq_true] at h
    exact h.1.1 ▸ .recCons l (ihA h.1.2) (ihR h.2)
  | rvalEmpty =>
    cases t' <;> simp only [lequivBool, Bool.false_eq_true] at h
    exact .rvalEmpty
  | rvalCons l a r iha ihr =>
    cases t' <;> simp only [lequivBool, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_eq_true] at h
    exact h.1.1 ▸ .rvalCons l (iha h.1.2) (ihr h.2)
  | proj r l ihr =>
    cases t' <;> simp only [lequivBool, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_eq_true] at h
    exact h.1 ▸ .proj l (ihr h.2)

theorem lequivBool_of_lequiv {t t' : Term} (h : LEquiv t t') : lequivBool t t' = true := by
  induction h with
  | bvar i => exact decide_eq_true rfl
  | sort h => exact decide_eq_true h
  | const c h =>
    unfold lequivBool
    rw [decide_eq_true rfl, Bool.true_and]
    exact decide_eq_true h
  | recEmpty h => exact decide_eq_true h
  | recCons _ _ _ ih₁ ih₂ =>
    unfold lequivBool
    rw [decide_eq_true rfl, Bool.true_and, ih₁, ih₂]; rfl
  | rvalEmpty => rfl
  | rvalCons _ _ _ ih₁ ih₂ =>
    unfold lequivBool
    rw [decide_eq_true rfl, Bool.true_and, ih₁, ih₂]; rfl
  | proj _ _ ih =>
    unfold lequivBool
    rw [decide_eq_true rfl, Bool.true_and, ih]
  | _ => simp only [lequivBool, Bool.and_eq_true, true_and, *]

theorem lequivBool_eq_true {t t' : Term} : lequivBool t t' = true ↔ LEquiv t t' :=
  ⟨lequiv_of_lequivBool, lequivBool_of_lequiv⟩

/-- Raw-term level equivalence is decidable (`prop:mltt-levels`). -/
instance LEquiv.decidable : DecidableRel LEquiv :=
  fun t t' ↦ decidable_of_iff (lequivBool t t' = true) lequivBool_eq_true

/-! ### Head formers -/

/-- The head former of a type: a universe, `Π`, `Σ`, `Id`, a record type, or an applied
constant. -/
inductive Head where
  | sort
  | pi
  | sigma
  | ident
  | recEmpty
  | recCons (l : Name)
  | const (c : Name)
  deriving DecidableEq

/-- Keeps a constant head and forgets every other, as the head of an application. -/
def Head.constOnly : Option Head → Option Head
  | some (.const c) => some (.const c)
  | _ => none

/-- The head former of a term, when it has one: an application has one when its head is a
constant. -/
def head? : Term → Option Head
  | .sort _ => some .sort
  | .pi _ _ => some .pi
  | .sigma _ _ => some .sigma
  | .ident _ _ _ => some .ident
  | .recEmpty _ => some .recEmpty
  | .recCons l _ _ => some (.recCons l)
  | .const c _ => some (.const c)
  | .app f _ => Head.constOnly (head? f)
  | _ => none

theorem Head.constOnly_eq_some {o : Option Head} {hd : Head} (h : Head.constOnly o = some hd) :
    ∃ c, hd = .const c ∧ o = some (.const c) := by
  cases o with
  | none => simp [Head.constOnly] at h
  | some hd' =>
    cases hd' with
    | const c => exact ⟨c, (Option.some.inj h).symm, rfl⟩
    | _ => simp [Head.constOnly] at h

theorem head?_mkApp_const (c : Name) (ls : List Level) (args : List Term) :
    head? (mkApp (const c ls) args) = some (.const c) := by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton as a ih => rw [mkApp_concat]; simp [head?, ih, Head.constOnly]

theorem exists_of_head?_sort {t : Term} (h : head? t = some .sort) : ∃ ℓ, t = sort ℓ := by
  cases t with
  | sort ℓ => exact ⟨ℓ, rfl⟩
  | app f a =>
    simp only [head?] at h
    obtain ⟨c, hc, -⟩ := Head.constOnly_eq_some h
    cases hc
  | _ => simp [head?] at h

theorem exists_of_head?_pi {t : Term} (h : head? t = some .pi) : ∃ A B, t = pi A B := by
  cases t with
  | pi A B => exact ⟨A, B, rfl⟩
  | app f a =>
    simp only [head?] at h
    obtain ⟨c, hc, -⟩ := Head.constOnly_eq_some h
    cases hc
  | _ => simp [head?] at h

theorem exists_of_head?_sigma {t : Term} (h : head? t = some .sigma) :
    ∃ A B, t = sigma A B := by
  cases t with
  | sigma A B => exact ⟨A, B, rfl⟩
  | app f a =>
    simp only [head?] at h
    obtain ⟨c, hc, -⟩ := Head.constOnly_eq_some h
    cases hc
  | _ => simp [head?] at h

theorem exists_of_head?_ident {t : Term} (h : head? t = some .ident) :
    ∃ A a b, t = ident A a b := by
  cases t with
  | ident A a b => exact ⟨A, a, b, rfl⟩
  | app f a =>
    simp only [head?] at h
    obtain ⟨c, hc, -⟩ := Head.constOnly_eq_some h
    cases hc
  | _ => simp [head?] at h

theorem exists_of_head?_recEmpty {t : Term} (h : head? t = some .recEmpty) :
    ∃ w, t = recEmpty w := by
  cases t with
  | recEmpty w => exact ⟨w, rfl⟩
  | app f a =>
    simp only [head?] at h
    obtain ⟨c, hc, -⟩ := Head.constOnly_eq_some h
    cases hc
  | _ => simp [head?] at h

theorem exists_of_head?_recCons {t : Term} {l : Name} (h : head? t = some (.recCons l)) :
    ∃ A R, t = recCons l A R := by
  cases t with
  | recCons l' A R =>
    simp only [head?, Option.some.injEq, Head.recCons.injEq] at h
    subst h
    exact ⟨A, R, rfl⟩
  | app f a =>
    simp only [head?] at h
    obtain ⟨c, hc, -⟩ := Head.constOnly_eq_some h
    cases hc
  | _ => simp [head?] at h

theorem exists_of_head?_const {t : Term} {c : Name} (h : head? t = some (.const c)) :
    ∃ ls args, t = mkApp (const c ls) args := by
  induction t with
  | const c' ls =>
    simp only [head?, Option.some.injEq, Head.const.injEq] at h
    subst h
    exact ⟨ls, [], rfl⟩
  | app f a ih _ =>
    simp only [head?] at h
    obtain ⟨c', hc, hf⟩ := Head.constOnly_eq_some h
    cases hc
    obtain ⟨ls, args, rfl⟩ := ih hf
    exact ⟨ls, args ++ [a], (mkApp_concat ..).symm⟩
  | _ => simp [head?] at h

/-- Level equivalence preserves the head former. -/
theorem LEquiv.head?_eq {t t' : Term} (h : LEquiv t t') : head? t = head? t' := by
  induction h with
  | app _ _ ih₁ _ => simp only [head?, ih₁]
  | _ => rfl

end Term

namespace RuleSet

open Relation

variable {S : RuleSet}

theorem parArgs_iff_pointwise {as as' : List Term} : S.ParArgs as as' ↔ Pointwise S.Par as as' :=
  Iff.rfl

/-! ### Level equivalence commutes with reduction -/

/-- The rules commute with level equivalence: a rule that fires on a term fires on every term
identical to it up to level equivalence, with equivalent reducts. `δ` and the `ι`-rule of
`def:mltt-recursor` have this property, since their right-hand sides are built from the levels
and the arguments of their left-hand sides. -/
def LevelCompat (S : RuleSet) : Prop :=
  ∀ {t t' u : Term}, S.R t u → LEquiv t t' → ∃ u', S.R t' u' ∧ LEquiv u u'

/-- Level equivalence commutes with one-step reduction. -/
theorem Red.lequiv (hL : S.LevelCompat) {a b a' : Term} (h : S.Red a b) (ha : LEquiv a a') :
    ∃ b', S.Red a' b' ∧ LEquiv b b' := by
  induction h generalizing a' with
  | beta A b a =>
    cases ha with
    | app hf ha =>
      cases hf with
      | lam hA hb => exact ⟨_, .beta _ _ _, hb.inst ha 0⟩
  | fstPair a b =>
    cases ha with
    | fst hp =>
      cases hp with
      | pair ha hb => exact ⟨_, .fstPair _ _, ha⟩
  | sndPair a b =>
    cases ha with
    | snd hp =>
      cases hp with
      | pair ha hb => exact ⟨_, .sndPair _ _, hb⟩
  | annE a A =>
    cases ha with
    | ann ha hA => exact ⟨_, .annE _ _, ha⟩
  | jRefl a C d b a' =>
    cases ha with
    | jelim ha₀ hC hd hb hp =>
      cases hp with
      | reflC ha => exact ⟨_, .jRefl _ _ _ _ _, hd⟩
  | projHit l a r =>
    cases ha with
    | proj _ hr =>
      cases hr with
      | rvalCons _ ha hr => exact ⟨_, .projHit l _ _, ha⟩
  | projMiss hne a r =>
    cases ha with
    | proj _ hr =>
      cases hr with
      | rvalCons _ ha hr => exact ⟨_, .projMiss hne _ _, .proj _ hr⟩
  | rule hR =>
    obtain ⟨u', hR', hu⟩ := hL hR ha
    exact ⟨u', .rule hR', hu⟩
  | pi₁ _ ih =>
    cases ha with
    | pi hA hB =>
      obtain ⟨_, h, h'⟩ := ih hA
      exact ⟨_, .pi₁ h, .pi h' hB⟩
  | pi₂ _ ih =>
    cases ha with
    | pi hA hB =>
      obtain ⟨_, h, h'⟩ := ih hB
      exact ⟨_, .pi₂ h, .pi hA h'⟩
  | lam₁ _ ih =>
    cases ha with
    | lam hA hb =>
      obtain ⟨_, h, h'⟩ := ih hA
      exact ⟨_, .lam₁ h, .lam h' hb⟩
  | lam₂ _ ih =>
    cases ha with
    | lam hA hb =>
      obtain ⟨_, h, h'⟩ := ih hb
      exact ⟨_, .lam₂ h, .lam hA h'⟩
  | app₁ _ ih =>
    cases ha with
    | app hf ha =>
      obtain ⟨_, h, h'⟩ := ih hf
      exact ⟨_, .app₁ h, .app h' ha⟩
  | app₂ _ ih =>
    cases ha with
    | app hf ha =>
      obtain ⟨_, h, h'⟩ := ih ha
      exact ⟨_, .app₂ h, .app hf h'⟩
  | sigma₁ _ ih =>
    cases ha with
    | sigma hA hB =>
      obtain ⟨_, h, h'⟩ := ih hA
      exact ⟨_, .sigma₁ h, .sigma h' hB⟩
  | sigma₂ _ ih =>
    cases ha with
    | sigma hA hB =>
      obtain ⟨_, h, h'⟩ := ih hB
      exact ⟨_, .sigma₂ h, .sigma hA h'⟩
  | pair₁ _ ih =>
    cases ha with
    | pair ha hb =>
      obtain ⟨_, h, h'⟩ := ih ha
      exact ⟨_, .pair₁ h, .pair h' hb⟩
  | pair₂ _ ih =>
    cases ha with
    | pair ha hb =>
      obtain ⟨_, h, h'⟩ := ih hb
      exact ⟨_, .pair₂ h, .pair ha h'⟩
  | fst₁ _ ih =>
    cases ha with
    | fst hp =>
      obtain ⟨_, h, h'⟩ := ih hp
      exact ⟨_, .fst₁ h, .fst h'⟩
  | snd₁ _ ih =>
    cases ha with
    | snd hp =>
      obtain ⟨_, h, h'⟩ := ih hp
      exact ⟨_, .snd₁ h, .snd h'⟩
  | ident₁ _ ih =>
    cases ha with
    | ident hA ha hb =>
      obtain ⟨_, h, h'⟩ := ih hA
      exact ⟨_, .ident₁ h, .ident h' ha hb⟩
  | ident₂ _ ih =>
    cases ha with
    | ident hA ha hb =>
      obtain ⟨_, h, h'⟩ := ih ha
      exact ⟨_, .ident₂ h, .ident hA h' hb⟩
  | ident₃ _ ih =>
    cases ha with
    | ident hA ha hb =>
      obtain ⟨_, h, h'⟩ := ih hb
      exact ⟨_, .ident₃ h, .ident hA ha h'⟩
  | refl₁ _ ih =>
    cases ha with
    | reflC ha =>
      obtain ⟨_, h, h'⟩ := ih ha
      exact ⟨_, .refl₁ h, .reflC h'⟩
  | jelim₀ _ ih =>
    cases ha with
    | jelim ha₀ hC hd hb hp =>
      obtain ⟨_, h, h'⟩ := ih ha₀
      exact ⟨_, .jelim₀ h, .jelim h' hC hd hb hp⟩
  | jelim₁ _ ih =>
    cases ha with
    | jelim ha₀ hC hd hb hp =>
      obtain ⟨_, h, h'⟩ := ih hC
      exact ⟨_, .jelim₁ h, .jelim ha₀ h' hd hb hp⟩
  | jelim₂ _ ih =>
    cases ha with
    | jelim ha₀ hC hd hb hp =>
      obtain ⟨_, h, h'⟩ := ih hd
      exact ⟨_, .jelim₂ h, .jelim ha₀ hC h' hb hp⟩
  | jelim₃ _ ih =>
    cases ha with
    | jelim ha₀ hC hd hb hp =>
      obtain ⟨_, h, h'⟩ := ih hb
      exact ⟨_, .jelim₃ h, .jelim ha₀ hC hd h' hp⟩
  | jelim₄ _ ih =>
    cases ha with
    | jelim ha₀ hC hd hb hp =>
      obtain ⟨_, h, h'⟩ := ih hp
      exact ⟨_, .jelim₄ h, .jelim ha₀ hC hd hb h'⟩
  | ann₁ _ ih =>
    cases ha with
    | ann ha hA =>
      obtain ⟨_, h, h'⟩ := ih ha
      exact ⟨_, .ann₁ h, .ann h' hA⟩
  | ann₂ _ ih =>
    cases ha with
    | ann ha hA =>
      obtain ⟨_, h, h'⟩ := ih hA
      exact ⟨_, .ann₂ h, .ann ha h'⟩
  | recCons₁ _ ih =>
    cases ha with
    | recCons _ hA hR =>
      obtain ⟨_, h, h'⟩ := ih hA
      exact ⟨_, .recCons₁ h, .recCons _ h' hR⟩
  | recCons₂ _ ih =>
    cases ha with
    | recCons _ hA hR =>
      obtain ⟨_, h, h'⟩ := ih hR
      exact ⟨_, .recCons₂ h, .recCons _ hA h'⟩
  | rvalCons₁ _ ih =>
    cases ha with
    | rvalCons _ ha hr =>
      obtain ⟨_, h, h'⟩ := ih ha
      exact ⟨_, .rvalCons₁ h, .rvalCons _ h' hr⟩
  | rvalCons₂ _ ih =>
    cases ha with
    | rvalCons _ ha hr =>
      obtain ⟨_, h, h'⟩ := ih hr
      exact ⟨_, .rvalCons₂ h, .rvalCons _ ha h'⟩
  | proj₁ _ ih =>
    cases ha with
    | proj _ hr =>
      obtain ⟨_, h, h'⟩ := ih hr
      exact ⟨_, .proj₁ h, .proj _ h'⟩

/-- Level equivalence commutes with many-step reduction. -/
theorem RedStar.lequiv (hL : S.LevelCompat) {a b a' : Term} (h : S.RedStar a b)
    (ha : LEquiv a a') : ∃ b', S.RedStar a' b' ∧ LEquiv b b' := by
  induction h with
  | refl => exact ⟨a', ReflTransGen.refl, ha⟩
  | tail _ hbc ih =>
    obtain ⟨b', hab', hb⟩ := ih
    obtain ⟨c', hbc', hc⟩ := Red.lequiv hL hbc hb
    exact ⟨c', hab'.tail hbc', hc⟩

/-! ### Many-step reduction: lifting, substitution, and inversion -/

theorem RedStar.liftN {t t' : Term} (h : S.RedStar t t') (n k : Nat) :
    S.RedStar (t.liftN n k) (t'.liftN n k) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih => exact ih.trans (h.toPar.liftN n k).toRedStar

/-- Reduction is closed under substitution and substitution commutes with reduction
(`lem:mltt-substitution` (3), for `→*`). -/
theorem RedStar.inst {t t' a a' : Term} (h : S.RedStar t t') (ha : S.RedStar a a') (k : Nat) :
    S.RedStar (t.inst a k) (t'.inst a' k) := by
  have h₁ : S.RedStar (t.inst a k) (t'.inst a k) := by
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ h ih => exact ih.trans (Par.inst h.toPar (Par.refl a) k).toRedStar
  have h₂ : S.RedStar (t'.inst a k) (t'.inst a' k) := by
    induction ha with
    | refl => exact ReflTransGen.refl
    | tail _ h ih => exact ih.trans (Par.inst (Par.refl t') h.toPar k).toRedStar
  exact h₁.trans h₂

theorem RedStar.bvar_inv {i : Nat} {t : Term} (h : S.RedStar (Term.bvar i) t) :
    t = Term.bvar i := by
  rw [RedStar.iff_parStar] at h
  induction h with
  | refl => rfl
  | tail _ hp ih => subst ih; exact hp.bvar_inv

theorem RedStar.sort_inv {ℓ : Level} {t : Term} (h : S.RedStar (Term.sort ℓ) t) :
    t = Term.sort ℓ := by
  rw [RedStar.iff_parStar] at h
  induction h with
  | refl => rfl
  | tail _ hp ih => subst ih; exact hp.sort_inv

/-- A reduct of `Π x:A. B` is `Π x:A'. B'` with `A →* A'` and `B →* B'` (`lem:mltt-confluence`). -/
theorem RedStar.pi_inv {A B t : Term} (h : S.RedStar (Term.pi A B) t) :
    ∃ A' B', t = Term.pi A' B' ∧ S.RedStar A A' ∧ S.RedStar B B' := by
  rw [RedStar.iff_parStar] at h
  induction h with
  | refl => exact ⟨A, B, rfl, ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _ hp ih =>
    obtain ⟨A', B', rfl, hA, hB⟩ := ih
    obtain ⟨A'', B'', rfl, hA', hB'⟩ := hp.pi_inv
    exact ⟨A'', B'', rfl, hA.trans hA'.toRedStar, hB.trans hB'.toRedStar⟩

theorem RedStar.sigma_inv {A B t : Term} (h : S.RedStar (Term.sigma A B) t) :
    ∃ A' B', t = Term.sigma A' B' ∧ S.RedStar A A' ∧ S.RedStar B B' := by
  rw [RedStar.iff_parStar] at h
  induction h with
  | refl => exact ⟨A, B, rfl, ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _ hp ih =>
    obtain ⟨A', B', rfl, hA, hB⟩ := ih
    obtain ⟨A'', B'', rfl, hA', hB'⟩ := hp.sigma_inv
    exact ⟨A'', B'', rfl, hA.trans hA'.toRedStar, hB.trans hB'.toRedStar⟩

/-- No rule has an abstraction at the head of its left-hand side: a reduct of an abstraction is
an abstraction (`def:mltt-defeq`). -/
theorem RedStar.lam_inv {A b t : Term} (h : S.RedStar (Term.lam A b) t) :
    ∃ A' b', t = Term.lam A' b' ∧ S.RedStar A A' ∧ S.RedStar b b' := by
  rw [RedStar.iff_parStar] at h
  induction h with
  | refl => exact ⟨A, b, rfl, ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _ hp ih =>
    obtain ⟨A', b', rfl, hA, hb⟩ := ih
    obtain ⟨A'', b'', rfl, hA', hb'⟩ := hp.lam_inv
    exact ⟨A'', b'', rfl, hA.trans hA'.toRedStar, hb.trans hb'.toRedStar⟩

theorem RedStar.ident_inv {A a b t : Term} (h : S.RedStar (Term.ident A a b) t) :
    ∃ A' a' b', t = Term.ident A' a' b' ∧ S.RedStar A A' ∧ S.RedStar a a' ∧ S.RedStar b b' := by
  rw [RedStar.iff_parStar] at h
  induction h with
  | refl => exact ⟨A, a, b, rfl, ReflTransGen.refl, ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _ hp ih =>
    obtain ⟨A', a', b', rfl, hA, ha, hb⟩ := ih
    obtain ⟨A'', a'', b'', rfl, hA', ha', hb'⟩ := hp.ident_inv
    exact ⟨A'', a'', b'', rfl, hA.trans hA'.toRedStar, ha.trans ha'.toRedStar,
      hb.trans hb'.toRedStar⟩

theorem RedStar.recEmpty_inv {w : Level} {t : Term} (h : S.RedStar (Term.recEmpty w) t) :
    t = Term.recEmpty w := by
  rw [RedStar.iff_parStar] at h
  induction h with
  | refl => rfl
  | tail _ hp ih => subst ih; exact hp.recEmpty_inv

theorem RedStar.recCons_inv {l : Name} {A R t : Term} (h : S.RedStar (Term.recCons l A R) t) :
    ∃ A' R', t = Term.recCons l A' R' ∧ S.RedStar A A' ∧ S.RedStar R R' := by
  rw [RedStar.iff_parStar] at h
  induction h with
  | refl => exact ⟨A, R, rfl, ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _ hp ih =>
    obtain ⟨A', R', rfl, hA, hR⟩ := ih
    obtain ⟨A'', R'', rfl, hA', hR'⟩ := hp.recCons_inv
    exact ⟨A'', R'', rfl, hA.trans hA'.toRedStar, hR.trans hR'.toRedStar⟩

theorem RedStar.rvalEmpty_inv {t : Term} (h : S.RedStar Term.rvalEmpty t) :
    t = Term.rvalEmpty := by
  rw [RedStar.iff_parStar] at h
  induction h with
  | refl => rfl
  | tail _ hp ih => subst ih; exact hp.rvalEmpty_inv

theorem RedStar.rvalCons_inv {l : Name} {a r t : Term} (h : S.RedStar (Term.rvalCons l a r) t) :
    ∃ a' r', t = Term.rvalCons l a' r' ∧ S.RedStar a a' ∧ S.RedStar r r' := by
  rw [RedStar.iff_parStar] at h
  induction h with
  | refl => exact ⟨a, r, rfl, ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _ hp ih =>
    obtain ⟨a', r', rfl, ha, hr⟩ := ih
    obtain ⟨a'', r'', rfl, ha', hr'⟩ := hp.rvalCons_inv
    exact ⟨a'', r'', rfl, ha.trans ha'.toRedStar, hr.trans hr'.toRedStar⟩

/-- A parallel reduct of a constant application on which no rule can fire, because the constant
has no rule or its arity exceeds the number of arguments, is a constant application with
parallel-reduced arguments. -/
theorem Par.spine_below {t t₂ : Term} (h : S.Par t t₂) : ∀ {c : Name} {ls : List Level}
    {as : List Term}, t = mkApp (Term.const c ls) as →
    (∀ n, S.arity c = some n → as.length < n) →
    ∃ as', t₂ = mkApp (Term.const c ls) as' ∧ S.ParArgs as as' := by
  induction h with
  | const c ls =>
    intro c' ls' as ht _
    obtain ⟨rfl, rfl, rfl⟩ := mkApp_const_inj (args := []) ht
    exact ⟨[], rfl, ParArgs.nil⟩
  | app _ ha ih =>
    intro c ls as ht hno
    obtain ⟨as₀, rfl, rfl⟩ := mkApp_const_eq_app ht.symm
    obtain ⟨as₀', rfl, has₀⟩ :=
      ih rfl (fun n hn ↦ by have := hno n hn; simp at this; omega)
    exact ⟨as₀' ++ [_], (mkApp_concat ..).symm, has₀.append_singleton ha⟩
  | beta _ _ _ _ =>
    intro c ls as ht _
    obtain ⟨as₀, -, h⟩ := mkApp_const_eq_app ht.symm
    exact absurd h.symm mkApp_const_ne_lam
  | rule hlen _ hR _ =>
    intro c' ls' as ht hno
    obtain ⟨rfl, rfl, rfl⟩ := mkApp_const_inj ht
    obtain ⟨_, _, _, heq, har'⟩ := S.shape hR
    obtain ⟨rfl, rfl, rfl⟩ := mkApp_const_inj heq
    have := hno _ har'
    omega
  | _ =>
    intro c ls as ht _
    exact absurd ht.symm (mkApp_const_ne nofun)

/-- A reduct of an applied family, a constant on which no rule fires, is the family applied to
reducts of the arguments (`lem:mltt-confluence`). -/
theorem RedStar.mkApp_const_inv {c : Name} {ls : List Level} {as : List Term} {t : Term}
    (hno : ∀ n, S.arity c = some n → as.length < n)
    (h : S.RedStar (Term.mkApp (Term.const c ls) as) t) :
    ∃ as', t = Term.mkApp (Term.const c ls) as' ∧ Pointwise S.RedStar as as' := by
  rw [RedStar.iff_parStar] at h
  induction h with
  | refl => exact ⟨as, rfl, Pointwise.refl (fun _ ↦ ReflTransGen.refl) as⟩
  | tail _ hp ih =>
    obtain ⟨as₁, rfl, has₁⟩ := ih
    obtain ⟨as₂, rfl, has₂⟩ := hp.spine_below rfl
      (fun n hn ↦ by have := hno n hn; have := has₁.length_eq; omega)
    exact ⟨as₂, rfl, has₁.trans (fun h₁ h₂ ↦ h₁.trans h₂)
      ((parArgs_iff_pointwise.mp has₂).mono fun h ↦ h.toRedStar)⟩

/-- Many-step reduction preserves a head former that is a universe, `Π`, `Σ`, `Id`, or a
constant without rules. -/
theorem RedStar.head?_eq {a a' : Term} {hd : Head} (h : S.RedStar a a') (ha : head? a = some hd)
    (hno : ∀ c, hd = .const c → S.arity c = none) : head? a' = some hd := by
  cases hd with
  | sort =>
    obtain ⟨ℓ, rfl⟩ := exists_of_head?_sort ha
    obtain rfl := RedStar.sort_inv h
    rfl
  | pi =>
    obtain ⟨A, B, rfl⟩ := exists_of_head?_pi ha
    obtain ⟨A', B', rfl, -, -⟩ := RedStar.pi_inv h
    rfl
  | sigma =>
    obtain ⟨A, B, rfl⟩ := exists_of_head?_sigma ha
    obtain ⟨A', B', rfl, -, -⟩ := RedStar.sigma_inv h
    rfl
  | ident =>
    obtain ⟨A, a, b, rfl⟩ := exists_of_head?_ident ha
    obtain ⟨A', a', b', rfl, -, -, -⟩ := RedStar.ident_inv h
    rfl
  | recEmpty =>
    obtain ⟨w, rfl⟩ := exists_of_head?_recEmpty ha
    obtain rfl := RedStar.recEmpty_inv h
    rfl
  | recCons l =>
    obtain ⟨A, R, rfl⟩ := exists_of_head?_recCons ha
    obtain ⟨A', R', rfl, -, -⟩ := RedStar.recCons_inv h
    rfl
  | const c =>
    obtain ⟨ls, args, rfl⟩ := exists_of_head?_const ha
    obtain ⟨args', rfl, -⟩ :=
      RedStar.mkApp_const_inv (fun n hn ↦ by rw [hno c rfl] at hn; cases hn) h
    exact head?_mkApp_const ..

/-! ### Definitional equality -/

/-- Definitional equality `≡` (`def:mltt-defeq`): joinability under reduction up to level
equivalence. -/
def DefEq (S : RuleSet) (a b : Term) : Prop :=
  ∃ a' b', S.RedStar a a' ∧ S.RedStar b b' ∧ LEquiv a' b'

namespace DefEq

theorem of_lequiv {a b : Term} (h : LEquiv a b) : S.DefEq a b :=
  ⟨a, b, ReflTransGen.refl, ReflTransGen.refl, h⟩

theorem refl (a : Term) : S.DefEq a a :=
  of_lequiv (LEquiv.refl a)

theorem symm {a b : Term} (h : S.DefEq a b) : S.DefEq b a := by
  obtain ⟨a', b', ha, hb, h⟩ := h
  exact ⟨b', a', hb, ha, h.symm⟩

/-- `≡` is closed under reduction. -/
theorem of_redStar {a b : Term} (h : S.RedStar a b) : S.DefEq a b :=
  ⟨b, b, h, ReflTransGen.refl, LEquiv.refl b⟩

theorem of_red {a b : Term} (h : S.Red a b) : S.DefEq a b :=
  of_redStar (ReflTransGen.single h)

/-- Rule `Sort-≡`: universes at equivalent levels are definitionally equal. -/
theorem sort {ℓ ℓ' : Level} (h : ℓ ≈ ℓ') : S.DefEq (Term.sort ℓ) (Term.sort ℓ') :=
  of_lequiv (.sort h)

theorem const (c : Name) {ls ls' : List Level} (h : Pointwise (· ≈ ·) ls ls') :
    S.DefEq (Term.const c ls) (Term.const c ls') :=
  of_lequiv (.const c h)

/-- Transitivity, by confluence (`lem:mltt-confluence`). -/
theorem trans (hS : S.Stable) (hL : S.LevelCompat) {a b c : Term} (h₁ : S.DefEq a b)
    (h₂ : S.DefEq b c) : S.DefEq a c := by
  obtain ⟨a', b', haa', hbb', hab⟩ := h₁
  obtain ⟨b'', c', hbb'', hcc', hbc⟩ := h₂
  obtain ⟨d, hb'd, hb''d⟩ := confluent hS hbb' hbb''
  obtain ⟨d₁, ha'd₁, hd₁⟩ := RedStar.lequiv hL hb'd hab.symm
  obtain ⟨d₂, hc'd₂, hd₂⟩ := RedStar.lequiv hL hb''d hbc
  exact ⟨d₁, d₂, haa'.trans ha'd₁, hcc'.trans hc'd₂, hd₁.symm.trans hd₂⟩

/-- `≡` is an equivalence relation (`lem:mltt-confluence`). -/
theorem equivalence (hS : S.Stable) (hL : S.LevelCompat) : Equivalence S.DefEq :=
  ⟨refl, symm, trans hS hL⟩

/-! #### Closure under the term formers -/

theorem pi {A A' B B' : Term} (h₁ : S.DefEq A A') (h₂ : S.DefEq B B') :
    S.DefEq (Term.pi A B) (Term.pi A' B') := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hA⟩ := h₁
  obtain ⟨B₁, B₂, hB₁, hB₂, hB⟩ := h₂
  exact ⟨_, _, RedStar.pi hA₁ hB₁, RedStar.pi hA₂ hB₂, .pi hA hB⟩

theorem lam {A A' b b' : Term} (h₁ : S.DefEq A A') (h₂ : S.DefEq b b') :
    S.DefEq (Term.lam A b) (Term.lam A' b') := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hA⟩ := h₁
  obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := h₂
  exact ⟨_, _, RedStar.lam hA₁ hb₁, RedStar.lam hA₂ hb₂, .lam hA hb⟩

theorem app {f f' a a' : Term} (h₁ : S.DefEq f f') (h₂ : S.DefEq a a') :
    S.DefEq (Term.app f a) (Term.app f' a') := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hf⟩ := h₁
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := h₂
  exact ⟨_, _, RedStar.app hf₁ ha₁, RedStar.app hf₂ ha₂, .app hf ha⟩

theorem sigma {A A' B B' : Term} (h₁ : S.DefEq A A') (h₂ : S.DefEq B B') :
    S.DefEq (Term.sigma A B) (Term.sigma A' B') := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hA⟩ := h₁
  obtain ⟨B₁, B₂, hB₁, hB₂, hB⟩ := h₂
  exact ⟨_, _, RedStar.sigma hA₁ hB₁, RedStar.sigma hA₂ hB₂, .sigma hA hB⟩

theorem pair {a a' b b' : Term} (h₁ : S.DefEq a a') (h₂ : S.DefEq b b') :
    S.DefEq (Term.pair a b) (Term.pair a' b') := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := h₁
  obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := h₂
  exact ⟨_, _, RedStar.pair ha₁ hb₁, RedStar.pair ha₂ hb₂, .pair ha hb⟩

theorem fst {p p' : Term} (h : S.DefEq p p') : S.DefEq (Term.fst p) (Term.fst p') := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hp⟩ := h
  exact ⟨_, _, RedStar.fst hp₁, RedStar.fst hp₂, .fst hp⟩

theorem snd {p p' : Term} (h : S.DefEq p p') : S.DefEq (Term.snd p) (Term.snd p') := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hp⟩ := h
  exact ⟨_, _, RedStar.snd hp₁, RedStar.snd hp₂, .snd hp⟩

theorem ident {A A' a a' b b' : Term} (h₁ : S.DefEq A A') (h₂ : S.DefEq a a')
    (h₃ : S.DefEq b b') : S.DefEq (Term.ident A a b) (Term.ident A' a' b') := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hA⟩ := h₁
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := h₂
  obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := h₃
  exact ⟨_, _, RedStar.ident hA₁ ha₁ hb₁, RedStar.ident hA₂ ha₂ hb₂, .ident hA ha hb⟩

theorem reflC {a a' : Term} (h : S.DefEq a a') : S.DefEq (Term.refl a) (Term.refl a') := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := h
  exact ⟨_, _, RedStar.refl' ha₁, RedStar.refl' ha₂, .reflC ha⟩

theorem jelim {a a' C C' d d' b b' p p' : Term} (h₀ : S.DefEq a a') (h₁ : S.DefEq C C')
    (h₂ : S.DefEq d d') (h₃ : S.DefEq b b') (h₄ : S.DefEq p p') :
    S.DefEq (Term.jelim a C d b p) (Term.jelim a' C' d' b' p') := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := h₀
  obtain ⟨C₁, C₂, hC₁, hC₂, hC⟩ := h₁
  obtain ⟨d₁, d₂, hd₁, hd₂, hd⟩ := h₂
  obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := h₃
  obtain ⟨p₁, p₂, hp₁, hp₂, hp⟩ := h₄
  exact ⟨_, _, RedStar.jelim ha₁ hC₁ hd₁ hb₁ hp₁, RedStar.jelim ha₂ hC₂ hd₂ hb₂ hp₂,
    .jelim ha hC hd hb hp⟩

theorem ann {a a' A A' : Term} (h₁ : S.DefEq a a') (h₂ : S.DefEq A A') :
    S.DefEq (Term.ann a A) (Term.ann a' A') := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := h₁
  obtain ⟨A₁, A₂, hA₁, hA₂, hA⟩ := h₂
  exact ⟨_, _, RedStar.ann ha₁ hA₁, RedStar.ann ha₂ hA₂, .ann ha hA⟩

theorem recEmpty {w w' : Level} (h : w ≈ w') :
    S.DefEq (Term.recEmpty w) (Term.recEmpty w') :=
  of_lequiv (.recEmpty h)

theorem recCons (l : Name) {A A' R R' : Term} (h₁ : S.DefEq A A') (h₂ : S.DefEq R R') :
    S.DefEq (Term.recCons l A R) (Term.recCons l A' R') := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hA⟩ := h₁
  obtain ⟨R₁, R₂, hR₁, hR₂, hR⟩ := h₂
  exact ⟨_, _, RedStar.recCons hA₁ hR₁, RedStar.recCons hA₂ hR₂, .recCons l hA hR⟩

theorem rvalCons (l : Name) {a a' r r' : Term} (h₁ : S.DefEq a a') (h₂ : S.DefEq r r') :
    S.DefEq (Term.rvalCons l a r) (Term.rvalCons l a' r') := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := h₁
  obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := h₂
  exact ⟨_, _, RedStar.rvalCons ha₁ hr₁, RedStar.rvalCons ha₂ hr₂, .rvalCons l ha hr⟩

theorem proj {r r' : Term} (l : Name) (h : S.DefEq r r') :
    S.DefEq (Term.proj r l) (Term.proj r' l) := by
  obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := h
  exact ⟨_, _, RedStar.proj hr₁, RedStar.proj hr₂, .proj l hr⟩

/-- Closure under application spines. -/
theorem mkApp {f f' : Term} (hf : S.DefEq f f') : ∀ {as as' : List Term},
    Pointwise S.DefEq as as' → S.DefEq (Term.mkApp f as) (Term.mkApp f' as') := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro as' h
    obtain ⟨hlen, -⟩ := h
    obtain rfl : as' = [] := List.eq_nil_of_length_eq_zero hlen.symm
    exact hf
  | append_singleton as a ih =>
    intro as' h
    obtain ⟨as', a', rfl, has, ha⟩ := h.of_append_singleton
    rw [mkApp_concat, mkApp_concat]
    exact DefEq.app (ih has) ha

/-! #### Lifting and substitution -/

theorem liftN {t t' : Term} (h : S.DefEq t t') (n k : Nat) :
    S.DefEq (t.liftN n k) (t'.liftN n k) := by
  obtain ⟨t₁, t₂, h₁, h₂, h⟩ := h
  exact ⟨_, _, RedStar.liftN h₁ n k, RedStar.liftN h₂ n k, h.liftN n k⟩

/-- Closure under substitution (`lem:mltt-substitution` (3)): `a ≡ a'` gives
`b[a/x] ≡ b[a'/x]`, and `b ≡ b'` gives `b[a/x] ≡ b'[a/x]`. -/
theorem inst {t t' a a' : Term} (h : S.DefEq t t') (ha : S.DefEq a a') (k : Nat) :
    S.DefEq (t.inst a k) (t'.inst a' k) := by
  obtain ⟨t₁, t₂, h₁, h₂, h⟩ := h
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := ha
  exact ⟨_, _, RedStar.inst h₁ ha₁ k, RedStar.inst h₂ ha₂ k, h.inst ha k⟩

/-! #### Injectivity and separation (`lem:mltt-confluence`) -/

/-- `Π x:A. B ≡ Π x:A'. B'` implies `A ≡ A'` and `B ≡ B'`. -/
theorem pi_inj {A A' B B' : Term} (h : S.DefEq (Term.pi A B) (Term.pi A' B')) :
    S.DefEq A A' ∧ S.DefEq B B' := by
  obtain ⟨t, t', h₁, h₂, ht⟩ := h
  obtain ⟨A₁, B₁, rfl, hA₁, hB₁⟩ := RedStar.pi_inv h₁
  obtain ⟨A₂, B₂, rfl, hA₂, hB₂⟩ := RedStar.pi_inv h₂
  cases ht with
  | pi hA hB => exact ⟨⟨_, _, hA₁, hA₂, hA⟩, ⟨_, _, hB₁, hB₂, hB⟩⟩

theorem sigma_inj {A A' B B' : Term} (h : S.DefEq (Term.sigma A B) (Term.sigma A' B')) :
    S.DefEq A A' ∧ S.DefEq B B' := by
  obtain ⟨t, t', h₁, h₂, ht⟩ := h
  obtain ⟨A₁, B₁, rfl, hA₁, hB₁⟩ := RedStar.sigma_inv h₁
  obtain ⟨A₂, B₂, rfl, hA₂, hB₂⟩ := RedStar.sigma_inv h₂
  cases ht with
  | sigma hA hB => exact ⟨⟨_, _, hA₁, hA₂, hA⟩, ⟨_, _, hB₁, hB₂, hB⟩⟩

theorem ident_inj {A A' a a' b b' : Term}
    (h : S.DefEq (Term.ident A a b) (Term.ident A' a' b')) :
    S.DefEq A A' ∧ S.DefEq a a' ∧ S.DefEq b b' := by
  obtain ⟨t, t', h₁, h₂, ht⟩ := h
  obtain ⟨A₁, a₁, b₁, rfl, hA₁, ha₁, hb₁⟩ := RedStar.ident_inv h₁
  obtain ⟨A₂, a₂, b₂, rfl, hA₂, ha₂, hb₂⟩ := RedStar.ident_inv h₂
  cases ht with
  | ident hA ha hb =>
    exact ⟨⟨_, _, hA₁, hA₂, hA⟩, ⟨_, _, ha₁, ha₂, ha⟩, ⟨_, _, hb₁, hb₂, hb⟩⟩

/-- Two abstractions are definitionally equal only if their domains and their bodies are
(`def:mltt-defeq`, `lem:mltt-confluence`). -/
theorem lam_inj {A A' b b' : Term} (h : S.DefEq (Term.lam A b) (Term.lam A' b')) :
    S.DefEq A A' ∧ S.DefEq b b' := by
  obtain ⟨t, t', h₁, h₂, ht⟩ := h
  obtain ⟨A₁, b₁, rfl, hA₁, hb₁⟩ := RedStar.lam_inv h₁
  obtain ⟨A₂, b₂, rfl, hA₂, hb₂⟩ := RedStar.lam_inv h₂
  cases ht with
  | lam hA hb => exact ⟨⟨_, _, hA₁, hA₂, hA⟩, ⟨_, _, hb₁, hb₂, hb⟩⟩

/-- Injectivity of applied families: two applications of constants without rules are
definitionally equal only if the constants agree, their levels are equivalent, and their
arguments are definitionally equal. -/
theorem mkApp_const_inj {c c' : Name} {ls ls' : List Level} {as as' : List Term}
    (hc : S.arity c = none) (hc' : S.arity c' = none)
    (h : S.DefEq (Term.mkApp (Term.const c ls) as) (Term.mkApp (Term.const c' ls') as')) :
    c = c' ∧ Pointwise (· ≈ ·) ls ls' ∧ Pointwise S.DefEq as as' := by
  obtain ⟨t, t', h₁, h₂, ht⟩ := h
  obtain ⟨as₁, rfl, has₁⟩ :=
    RedStar.mkApp_const_inv (fun n hn ↦ by rw [hc] at hn; cases hn) h₁
  obtain ⟨as₂, rfl, has₂⟩ :=
    RedStar.mkApp_const_inv (fun n hn ↦ by rw [hc'] at hn; cases hn) h₂
  obtain ⟨ls₂, as₂', heq, hls, has⟩ := LEquiv.mkApp_const_inv ht
  obtain ⟨rfl, rfl, rfl⟩ := Term.mkApp_const_inj heq
  refine ⟨rfl, hls, ?_⟩
  obtain ⟨hlen₁, has₁⟩ := has₁
  obtain ⟨hlen₂, has₂⟩ := has₂
  obtain ⟨hlen, has⟩ := has
  refine ⟨by omega, fun i hi ↦ ?_⟩
  exact ⟨_, _, has₁ i hi, has₂ i (by omega), has i (by omega)⟩

/-- Two universes are definitionally equal only at equivalent levels. -/
theorem sort_inj {ℓ ℓ' : Level} (h : S.DefEq (Term.sort ℓ) (Term.sort ℓ')) : ℓ ≈ ℓ' := by
  obtain ⟨t, t', h₁, h₂, ht⟩ := h
  obtain rfl := RedStar.sort_inv h₁
  obtain rfl := RedStar.sort_inv h₂
  cases ht with
  | sort h => exact h

/-- Two empty record types are definitionally equal only at equivalent levels. -/
theorem recEmpty_inj {w w' : Level} (h : S.DefEq (Term.recEmpty w) (Term.recEmpty w')) :
    w ≈ w' := by
  obtain ⟨t, t', h₁, h₂, ht⟩ := h
  obtain rfl := RedStar.recEmpty_inv h₁
  obtain rfl := RedStar.recEmpty_inv h₂
  cases ht with
  | recEmpty h => exact h

/-- Two record cons types are definitionally equal only if their labels agree and their field
types and tails are definitionally equal. -/
theorem recCons_inj {l l' : Name} {A A' R R' : Term}
    (h : S.DefEq (Term.recCons l A R) (Term.recCons l' A' R')) :
    l = l' ∧ S.DefEq A A' ∧ S.DefEq R R' := by
  obtain ⟨t, t', h₁, h₂, ht⟩ := h
  obtain ⟨A₁, R₁, rfl, hA₁, hR₁⟩ := RedStar.recCons_inv h₁
  obtain ⟨A₂, R₂, rfl, hA₂, hR₂⟩ := RedStar.recCons_inv h₂
  cases ht with
  | recCons _ hA hR => exact ⟨rfl, ⟨_, _, hA₁, hA₂, hA⟩, ⟨_, _, hR₁, hR₂, hR⟩⟩

/-- Separation: definitionally equal terms with head formers have the same head former, for
heads that are universes, `Π`, `Σ`, `Id`, or constants without rules. -/
theorem head_eq {a b : Term} {hd hd' : Head} (h : S.DefEq a b) (ha : head? a = some hd)
    (hb : head? b = some hd') (hno : ∀ c, hd = .const c → S.arity c = none)
    (hno' : ∀ c, hd' = .const c → S.arity c = none) : hd = hd' := by
  obtain ⟨a', b', h₁, h₂, hab⟩ := h
  have ha' := RedStar.head?_eq h₁ ha hno
  have hb' := RedStar.head?_eq h₂ hb hno'
  rw [hab.head?_eq, hb'] at ha'
  exact (Option.some.inj ha').symm

/-- Two types with different head formers are not definitionally equal. -/
theorem ne_of_head_ne {a b : Term} {hd hd' : Head} (ha : head? a = some hd)
    (hb : head? b = some hd') (hne : hd ≠ hd') (hno : ∀ c, hd = .const c → S.arity c = none)
    (hno' : ∀ c, hd' = .const c → S.arity c = none) : ¬ S.DefEq a b :=
  fun h ↦ hne (head_eq h ha hb hno hno')

/-- Two record types built by `mkRecTy` are definitionally equal only if their levels are
equivalent and they have identical labels in the same order with definitionally equal field
types. -/
theorem mkRecTy_inj {w w' : Level} : ∀ {fs fs' : List (Name × Term)},
    S.DefEq (Term.mkRecTy w fs) (Term.mkRecTy w' fs') →
      w ≈ w' ∧ fs.length = fs'.length ∧ fs.map Prod.fst = fs'.map Prod.fst ∧
        ∀ (i : Nat) (l : Name) (A A' : Term),
          fs[i]? = some (l, A) → fs'[i]? = some (l, A') → S.DefEq A A'
  | [], [], h => ⟨recEmpty_inj h, rfl, rfl, fun _ _ _ _ h₁ _ ↦ by simp at h₁⟩
  | [], (_, _) :: _, h =>
    absurd h (ne_of_head_ne rfl rfl nofun nofun nofun)
  | (_, _) :: _, [], h =>
    absurd h (ne_of_head_ne rfl rfl nofun nofun nofun)
  | (_, _) :: fs₁, (_, _) :: fs₂, h => by
    obtain ⟨rfl, hA, hR⟩ := recCons_inj h
    obtain ⟨hw, hlen, hlab, hfields⟩ := mkRecTy_inj hR
    refine ⟨hw, congrArg Nat.succ hlen, by simp [hlab], fun i l A A' h₁ h₂ ↦ ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := h₁
      obtain ⟨-, rfl⟩ := h₂
      exact hA
    | succ i =>
      exact hfields i l A A' h₁ h₂

/-- `instList` respects definitional equality. -/
theorem instList {t t' : Term} (ht : S.DefEq t t') :
    ∀ {es es' : List Term}, Pointwise S.DefEq es es' →
      S.DefEq (t.instList es) (t'.instList es')
  | [], [], _ => ht
  | _ :: _, [], h => absurd h.1 (by simp)
  | [], _ :: _, h => absurd h.1 (by simp)
  | e :: es, e' :: es', h => by
    have hlen : es.length = es'.length := Nat.succ.inj h.1
    have he : S.DefEq e e' := h.2 0 (Nat.zero_lt_succ _)
    have hes : Pointwise S.DefEq es es' :=
      ⟨hlen, fun i hi ↦ h.2 (i + 1) (Nat.succ_lt_succ hi)⟩
    simp only [Term.instList, hlen]
    exact instList (DefEq.inst ht he _) hes

/-- `recFieldType?` respects definitional equality of both the target record and the record type. -/
theorem recFieldTypeAux {r r' : Term} (hr : S.DefEq r r') (l : Name) :
    ∀ {R R' : Term} {w w' : Level} {es es' : List Term} {A A' : Term},
      R.IsRecTy w → R'.IsRecTy w' → S.DefEq R R' → Pointwise S.DefEq es es' →
      Term.recFieldTypeAux r l es R = some A → Term.recFieldTypeAux r' l es' R' = some A' →
      S.DefEq A A'
  | _, _, _, _, _, _, _, _, .empty _, .empty _, _, _, h₁, _ => by simp [Term.recFieldTypeAux] at h₁
  | _, _, _, _, _, _, _, _, .empty _, .cons _ _ _ _ _, hR, _, _, _ =>
    absurd hR (ne_of_head_ne rfl rfl nofun nofun nofun)
  | _, _, _, _, _, _, _, _, .cons _ _ _ _ _, .empty _, hR, _, _, _ =>
    absurd hR (ne_of_head_ne rfl rfl nofun nofun nofun)
  | _, _, _, _, es, es', A, A', .cons k₁ B₁ R₁ hR₁ _, .cons k₂ B₂ R₂ hR₂ _, hR, hes, h₁, h₂ => by
    obtain ⟨rfl, hB, hRest⟩ := recCons_inj hR
    simp only [Term.recFieldTypeAux] at h₁ h₂
    split_ifs at h₁ h₂ with heq
    · obtain rfl := Option.some.inj h₁
      obtain rfl := Option.some.inj h₂
      exact instList hB hes
    · have happ : Pointwise S.DefEq (es ++ [Term.proj r k₁]) (es' ++ [Term.proj r' k₁]) := by
        refine ⟨by simp [hes.1], fun i hi ↦ ?_⟩
        by_cases hlt : i < es.length
        · have hlt' : i < es'.length := hes.1 ▸ hlt
          simp only [List.getElem_append_left hlt, List.getElem_append_left hlt']
          exact hes.2 i hlt
        · have heq' : i = es.length := by simp at hi; omega
          have heq'' : i = es'.length := hes.1 ▸ heq'
          subst heq'
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
          have hle : es'.length ≤ es.length := Nat.le_of_eq hes.1.symm
          have hsub : es.length - es'.length = 0 := by omega
          simp only [List.getElem_append_right hle, hsub, List.getElem_cons_zero]
          exact DefEq.proj k₁ hr
      exact recFieldTypeAux hr l hR₁ hR₂ hRest happ h₁ h₂

/-- `recFieldType?` respects definitional equality. -/
theorem recFieldType? {r r' R R' A A' : Term} {w w' : Level} {l : Name}
    (hr : S.DefEq r r') (hR₁ : R.IsRecTy w) (hR₂ : R'.IsRecTy w') (hR : S.DefEq R R')
    (h₁ : Term.recFieldType? r l R = some A) (h₂ : Term.recFieldType? r' l R' = some A') :
    S.DefEq A A' :=
  recFieldTypeAux hr l hR₁ hR₂ hR ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩ h₁ h₂

/-- A record type has a record head former (`recEmpty` or `recCons`). -/
theorem head?_isRecTy {R : Term} {w : Level} (h : R.IsRecTy w) :
    ∃ hd, head? R = some hd ∧ (hd = .recEmpty ∨ ∃ l, hd = .recCons l) := by
  cases h with
  | empty _ => exact ⟨.recEmpty, rfl, Or.inl rfl⟩
  | cons l _ _ _ _ => exact ⟨.recCons l, rfl, Or.inr ⟨l, rfl⟩⟩

/-- A record type is not definitionally equal to a term with a non-record head former without
rules. -/
theorem isRecTy_ne_former {R T : Term} {w : Level} {hd : Head} (hR : R.IsRecTy w)
    (hT : head? T = some hd) (h1 : hd ≠ .recEmpty) (h2 : ∀ l, hd ≠ .recCons l)
    (hno : ∀ c, hd = .const c → S.arity c = none) : ¬ S.DefEq R T := by
  obtain ⟨hd₀, hhd₀, rfl | ⟨l, rfl⟩⟩ := head?_isRecTy hR
  · exact ne_of_head_ne hhd₀ hT h1.symm nofun hno
  · exact ne_of_head_ne hhd₀ hT (h2 l).symm nofun hno

end DefEq

end RuleSet

end Eigenius
