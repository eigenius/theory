module

public import EigeniusTheory.TypeTheory.Typing

/-!
# Weakening and substitution

Chapter 2, Section 2.1 (`lem:mltt-substitution` (1) and (2)).

Weakening inserts a type at any depth of the context, and substitution instantiates the variable
at any depth by a term of its type. Both are proved by one induction over derivations for the
three judgment forms, with the lifting and instantiation lemmas on terms. With de Bruijn indices
the entries of the context above the insertion or instantiation point are lifted or instantiated
as well; the relations `Ctx.InsertAt` and `Ctx.SubstAt` describe the two context changes, and
`Ctx.Lookup.weaken` and `Ctx.Lookup.subst` are the corresponding facts about variables. Both
lemmas assume that the types declared in the environment are closed (`Env.ClosedTypes`), as
they are in a well-formed environment, where a declared type is checked in the empty context.
-/

@[expose] public section

namespace Eigenius

open Term

namespace Term

/-- Instantiating below the range of a lift by `n + 1` lowers the lift to `n`. -/
theorem inst_liftN_of_le {e a : Term} {n k : Nat} (h : k ≤ n) :
    (liftN (n + 1) e).inst a k = liftN n e := by
  rw [← liftN'_liftN' (e := e) (n1 := n) (n2 := 1) (k1 := 0) (k2 := k) (Nat.zero_le _)
    (by simpa using h), inst_liftN]

end Term

namespace Ctx

/-- `InsertAt B Γ₁ k Γ Γ'`: `Γ'` is `Γ` with `B` inserted at depth `k`; `Γ₁` is the part of `Γ`
below the insertion point, and the `k` entries above it are lifted over `B`. This is the
context `Γ, y:B, Γ'` of `lem:mltt-substitution` (1). -/
inductive InsertAt (B : Term) (Γ₁ : Ctx) : Nat → Ctx → Ctx → Prop
  | zero : InsertAt B Γ₁ 0 Γ₁ (B :: Γ₁)
  | succ {k : Nat} {Γ Γ' : Ctx} {A : Term} :
      InsertAt B Γ₁ k Γ Γ' → InsertAt B Γ₁ (k + 1) (A :: Γ) (A.liftN 1 k :: Γ')

/-- `SubstAt a A Γ₁ k Γ Γ'`: `Γ` is `Γ₁` extended by `A` and then by `k` entries, and `Γ'` is
`Γ` with the entry `A` removed and the `k` entries above it instantiated by `a`. This is the
context `Γ, Γ'[a/x]` of `lem:mltt-substitution` (2). -/
inductive SubstAt (a A : Term) (Γ₁ : Ctx) : Nat → Ctx → Ctx → Prop
  | zero : SubstAt a A Γ₁ 0 (A :: Γ₁) Γ₁
  | succ {k : Nat} {Γ Γ' : Ctx} {C : Term} :
      SubstAt a A Γ₁ k Γ Γ' → SubstAt a A Γ₁ (k + 1) (C :: Γ) (C.inst a k :: Γ')

theorem SubstAt.exists_append {a A : Term} {Γ₁ : Ctx} : ∀ {k : Nat} {Γ Γ' : Ctx},
    SubstAt a A Γ₁ k Γ Γ' → ∃ Γ₂ : Ctx, Γ' = Γ₂ ++ Γ₁ ∧ Γ₂.length = k := by
  intro k Γ Γ' h
  induction h with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ _ ih =>
    obtain ⟨Γ₂, rfl, rfl⟩ := ih
    exact ⟨_ :: Γ₂, rfl, rfl⟩

/-- Lookup after inserting an entry at depth `k`. -/
theorem Lookup.weaken {B : Term} {Γ₁ : Ctx} : ∀ {k : Nat} {Γ Γ' : Ctx},
    InsertAt B Γ₁ k Γ Γ' → ∀ {i : Nat} {A : Term}, Lookup Γ i A →
    Lookup Γ' (liftVar 1 i k) (A.liftN 1 k) := by
  intro k Γ Γ' hW
  induction hW with
  | zero =>
    intro i A h
    rw [liftVar_base']
    exact .succ h
  | succ _ ih =>
    intro i A h
    cases h with
    | zero =>
      rw [liftVar_zero, ← lift_liftN']
      exact .zero
    | succ h =>
      rw [liftVar_succ, ← lift_liftN']
      exact .succ (ih h)

/-- Lookup after instantiating the entry at depth `k` by `a`: below it, unchanged; at it, the
instantiated entry; above it, shifted down by one. -/
theorem Lookup.subst {a A : Term} {Γ₁ : Ctx} : ∀ {k : Nat} {Γ Γ' : Ctx},
    SubstAt a A Γ₁ k Γ Γ' → ∀ {i : Nat} {T : Term}, Lookup Γ i T →
    (i < k ∧ Lookup Γ' i (T.inst a k)) ∨ (i = k ∧ T = A.liftN (k + 1)) ∨
    (∃ i', i = i' + 1 ∧ k ≤ i' ∧ Lookup Γ' i' (T.inst a k)) := by
  intro k Γ Γ' hW
  induction hW with
  | zero =>
    intro i T h
    cases h with
    | zero => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | succ h => exact Or.inr (Or.inr ⟨_, rfl, Nat.zero_le _, by rwa [inst_lift]⟩)
  | succ _ ih =>
    intro i T h
    cases h with
    | zero =>
      refine Or.inl ⟨Nat.succ_pos _, ?_⟩
      rw [← lift_instN_lo]
      exact .zero
    | succ h =>
      rcases ih h with ⟨hlt, hL⟩ | ⟨rfl, rfl⟩ | ⟨i', rfl, hle, hL⟩
      · refine Or.inl ⟨Nat.succ_lt_succ hlt, ?_⟩
        rw [← lift_instN_lo]
        exact .succ hL
      · exact Or.inr (Or.inl ⟨rfl, (liftN_succ ..).symm⟩)
      · refine Or.inr (Or.inr ⟨i' + 1, rfl, Nat.succ_le_succ hle, ?_⟩)
        rw [← lift_instN_lo]
        exact .succ hL

end Ctx

/-- The judgment `j` after weakening its context to `Γ'` at depth `k`. -/
def Judgment.weakenTo (k : Nat) (Γ' : Ctx) : Judgment → Judgment
  | .ctx _ => .ctx Γ'
  | .typ _ a A => .typ Γ' (a.liftN 1 k) (A.liftN 1 k)
  | .sub _ A A' => .sub Γ' (A.liftN 1 k) (A'.liftN 1 k)

/-- The judgment `j` after substituting `a` at depth `k`, in the context `Γ'`. -/
def Judgment.substTo (a : Term) (k : Nat) (Γ' : Ctx) : Judgment → Judgment
  | .ctx _ => .ctx Γ'
  | .typ _ b B => .typ Γ' (b.inst a k) (B.inst a k)
  | .sub _ A A' => .sub Γ' (A.inst a k) (A'.inst a k)

variable {E : Env} {S : RuleSet} {U : Nat}

/-! ### Weakening -/

/-- Weakening (`lem:mltt-substitution` (1)): a judgment holds in its context with a type `B` of
the part `Γ₁` below depth `k` inserted at that depth, with the indices adjusted. -/
theorem Derivable.weakenAt (hE : E.ClosedTypes) {j : Judgment} (h : Derivable E S U j) :
    ∀ {B : Term} {Γ₁ : Ctx} {ℓ : Level} {k : Nat} {Γ' : Ctx}, Ctx.InsertAt B Γ₁ k j.ctxOf Γ' →
    HasType E S U Γ₁ B (Term.sort ℓ) → Derivable E S U (j.weakenTo k Γ') := by
  induction h with
  | empty =>
    intro B Γ₁ ℓ k Γ' hW hB
    cases hW
    exact .ext hB
  | ext _ ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    cases hW with
    | zero => exact .ext hB
    | succ hW => exact .ext (ih hW hB)
  | var _ hi ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .var (ih hW hB) (Ctx.Lookup.weaken hW hi)
  | conv _ hAB _ ih₁ ih₂ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .conv (ih₁ hW hB) (RuleSet.DefEq.liftN hAB 1 k) (ih₂ hW hB)
  | sub _ _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .sub (ih₁ hW hB) (ih₂ hW hB) (ih₃ hW hB)
  | sort _ hℓ ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .sort (ih hW hB) hℓ
  | const _ hc hlen hls ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    dsimp only [Judgment.weakenTo]
    rw [(hE _ _ _ hc).instL.liftN_eq (Nat.zero_le _)]
    exact .const (ih hW hB) hc hlen hls
  | piF _ _ ih₁ ih₂ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .piF (ih₁ hW hB) (ih₂ (.succ hW) hB)
  | piI _ ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .piI (ih (.succ hW) hB)
  | piE _ _ ih₁ ih₂ =>
    intro B Γ₁ ℓ k Γ' hW hB
    dsimp only [Judgment.weakenTo]
    rw [liftN_inst_hi]
    exact .piE (ih₁ hW hB) (ih₂ hW hB)
  | sigmaF _ _ ih₁ ih₂ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .sigmaF (ih₁ hW hB) (ih₂ (.succ hW) hB)
  | sigmaI _ _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ ℓ k Γ' hW hB
    have hb := ih₂ hW hB
    dsimp only [Judgment.weakenTo] at hb
    rw [liftN_inst_hi] at hb
    exact .sigmaI (ih₁ hW hB) hb (ih₃ (.succ hW) hB)
  | sigmaE₁ _ ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .sigmaE₁ (ih hW hB)
  | sigmaE₂ _ ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    dsimp only [Judgment.weakenTo]
    rw [liftN_inst_hi]
    exact .sigmaE₂ (ih hW hB)
  | ann _ _ ih₁ ih₂ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .ann (ih₁ hW hB) (ih₂ hW hB)
  | idF _ _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .idF (ih₁ hW hB) (ih₂ hW hB) (ih₃ hW hB)
  | idI _ ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .idI (ih hW hB)
  | idE _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro B Γ₁ ℓ k Γ' hW hB
    have hC := ih₁ hW hB
    dsimp only [Judgment.weakenTo] at hC
    simp only [Term.liftN, liftVar_zero] at hC
    rw [← lift_liftN', ← lift_liftN'] at hC
    exact .idE hC (ih₂ hW hB) (ih₃ hW hB) (ih₄ hW hB)
  | subConv hAB _ _ ih₁ ih₂ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .subConv (RuleSet.DefEq.liftN hAB 1 k) (ih₁ hW hB) (ih₂ hW hB)
  | subCum _ hmn hm hn ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .subCum (ih hW hB) hmn hm hn
  | subTrans _ _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .subTrans (ih₁ hW hB) (ih₂ hW hB) (ih₃ hW hB)
  | subPi hAA _ _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .subPi (RuleSet.DefEq.liftN hAA 1 k) (ih₁ (.succ hW) hB) (ih₂ hW hB) (ih₃ hW hB)
  | subClassEnt _ hC ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .subClassEnt (ih hW hB) hC
  | subClassSub _ hC ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .subClassSub (ih hW hB) hC
  | singI hs _ _ ih₁ ih₂ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .singI hs (ih₁ hW hB) (ih₂ hW hB)
  | subJoinI hj _ _ hT ih₁ ih₂ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .subJoinI hj (ih₁ hW hB) (ih₂ hW hB)
      (hT.imp (congrArg fun x : Term ↦ x.liftN 1 k) (congrArg fun x : Term ↦ x.liftN 1 k))
  | subJoinL hj _ _ hB' hc _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .subJoinL hj (ih₁ hW hB) (ih₂ hW hB) (hB'.liftN_mkApp_const 1 k) hc (ih₃ hW hB)
      (ih₄ hW hB)
  | subSing hs _ _ hB' hc _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .subSing hs (ih₁ hW hB) (ih₂ hW hB) (hB'.liftN_mkApp_const 1 k) hc (ih₃ hW hB)

/-- Weakening by one type at the top of the context. -/
theorem HasType.weaken₀ (hE : E.ClosedTypes) {Γ : Ctx} {a A B : Term} {ℓ : Level}
    (h : HasType E S U Γ a A) (hB : HasType E S U Γ B (Term.sort ℓ)) :
    HasType E S U (B :: Γ) a.lift A.lift :=
  h.weakenAt hE .zero hB

theorem Sub.weaken₀ (hE : E.ClosedTypes) {Γ : Ctx} {A A' B : Term} {ℓ : Level}
    (h : Sub E S U Γ A A') (hB : HasType E S U Γ B (Term.sort ℓ)) :
    Sub E S U (B :: Γ) A.lift A'.lift :=
  h.weakenAt hE .zero hB

/-- Weakening by a whole inner context: a term of `Γ₁` is a term of `Γ₂ ++ Γ₁`, lifted over
`Γ₂`, when that context is well formed. -/
theorem HasType.weakenMany (hE : E.ClosedTypes) {Γ₁ : Ctx} {a A : Term} (Γ₂ : Ctx)
    (hΓ : WfCtx E S U (Γ₂ ++ Γ₁)) (ha : HasType E S U Γ₁ a A) :
    HasType E S U (Γ₂ ++ Γ₁) (a.liftN Γ₂.length) (A.liftN Γ₂.length) := by
  induction Γ₂ with
  | nil => simpa using ha
  | cons C Γ₂ ih =>
    rw [List.cons_append] at hΓ ⊢
    have hC : ∃ ℓ, HasType E S U (Γ₂ ++ Γ₁) C (Term.sort ℓ) := by
      cases hΓ with | ext hC => exact ⟨_, hC⟩
    obtain ⟨ℓ, hC⟩ := hC
    have := (ih hΓ.tail).weakenAt hE Ctx.InsertAt.zero hC
    dsimp only [Judgment.weakenTo] at this
    rw [List.length_cons, liftN_succ, liftN_succ]
    exact this

theorem Sub.weakenMany (hE : E.ClosedTypes) {Γ₁ : Ctx} {A B : Term} (Γ₂ : Ctx)
    (hΓ : WfCtx E S U (Γ₂ ++ Γ₁)) (h : Sub E S U Γ₁ A B) :
    Sub E S U (Γ₂ ++ Γ₁) (A.liftN Γ₂.length) (B.liftN Γ₂.length) := by
  induction Γ₂ with
  | nil => simpa using h
  | cons C Γ₂ ih =>
    rw [List.cons_append] at hΓ ⊢
    have hC : ∃ ℓ, HasType E S U (Γ₂ ++ Γ₁) C (Term.sort ℓ) := by
      cases hΓ with | ext hC => exact ⟨_, hC⟩
    obtain ⟨ℓ, hC⟩ := hC
    have := (ih hΓ.tail).weakenAt hE Ctx.InsertAt.zero hC
    dsimp only [Judgment.weakenTo] at this
    rw [List.length_cons, liftN_succ, liftN_succ]
    exact this

/-! ### Substitution -/

/-- Substitution (`lem:mltt-substitution` (2)): a judgment in a context with the entry `A` at
depth `k` holds with a term `a : A` of the part below substituted for that variable, in the
context with the entry removed and the entries above it instantiated. -/
theorem Derivable.substAt (hE : E.ClosedTypes) {j : Judgment} (h : Derivable E S U j) :
    ∀ {a A : Term} {Γ₁ : Ctx} {k : Nat} {Γ' : Ctx}, Ctx.SubstAt a A Γ₁ k j.ctxOf Γ' →
    HasType E S U Γ₁ a A → Derivable E S U (j.substTo a k Γ') := by
  induction h with
  | empty =>
    intro a A Γ₁ k Γ' hW ha
    cases hW
  | ext _ ih =>
    intro a A Γ₁ k Γ' hW ha
    cases hW with
    | zero => exact ha.wfCtx
    | succ hW => exact .ext (ih hW ha)
  | var _ hi ih =>
    rename_i Γ i T hΓ
    intro a A Γ₁ k Γ' hW ha
    have hΓ' := ih hW ha
    dsimp only [Judgment.substTo] at hΓ' ⊢
    rcases Ctx.Lookup.subst hW hi with ⟨hlt, hL⟩ | ⟨hik, hT⟩ | ⟨i', rfl, hle, hL⟩
    · rw [show (Term.bvar i).inst a k = Term.bvar i from by simp [Term.inst, instVar, hlt]]
      exact .var hΓ' hL
    · subst hik hT
      rw [show (Term.bvar i).inst a i = a.liftN i from by simp [Term.inst, instVar],
        inst_liftN_of_le (Nat.le_refl _)]
      obtain ⟨Γ₂, rfl, rfl⟩ := hW.exists_append
      exact HasType.weakenMany hE Γ₂ hΓ' ha
    · have h1 : ¬ i' + 1 < k := by omega
      have h2 : i' + 1 ≠ k := by omega
      rw [show (Term.bvar (i' + 1)).inst a k = Term.bvar i' from by
        simp [Term.inst, instVar, h1, h2]]
      exact .var hΓ' hL
  | conv _ hAB _ ih₁ ih₂ =>
    intro a A Γ₁ k Γ' hW ha
    exact .conv (ih₁ hW ha) (RuleSet.DefEq.inst hAB (RuleSet.DefEq.refl a) k) (ih₂ hW ha)
  | sub _ _ _ ih₁ ih₂ ih₃ =>
    intro a A Γ₁ k Γ' hW ha
    exact .sub (ih₁ hW ha) (ih₂ hW ha) (ih₃ hW ha)
  | sort _ hℓ ih =>
    intro a A Γ₁ k Γ' hW ha
    exact .sort (ih hW ha) hℓ
  | const _ hc hlen hls ih =>
    intro a A Γ₁ k Γ' hW ha
    dsimp only [Judgment.substTo]
    rw [(hE _ _ _ hc).instL.instN_eq (Nat.zero_le _)]
    exact .const (ih hW ha) hc hlen hls
  | piF _ _ ih₁ ih₂ =>
    intro a A Γ₁ k Γ' hW ha
    exact .piF (ih₁ hW ha) (ih₂ (.succ hW) ha)
  | piI _ ih =>
    intro a A Γ₁ k Γ' hW ha
    exact .piI (ih (.succ hW) ha)
  | piE _ _ ih₁ ih₂ =>
    intro a A Γ₁ k Γ' hW ha
    dsimp only [Judgment.substTo]
    rw [inst0_inst_hi]
    exact .piE (ih₁ hW ha) (ih₂ hW ha)
  | sigmaF _ _ ih₁ ih₂ =>
    intro a A Γ₁ k Γ' hW ha
    exact .sigmaF (ih₁ hW ha) (ih₂ (.succ hW) ha)
  | sigmaI _ _ _ ih₁ ih₂ ih₃ =>
    intro a A Γ₁ k Γ' hW ha
    have hb := ih₂ hW ha
    dsimp only [Judgment.substTo] at hb
    rw [inst0_inst_hi] at hb
    exact .sigmaI (ih₁ hW ha) hb (ih₃ (.succ hW) ha)
  | sigmaE₁ _ ih =>
    intro a A Γ₁ k Γ' hW ha
    exact .sigmaE₁ (ih hW ha)
  | sigmaE₂ _ ih =>
    intro a A Γ₁ k Γ' hW ha
    dsimp only [Judgment.substTo]
    rw [inst0_inst_hi]
    exact .sigmaE₂ (ih hW ha)
  | ann _ _ ih₁ ih₂ =>
    intro a A Γ₁ k Γ' hW ha
    exact .ann (ih₁ hW ha) (ih₂ hW ha)
  | idF _ _ _ ih₁ ih₂ ih₃ =>
    intro a A Γ₁ k Γ' hW ha
    exact .idF (ih₁ hW ha) (ih₂ hW ha) (ih₃ hW ha)
  | idI _ ih =>
    intro a A Γ₁ k Γ' hW ha
    exact .idI (ih hW ha)
  | idE _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro a A Γ₁ k Γ' hW ha
    have hC := ih₁ hW ha
    dsimp only [Judgment.substTo] at hC
    simp only [Term.inst, instVar_lower] at hC
    rw [← lift_instN_lo, ← lift_instN_lo] at hC
    exact .idE hC (ih₂ hW ha) (ih₃ hW ha) (ih₄ hW ha)
  | subConv hAB _ _ ih₁ ih₂ =>
    intro a A Γ₁ k Γ' hW ha
    exact .subConv (RuleSet.DefEq.inst hAB (RuleSet.DefEq.refl a) k) (ih₁ hW ha) (ih₂ hW ha)
  | subCum _ hmn hm hn ih =>
    intro a A Γ₁ k Γ' hW ha
    exact .subCum (ih hW ha) hmn hm hn
  | subTrans _ _ _ ih₁ ih₂ ih₃ =>
    intro a A Γ₁ k Γ' hW ha
    exact .subTrans (ih₁ hW ha) (ih₂ hW ha) (ih₃ hW ha)
  | subPi hAA _ _ _ ih₁ ih₂ ih₃ =>
    intro a A Γ₁ k Γ' hW ha
    exact .subPi (RuleSet.DefEq.inst hAA (RuleSet.DefEq.refl a) k) (ih₁ (.succ hW) ha)
      (ih₂ hW ha) (ih₃ hW ha)
  | subClassEnt _ hC ih =>
    intro a A Γ₁ k Γ' hW ha
    exact .subClassEnt (ih hW ha) hC
  | subClassSub _ hC ih =>
    intro a A Γ₁ k Γ' hW ha
    exact .subClassSub (ih hW ha) hC
  | singI hs _ _ ih₁ ih₂ =>
    intro a A Γ₁ k Γ' hW ha
    exact .singI hs (ih₁ hW ha) (ih₂ hW ha)
  | subJoinI hj _ _ hT ih₁ ih₂ =>
    intro a A Γ₁ k Γ' hW ha
    exact .subJoinI hj (ih₁ hW ha) (ih₂ hW ha)
      (hT.imp (congrArg fun x : Term ↦ x.inst a k) (congrArg fun x : Term ↦ x.inst a k))
  | subJoinL hj _ _ hB hc _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro a A Γ₁ k Γ' hW ha
    exact .subJoinL hj (ih₁ hW ha) (ih₂ hW ha) (hB.inst_mkApp_const a k) hc (ih₃ hW ha)
      (ih₄ hW ha)
  | subSing hs _ _ hB hc _ ih₁ ih₂ ih₃ =>
    intro a A Γ₁ k Γ' hW ha
    exact .subSing hs (ih₁ hW ha) (ih₂ hW ha) (hB.inst_mkApp_const a k) hc (ih₃ hW ha)

/-- Substitution for the innermost variable: from `Γ, x:A ⊢ b : B` and `Γ ⊢ a : A` follows
`Γ ⊢ b[a/x] : B[a/x]`. -/
theorem HasType.subst₀ (hE : E.ClosedTypes) {Γ : Ctx} {A a b B : Term}
    (h : HasType E S U (A :: Γ) b B) (ha : HasType E S U Γ a A) :
    HasType E S U Γ (b.inst a) (B.inst a) :=
  h.substAt hE .zero ha

theorem Sub.subst₀ (hE : E.ClosedTypes) {Γ : Ctx} {A a B B' : Term}
    (h : Sub E S U (A :: Γ) B B') (ha : HasType E S U Γ a A) :
    Sub E S U Γ (B.inst a) (B'.inst a) :=
  h.substAt hE .zero ha

end Eigenius
