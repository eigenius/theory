module

public import EigeniusTheory.TypeTheory.Bidirectional

/-!
# Weakening and substitution in K₀ and K₁

Chapter 2, Section 2.9.3 (`lem:mltt-k0-annotated` (2)).

The bidirectional systems admit weakening, with no typing of the inserted entry since they have
no context judgment, and the substitution of a term that infers `A` for a variable of type `A`:
every use of the variable infers `A`, and so does the substituted term, so no premise changes
mode. The substitution of an annotated term `(a : A)` for `a ⇐ A`, which is the substitution of
`lem:mltt-k0-annotated` (2), is the instance for `Inf-Ann`. Both lemmas assume the declared
types of the environment closed, as the declarative ones do, since the type of a constant must
be invariant under lifting and instantiation.
-/

@[expose] public section

namespace Eigenius

open Term

/-- The context of a judgment of K₀. -/
def KJudgment.ctxOf : KJudgment → Ctx
  | .inf Γ _ _ => Γ
  | .chk Γ _ _ => Γ
  | .sub Γ _ _ => Γ

/-- The judgment `j` weakened at depth `k` into the context `Γ'`. -/
def KJudgment.weakenTo (k : Nat) (Γ' : Ctx) : KJudgment → KJudgment
  | .inf _ a A => .inf Γ' (a.liftN 1 k) (A.liftN 1 k)
  | .chk _ a A => .chk Γ' (a.liftN 1 k) (A.liftN 1 k)
  | .sub _ A B => .sub Γ' (A.liftN 1 k) (B.liftN 1 k)

/-- The judgment `j` after substituting `a` at depth `k`, in the context `Γ'`. -/
def KJudgment.substTo (a : Term) (k : Nat) (Γ' : Ctx) : KJudgment → KJudgment
  | .inf _ b B => .inf Γ' (b.inst a k) (B.inst a k)
  | .chk _ b B => .chk Γ' (b.inst a k) (B.inst a k)
  | .sub _ A B => .sub Γ' (A.inst a k) (B.inst a k)

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-! ### Weakening -/

/-- Weakening of K₀ and K₁: a judgment holds with an entry inserted at any position of the
context. No typing of the entry is needed, since the systems have no context judgment. -/
theorem Bidir.weakenAt (hE : E.ClosedTypes) {j : KJudgment}
    (h : Bidir E S U k1 j) : ∀ {B : Term} {Γ₁ : Ctx} {k : Nat} {Γ' : Ctx},
    Ctx.InsertAt B Γ₁ k j.ctxOf Γ' → Bidir E S U k1 (j.weakenTo k Γ') := by
  induction h with
  | var hi =>
    intro B Γ₁ k Γ' hW
    exact .var (Ctx.Lookup.weaken hW hi)
  | sort hℓ =>
    intro B Γ₁ k Γ' hW
    exact .sort hℓ
  | const hc hlen hls =>
    intro B Γ₁ k Γ' hW
    dsimp only [KJudgment.weakenTo]
    rw [(hE _ _ _ hc).instL.liftN_eq (Nat.zero_le _)]
    exact .const hc hlen hls
  | piF _ hC₁ hℓ₁ _ hC₂ hℓ₂ ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    exact .piF (ih₁ hW) (RuleSet.DefEq.liftN hC₁ 1 k) hℓ₁ (ih₂ (.succ hW))
      (RuleSet.DefEq.liftN hC₂ 1 (k + 1)) hℓ₂
  | infLam _ hC hℓ _ ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    exact .infLam (ih₁ hW) (RuleSet.DefEq.liftN hC 1 k) hℓ (ih₂ (.succ hW))
  | infApp _ hC _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    dsimp only [KJudgment.weakenTo]
    rw [liftN_inst_hi]
    exact .infApp (ih₁ hW) (RuleSet.DefEq.liftN hC 1 k) (ih₂ hW) (ih₃ hW)
  | sigmaF _ hC₁ hℓ₁ _ hC₂ hℓ₂ ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    exact .sigmaF (ih₁ hW) (RuleSet.DefEq.liftN hC₁ 1 k) hℓ₁ (ih₂ (.succ hW))
      (RuleSet.DefEq.liftN hC₂ 1 (k + 1)) hℓ₂
  | infFst _ hC _ ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    exact .infFst (ih₁ hW) (RuleSet.DefEq.liftN hC 1 k) (ih₂ hW)
  | infSnd _ hC _ ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    dsimp only [KJudgment.weakenTo]
    rw [liftN_inst_hi]
    exact .infSnd (ih₁ hW) (RuleSet.DefEq.liftN hC 1 k) (ih₂ hW)
  | idF _ hC hℓ _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    exact .idF (ih₁ hW) (RuleSet.DefEq.liftN hC 1 k) hℓ (ih₂ hW) (ih₃ hW)
  | infJ _ hT _ _ _ _ _ ih₁ ih₂ ihA ih₃ ih₄ ih₅ =>
    intro B Γ₁ k Γ' hW
    have hT' := RuleSet.DefEq.liftN hT 1 k
    have hPi := ih₂ hW
    dsimp only [KJudgment.weakenTo] at hPi
    simp only [Term.liftN, liftVar_zero] at hT' hPi
    rw [← lift_liftN', ← lift_liftN'] at hT' hPi
    exact .infJ (ih₁ hW) hT' hPi (ihA hW) (ih₃ hW) (ih₄ hW) (ih₅ hW)
  | infAnn _ hC hℓ _ ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    exact .infAnn (ih₁ hW) (RuleSet.DefEq.liftN hC 1 k) hℓ (ih₂ hW)
  | chkLam _ hD hℓ₀ hC _ _ hC' hℓ' hAA' _ ih₁ ih₂ ih₃ ih₄ =>
    intro B Γ₁ k Γ' hW
    exact .chkLam (ih₁ hW) (RuleSet.DefEq.liftN hD 1 k) hℓ₀ (RuleSet.DefEq.liftN hC 1 k)
      (ih₂ hW) (ih₃ hW) (RuleSet.DefEq.liftN hC' 1 k) hℓ' (RuleSet.DefEq.liftN hAA' 1 k)
      (ih₄ (.succ hW))
  | chkPair _ hD hℓ₀ hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro B Γ₁ k Γ' hW
    have hb := ih₄ hW
    dsimp only [KJudgment.weakenTo] at hb
    rw [liftN_inst_hi] at hb
    exact .chkPair (ih₁ hW) (RuleSet.DefEq.liftN hD 1 k) hℓ₀ (RuleSet.DefEq.liftN hC 1 k)
      (ih₂ hW) (ih₃ hW) hb
  | chkRefl _ hD hℓ₀ hC _ _ hxa hay ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    exact .chkRefl (ih₁ hW) (RuleSet.DefEq.liftN hD 1 k) hℓ₀ (RuleSet.DefEq.liftN hC 1 k)
      (ih₂ hW) (ih₃ hW) (RuleSet.DefEq.liftN hxa 1 k) (RuleSet.DefEq.liftN hay 1 k)
  | chkSub _ hD hℓ₀ _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    exact .chkSub (ih₁ hW) (RuleSet.DefEq.liftN hD 1 k) hℓ₀ (ih₂ hW) (ih₃ hW)
  | subConv hAB =>
    intro B Γ₁ k Γ' hW
    exact .subConv (RuleSet.DefEq.liftN hAB 1 k)
  | subCum hAm hBn hmn hm hn =>
    intro B Γ₁ k Γ' hW
    exact .subCum (RuleSet.DefEq.liftN hAm 1 k) (RuleSet.DefEq.liftN hBn 1 k) hmn hm hn
  | subPi hk hA hB _ _ hAA _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    exact .subPi hk (RuleSet.DefEq.liftN hA 1 k) (RuleSet.DefEq.liftN hB 1 k) (ih₁ hW)
      (ih₂ hW) (RuleSet.DefEq.liftN hAA 1 k) (ih₃ (.succ hW))
  | subClassEnt hk hA hB hC =>
    intro B Γ₁ k Γ' hW
    exact .subClassEnt hk (RuleSet.DefEq.liftN hA 1 k) (RuleSet.DefEq.liftN hB 1 k) hC
  | subClassSub hk hA hB hC =>
    intro B Γ₁ k Γ' hW
    exact .subClassSub hk (RuleSet.DefEq.liftN hA 1 k) (RuleSet.DefEq.liftN hB 1 k) hC
  | chkSing hk _ hD hℓ₀ hC hs hl _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    exact .chkSing hk (ih₁ hW) (RuleSet.DefEq.liftN hD 1 k) hℓ₀ (RuleSet.DefEq.liftN hC 1 k) hs
      hl (ih₂ hW) (ih₃ hW)
  | chkJoin hk _ hD hℓ₀ hC hj hl _ _ hT _ ih₁ ih₂ ih₃ ih₄ =>
    intro B Γ₁ k Γ' hW
    exact .chkJoin hk (ih₁ hW) (RuleSet.DefEq.liftN hD 1 k) hℓ₀ (RuleSet.DefEq.liftN hC 1 k) hj
      hl (ih₂ hW) (ih₃ hW)
      (hT.imp (congrArg fun x : Term ↦ x.liftN 1 k) (congrArg fun x : Term ↦ x.liftN 1 k))
      (ih₄ hW)
  | subJoinI hk hB hj hl _ _ hT _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    exact .subJoinI hk (RuleSet.DefEq.liftN hB 1 k) hj hl (ih₁ hW) (ih₂ hW)
      (hT.imp (congrArg fun x : Term ↦ x.liftN 1 k) (congrArg fun x : Term ↦ x.liftN 1 k))
      (ih₃ hW)
  | subJoinL hk hA hj hl _ _ hB hc _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro B Γ₁ k Γ' hW
    exact .subJoinL hk (RuleSet.DefEq.liftN hA 1 k) hj hl (ih₁ hW) (ih₂ hW)
      (hB.liftN_mkApp_const 1 k) hc (ih₃ hW) (ih₄ hW)
  | subSing hk hA hs hl _ _ hB hc _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    exact .subSing hk (RuleSet.DefEq.liftN hA 1 k) hs hl (ih₁ hW) (ih₂ hW)
      (hB.liftN_mkApp_const 1 k) hc (ih₃ hW)

/-- Weakening of an inferring judgment by a whole inner context. -/
theorem Inf.weakenMany (hE : E.ClosedTypes) {Γ₁ : Ctx} {t T : Term} (Γ₂ : Ctx)
    (h : Inf E S U k1 Γ₁ t T) :
    Inf E S U k1 (Γ₂ ++ Γ₁) (t.liftN Γ₂.length) (T.liftN Γ₂.length) := by
  induction Γ₂ with
  | nil => simpa using h
  | cons C Γ₂ ih =>
    have := Bidir.weakenAt hE ih (Ctx.InsertAt.zero (B := C))
    dsimp only [KJudgment.weakenTo] at this
    rw [List.cons_append, List.length_cons, liftN_succ, liftN_succ]
    exact this

/-! ### Substitution -/

/-- Substitution of a term that infers the type of a variable: a judgment in a context with the
entry `A` at position `k` holds with `t` substituted for that variable, for `t` inferring `A` in
the part of the context below. -/
theorem Bidir.substAt (hE : E.ClosedTypes) {j : KJudgment}
    (h : Bidir E S U k1 j) : ∀ {t A : Term} {Γ₁ : Ctx} {k : Nat} {Γ' : Ctx},
    Ctx.SubstAt t A Γ₁ k j.ctxOf Γ' → Inf E S U k1 Γ₁ t A →
    Bidir E S U k1 (j.substTo t k Γ') := by
  induction h with
  | var hi =>
    rename_i Γ₀ i T
    intro t A Γ₁ k Γ' hW ht
    dsimp only [KJudgment.substTo]
    rcases Ctx.Lookup.subst hW hi with ⟨hlt, hL⟩ | ⟨hik, hT⟩ | ⟨i', rfl, hle, hL⟩
    · rw [show (Term.bvar i).inst t k = Term.bvar i from by simp [Term.inst, instVar, hlt]]
      exact .var hL
    · subst hik hT
      rw [show (Term.bvar i).inst t i = t.liftN i from by simp [Term.inst, instVar],
        inst_liftN_of_le (Nat.le_refl _)]
      obtain ⟨Γ₂, rfl, rfl⟩ := hW.exists_append
      exact Inf.weakenMany hE Γ₂ ht
    · have h1 : ¬ i' + 1 < k := by omega
      have h2 : i' + 1 ≠ k := by omega
      rw [show (Term.bvar (i' + 1)).inst t k = Term.bvar i' from by
        simp [Term.inst, instVar, h1, h2]]
      exact .var hL
  | sort hℓ =>
    intro t A Γ₁ k Γ' hW ht
    exact .sort hℓ
  | const hc hlen hls =>
    intro t A Γ₁ k Γ' hW ht
    dsimp only [KJudgment.substTo]
    rw [(hE _ _ _ hc).instL.instN_eq (Nat.zero_le _)]
    exact .const hc hlen hls
  | piF _ hC₁ hℓ₁ _ hC₂ hℓ₂ ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    exact .piF (ih₁ hW ht) (RuleSet.DefEq.inst hC₁ (RuleSet.DefEq.refl _) k) hℓ₁
      (ih₂ (.succ hW) ht) (RuleSet.DefEq.inst hC₂ (RuleSet.DefEq.refl _) (k + 1)) hℓ₂
  | infLam _ hC hℓ _ ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    exact .infLam (ih₁ hW ht) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) hℓ
      (ih₂ (.succ hW) ht)
  | infApp _ hC _ _ ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    dsimp only [KJudgment.substTo]
    rw [inst0_inst_hi]
    exact .infApp (ih₁ hW ht) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) (ih₂ hW ht)
      (ih₃ hW ht)
  | sigmaF _ hC₁ hℓ₁ _ hC₂ hℓ₂ ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    exact .sigmaF (ih₁ hW ht) (RuleSet.DefEq.inst hC₁ (RuleSet.DefEq.refl _) k) hℓ₁
      (ih₂ (.succ hW) ht) (RuleSet.DefEq.inst hC₂ (RuleSet.DefEq.refl _) (k + 1)) hℓ₂
  | infFst _ hC _ ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    exact .infFst (ih₁ hW ht) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) (ih₂ hW ht)
  | infSnd _ hC _ ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    dsimp only [KJudgment.substTo]
    rw [inst0_inst_hi]
    exact .infSnd (ih₁ hW ht) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) (ih₂ hW ht)
  | idF _ hC hℓ _ _ ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    exact .idF (ih₁ hW ht) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) hℓ (ih₂ hW ht)
      (ih₃ hW ht)
  | infJ _ hT _ _ _ _ _ ih₁ ih₂ ihA ih₃ ih₄ ih₅ =>
    intro t A Γ₁ k Γ' hW ht
    have hT' := RuleSet.DefEq.inst hT (RuleSet.DefEq.refl t) k
    have hPi := ih₂ hW ht
    dsimp only [KJudgment.substTo] at hPi
    simp only [Term.inst, instVar_lower] at hT' hPi
    rw [← lift_instN_lo, ← lift_instN_lo] at hT' hPi
    exact .infJ (ih₁ hW ht) hT' hPi (ihA hW ht) (ih₃ hW ht) (ih₄ hW ht) (ih₅ hW ht)
  | infAnn _ hC hℓ _ ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    exact .infAnn (ih₁ hW ht) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) hℓ (ih₂ hW ht)
  | chkLam _ hD hℓ₀ hC _ _ hC' hℓ' hAA' _ ih₁ ih₂ ih₃ ih₄ =>
    intro t A Γ₁ k Γ' hW ht
    exact .chkLam (ih₁ hW ht) (RuleSet.DefEq.inst hD (RuleSet.DefEq.refl _) k) hℓ₀
      (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) (ih₂ hW ht) (ih₃ hW ht)
      (RuleSet.DefEq.inst hC' (RuleSet.DefEq.refl _) k) hℓ'
      (RuleSet.DefEq.inst hAA' (RuleSet.DefEq.refl _) k) (ih₄ (.succ hW) ht)
  | chkPair _ hD hℓ₀ hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro t A Γ₁ k Γ' hW ht
    have hb := ih₄ hW ht
    dsimp only [KJudgment.substTo] at hb
    rw [inst0_inst_hi] at hb
    exact .chkPair (ih₁ hW ht) (RuleSet.DefEq.inst hD (RuleSet.DefEq.refl _) k) hℓ₀
      (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) (ih₂ hW ht) (ih₃ hW ht) hb
  | chkRefl _ hD hℓ₀ hC _ _ hxa hay ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    exact .chkRefl (ih₁ hW ht) (RuleSet.DefEq.inst hD (RuleSet.DefEq.refl _) k) hℓ₀
      (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) (ih₂ hW ht) (ih₃ hW ht)
      (RuleSet.DefEq.inst hxa (RuleSet.DefEq.refl _) k)
      (RuleSet.DefEq.inst hay (RuleSet.DefEq.refl _) k)
  | chkSub _ hD hℓ₀ _ _ ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    exact .chkSub (ih₁ hW ht) (RuleSet.DefEq.inst hD (RuleSet.DefEq.refl _) k) hℓ₀ (ih₂ hW ht)
      (ih₃ hW ht)
  | subConv hAB =>
    intro t A Γ₁ k Γ' hW ht
    exact .subConv (RuleSet.DefEq.inst hAB (RuleSet.DefEq.refl _) k)
  | subCum hAm hBn hmn hm hn =>
    intro t A Γ₁ k Γ' hW ht
    exact .subCum (RuleSet.DefEq.inst hAm (RuleSet.DefEq.refl _) k)
      (RuleSet.DefEq.inst hBn (RuleSet.DefEq.refl _) k) hmn hm hn
  | subPi hk hA hB _ _ hAA _ ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    exact .subPi hk (RuleSet.DefEq.inst hA (RuleSet.DefEq.refl _) k)
      (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl _) k) (ih₁ hW ht) (ih₂ hW ht)
      (RuleSet.DefEq.inst hAA (RuleSet.DefEq.refl _) k) (ih₃ (.succ hW) ht)
  | subClassEnt hk hA hB hC =>
    intro t A Γ₁ k Γ' hW ht
    exact .subClassEnt hk (RuleSet.DefEq.inst hA (RuleSet.DefEq.refl _) k)
      (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl _) k) hC
  | subClassSub hk hA hB hC =>
    intro t A Γ₁ k Γ' hW ht
    exact .subClassSub hk (RuleSet.DefEq.inst hA (RuleSet.DefEq.refl _) k)
      (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl _) k) hC
  | chkSing hk _ hD hℓ₀ hC hs hl _ _ ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    exact .chkSing hk (ih₁ hW ht) (RuleSet.DefEq.inst hD (RuleSet.DefEq.refl _) k) hℓ₀
      (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) hs hl (ih₂ hW ht) (ih₃ hW ht)
  | chkJoin hk _ hD hℓ₀ hC hj hl _ _ hT _ ih₁ ih₂ ih₃ ih₄ =>
    intro t A Γ₁ k Γ' hW ht
    exact .chkJoin hk (ih₁ hW ht) (RuleSet.DefEq.inst hD (RuleSet.DefEq.refl _) k) hℓ₀
      (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) hj hl (ih₂ hW ht) (ih₃ hW ht)
      (hT.imp (congrArg fun x : Term ↦ x.inst t k) (congrArg fun x : Term ↦ x.inst t k))
      (ih₄ hW ht)
  | subJoinI hk hB hj hl _ _ hT _ ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    exact .subJoinI hk (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl _) k) hj hl (ih₁ hW ht)
      (ih₂ hW ht)
      (hT.imp (congrArg fun x : Term ↦ x.inst t k) (congrArg fun x : Term ↦ x.inst t k))
      (ih₃ hW ht)
  | subJoinL hk hA hj hl _ _ hB hc _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro t A Γ₁ k Γ' hW ht
    exact .subJoinL hk (RuleSet.DefEq.inst hA (RuleSet.DefEq.refl _) k) hj hl (ih₁ hW ht)
      (ih₂ hW ht) (hB.inst_mkApp_const t k) hc (ih₃ hW ht) (ih₄ hW ht)
  | subSing hk hA hs hl _ _ hB hc _ ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    exact .subSing hk (RuleSet.DefEq.inst hA (RuleSet.DefEq.refl _) k) hs hl (ih₁ hW ht)
      (ih₂ hW ht) (hB.inst_mkApp_const t k) hc (ih₃ hW ht)

/-- Substitution for the innermost variable, in inference mode. -/
theorem Inf.subst₀ (hE : E.ClosedTypes) {Γ : Ctx} {A t b B : Term}
    (h : Inf E S U k1 (A :: Γ) b B) (ht : Inf E S U k1 Γ t A) :
    Inf E S U k1 Γ (b.inst t) (B.inst t) :=
  h.substAt hE .zero ht

/-- Substitution for the innermost variable, in checking mode. -/
theorem Chk.subst₀ (hE : E.ClosedTypes) {Γ : Ctx} {A t b B : Term}
    (h : Chk E S U k1 (A :: Γ) b B) (ht : Inf E S U k1 Γ t A) :
    Chk E S U k1 Γ (b.inst t) (B.inst t) :=
  h.substAt hE .zero ht

/-- Substitution for the innermost variable, for subsumption. -/
theorem SubK.subst₀ (hE : E.ClosedTypes) {Γ : Ctx} {A t B B' : Term}
    (h : SubK E S U k1 (A :: Γ) B B') (ht : Inf E S U k1 Γ t A) :
    SubK E S U k1 Γ (B.inst t) (B'.inst t) :=
  h.substAt hE .zero ht

/-- The annotated term `(a : A)` infers `A` when `a` checks against `A`
(`lem:mltt-k0-annotated` (2)). -/
theorem Chk.inf_ann {Γ : Ctx} {a A : Term} (ha : Chk E S U k1 Γ a A) :
    Inf E S U k1 Γ (ann a A) A := by
  obtain ⟨D, ℓ, hD, hDℓ, hℓ⟩ := ha.expected_wf
  exact .infAnn hD hDℓ hℓ ha

/-- Substitution of an annotated term for the innermost variable
(`lem:mltt-k0-annotated` (2)). -/
theorem Chk.subst_ann (hE : E.ClosedTypes) {Γ : Ctx} {A a b B : Term}
    (h : Chk E S U k1 (A :: Γ) b B) (ha : Chk E S U k1 Γ a A) :
    Chk E S U k1 Γ (b.inst (ann a A)) (B.inst (ann a A)) :=
  h.subst₀ hE ha.inf_ann

end Eigenius
