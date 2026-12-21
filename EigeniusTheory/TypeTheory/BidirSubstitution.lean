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
  | piF _ hC₁ _ hC₂ ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    exact .piF (ih₁ hW) (hC₁.liftN 1 k) (ih₂ (.succ hW)) (hC₂.liftN 1 (k + 1))
  | infLam _ hC _ ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    exact .infLam (ih₁ hW) (hC.liftN 1 k) (ih₂ (.succ hW))
  | infApp _ hC _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    dsimp only [KJudgment.weakenTo]
    rw [liftN_inst_hi]
    exact .infApp (ih₁ hW) (RuleSet.DefEq.liftN hC 1 k) (ih₂ hW) (ih₃ hW)
  | sigmaF _ hC₁ _ hC₂ ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    exact .sigmaF (ih₁ hW) (hC₁.liftN 1 k) (ih₂ (.succ hW)) (hC₂.liftN 1 (k + 1))
  | infFst _ hC _ ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    exact .infFst (ih₁ hW) (RuleSet.DefEq.liftN hC 1 k) (ih₂ hW)
  | infSnd _ hC _ ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    dsimp only [KJudgment.weakenTo]
    rw [liftN_inst_hi]
    exact .infSnd (ih₁ hW) (RuleSet.DefEq.liftN hC 1 k) (ih₂ hW)
  | idF _ hC _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    exact .idF (ih₁ hW) (hC.liftN 1 k) (ih₂ hW) (ih₃ hW)
  | infJ _ hT _ _ _ _ _ ih₁ ih₂ ihA ih₃ ih₄ ih₅ =>
    intro B Γ₁ k Γ' hW
    have hT' := RuleSet.DefEq.liftN hT 1 k
    have hPi := ih₂ hW
    dsimp only [KJudgment.weakenTo] at hPi
    simp only [Term.liftN, liftVar_zero] at hT' hPi
    rw [← lift_liftN', ← lift_liftN'] at hT' hPi
    exact .infJ (ih₁ hW) hT' hPi (ihA hW) (ih₃ hW) (ih₄ hW) (ih₅ hW)
  | infAnn _ hC _ ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    exact .infAnn (ih₁ hW) (hC.liftN 1 k) (ih₂ hW)
  | chkLam _ hD hC _ _ hC' hAA' _ ih₁ ih₂ ih₃ ih₄ =>
    intro B Γ₁ k Γ' hW
    exact .chkLam (ih₁ hW) (hD.liftN 1 k) (RuleSet.DefEq.liftN hC 1 k)
      (ih₂ hW) (ih₃ hW) (hC'.liftN 1 k) (RuleSet.DefEq.liftN hAA' 1 k) (ih₄ (.succ hW))
  | chkPair _ hD hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro B Γ₁ k Γ' hW
    have hb := ih₄ hW
    dsimp only [KJudgment.weakenTo] at hb
    rw [liftN_inst_hi] at hb
    exact .chkPair (ih₁ hW) (hD.liftN 1 k) (RuleSet.DefEq.liftN hC 1 k) (ih₂ hW) (ih₃ hW) hb
  | chkRefl _ hD hC _ _ hxa hay ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    exact .chkRefl (ih₁ hW) (hD.liftN 1 k) (RuleSet.DefEq.liftN hC 1 k)
      (ih₂ hW) (ih₃ hW) (RuleSet.DefEq.liftN hxa 1 k) (RuleSet.DefEq.liftN hay 1 k)
  | chkSub _ hD _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    exact .chkSub (ih₁ hW) (hD.liftN 1 k) (ih₂ hW) (ih₃ hW)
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
  | chkSing hk _ hD hC hs hl _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    exact .chkSing hk (ih₁ hW) (hD.liftN 1 k) (RuleSet.DefEq.liftN hC 1 k) hs
      hl (ih₂ hW) (ih₃ hW)
  | chkJoin hk _ hD hC hj hl _ _ hT _ ih₁ ih₂ ih₃ ih₄ =>
    intro B Γ₁ k Γ' hW
    exact .chkJoin hk (ih₁ hW) (hD.liftN 1 k) (RuleSet.DefEq.liftN hC 1 k) hj
      hl (ih₂ hW) (ih₃ hW)
      (hT.imp (congrArg fun x : Term ↦ x.liftN 1 k) (congrArg fun x : Term ↦ x.liftN 1 k))
      (ih₄ hW)
  | subJoinI hk hB hj hl _ _ hT _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    exact .subJoinI hk (RuleSet.DefEq.liftN hB 1 k) hj hl (ih₁ hW) (ih₂ hW)
      (hT.imp (congrArg fun x : Term ↦ x.liftN 1 k) (congrArg fun x : Term ↦ x.liftN 1 k))
      (ih₃ hW)
  | subJoinL hk hA hj hl _ _ hB _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro B Γ₁ k Γ' hW
    exact .subJoinL hk (RuleSet.DefEq.liftN hA 1 k) hj hl (ih₁ hW) (ih₂ hW)
      (hB.liftN 1 k) (ih₃ hW) (ih₄ hW)
  | subSing hk hA hs hl _ _ hB _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    exact .subSing hk (RuleSet.DefEq.liftN hA 1 k) hs hl (ih₁ hW) (ih₂ hW)
      (hB.liftN 1 k) (ih₃ hW)
  | recEmptyF hk hw =>
    intro B Γ₁ k Γ' hW
    exact .recEmptyF hk hw
  | recConsF hk _ hC₁ hu _ hR hfresh ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    exact .recConsF hk (ih₁ hW) (hC₁.liftN 1 k) hu (ih₂ (.succ hW)) (hR.liftN 1 (k + 1))
      (by rwa [recLabels_liftN])
  | @infProj Γ r C R A l w hk _ hCR _ hR hf ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    have hf' : recFieldType? (r.liftN 1 k) l (R.liftN 1 k) = some (A.liftN 1 k) := by
      rw [recFieldType?_liftN, hf]; rfl
    exact .infProj hk (ih₁ hW) (RuleSet.DefEq.liftN hCR 1 k) (ih₂ hW) (hR.liftN 1 k) hf'
  | chkRvalEmpty hk _ hD hC hw ih₁ =>
    intro B Γ₁ k Γ' hW
    exact .chkRvalEmpty hk (ih₁ hW) (hD.liftN 1 k) (RuleSet.DefEq.liftN hC 1 k) hw
  | chkRvalConsHit hk _ hD hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro B Γ₁ k Γ' hW
    have hr := ih₄ hW
    dsimp only [KJudgment.weakenTo] at hr
    rw [liftN_inst_hi] at hr
    exact .chkRvalConsHit hk (ih₁ hW) (hD.liftN 1 k) (RuleSet.DefEq.liftN hC 1 k) (ih₂ hW)
      (ih₃ hW) hr
  | chkRvalConsExtra hk _ hD hC _ hR hfresh _ hTT₀ _ hUT hu _ ih₁ ih₂ ih₃ ih₄ ih₅ =>
    intro B Γ₁ k Γ' hW
    exact .chkRvalConsExtra hk (ih₁ hW) (hD.liftN 1 k) (RuleSet.DefEq.liftN hC 1 k) (ih₂ hW)
      (hR.liftN 1 k) (by rwa [recLabels_liftN]) (ih₃ hW) (RuleSet.DefEq.liftN hTT₀ 1 k) (ih₄ hW)
      (hUT.liftN 1 k) hu (ih₅ hW)
  | @subRec Γ A B w w' fs fs' hk hA hB _ _ hw hsub _ ih₁ ih₂ ih₃ =>
    intro B₀ Γ₁ k Γ' hW
    have h₁ := ih₁ hW
    have h₂ := ih₂ hW
    have hA' := RuleSet.DefEq.liftN hA 1 k
    have hB' := RuleSet.DefEq.liftN hB 1 k
    dsimp only [KJudgment.weakenTo] at h₁ h₂ ⊢
    simp only [liftN_mkRecTy] at h₁ h₂ hA' hB'
    refine .subRec hk hA' hB' h₁ h₂ hw ?_ ?_
    · intro j l A' hj
      rw [liftRec_getElem?, Option.map_eq_some_iff] at hj
      obtain ⟨⟨l₀, A₀⟩, hj₀, heq⟩ := hj
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [liftRec_labels]
      exact hsub j l₀ A₀ hj₀
    · intro j l A' i A₁ hj hi
      rw [liftRec_getElem?, Option.map_eq_some_iff] at hj hi
      obtain ⟨⟨l', A'₀⟩, hj₀, heq'⟩ := hj
      obtain ⟨⟨l₀, A₀⟩, hi₀, heq⟩ := hi
      simp only [Prod.mk.injEq] at heq' heq
      obtain ⟨rfl, rfl⟩ := heq'
      obtain ⟨rfl, rfl⟩ := heq
      have hW' := Ctx.InsertAt.recTel fs hW
      have hih := ih₃ j l₀ A'₀ i A₀ hj₀ hi₀ hW'
      dsimp only [KJudgment.weakenTo] at hih
      have hile : i < fs.length := (List.getElem?_eq_some_iff.1 hi₀).1
      have hleft : (A₀.liftN (fs.length - i) 0).liftN 1 (k + fs.length) =
          (A₀.liftN 1 (k + i)).liftN ((liftRec 1 fs k).length - i) 0 := by
        rw [liftRec_length]
        have h1 : k + fs.length = (fs.length - i) + (k + i) := by omega
        rw [h1]
        exact (liftN'_comm A₀ 1 (fs.length - i) (k + i) 0 (Nat.zero_le _)).symm
      have hsubm : ∀ m < j, ∃ l, (fs'.map Prod.fst)[m]? = some l ∧ l ∈ fs.map Prod.fst := by
        intro m hm
        have hlt : m < fs'.length := Nat.lt_trans hm (List.getElem?_eq_some_iff.1 hj₀).1
        refine ⟨(fs'[m]).1, by simp [hlt], hsub m _ _ (List.getElem?_eq_getElem hlt)⟩
      have hright : (A'₀.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)).liftN 1
            (k + fs.length) =
          (A'₀.liftN 1 (k + j)).rename
            (embedRen ((liftRec 1 fs k).map Prod.fst) ((liftRec 1 fs' k).map Prod.fst) j) := by
        rw [liftRec_labels, liftRec_labels]
        simpa [List.length_map] using
          liftN_rename_embedRen (ls := fs.map Prod.fst) (ls' := fs'.map Prod.fst) A'₀ hsubm
      rw [hleft, hright] at hih
      exact hih
  | chkClassMem hk _ hD hT hc ih₁ =>
    intro B Γ₁ k Γ' hW
    exact .chkClassMem hk (ih₁ hW) (hD.liftN 1 k) (RuleSet.DefEq.liftN hT 1 k) hc
  | subClassSet hk hA hB hc hcum hℓ =>
    intro B Γ₁ k Γ' hW
    exact .subClassSet hk (RuleSet.DefEq.liftN hA 1 k) (RuleSet.DefEq.liftN hB 1 k) hc hcum hℓ
  | subClassVar hk hc _ _ hDc hBe ih₁ ih₂ =>
    intro B Γ₁ k Γ' hW
    exact .subClassVar hk hc (ih₁ hW) (ih₂ hW) (RuleSet.DefEq.liftN hDc 1 k)
      (RuleSet.DefEq.liftN hBe 1 k)
  | subRef hk hr hl hl' hA hB hR hR' hcs hcs' hin hin' _ _ _ hanc ih₁ ih₂ ih₃ =>
    intro B Γ₁ k Γ' hW
    have hA' := RuleSet.DefEq.liftN hA 1 k
    have hB' := RuleSet.DefEq.liftN hB 1 k
    simp only [liftN_mkRefs] at hA' hB'
    exact .subRef hk hr hl hl' hA' hB' (hR.liftN 1 k) (hR'.liftN 1 k) hcs hcs' hin hin'
      (ih₁ hW) (ih₂ hW) (ih₃ hW) hanc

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
  | piF _ hC₁ _ hC₂ ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    exact .piF (ih₁ hW ht) (hC₁.inst t k) (ih₂ (.succ hW) ht) (hC₂.inst t (k + 1))
  | infLam _ hC _ ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    exact .infLam (ih₁ hW ht) (hC.inst t k) (ih₂ (.succ hW) ht)
  | infApp _ hC _ _ ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    dsimp only [KJudgment.substTo]
    rw [inst0_inst_hi]
    exact .infApp (ih₁ hW ht) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) (ih₂ hW ht)
      (ih₃ hW ht)
  | sigmaF _ hC₁ _ hC₂ ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    exact .sigmaF (ih₁ hW ht) (hC₁.inst t k) (ih₂ (.succ hW) ht) (hC₂.inst t (k + 1))
  | infFst _ hC _ ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    exact .infFst (ih₁ hW ht) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) (ih₂ hW ht)
  | infSnd _ hC _ ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    dsimp only [KJudgment.substTo]
    rw [inst0_inst_hi]
    exact .infSnd (ih₁ hW ht) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) (ih₂ hW ht)
  | idF _ hC _ _ ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    exact .idF (ih₁ hW ht) (hC.inst t k) (ih₂ hW ht) (ih₃ hW ht)
  | infJ _ hT _ _ _ _ _ ih₁ ih₂ ihA ih₃ ih₄ ih₅ =>
    intro t A Γ₁ k Γ' hW ht
    have hT' := RuleSet.DefEq.inst hT (RuleSet.DefEq.refl t) k
    have hPi := ih₂ hW ht
    dsimp only [KJudgment.substTo] at hPi
    simp only [Term.inst, instVar_lower] at hT' hPi
    rw [← lift_instN_lo, ← lift_instN_lo] at hT' hPi
    exact .infJ (ih₁ hW ht) hT' hPi (ihA hW ht) (ih₃ hW ht) (ih₄ hW ht) (ih₅ hW ht)
  | infAnn _ hC _ ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    exact .infAnn (ih₁ hW ht) (hC.inst t k) (ih₂ hW ht)
  | chkLam _ hD hC _ _ hC' hAA' _ ih₁ ih₂ ih₃ ih₄ =>
    intro t A Γ₁ k Γ' hW ht
    exact .chkLam (ih₁ hW ht) (hD.inst t k) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k)
      (ih₂ hW ht) (ih₃ hW ht) (hC'.inst t k)
      (RuleSet.DefEq.inst hAA' (RuleSet.DefEq.refl _) k) (ih₄ (.succ hW) ht)
  | chkPair _ hD hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro t A Γ₁ k Γ' hW ht
    have hb := ih₄ hW ht
    dsimp only [KJudgment.substTo] at hb
    rw [inst0_inst_hi] at hb
    exact .chkPair (ih₁ hW ht) (hD.inst t k) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k)
      (ih₂ hW ht) (ih₃ hW ht) hb
  | chkRefl _ hD hC _ _ hxa hay ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    exact .chkRefl (ih₁ hW ht) (hD.inst t k) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k)
      (ih₂ hW ht) (ih₃ hW ht) (RuleSet.DefEq.inst hxa (RuleSet.DefEq.refl _) k)
      (RuleSet.DefEq.inst hay (RuleSet.DefEq.refl _) k)
  | chkSub _ hD _ _ ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    exact .chkSub (ih₁ hW ht) (hD.inst t k) (ih₂ hW ht) (ih₃ hW ht)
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
  | chkSing hk _ hD hC hs hl _ _ ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    exact .chkSing hk (ih₁ hW ht) (hD.inst t k) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k)
      hs hl (ih₂ hW ht) (ih₃ hW ht)
  | chkJoin hk _ hD hC hj hl _ _ hT _ ih₁ ih₂ ih₃ ih₄ =>
    intro t A Γ₁ k Γ' hW ht
    exact .chkJoin hk (ih₁ hW ht) (hD.inst t k) (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k)
      hj hl (ih₂ hW ht) (ih₃ hW ht)
      (hT.imp (congrArg fun x : Term ↦ x.inst t k) (congrArg fun x : Term ↦ x.inst t k))
      (ih₄ hW ht)
  | subJoinI hk hB hj hl _ _ hT _ ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    exact .subJoinI hk (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl _) k) hj hl (ih₁ hW ht)
      (ih₂ hW ht)
      (hT.imp (congrArg fun x : Term ↦ x.inst t k) (congrArg fun x : Term ↦ x.inst t k))
      (ih₃ hW ht)
  | subJoinL hk hA hj hl _ _ hB _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro t A Γ₁ k Γ' hW ht
    exact .subJoinL hk (RuleSet.DefEq.inst hA (RuleSet.DefEq.refl _) k) hj hl (ih₁ hW ht)
      (ih₂ hW ht) (hB.inst t k) (ih₃ hW ht) (ih₄ hW ht)
  | subSing hk hA hs hl _ _ hB _ ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    exact .subSing hk (RuleSet.DefEq.inst hA (RuleSet.DefEq.refl _) k) hs hl (ih₁ hW ht)
      (ih₂ hW ht) (hB.inst t k) (ih₃ hW ht)
  | recEmptyF hk hw =>
    intro t A Γ₁ k Γ' hW ht
    exact .recEmptyF hk hw
  | recConsF hk _ hC₁ hu _ hR hfresh ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    exact .recConsF hk (ih₁ hW ht) (hC₁.inst t k) hu (ih₂ (.succ hW) ht) (hR.inst t (k + 1))
      (by rwa [hR.recLabels_inst])
  | @infProj Γ r C R A l w hk _ hCR _ hR hf ih₁ ih₂ =>
    intro t A₁ Γ₁ k Γ' hW ht
    have hf' : recFieldType? (r.inst t k) l (R.inst t k) = some (A.inst t k) := by
      rw [recFieldType?_inst _ _ _ hR, hf]; rfl
    exact .infProj hk (ih₁ hW ht) (RuleSet.DefEq.inst hCR (RuleSet.DefEq.refl _) k) (ih₂ hW ht)
      (hR.inst t k) hf'
  | chkRvalEmpty hk _ hD hC hw ih₁ =>
    intro t A Γ₁ k Γ' hW ht
    exact .chkRvalEmpty hk (ih₁ hW ht) (hD.inst t k)
      (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) hw
  | chkRvalConsHit hk _ hD hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro t A Γ₁ k Γ' hW ht
    have hr := ih₄ hW ht
    dsimp only [KJudgment.substTo] at hr
    rw [inst0_inst_hi] at hr
    exact .chkRvalConsHit hk (ih₁ hW ht) (hD.inst t k)
      (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) (ih₂ hW ht) (ih₃ hW ht) hr
  | chkRvalConsExtra hk _ hD hC _ hR hfresh _ hTT₀ _ hUT hu _ ih₁ ih₂ ih₃ ih₄ ih₅ =>
    intro t A Γ₁ k Γ' hW ht
    exact .chkRvalConsExtra hk (ih₁ hW ht) (hD.inst t k)
      (RuleSet.DefEq.inst hC (RuleSet.DefEq.refl _) k) (ih₂ hW ht) (hR.inst t k)
      (by rwa [hR.recLabels_inst]) (ih₃ hW ht) (RuleSet.DefEq.inst hTT₀ (RuleSet.DefEq.refl _) k)
      (ih₄ hW ht) (hUT.inst t k) hu (ih₅ hW ht)
  | @subRec Γ A B w w' fs fs' hk hA hB _ _ hw hsub _ ih₁ ih₂ ih₃ =>
    intro t A₀ Γ₁ k Γ' hW ht
    have h₁ := ih₁ hW ht
    have h₂ := ih₂ hW ht
    have hA' := RuleSet.DefEq.inst hA (RuleSet.DefEq.refl t) k
    have hB' := RuleSet.DefEq.inst hB (RuleSet.DefEq.refl t) k
    dsimp only [KJudgment.substTo] at h₁ h₂ ⊢
    simp only [inst_mkRecTy] at h₁ h₂ hA' hB'
    refine .subRec hk hA' hB' h₁ h₂ hw ?_ ?_
    · intro j l A' hj
      rw [instRec_getElem?, Option.map_eq_some_iff] at hj
      obtain ⟨⟨l₀, A'₀⟩, hj₀, heq⟩ := hj
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [instRec_labels]
      exact hsub j l₀ A'₀ hj₀
    · intro j l A' i A₁ hj hi
      rw [instRec_getElem?, Option.map_eq_some_iff] at hj hi
      obtain ⟨⟨l', A'₀⟩, hj₀, heq'⟩ := hj
      obtain ⟨⟨l₀, A₀'⟩, hi₀, heq⟩ := hi
      simp only [Prod.mk.injEq] at heq' heq
      obtain ⟨rfl, rfl⟩ := heq'
      obtain ⟨rfl, rfl⟩ := heq
      have hW' := Ctx.SubstAt.recTel fs hW
      have hih := ih₃ j l₀ A'₀ i A₀' hj₀ hi₀ hW' ht
      dsimp only [KJudgment.substTo] at hih
      have hile : i < fs.length := (List.getElem?_eq_some_iff.1 hi₀).1
      have hleft : (A₀'.liftN (fs.length - i) 0).inst t (k + fs.length) =
          (A₀'.inst t (k + i)).liftN ((instRec t fs k).length - i) 0 := by
        rw [instRec_length]
        have h1 : k + fs.length = (fs.length - i) + (k + i) := by omega
        rw [h1]
        exact (liftN_instN_lo (fs.length - i) A₀' t (k + i) 0 (Nat.zero_le _)).symm
      have hsubm : ∀ m < j, ∃ l, (fs'.map Prod.fst)[m]? = some l ∧ l ∈ fs.map Prod.fst := by
        intro m hm
        have hlt : m < fs'.length := Nat.lt_trans hm (List.getElem?_eq_some_iff.1 hj₀).1
        refine ⟨(fs'[m]).1, by simp [hlt], hsub m _ _ (List.getElem?_eq_getElem hlt)⟩
      have hright : (A'₀.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)).inst t
            (k + fs.length) =
          (A'₀.inst t (k + j)).rename
            (embedRen ((instRec t fs k).map Prod.fst) ((instRec t fs' k).map Prod.fst) j) := by
        rw [instRec_labels, instRec_labels]
        simpa [List.length_map] using
          inst_rename_embedRen (ls := fs.map Prod.fst) (ls' := fs'.map Prod.fst) hsubm A'₀ t k
      rw [hleft, hright] at hih
      exact hih
  | chkClassMem hk _ hD hT hc ih₁ =>
    intro t A Γ₁ k Γ' hW ht
    exact .chkClassMem hk (ih₁ hW ht) (hD.inst t k)
      (RuleSet.DefEq.inst hT (RuleSet.DefEq.refl _) k) hc
  | subClassSet hk hA hB hc hcum hℓ =>
    intro t A Γ₁ k Γ' hW ht
    exact .subClassSet hk (RuleSet.DefEq.inst hA (RuleSet.DefEq.refl _) k)
      (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl _) k) hc hcum hℓ
  | subClassVar hk hc _ _ hDc hBe ih₁ ih₂ =>
    intro t A Γ₁ k Γ' hW ht
    exact .subClassVar hk hc (ih₁ hW ht) (ih₂ hW ht)
      (RuleSet.DefEq.inst hDc (RuleSet.DefEq.refl _) k)
      (RuleSet.DefEq.inst hBe (RuleSet.DefEq.refl _) k)
  | subRef hk hr hl hl' hA hB hR hR' hcs hcs' hin hin' _ _ _ hanc ih₁ ih₂ ih₃ =>
    intro t A Γ₁ k Γ' hW ht
    have hA' := RuleSet.DefEq.inst hA (RuleSet.DefEq.refl t) k
    have hB' := RuleSet.DefEq.inst hB (RuleSet.DefEq.refl t) k
    simp only [inst_mkRefs] at hA' hB'
    exact .subRef hk hr hl hl' hA' hB' (hR.inst t k) (hR'.inst t k) hcs hcs' hin hin'
      (ih₁ hW ht) (ih₂ hW ht) (ih₃ hW ht) hanc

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
  obtain ⟨D, ℓ, hD, hDℓ⟩ := ha.expected_wf
  exact .infAnn hD hDℓ ha

/-- Substitution of an annotated term for the innermost variable
(`lem:mltt-k0-annotated` (2)). -/
theorem Chk.subst_ann (hE : E.ClosedTypes) {Γ : Ctx} {A a b B : Term}
    (h : Chk E S U k1 (A :: Γ) b B) (ha : Chk E S U k1 Γ a A) :
    Chk E S U k1 Γ (b.inst (ann a A)) (B.inst (ann a A)) :=
  h.subst₀ hE ha.inf_ann

end Eigenius
