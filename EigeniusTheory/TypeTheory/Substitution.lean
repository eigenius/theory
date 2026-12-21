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
theorem Ctx.InsertAt.recTel {B : Term} {Γ₁ : Ctx} :
    ∀ (fs : List (Name × Term)) {k : Nat} {Γ Γ' : Ctx}, Ctx.InsertAt B Γ₁ k Γ Γ' →
      Ctx.InsertAt B Γ₁ (k + fs.length) (Term.recTel fs ++ Γ)
        (Term.recTel (Term.liftRec 1 fs k) ++ Γ')
  | [], _, _, _, hW => hW
  | (_, A) :: fs, k, Γ, Γ', hW => by
    simp only [Term.recTel, Term.liftRec, List.append_assoc, List.singleton_append,
      List.length_cons]
    have h := Ctx.InsertAt.recTel fs (Ctx.InsertAt.succ (A := A) hW)
    rwa [show k + 1 + fs.length = k + (fs.length + 1) by omega] at h

theorem Ctx.SubstAt.recTel {a A₀ : Term} {Γ₁ : Ctx} :
    ∀ (fs : List (Name × Term)) {k : Nat} {Γ Γ' : Ctx}, Ctx.SubstAt a A₀ Γ₁ k Γ Γ' →
      Ctx.SubstAt a A₀ Γ₁ (k + fs.length) (Term.recTel fs ++ Γ)
        (Term.recTel (Term.instRec a fs k) ++ Γ')
  | [], _, _, _, hW => hW
  | (_, A) :: fs, k, Γ, Γ', hW => by
    simp only [Term.recTel, Term.instRec, List.append_assoc, List.singleton_append,
      List.length_cons]
    have h := Ctx.SubstAt.recTel fs (Ctx.SubstAt.succ (C := A) hW)
    rwa [show k + 1 + fs.length = k + (fs.length + 1) by omega] at h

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
  | subJoinL hj _ _ hB' _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .subJoinL hj (ih₁ hW hB) (ih₂ hW hB) (hB'.liftN 1 k) (ih₃ hW hB) (ih₄ hW hB)
  | subSing hs _ _ hB' _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .subSing hs (ih₁ hW hB) (ih₂ hW hB) (hB'.liftN 1 k) (ih₃ hW hB)
  | recEmptyF _ hw ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .recEmptyF (ih hW hB) hw
  | recConsF _ hu _ hR hmem ih₁ ih₂ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .recConsF (ih₁ hW hB) hu (ih₂ (.succ hW) hB) (hR.liftN 1 (k + 1))
      (by rwa [recLabels_liftN])
  | rvalEmpty _ hw ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .rvalEmpty (ih hW hB) hw
  | rvalConsHit _ _ _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ ℓ k Γ' hW hB
    have hr := ih₂ hW hB
    dsimp only [Judgment.weakenTo] at hr
    rw [liftN_inst_hi] at hr
    exact .rvalConsHit (ih₁ hW hB) hr (ih₃ hW hB)
  | rvalConsExtra _ _ hu _ hR hmem ih₁ ih₂ ih₃ =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .rvalConsExtra (ih₁ hW hB) (ih₂ hW hB) hu (ih₃ hW hB) (hR.liftN 1 k)
      (by rwa [recLabels_liftN])
  | @recE Γ r R A l w _ hR hf ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    have hf' : recFieldType? (r.liftN 1 k) l (R.liftN 1 k) = some (A.liftN 1 k) := by
      rw [recFieldType?_liftN, hf]; rfl
    exact .recE (ih hW hB) (hR.liftN 1 k) hf'
  | @subRec Γ w w' fs fs' _ _ hw hsub _ ih₁ ih₂ ih₃ =>
    intro B Γ₁ ℓ k Γ' hW hB
    have h₁ := ih₁ hW hB
    have h₂ := ih₂ hW hB
    dsimp only [Judgment.weakenTo] at h₁ h₂ ⊢
    simp only [liftN_mkRecTy] at h₁ h₂ ⊢
    refine .subRec h₁ h₂ hw ?_ ?_
    · intro j l A' hj
      rw [liftRec_getElem?, Option.map_eq_some_iff] at hj
      obtain ⟨⟨l₀, A₀⟩, hj₀, heq⟩ := hj
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [liftRec_labels]
      exact hsub j l₀ A₀ hj₀
    · intro j l A' i A hj hi
      rw [liftRec_getElem?, Option.map_eq_some_iff] at hj hi
      obtain ⟨⟨l', A'₀⟩, hj₀, heq'⟩ := hj
      obtain ⟨⟨l₀, A₀⟩, hi₀, heq⟩ := hi
      simp only [Prod.mk.injEq] at heq' heq
      obtain ⟨rfl, rfl⟩ := heq'
      obtain ⟨rfl, rfl⟩ := heq
      have hW' := Ctx.InsertAt.recTel fs hW
      have hih := ih₃ j l₀ A'₀ i A₀ hj₀ hi₀ hW' hB
      dsimp only [Judgment.weakenTo] at hih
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
  | classMem _ hc ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .classMem (ih hW hB) hc
  | subClassSet _ hc ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .subClassSet (ih hW hB) hc
  | subClassVar hc _ ih =>
    intro B Γ₁ ℓ k Γ' hW hB
    exact .subClassVar hc (ih hW hB)
  | subRef hr hl hl' hR hR' hcs hcs' hC hC' _ _ _ hanc ih₁ ih₂ ih₃ =>
    intro B Γ₁ ℓ k Γ' hW hB
    dsimp only [Judgment.weakenTo]
    simp only [liftN_mkRefs]
    exact .subRef hr hl hl' (hR.liftN 1 k) (hR'.liftN 1 k) hcs hcs' hC hC'
      (ih₁ hW hB) (ih₂ hW hB) (ih₃ hW hB) hanc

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
  | subJoinL hj _ _ hB _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro a A Γ₁ k Γ' hW ha
    exact .subJoinL hj (ih₁ hW ha) (ih₂ hW ha) (hB.inst a k) (ih₃ hW ha) (ih₄ hW ha)
  | subSing hs _ _ hB _ ih₁ ih₂ ih₃ =>
    intro a A Γ₁ k Γ' hW ha
    exact .subSing hs (ih₁ hW ha) (ih₂ hW ha) (hB.inst a k) (ih₃ hW ha)
  | recEmptyF _ hw ih =>
    intro a A Γ₁ k Γ' hW ha
    exact .recEmptyF (ih hW ha) hw
  | recConsF _ hu _ hR hmem ih₁ ih₂ =>
    intro a A Γ₁ k Γ' hW ha
    exact .recConsF (ih₁ hW ha) hu (ih₂ (.succ hW) ha) (hR.inst a (k + 1))
      (by rwa [hR.recLabels_inst])
  | rvalEmpty _ hw ih =>
    intro a A Γ₁ k Γ' hW ha
    exact .rvalEmpty (ih hW ha) hw
  | rvalConsHit _ _ _ ih₁ ih₂ ih₃ =>
    intro a A Γ₁ k Γ' hW ha
    have hr := ih₂ hW ha
    dsimp only [Judgment.substTo] at hr
    rw [inst0_inst_hi] at hr
    exact .rvalConsHit (ih₁ hW ha) hr (ih₃ hW ha)
  | rvalConsExtra _ _ hu _ hR hmem ih₁ ih₂ ih₃ =>
    intro a A Γ₁ k Γ' hW ha
    exact .rvalConsExtra (ih₁ hW ha) (ih₂ hW ha) hu (ih₃ hW ha) (hR.inst a k)
      (by rwa [hR.recLabels_inst])
  | @recE Γ r R A l w _ hR hf ih =>
    intro a A₁ Γ₁ k Γ' hW ha
    have hf' : recFieldType? (r.inst a k) l (R.inst a k) = some (A.inst a k) := by
      rw [recFieldType?_inst _ _ _ hR, hf]; rfl
    exact .recE (ih hW ha) (hR.inst a k) hf'
  | @subRec Γ w w' fs fs' _ _ hw hsub _ ih₁ ih₂ ih₃ =>
    intro a A₀ Γ₁ k Γ' hW ha
    have h₁ := ih₁ hW ha
    have h₂ := ih₂ hW ha
    dsimp only [Judgment.substTo] at h₁ h₂ ⊢
    simp only [inst_mkRecTy] at h₁ h₂ ⊢
    refine .subRec h₁ h₂ hw ?_ ?_
    · intro j l A' hj
      rw [instRec_getElem?, Option.map_eq_some_iff] at hj
      obtain ⟨⟨l₀, A'₀⟩, hj₀, heq⟩ := hj
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [instRec_labels]
      exact hsub j l₀ A'₀ hj₀
    · intro j l A' i A hj hi
      rw [instRec_getElem?, Option.map_eq_some_iff] at hj hi
      obtain ⟨⟨l', A'₀⟩, hj₀, heq'⟩ := hj
      obtain ⟨⟨l₀, A₀'⟩, hi₀, heq⟩ := hi
      simp only [Prod.mk.injEq] at heq' heq
      obtain ⟨rfl, rfl⟩ := heq'
      obtain ⟨rfl, rfl⟩ := heq
      have hW' := Ctx.SubstAt.recTel fs hW
      have hih := ih₃ j l₀ A'₀ i A₀' hj₀ hi₀ hW' ha
      dsimp only [Judgment.substTo] at hih
      have hile : i < fs.length := (List.getElem?_eq_some_iff.1 hi₀).1
      have hleft : (A₀'.liftN (fs.length - i) 0).inst a (k + fs.length) =
          (A₀'.inst a (k + i)).liftN ((instRec a fs k).length - i) 0 := by
        rw [instRec_length]
        have h1 : k + fs.length = (fs.length - i) + (k + i) := by omega
        rw [h1]
        exact (liftN_instN_lo (fs.length - i) A₀' a (k + i) 0 (Nat.zero_le _)).symm
      have hsubm : ∀ m < j, ∃ l, (fs'.map Prod.fst)[m]? = some l ∧ l ∈ fs.map Prod.fst := by
        intro m hm
        have hlt : m < fs'.length := Nat.lt_trans hm (List.getElem?_eq_some_iff.1 hj₀).1
        refine ⟨(fs'[m]).1, by simp [hlt], hsub m _ _ (List.getElem?_eq_getElem hlt)⟩
      have hright : (A'₀.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)).inst a
            (k + fs.length) =
          (A'₀.inst a (k + j)).rename
            (embedRen ((instRec a fs k).map Prod.fst) ((instRec a fs' k).map Prod.fst) j) := by
        rw [instRec_labels, instRec_labels]
        simpa [List.length_map] using
          inst_rename_embedRen (ls := fs.map Prod.fst) (ls' := fs'.map Prod.fst) hsubm A'₀ a k
      rw [hleft, hright] at hih
      exact hih
  | classMem _ hc ih =>
    intro a A Γ₁ k Γ' hW ha
    exact .classMem (ih hW ha) hc
  | subClassSet _ hc ih =>
    intro a A Γ₁ k Γ' hW ha
    exact .subClassSet (ih hW ha) hc
  | subClassVar hc _ ih =>
    intro a A Γ₁ k Γ' hW ha
    exact .subClassVar hc (ih hW ha)
  | subRef hr hl hl' hR hR' hcs hcs' hC hC' _ _ _ hanc ih₁ ih₂ ih₃ =>
    intro a A Γ₁ k Γ' hW ha
    dsimp only [Judgment.substTo]
    simp only [inst_mkRefs]
    exact .subRef hr hl hl' (hR.inst a k) (hR'.inst a k) hcs hcs' hC hC'
      (ih₁ hW ha) (ih₂ hW ha) (ih₃ hW ha) hanc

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
