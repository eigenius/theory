module

public import EigeniusTheory.TypeTheory.Substitution
public import Mathlib.Data.List.Induction

/-!
# Telescopes: well-formedness, weakening, and application to variables

Chapter 2, Section 2.6 (the types of `def:mltt-recursor`).

The derived types of an inductive declaration are built from telescopes, `Π` over a context,
and from constants applied to the variables of telescopes. This module provides the typing
lemmas these constructions need: `Π` over a telescope is a type when the telescope is well
formed and its body is a type, and conversely; weakening by a telescope inserted in the middle
of a context, which lifts the entries above the insertion at their depths (`liftTele`); a term
of a `Π`-telescope type applied to the variables of the telescope, in the context that the
telescope extends; arguments typed against a telescope (`ArgsTyped`), each against its entry
instantiated by the earlier ones, and the application to such arguments, whose type is the
instance of the result; and the substitution of the variables of a telescope, which lifts
(`instRevAt_varsFrom`). Judgments are also monotone in the number of level parameters in
scope.
-/

@[expose] public section

namespace Eigenius

open Term

/-! ### Telescopes and variables -/

namespace Term

theorem pis_append : ∀ (Θ₁ Θ₂ : List Term) (T : Term), pis (Θ₁ ++ Θ₂) T = pis Θ₂ (pis Θ₁ T)
  | [], _, _ => rfl
  | A :: Θ₁, Θ₂, T => by rw [List.cons_append, pis_cons, pis_append Θ₁ Θ₂, pis_cons]

theorem pis_append_singleton (Θ : List Term) (A T : Term) :
    pis (Θ ++ [A]) T = pi A (pis Θ T) := by
  rw [pis_append]; rfl

theorem varsFrom_succ (k n : Nat) : varsFrom k (n + 1) = bvar (n + k) :: varsFrom k n := by
  simp [varsFrom, List.range_succ]

theorem varsFrom_succ' (k : Nat) : ∀ n : Nat, varsFrom k (n + 1) = varsFrom (k + 1) n ++ [bvar k]
  | 0 => by simp [varsFrom]
  | n + 1 => by
    rw [varsFrom_succ, varsFrom_succ' k n, varsFrom_succ, List.cons_append]
    congr 2
    omega

theorem varsFrom_add (k m n : Nat) : varsFrom k (m + n) = varsFrom (k + n) m ++ varsFrom k n := by
  induction m with
  | zero => simp [varsFrom]
  | succ m ih =>
    rw [Nat.add_right_comm, varsFrom_succ, ih, varsFrom_succ, List.cons_append]
    congr 2
    omega

theorem varsFrom_getElem (k n j : Nat) (hj : j < n) :
    (varsFrom k n)[j]'(by simp [hj]) = bvar (n - 1 - j + k) := by
  simp [varsFrom, List.getElem_reverse, List.getElem_range]

theorem liftN_mkApp (n k : Nat) : ∀ (f : Term) (as : List Term),
    (mkApp f as).liftN n k = mkApp (f.liftN n k) (as.map (liftN n · k))
  | _, [] => rfl
  | f, a :: as => by rw [mkApp, liftN_mkApp n k (app f a) as, List.map_cons, mkApp]; rfl

theorem map_liftN_varsFrom_of_le {n j m k : Nat} (h : k ≤ j) :
    (varsFrom j m).map (liftN n · k) = varsFrom (j + n) m := by
  simp only [varsFrom, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Term.liftN, liftVar_le (show k ≤ i + j by omega)]
  congr 1
  omega

theorem map_liftN_varsFrom_of_ge {n j m k : Nat} (h : j + m ≤ k) :
    (varsFrom j m).map (liftN n · k) = varsFrom j m := by
  simp only [varsFrom, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp, Term.liftN, liftVar_lt (show i + j < k by omega)]

theorem liftTele_zero (k : Nat) : ∀ Θ : List Term, liftTele 0 k Θ = Θ
  | [] => rfl
  | B :: Θ => by rw [liftTele_cons, liftN_zero, liftTele_zero k Θ]

theorem liftTele_liftTele' {n₁ n₂ k₁ k₂ : Nat} (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ n₁ + k₁) :
    ∀ Θ : List Term, liftTele n₂ k₂ (liftTele n₁ k₁ Θ) = liftTele (n₁ + n₂) k₁ Θ
  | [] => rfl
  | B :: Θ => by
    rw [liftTele_cons, liftTele_cons, liftTele_length, liftTele_liftTele' h₁ h₂ Θ,
      liftN'_liftN' (by omega) (by omega)]
    rfl

theorem liftTele_liftTele (n₁ n₂ k : Nat) (Θ : List Term) :
    liftTele n₂ k (liftTele n₁ k Θ) = liftTele (n₁ + n₂) k Θ :=
  liftTele_liftTele' (Nat.le_refl _) (Nat.le_add_left _ _) Θ

theorem liftTele_getElem (n k : Nat) : ∀ (Γ : List Term) (i : Nat) (hi : i < Γ.length),
    (liftTele n k Γ)[i]'(by simp [hi]) = Γ[i].liftN n (k + (Γ.length - 1 - i))
  | B :: Γ, 0, _ => by simp
  | B :: Γ, i + 1, hi => by
    have hi' : i < Γ.length := by simpa using hi
    have e : k + ((B :: Γ).length - 1 - (i + 1)) = k + (Γ.length - 1 - i) := by simp; omega
    simp only [liftTele_cons, List.getElem_cons_succ, e]
    exact liftTele_getElem n k Γ i hi'

/-- `Π` over a telescope, lifted. -/
theorem liftN_pis (n k : Nat) : ∀ (Θ : List Term) (T : Term),
    (pis Θ T).liftN n k = pis (liftTele n k Θ) (T.liftN n (k + Θ.length))
  | [], T => by simp
  | B :: Θ, T => by
    rw [pis_cons, liftN_pis n k Θ, liftTele_cons, pis_cons, List.length_cons]
    rfl

/-- Level substitution by the parameters in scope is the identity on a term whose levels are
well formed. -/
theorem instL_params {n : Nat} : ∀ {t : Term}, t.LevelWF n → t.instL (Level.params n) = t
  | bvar _, _ => rfl
  | sort ℓ, h => by simp only [Term.instL, Level.inst_id h]
  | const c ls, h => by
    simp only [Term.instL]
    rw [List.map_congr_left (fun l hl ↦ Level.inst_id (h l hl)), List.map_id']
  | pi A B, ⟨hA, hB⟩ => by simp only [Term.instL, instL_params hA, instL_params hB]
  | lam A b, ⟨hA, hb⟩ => by simp only [Term.instL, instL_params hA, instL_params hb]
  | app f a, ⟨hf, ha⟩ => by simp only [Term.instL, instL_params hf, instL_params ha]
  | sigma A B, ⟨hA, hB⟩ => by simp only [Term.instL, instL_params hA, instL_params hB]
  | pair a b, ⟨ha, hb⟩ => by simp only [Term.instL, instL_params ha, instL_params hb]
  | fst p, h => by simp only [Term.instL, instL_params (t := p) h]
  | snd p, h => by simp only [Term.instL, instL_params (t := p) h]
  | ident A a b, ⟨hA, ha, hb⟩ => by
    simp only [Term.instL, instL_params hA, instL_params ha, instL_params hb]
  | refl a, h => by simp only [Term.instL, instL_params (t := a) h]
  | jelim x C d b q, ⟨hx, hC, hd, hb, hq⟩ => by
    simp only [Term.instL, instL_params hx, instL_params hC, instL_params hd, instL_params hb,
      instL_params hq]
  | ann a A, ⟨ha, hA⟩ => by simp only [Term.instL, instL_params ha, instL_params hA]
  | recEmpty _, h => by simp only [Term.instL, Level.inst_id h]
  | recCons _ A R, ⟨hA, hR⟩ => by simp only [Term.instL, instL_params hA, instL_params hR]
  | rvalEmpty, _ => rfl
  | rvalCons _ a r, ⟨ha, hr⟩ => by simp only [Term.instL, instL_params ha, instL_params hr]
  | proj r _, h => by simp only [Term.instL, instL_params (t := r) h]

/-- Instantiation preserves well-formedness of levels. -/
theorem LevelWF.inst {U : Nat} {a : Term} (ha : a.LevelWF U) : ∀ {e : Term}, e.LevelWF U →
    ∀ k, (e.inst a k).LevelWF U
  | bvar i, _, k => by
    simp only [Term.inst, instVar]
    split_ifs
    · trivial
    · exact levelWF_liftN.mpr ha
    · trivial
  | sort _, h, _ => h
  | const _ _, h, _ => h
  | pi A B, ⟨hA, hB⟩, k => ⟨LevelWF.inst ha hA k, LevelWF.inst ha hB (k + 1)⟩
  | lam A b, ⟨hA, hb⟩, k => ⟨LevelWF.inst ha hA k, LevelWF.inst ha hb (k + 1)⟩
  | app f b, ⟨hf, hb⟩, k => ⟨LevelWF.inst ha hf k, LevelWF.inst ha hb k⟩
  | sigma A B, ⟨hA, hB⟩, k => ⟨LevelWF.inst ha hA k, LevelWF.inst ha hB (k + 1)⟩
  | pair b c, ⟨hb, hc⟩, k => ⟨LevelWF.inst ha hb k, LevelWF.inst ha hc k⟩
  | fst p, h, k => LevelWF.inst ha (e := p) h k
  | snd p, h, k => LevelWF.inst ha (e := p) h k
  | ident A b c, ⟨hA, hb, hc⟩, k =>
    ⟨LevelWF.inst ha hA k, LevelWF.inst ha hb k, LevelWF.inst ha hc k⟩
  | refl b, h, k => LevelWF.inst ha (e := b) h k
  | jelim x C d b q, ⟨hx, hC, hd, hb, hq⟩, k =>
    ⟨LevelWF.inst ha hx k, LevelWF.inst ha hC k, LevelWF.inst ha hd k, LevelWF.inst ha hb k,
      LevelWF.inst ha hq k⟩
  | ann b A, ⟨hb, hA⟩, k => ⟨LevelWF.inst ha hb k, LevelWF.inst ha hA k⟩
  | recEmpty _, h, _ => h
  | recCons _ A R, ⟨hA, hR⟩, k => ⟨LevelWF.inst ha hA k, LevelWF.inst ha hR (k + 1)⟩
  | rvalEmpty, _, _ => trivial
  | rvalCons _ b r, ⟨hb, hr⟩, k => ⟨LevelWF.inst ha hb k, LevelWF.inst ha hr k⟩
  | proj r _, h, k => LevelWF.inst ha (e := r) h k

/-- Substituting the variables of a telescope, seen from under `L` binders, for the variables
of a term closed under them lifts the term by `L` at the depth. -/
theorem instRevAt_varsFrom {t : Term} : ∀ {p k L : Nat}, ClosedN t (k + p) →
    instRevAt t (varsFrom L p) k = t.liftN L k
  | 0, k, L, h => by
    simp only [varsFrom, List.range_zero, List.reverse_nil, List.map_nil, instRevAt_nil]
    exact (h.liftN_eq (Nat.le_refl _)).symm
  | p + 1, k, L, h => by
    rw [varsFrom_succ', instRevAt_append_singleton,
      instRevAt_varsFrom (show ClosedN t (k + 1 + p) by rwa [Nat.add_right_comm]),
      inst_liftN_succ_bvar]

theorem instRev_varsFrom_append {t : Term} {p L : Nat} {bs : List Term}
    (h : ClosedN t (bs.length + p)) :
    instRev t (varsFrom L p ++ bs) = instRev (t.liftN L bs.length) bs := by
  rw [instRev_eq_instRevAt, instRevAt_append, Nat.zero_add, instRevAt_varsFrom h,
    instRev_eq_instRevAt]

/-- `Π` over a telescope, instantiated at the base. -/
theorem inst_pis (a : Term) : ∀ (Θ : List Term) (T : Term),
    (pis Θ T).inst a = pis (instTele a Θ) (T.inst a Θ.length)
  | [], T => rfl
  | B :: Θ, T => by
    rw [pis_cons, inst_pis a Θ, instTele_cons, pis_cons, List.length_cons]
    rfl

end Term

/-! ### Level parameters in scope -/

/-- Well-formedness of levels is monotone in the number of parameters in scope. -/
theorem Level.WF.mono {U U' : Nat} (h : U ≤ U') : ∀ {l : Level}, l.WF U → l.WF U'
  | .zero, _ => trivial
  | .succ l, hl => Level.WF.mono h (l := l) hl
  | .max _ _, ⟨h₁, h₂⟩ => ⟨Level.WF.mono h h₁, Level.WF.mono h h₂⟩
  | .imax _ _, ⟨h₁, h₂⟩ => ⟨Level.WF.mono h h₁, Level.WF.mono h h₂⟩
  | .param _, hi => Nat.lt_of_lt_of_le hi h

variable {E : Env} {S : RuleSet} {U : Nat}

/-- Judgments are monotone in the number of level parameters in scope. -/
theorem Derivable.monoU {U' : Nat} (hU : U ≤ U') {j : Judgment} (h : Derivable E S U j) :
    Derivable E S U' j := by
  induction h with
  | empty => exact .empty
  | ext _ ih => exact .ext ih
  | var _ hi ih => exact .var ih hi
  | conv _ hAB _ ih₁ ih₂ => exact .conv ih₁ hAB ih₂
  | sub _ _ _ ih₁ ih₂ ih₃ => exact .sub ih₁ ih₂ ih₃
  | sort _ hℓ ih => exact .sort ih (hℓ.mono hU)
  | const _ hc hlen hls ih => exact .const ih hc hlen (fun l hl ↦ (hls l hl).mono hU)
  | piF _ _ ih₁ ih₂ => exact .piF ih₁ ih₂
  | piI _ ih => exact .piI ih
  | piE _ _ ih₁ ih₂ => exact .piE ih₁ ih₂
  | sigmaF _ _ ih₁ ih₂ => exact .sigmaF ih₁ ih₂
  | sigmaI _ _ _ ih₁ ih₂ ih₃ => exact .sigmaI ih₁ ih₂ ih₃
  | sigmaE₁ _ ih => exact .sigmaE₁ ih
  | sigmaE₂ _ ih => exact .sigmaE₂ ih
  | ann _ _ ih₁ ih₂ => exact .ann ih₁ ih₂
  | idF _ _ _ ih₁ ih₂ ih₃ => exact .idF ih₁ ih₂ ih₃
  | idI _ ih => exact .idI ih
  | idE _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact .idE ih₁ ih₂ ih₃ ih₄
  | subConv hAB _ _ ih₁ ih₂ => exact .subConv hAB ih₁ ih₂
  | subCum _ hmn hm hn ih => exact .subCum ih hmn (hm.mono hU) (hn.mono hU)
  | subTrans _ _ _ ih₁ ih₂ ih₃ => exact .subTrans ih₁ ih₂ ih₃
  | subPi hAA _ _ _ ih₁ ih₂ ih₃ => exact .subPi hAA ih₁ ih₂ ih₃
  | subClassEnt _ hC ih => exact .subClassEnt ih hC
  | subClassSub _ hC ih => exact .subClassSub ih hC
  | singI hs _ _ ih₁ ih₂ => exact .singI hs ih₁ ih₂
  | subJoinI hj _ _ hT ih₁ ih₂ => exact .subJoinI hj ih₁ ih₂ hT
  | subJoinL hj _ _ hB _ _ ih₁ ih₂ ih₃ ih₄ => exact .subJoinL hj ih₁ ih₂ hB ih₃ ih₄
  | subSing hs _ _ hB _ ih₁ ih₂ ih₃ => exact .subSing hs ih₁ ih₂ hB ih₃
  | recEmptyF _ hw ih => exact .recEmptyF ih (hw.mono hU)
  | recConsF _ hu _ hR hmem ih₁ ih₂ => exact .recConsF ih₁ hu ih₂ hR hmem
  | rvalEmpty _ hw ih => exact .rvalEmpty ih (hw.mono hU)
  | rvalConsHit _ _ _ ih₁ ih₂ ih₃ => exact .rvalConsHit ih₁ ih₂ ih₃
  | rvalConsExtra _ _ hu _ hR hmem ih₁ ih₂ ih₃ => exact .rvalConsExtra ih₁ ih₂ hu ih₃ hR hmem
  | recE _ hR hf ih => exact .recE ih hR hf
  | subRec _ _ hw hsub _ ih₁ ih₂ ih₃ => exact .subRec ih₁ ih₂ hw hsub ih₃
  | classMem _ hc ih => exact .classMem ih hc
  | subClassSet _ hc ih => exact .subClassSet ih hc
  | subClassVar hc _ ih => exact .subClassVar hc ih
  | subRef hr hl hl' hR hR' hcs hcs' hC hC' _ _ _ hanc ih₁ ih₂ ih₃ =>
    exact .subRef hr (hl.mono hU) (hl'.mono hU) hR hR' hcs hcs' hC hC' ih₁ ih₂ ih₃ hanc

/-- The variable at position `i` has the entry there, lifted over the entries above it. -/
theorem Ctx.Lookup.of_getElem : ∀ (Γ : Ctx) (i : Nat) (hi : i < Γ.length),
    Γ.Lookup i (Γ[i].liftN (i + 1))
  | A :: Γ, 0, _ => .zero
  | A :: Γ, i + 1, hi => by
    have h := Ctx.Lookup.of_getElem Γ i (by simpa using hi)
    rw [List.getElem_cons_succ, liftN_succ]
    exact .succ h

theorem Ctx.Lookup.levelWF {Γ : Ctx} (hΓ : ∀ A ∈ Γ, A.LevelWF U) :
    ∀ {i : Nat} {A : Term}, Γ.Lookup i A → A.LevelWF U := by
  intro i A h
  induction h with
  | zero => exact levelWF_liftN.mpr (hΓ _ (List.mem_cons_self ..))
  | succ _ ih => exact levelWF_liftN.mpr (ih fun B hB ↦ hΓ B (List.mem_cons_of_mem _ hB))

/-- The levels of every term of a derivable judgment are well formed in scope. -/
def Judgment.LevelWFMotive (U : Nat) : Judgment → Prop
  | .ctx Γ => ∀ A ∈ Γ, A.LevelWF U
  | .typ Γ a A => (∀ B ∈ Γ, B.LevelWF U) ∧ a.LevelWF U ∧ A.LevelWF U
  | .sub Γ A B => (∀ C ∈ Γ, C.LevelWF U) ∧ A.LevelWF U ∧ B.LevelWF U

theorem Derivable.levelWF {j : Judgment} (h : Derivable E S U j) : j.LevelWFMotive U := by
  induction h with
  | empty => intro A hA; simp at hA
  | ext _ ih =>
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact ih.2.1
    · exact ih.1 B hB
  | var _ hi ih => exact ⟨ih, trivial, Ctx.Lookup.levelWF ih hi⟩
  | conv _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₁.2.1, ih₂.2.1⟩
  | sub _ _ _ ih₁ _ ih₃ => exact ⟨ih₁.1, ih₁.2.1, ih₃.2.1⟩
  | sort _ hℓ ih => exact ⟨ih, hℓ, hℓ⟩
  | const _ _ _ hls ih => exact ⟨ih, hls, LevelWF.instL hls⟩
  | piF _ _ ih₁ ih₂ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1⟩, ⟨ih₁.2.2, ih₂.2.2⟩⟩
  | piI _ ih =>
    exact ⟨fun C hC ↦ ih.1 C (List.mem_cons_of_mem _ hC),
      ⟨ih.1 _ (List.mem_cons_self ..), ih.2.1⟩, ⟨ih.1 _ (List.mem_cons_self ..), ih.2.2⟩⟩
  | piE _ _ ih₁ ih₂ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1⟩, LevelWF.inst ih₂.2.1 ih₁.2.2.2 0⟩
  | sigmaF _ _ ih₁ ih₂ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1⟩, ⟨ih₁.2.2, ih₂.2.2⟩⟩
  | sigmaI _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1⟩, ⟨ih₁.2.2, ih₃.2.1⟩⟩
  | sigmaE₁ _ ih => exact ⟨ih.1, ih.2.1, ih.2.2.1⟩
  | sigmaE₂ _ ih => exact ⟨ih.1, ih.2.1, LevelWF.inst (a := Term.fst _) ih.2.1 ih.2.2.2 0⟩
  | ann _ _ ih₁ ih₂ => exact ⟨ih₁.1, ⟨ih₂.2.1, ih₁.2.1⟩, ih₁.2.1⟩
  | idF _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1, ih₃.2.1⟩, trivial⟩
  | idI _ ih => exact ⟨ih.1, ih.2.1, ⟨ih.2.2, ih.2.1, ih.2.1⟩⟩
  | idE _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact ⟨ih₁.1, ⟨ih₄.2.2.2.1, ih₁.2.1, ih₂.2.1, ih₃.2.1, ih₄.2.1⟩,
      ⟨⟨ih₁.2.1, ih₃.2.1⟩, ih₄.2.1⟩⟩
  | subConv _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₁.2.1, ih₂.2.1⟩
  | subCum _ _ hm hn ih => exact ⟨ih, hm, hn⟩
  | subTrans _ _ _ ih₁ _ ih₃ => exact ⟨ih₁.1, ih₁.2.1, ih₃.2.2⟩
  | subPi _ _ _ _ _ ih₂ ih₃ => exact ⟨ih₂.1, ih₂.2.1, ih₃.2.1⟩
  | subClassEnt _ _ ih => exact ⟨ih, by simp [Term.LevelWF], by simp [Term.LevelWF]⟩
  | subClassSub _ _ ih => exact ⟨ih, by simp [Term.LevelWF], by simp [Term.LevelWF]⟩
  | singI _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₁.2.1, Term.levelWF_mkSing ih₂.2.2 ih₁.2.2 ih₁.2.1⟩
  | subJoinI _ _ _ hT ih₁ ih₂ =>
    exact ⟨ih₁.1, Term.of_eq_or (P := fun X ↦ X.LevelWF U) hT ih₁.2.1 ih₂.2.1,
      Term.levelWF_mkJoin ih₁.2.2 ih₁.2.1 ih₂.2.1⟩
  | subJoinL _ _ _ _ _ _ ih₁ ih₂ ih₃ _ =>
    exact ⟨ih₁.1, Term.levelWF_mkJoin ih₁.2.2 ih₁.2.1 ih₂.2.1, ih₃.2.2⟩
  | subSing _ _ _ _ _ ih₁ ih₂ ih₃ =>
    exact ⟨ih₁.1, Term.levelWF_mkSing ih₂.2.2 ih₁.2.2 ih₁.2.1, ih₃.2.2⟩
  | recEmptyF _ hw ih => exact ⟨ih, hw, hw⟩
  | recConsF _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1⟩, ih₂.2.2⟩
  | rvalEmpty _ hw ih => exact ⟨ih, trivial, hw⟩
  | rvalConsHit _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1⟩, ih₃.2.1⟩
  | rvalConsExtra _ _ _ _ _ _ ih₁ _ ih₃ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₃.2.1⟩, ih₃.2.2⟩
  | @recE Γ r R A l w _ hR hf ih =>
    refine ⟨ih.1, ih.2.1, ?_⟩
    have haux : ∀ (R : Term) (es : List Term) (A : Term),
        R.LevelWF U → (∀ e ∈ es, e.LevelWF U) → recFieldTypeAux r l es R = some A →
        A.LevelWF U := by
      intro R
      induction R with
      | recCons k B R' ihB ihR' =>
        intro es A hwf hes h
        simp only [recFieldTypeAux] at h
        split_ifs at h with heq
        · obtain rfl := Option.some.inj h
          have hinst : ∀ (t : Term) (es : List Term),
              t.LevelWF U → (∀ e ∈ es, e.LevelWF U) → (t.instList es).LevelWF U := by
            intro t es
            induction es generalizing t with
            | nil => intro ht _; exact ht
            | cons e es ihe =>
              intro ht he
              exact ihe _ (LevelWF.inst (he e (List.mem_cons_self ..)) ht _)
                fun x hx ↦ he x (List.mem_cons_of_mem _ hx)
          exact hinst B es hwf.1 hes
        · exact ihR' _ A hwf.2 (fun e he ↦ by
            rcases List.mem_append.1 he with he | he
            · exact hes e he
            · simp only [List.mem_singleton] at he; subst he; exact ih.2.1) h
      | _ => intro _ _ _ _ h; simp [recFieldTypeAux] at h
    exact haux R [] A ih.2.2 (fun _ h ↦ nomatch h) hf
  | subRec _ _ _ _ _ ih₁ ih₂ _ => exact ⟨ih₁.1, ih₁.2.1, ih₂.2.1⟩
  | classMem _ _ ih => exact ⟨ih, by simp [Term.LevelWF], by simp [Term.LevelWF]⟩
  | subClassSet _ _ ih => exact ⟨ih, by simp [Term.LevelWF], trivial⟩
  | subClassVar _ _ ih => exact ⟨ih.1, ih.2.1, by simp [Term.LevelWF]⟩
  | subRef _ hl hl' _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ _ =>
    exact ⟨ih₁.1, Term.levelWF_mkRefs hl ih₁.2.1, Term.levelWF_mkRefs hl' ih₂.2.1⟩

theorem HasType.levelWF {Γ : Ctx} {a A : Term} (h : HasType E S U Γ a A) :
    a.LevelWF U ∧ A.LevelWF U :=
  (Derivable.levelWF h).2

/-! ### `Π` over a telescope -/

/-- `Π` over a telescope is a type only if the telescope is well formed over the context and
the body is a type under it. -/
theorem HasType.pis_inv : ∀ {Θ : List Term} {Γ : Ctx} {T : Term} {ℓ : Level},
    HasType E S U Γ (Term.pis Θ T) (sort ℓ) →
    WfCtx E S U (Θ ++ Γ) ∧ ∃ ℓ', HasType E S U (Θ ++ Γ) T (sort ℓ')
  | [], _, _, ℓ, h => ⟨HasType.wfCtx h, ℓ, h⟩
  | A :: Θ, Γ, T, ℓ, h => by
    rw [pis_cons] at h
    obtain ⟨_, _, h'⟩ := HasType.pis_inv h
    obtain ⟨_, ℓ₂, hA, hT⟩ := h'.pi_inv
    exact ⟨.ext hA, ℓ₂, hT⟩

/-- `Π` over a well-formed telescope with a type as its body is a type, by `Π-F`. -/
theorem HasType.pis_sort : ∀ {Θ : List Term} {Γ : Ctx} {T : Term} {ℓ : Level},
    WfCtx E S U (Θ ++ Γ) → HasType E S U (Θ ++ Γ) T (sort ℓ) →
    ∃ ℓ', HasType E S U Γ (Term.pis Θ T) (sort ℓ')
  | [], _, _, ℓ, _, h => ⟨ℓ, h⟩
  | A :: Θ, Γ, T, ℓ, hΓ, h => by
    rw [List.cons_append] at hΓ h
    cases hΓ with
    | ext hA => exact HasType.pis_sort (Θ := Θ) (T := pi A T) (HasType.wfCtx hA) (.piF hA h)

/-! ### Weakening by a telescope in the middle of a context -/

/-- Insertion of `B` below a telescope `Θ`: the entries of `Θ` are lifted at their depths. -/
theorem Ctx.InsertAt.tele (B : Term) (Γ : Ctx) : ∀ (Θ : Ctx),
    Ctx.InsertAt B Γ Θ.length (Θ ++ Γ) (liftTele 1 0 Θ ++ B :: Γ)
  | [] => .zero
  | A :: Θ => by
    simp only [List.length_cons, List.cons_append, liftTele_cons, Nat.zero_add]
    exact .succ (Ctx.InsertAt.tele B Γ Θ)

/-- The judgment `j` lifted by `n` at depth `k`, in the context `Γ'`. -/
def Judgment.liftTo (n k : Nat) (Γ' : Ctx) : Judgment → Judgment
  | .ctx _ => .ctx Γ'
  | .typ _ a A => .typ Γ' (a.liftN n k) (A.liftN n k)
  | .sub _ A A' => .sub Γ' (A.liftN n k) (A'.liftN n k)

@[simp] theorem Judgment.ctxOf_liftTo (n k : Nat) (Γ' : Ctx) (j : Judgment) :
    (j.liftTo n k Γ').ctxOf = Γ' := by
  cases j <;> rfl

theorem Judgment.weakenTo_liftTo (n k : Nat) (Γ₁ Γ₂ : Ctx) (j : Judgment) :
    (j.liftTo n k Γ₁).weakenTo k Γ₂ = j.liftTo (n + 1) k Γ₂ := by
  cases j <;> simp only [Judgment.liftTo, Judgment.weakenTo,
    liftN'_liftN' (Nat.le_refl _) (Nat.le_add_left _ _)]

theorem Judgment.liftTo_zero (k : Nat) (j : Judgment) : j.liftTo 0 k j.ctxOf = j := by
  cases j <;> simp [Judgment.liftTo, Judgment.ctxOf]

/-- Weakening by a telescope `Δ` inserted below `Θ`: the entries of `Θ` and the judgment are
lifted by `Δ.length` at their depths. -/
theorem Derivable.weakenMid (hE : E.ClosedTypes) {j : Judgment} (h : Derivable E S U j)
    {Θ Γ : Ctx} (hj : j.ctxOf = Θ ++ Γ) : ∀ {Δ : Ctx}, WfCtx E S U (Δ ++ Γ) →
    Derivable E S U (j.liftTo Δ.length Θ.length (liftTele Δ.length 0 Θ ++ Δ ++ Γ))
  | [], _ => by
    simp only [List.length_nil, liftTele_zero, List.append_nil]
    rw [← hj, Judgment.liftTo_zero]
    exact h
  | B :: Δ, hΔ => by
    rw [List.cons_append] at hΔ
    have hB : ∃ ℓ, HasType E S U (Δ ++ Γ) B (Term.sort ℓ) := by
      cases hΔ with | ext hB => exact ⟨_, hB⟩
    obtain ⟨ℓ, hB⟩ := hB
    have ih := Derivable.weakenMid hE h hj hΔ.tail
    have hins : Ctx.InsertAt B (Δ ++ Γ) Θ.length
        (j.liftTo Δ.length Θ.length (liftTele Δ.length 0 Θ ++ Δ ++ Γ)).ctxOf
        (liftTele 1 0 (liftTele Δ.length 0 Θ) ++ B :: (Δ ++ Γ)) := by
      rw [Judgment.ctxOf_liftTo, List.append_assoc]
      have := Ctx.InsertAt.tele B (Δ ++ Γ) (liftTele Δ.length 0 Θ)
      rwa [liftTele_length] at this
    have := ih.weakenAt hE hins hB
    rw [Judgment.weakenTo_liftTo, liftTele_liftTele] at this
    simpa [List.length_cons, List.append_assoc] using this

theorem HasType.weakenMid (hE : E.ClosedTypes) {Θ Γ Δ : Ctx} {a A : Term}
    (h : HasType E S U (Θ ++ Γ) a A) (hΔ : WfCtx E S U (Δ ++ Γ)) :
    HasType E S U (liftTele Δ.length 0 Θ ++ Δ ++ Γ) (a.liftN Δ.length Θ.length)
      (A.liftN Δ.length Θ.length) :=
  Derivable.weakenMid hE h rfl hΔ

theorem WfCtx.weakenMid (hE : E.ClosedTypes) {Θ Γ Δ : Ctx}
    (h : WfCtx E S U (Θ ++ Γ)) (hΔ : WfCtx E S U (Δ ++ Γ)) :
    WfCtx E S U (liftTele Δ.length 0 Θ ++ Δ ++ Γ) :=
  Derivable.weakenMid hE h rfl hΔ

/-! ### Application to the variables of a telescope -/

/-- A term of type `Π Θ. T` applied to the variables of `Θ`, in the context extended by `Θ`. -/
theorem HasType.app_vars (hE : E.ClosedTypes) : ∀ {Θ Γ : Ctx} {f T : Term},
    WfCtx E S U (Θ ++ Γ) → HasType E S U Γ f (Term.pis Θ T) →
    HasType E S U (Θ ++ Γ) (mkApp (f.liftN Θ.length) (varsFrom 0 Θ.length)) T := by
  intro Θ
  induction Θ using List.reverseRecOn with
  | nil => intro Γ f T _ hf; simpa [varsFrom] using hf
  | append_singleton Θ A ih =>
    intro Γ f T hΓ hf
    rw [pis_append_singleton] at hf
    rw [List.append_assoc, List.singleton_append] at hΓ ⊢
    have hAΓ : WfCtx E S U (A :: Γ) := by
      have := hΓ.wfCtx_drop Θ.length
      rwa [Judgment.ctxOf, List.drop_left] at this
    have hA : ∃ ℓ, HasType E S U Γ A (sort ℓ) := by
      cases hAΓ with | ext hA => exact ⟨_, hA⟩
    obtain ⟨ℓ, hA⟩ := hA
    have h₁ : HasType E S U (A :: Γ) (app f.lift (bvar 0)) (Term.pis Θ T) := by
      have h := Derivable.piE (hf.weaken₀ hE hA) (.var hAΓ .zero)
      rwa [instN_bvar0] at h
    have h₂ := ih hΓ h₁
    have hlift : (app f.lift (bvar 0)).liftN Θ.length =
        app (f.liftN (Θ.length + 1)) (bvar Θ.length) := by
      simp [Term.liftN, liftN_liftN, Nat.add_comm]
    rw [hlift] at h₂
    rw [List.length_append, List.length_singleton, varsFrom_succ, Nat.add_zero, mkApp]
    exact h₂

/-- A term of type `Π (Θ₂ ++ Θ₁). T` applied to the variables of `Θ₁` and `Θ₂`, in a context in
which a telescope `Δ` is inserted between them. -/
theorem HasType.app_vars_mid (hE : E.ClosedTypes) {Θ₂ Θ₁ Γ Δ : Ctx} {f T : Term}
    (hΓ : WfCtx E S U (Θ₂ ++ Θ₁ ++ Γ)) (hΔ : WfCtx E S U (Δ ++ Θ₁ ++ Γ))
    (hf : HasType E S U Γ f (Term.pis (Θ₂ ++ Θ₁) T)) :
    HasType E S U (liftTele Δ.length 0 Θ₂ ++ Δ ++ Θ₁ ++ Γ)
      (mkApp (f.liftN (Θ₂.length + Θ₁.length + Δ.length))
        (varsFrom (Θ₂.length + Δ.length) Θ₁.length ++ varsFrom 0 Θ₂.length))
      (T.liftN Δ.length Θ₂.length) := by
  have h := HasType.app_vars hE hΓ hf
  rw [List.append_assoc] at h
  rw [List.append_assoc] at hΔ
  have h' := h.weakenMid hE hΔ
  rw [liftN_mkApp, List.length_append, Nat.add_comm Θ₂.length Θ₁.length, varsFrom_add,
    List.map_append, map_liftN_varsFrom_of_le (Nat.le_of_eq (Nat.zero_add _).symm),
    map_liftN_varsFrom_of_ge (by simp), Nat.zero_add,
    liftN'_liftN' (Nat.zero_le _) (by omega)] at h'
  simpa [List.append_assoc, Nat.add_comm, Nat.add_left_comm] using h'

/-! ### Arguments typed against a telescope -/

/-- `as`, in application order, are typed against the telescope `Θ`, innermost first: each
against its entry instantiated by the earlier ones. -/
structure ArgsTyped (E : Env) (S : RuleSet) (U : Nat) (Γ : Ctx) (Θ : List Term)
    (as : List Term) : Prop where
  len : as.length ≤ Θ.length
  typed : ∀ (i : Nat) (hi : i < as.length),
    HasType E S U Γ as[i] ((Θ[Θ.length - 1 - i]'(by omega)).instRev (as.take i))

/-- A term of type `Π Θ. R` applied to arguments typed against `Θ` has the instance of `R`. -/
theorem HasType.mkApp_of_argsTyped (hE : E.ClosedTypes) : ∀ (as : List Term) {Γ : Ctx}
    {Θ : List Term} {R f : Term}, as.length = Θ.length → HasType E S U Γ f (Term.pis Θ R) →
    ArgsTyped E S U Γ Θ as → HasType E S U Γ (mkApp f as) (R.instRev as)
  | [], Γ, Θ, R, f, hlen, hf, _ => by
    cases Θ with
    | nil => simpa using hf
    | cons => simp at hlen
  | a :: as, Γ, Θ, R, f, hlen, hf, hargs => by
    rcases Θ.eq_nil_or_concat with rfl | ⟨Θ', A, rfl⟩
    · simp at hlen
    rw [List.concat_eq_append] at hlen hf hargs
    rw [pis_append_singleton] at hf
    rw [List.length_cons, List.length_append, List.length_singleton] at hlen
    have ha : HasType E S U Γ a A := by
      have := hargs.typed 0 (by simp)
      have hidx : (Θ' ++ [A]).length - 1 - 0 = Θ'.length := by simp
      simp only [List.getElem_cons_zero, List.take_zero, instRev_nil, hidx,
        List.getElem_append_right (Nat.le_refl _), Nat.sub_self] at this
      exact this
    have h₁ := Derivable.piE hf ha
    rw [inst_pis] at h₁
    have hlen' : as.length = (instTele a Θ').length := by rw [instTele_length]; omega
    have hargs' : ArgsTyped E S U Γ (instTele a Θ') as := by
      refine ⟨Nat.le_of_eq hlen', fun i hi ↦ ?_⟩
      have := hargs.typed (i + 1) (by simpa using hi)
      have hidx : (Θ' ++ [A]).length - 1 - (i + 1) = Θ'.length - 1 - i := by simp; omega
      simp only [List.getElem_cons_succ, List.take_succ_cons, instRev_cons, hidx] at this
      rw [List.getElem_append_left (by omega)] at this
      have hidx' : (instTele a Θ').length - 1 - i = Θ'.length - 1 - i := by
        rw [instTele_length]
      rw [getElem_congr_idx hidx', instTele_getElem a Θ' _ (by omega)]
      have hti : (as.take i).length = i := List.length_take_of_le (by omega)
      rw [hti] at this
      have heq : Θ'.length - 1 - (Θ'.length - 1 - i) = i := by omega
      rw [heq]
      exact this
    have := HasType.mkApp_of_argsTyped hE as hlen' h₁ hargs'
    rw [mkApp, instRev_cons]
    have hl : as.length = Θ'.length := by omega
    rw [hl]
    exact this

/-- Typed arguments under weakening at the top of the context. -/
theorem ArgsTyped.weakenMany (hE : E.ClosedTypes) {Γ₁ : Ctx} {Θ as : List Term}
    (h : ArgsTyped E S U Γ₁ Θ as) (Γ₂ : Ctx) (hΓ : WfCtx E S U (Γ₂ ++ Γ₁)) :
    ArgsTyped E S U (Γ₂ ++ Γ₁) (liftTele Γ₂.length 0 Θ) (as.map (liftN Γ₂.length · 0)) := by
  refine ⟨by simpa using h.len, fun i hi ↦ ?_⟩
  rw [List.length_map] at hi
  have hlen := h.len
  have := (h.typed i hi).weakenMany hE Γ₂ hΓ
  rw [instRev_liftN, List.length_take_of_le (by omega), Nat.zero_add] at this
  have hidx : (liftTele Γ₂.length 0 Θ).length - 1 - i = Θ.length - 1 - i := by
    rw [liftTele_length]
  rw [List.getElem_map, ← List.map_take, getElem_congr_idx hidx,
    liftTele_getElem _ _ Θ _ (by omega), Nat.zero_add]
  have heq : Θ.length - 1 - (Θ.length - 1 - i) = i := by omega
  rw [heq]
  exact this

/-- Typed arguments under weakening by a telescope inserted below `Θ₀`. -/
theorem ArgsTyped.weakenMid (hE : E.ClosedTypes) {Θ₀ Γ Δ : Ctx} {Θ as : List Term}
    (h : ArgsTyped E S U (Θ₀ ++ Γ) Θ as) (hΔ : WfCtx E S U (Δ ++ Γ)) :
    ArgsTyped E S U (liftTele Δ.length 0 Θ₀ ++ Δ ++ Γ) (liftTele Δ.length Θ₀.length Θ)
      (as.map (liftN Δ.length · Θ₀.length)) := by
  refine ⟨by simpa using h.len, fun i hi ↦ ?_⟩
  rw [List.length_map] at hi
  have hlen := h.len
  have := (h.typed i hi).weakenMid hE hΔ
  rw [instRev_liftN, List.length_take_of_le (by omega)] at this
  have hidx : (liftTele Δ.length Θ₀.length Θ).length - 1 - i = Θ.length - 1 - i := by
    rw [liftTele_length]
  rw [List.getElem_map, ← List.map_take, getElem_congr_idx hidx,
    liftTele_getElem _ _ Θ _ (by omega)]
  have heq : Θ.length - 1 - (Θ.length - 1 - i) = i := by omega
  rw [heq]
  exact this

/-- Typed arguments under environment extension. -/
theorem ArgsTyped.mono {E' : Env} {S' : RuleSet}
    (hE : ∀ c x, E.type? c = some x → E'.type? c = some x) (hS : ∀ {t u}, S.R t u → S'.R t u)
    (hK : E.KGLe E' S') {Γ : Ctx} {Θ as : List Term} (h : ArgsTyped E S U Γ Θ as) :
    ArgsTyped E' S' U Γ Θ as :=
  ⟨h.len, fun i hi ↦ (h.typed i hi).mono hE hS hK⟩

/-- Typed arguments with more level parameters in scope. -/
theorem ArgsTyped.monoU {U' : Nat} (hU : U ≤ U') {Γ : Ctx} {Θ as : List Term}
    (h : ArgsTyped E S U Γ Θ as) : ArgsTyped E S U' Γ Θ as :=
  ⟨h.len, fun i hi ↦ (h.typed i hi).monoU hU⟩

end Eigenius
