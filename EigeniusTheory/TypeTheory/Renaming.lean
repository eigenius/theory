module

public import EigeniusTheory.TypeTheory.Telescopes
public import EigeniusTheory.TypeTheory.Validity
public import EigeniusTheory.TypeTheory.Bidirectional

/-!
# Renaming of variables in the declarative system

Chapter 2, Section 2.4 (`lem:mltt-substitution`), used for the record types of Chapter 5,
Section 5.4.

The declarative system is closed under renamings of the variables of a telescope. A renaming
`ρ` from `Δ_B ++ Γ` to `Δ_A ++ Γ` (`CtxRen`) sends the variables of `Δ_B` to variables of `Δ_A`,
shifts the variables of `Γ` past `Δ_A`, and sends each variable to a variable whose type lies
below the renamed type. A judgment of `Δ_B ++ Γ` then holds, renamed, in `Δ_A ++ Γ`
(`CtxRen.derivable`, `CtxRen.hasType`, `CtxRen.sub`). Such renamings permute, weaken, and narrow
a telescope; they do not strengthen it, since every variable needs a target.

The proof reuses weakening and substitution rather than a new induction over derivations: the
judgment is weakened by `Δ_A` inserted below `Δ_B` (`Derivable.weakenMid`), and the variables of
`Δ_B` are then instantiated, outermost first, by the variables `ρ` assigns them
(`Derivable.instList`, substitution of a telescope by arguments typed up to subsumption, each
against its entry instantiated by the earlier ones). The instance of the weakened term is the
renamed term (`Term.instList_bvar_eq_rename`).

A renaming that sends each variable of the source telescope to a variable of exactly the
renamed type, such as a permutation or a weakening, is a `CtxRen` (`CtxRen.of_lookup`; the
variables of the context are shifted, `Ctx.Lookup.append`, `Ctx.Lookup.of_append`). The identity
is `CtxRen.id`, and a renaming extends under a binder whose type narrows (`CtxRen.cons`).
Definitional equality is closed under the renamings that shift from a depth on
(`RuleSet.DefEq.rename_bounded`).
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat}

/-! ### Lookup by position -/

/-- A looked-up type is the entry at the position, lifted over the entries up to it. -/
theorem Ctx.Lookup.eq_getElem : ∀ {Γ : Ctx} {i : Nat} {T : Term}, Γ.Lookup i T →
    ∃ hi : i < Γ.length, T = Γ[i].liftN (i + 1)
  | _ :: _, _, _, .zero => ⟨Nat.zero_lt_succ _, rfl⟩
  | _ :: _, _, _, .succ h => by
    obtain ⟨hi, rfl⟩ := Ctx.Lookup.eq_getElem h
    exact ⟨Nat.succ_lt_succ hi, by rw [List.getElem_cons_succ]; exact (liftN_succ _ _).symm⟩

/-- A variable of the context under a telescope has the type it has in the context, lifted over
the telescope. -/
theorem Ctx.Lookup.append : ∀ (Δ : Ctx) {Γ : Ctx} {k : Nat} {T : Term}, Γ.Lookup k T →
    (Δ ++ Γ).Lookup (Δ.length + k) (T.liftN Δ.length)
  | [], _, _, _, h => by simpa using h
  | _ :: Δ, _, _, _, h => by
    rw [List.cons_append, List.length_cons, Nat.add_right_comm, liftN_succ]
    exact .succ (Ctx.Lookup.append Δ h)

/-- A variable past a telescope is a variable of the context, and its type is the type it has
there, lifted over the telescope. -/
theorem Ctx.Lookup.of_append : ∀ (Δ : Ctx) {Γ : Ctx} {i : Nat} {T : Term},
    (Δ ++ Γ).Lookup i T → Δ.length ≤ i →
    ∃ T₀, Γ.Lookup (i - Δ.length) T₀ ∧ T = T₀.liftN Δ.length
  | [], _, _, T, h, _ => ⟨T, by simpa using h, (liftN_zero ..).symm⟩
  | _ :: Δ, _, _, _, h, hi => by
    rw [List.cons_append] at h
    cases h with
    | zero => simp at hi
    | succ h =>
      obtain ⟨T₀, h₀, rfl⟩ := Ctx.Lookup.of_append Δ h (by simpa using hi)
      exact ⟨T₀, by simpa using h₀, (liftN_succ ..).symm⟩

/-! ### Substitution of a telescope -/

/-- Substitution into a telescope: the context `Θ ++ A :: Γ` with a term of type `A`
substituted for the variable of `A` is `instTele a Θ ++ Γ`. -/
private theorem Ctx.SubstAt.instTele (a A : Term) (Γ : Ctx) :
    ∀ Θ : Ctx, Ctx.SubstAt a A Γ Θ.length (Θ ++ A :: Γ) (Term.instTele a Θ ++ Γ)
  | [] => .zero
  | C :: Θ => by
    simp only [List.length_cons, List.cons_append, instTele_cons]
    exact .succ (Ctx.SubstAt.instTele a A Γ Θ)

/-- The judgment `j` with the terms `as`, outermost first, substituted for its innermost
`as.length` variables, in the context `Γ'`. -/
def Judgment.instListTo (as : List Term) (Γ' : Ctx) : Judgment → Judgment
  | .ctx _ => .ctx Γ'
  | .typ _ b B => .typ Γ' (b.instList as) (B.instList as)
  | .sub _ A A' => .sub Γ' (A.instList as) (A'.instList as)

/-- The context of a judgment after a substitution is the context substituted into. -/
@[simp] theorem Judgment.ctxOf_substTo (a : Term) (k : Nat) (Γ' : Ctx) (j : Judgment) :
    (j.substTo a k Γ').ctxOf = Γ' := by
  cases j <;> rfl

/-- Substitution of a telescope (`lem:mltt-substitution` (2), iterated): a judgment in the
context `Θ ++ Γ` holds in `Γ` with the variables of `Θ` instantiated by terms `as`, outermost
first, each typed, up to subsumption, against its entry of `Θ` instantiated by the earlier
terms. -/
theorem Derivable.instList (hE : E.ClosedTypes) : ∀ (as : List Term) {Θ : List Term} {Γ : Ctx}
    {j : Judgment} (hlen : as.length = Θ.length), WfCtx E S U (Θ ++ Γ) →
    (∀ (i : Nat) (hi : i < as.length), ∃ T', HasType E S U Γ as[i] T' ∧
      Sub E S U Γ T' ((Θ[Θ.length - 1 - i]'(by omega)).instList (as.take i))) →
    Derivable E S U j → j.ctxOf = Θ ++ Γ → Derivable E S U (j.instListTo as Γ)
  | [], Θ, Γ, j, hlen, _, _, hj, hctx => by
    obtain rfl : Θ = [] := List.length_eq_zero_iff.1 hlen.symm
    rw [List.nil_append] at hctx
    cases j <;> simp only [Judgment.ctxOf] at hctx <;> subst hctx <;> exact hj
  | a :: as, Θ, Γ, j, hlen, hwf, hargs, hj, hctx => by
    rcases Θ.eq_nil_or_concat' with rfl | ⟨Θ', A, rfl⟩
    · simp at hlen
    rw [List.append_assoc, List.singleton_append] at hwf hctx
    have hlen' : as.length = Θ'.length := by simpa using hlen
    have hAΓ : WfCtx E S U (A :: Γ) := by
      have := hwf.wfCtx_drop Θ'.length
      rwa [Judgment.ctxOf, List.drop_left] at this
    obtain ⟨ℓ, hA⟩ : ∃ ℓ, HasType E S U Γ A (Term.sort ℓ) := by
      cases hAΓ with | ext hA => exact ⟨_, hA⟩
    obtain ⟨T₀, haT₀, hsub₀⟩ := hargs 0 (Nat.zero_lt_succ _)
    have ha : HasType E S U Γ a A := by
      refine Derivable.sub haT₀ ?_ hA
      simpa [Term.instList] using hsub₀
    have hS := Ctx.SubstAt.instTele a A Γ Θ'
    have hwf' : WfCtx E S U (instTele a Θ' ++ Γ) := Derivable.substAt hE hwf hS ha
    have hj' : Derivable E S U (j.substTo a Θ'.length (instTele a Θ' ++ Γ)) :=
      Derivable.substAt hE hj (by rw [hctx]; exact hS) ha
    have ih := Derivable.instList hE as (Θ := instTele a Θ') (Γ := Γ)
      (j := j.substTo a Θ'.length (instTele a Θ' ++ Γ)) (by rw [instTele_length]; exact hlen')
      hwf' (fun i hi ↦ ?_) hj' (Judgment.ctxOf_substTo ..)
    · cases j <;>
        simpa only [Judgment.instListTo, Judgment.substTo, Term.instList, hlen'] using ih
    · obtain ⟨T', hT', hsub'⟩ := hargs (i + 1) (Nat.succ_lt_succ hi)
      refine ⟨T', hT', ?_⟩
      have hti : (as.take i).length = i := List.length_take_of_le (by omega)
      have hidx : (Θ' ++ [A]).length - 1 - (i + 1) = Θ'.length - 1 - i := by simp; omega
      simp only [List.take_succ_cons, Term.instList, hidx, hti] at hsub'
      rw [List.getElem_append_left (by omega)] at hsub'
      have hidx' : (instTele a Θ').length - 1 - i = Θ'.length - 1 - i := by
        rw [instTele_length]
      rw [getElem_congr_idx hidx', instTele_getElem a Θ' _ (by omega)]
      have heq : Θ'.length - 1 - (Θ'.length - 1 - i) = i := by omega
      rw [heq]
      exact hsub'

/-! ### Renamings between telescopes -/

/-- `CtxRen E S U Γ Δ_A Δ_B ρ`: `ρ` renames the variables of `Δ_B ++ Γ` to variables of
`Δ_A ++ Γ`. It sends the variables of `Δ_B` to variables of `Δ_A`, shifts the variables of `Γ`
past `Δ_A`, and sends a variable to a variable whose type lies below the renamed type. -/
structure CtxRen (E : Env) (S : RuleSet) (U : Nat) (Γ Δ_A Δ_B : Ctx) (ρ : Nat → Nat) : Prop where
  /-- The variables of `Δ_B` go to variables of `Δ_A`. -/
  lt : ∀ v < Δ_B.length, ρ v < Δ_A.length
  /-- The variables of `Γ` are shifted past `Δ_A`. -/
  shift : ∀ k, ρ (Δ_B.length + k) = Δ_A.length + k
  /-- The type of the image of a variable lies below the renamed type of the variable. -/
  lookup : ∀ {i : Nat} {T : Term}, (Δ_B ++ Γ).Lookup i T →
    ∃ T', (Δ_A ++ Γ).Lookup (ρ i) T' ∧ Sub E S U (Δ_A ++ Γ) T' (T.rename ρ)

/-- The judgment `j` with its variables renamed by `ρ`, in the context `Γ'`. -/
def Judgment.renameTo (ρ : Nat → Nat) (Γ' : Ctx) : Judgment → Judgment
  | .ctx _ => .ctx Γ'
  | .typ _ a A => .typ Γ' (a.rename ρ) (A.rename ρ)
  | .sub _ A A' => .sub Γ' (A.rename ρ) (A'.rename ρ)

/-- A term lifted by `p` above its `k` innermost variables, with these instantiated by the
images under `ρ` of the `k` outermost of `n` variables, is the term lifted over the other
`n - k` and renamed by `ρ`, for a renaming that shifts by `p` from `n` on. -/
private theorem Term.instList_renVars {ρ : Nat → Nat} {n p : Nat}
    (hshift : ∀ k, ρ (n + k) = p + k) (X : Term) {k : Nat} (hk : k ≤ n) :
    (X.liftN p k).instList (((List.range k).map fun m ↦ ρ (n - 1 - m)).map bvar) =
      (X.liftN (n - k)).rename ρ := by
  rw [Term.instList_bvar_eq_rename, Term.liftN_eq_rename, Term.liftN_eq_rename,
    Term.rename_rename, Term.rename_rename]
  apply Term.rename_ext
  intro v
  simp only [Function.comp_apply, liftVar, List.length_map, List.length_range, Nat.not_lt_zero,
    ↓reduceIte]
  by_cases hv : v < k
  · simp only [hv, ↓reduceIte, ↓reduceDIte, List.getElem_map, List.getElem_range]
    congr 1
    omega
  · have hnot : ¬ (p + v < k) := by omega
    simp only [hv, hnot, ↓reduceIte, ↓reduceDIte]
    have hs := hshift (v - k)
    rw [show n + (v - k) = n - k + v by omega] at hs
    rw [hs]
    omega

/-- A judgment holds renamed along a renaming of its context (`lem:mltt-substitution`, for
renamings): the judgment is weakened by the target telescope, and the variables of the source
telescope are instantiated by their images. -/
theorem CtxRen.derivable (hE : E.ClosedTypes) {Γ Δ_A Δ_B : Ctx} {ρ : Nat → Nat}
    (hR : CtxRen E S U Γ Δ_A Δ_B ρ) (hwfA : WfCtx E S U (Δ_A ++ Γ)) {j : Judgment}
    (h : Derivable E S U j) (hj : j.ctxOf = Δ_B ++ Γ) :
    Derivable E S U (j.renameTo ρ (Δ_A ++ Γ)) := by
  have hwfB : WfCtx E S U (Δ_B ++ Γ) := by
    have := h.wfCtx_drop 0
    rwa [List.drop_zero, hj] at this
  have h1 := Derivable.weakenMid hE h hj hwfA
  have hwf1 : WfCtx E S U (liftTele Δ_A.length 0 Δ_B ++ (Δ_A ++ Γ)) := by
    simpa only [List.append_assoc] using WfCtx.weakenMid hE hwfB hwfA
  have hlen : (((List.range Δ_B.length).map fun m ↦ ρ (Δ_B.length - 1 - m)).map bvar).length =
      (liftTele Δ_A.length 0 Δ_B).length := by simp
  have key := Derivable.instList hE
    (((List.range Δ_B.length).map fun m ↦ ρ (Δ_B.length - 1 - m)).map bvar)
    (Θ := liftTele Δ_A.length 0 Δ_B) (Γ := Δ_A ++ Γ) hlen hwf1 (fun i hi ↦ ?_) h1
    (by rw [Judgment.ctxOf_liftTo, List.append_assoc])
  · cases j <;>
      simpa only [Judgment.instListTo, Judgment.liftTo, Judgment.renameTo,
        Term.instList_renVars hR.shift _ (Nat.le_refl _), Nat.sub_self, liftN_zero] using key
  · have hi' : i < Δ_B.length := by simpa using hi
    have hidx : Δ_B.length - 1 - i < Δ_B.length := by omega
    have hlk : (Δ_B ++ Γ).Lookup (Δ_B.length - 1 - i)
        ((Δ_B[Δ_B.length - 1 - i]).liftN (Δ_B.length - 1 - i + 1)) := by
      have := Ctx.Lookup.of_getElem (Δ_B ++ Γ) (Δ_B.length - 1 - i)
        (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hidx] at this
    obtain ⟨T', hlk', hsub⟩ := hR.lookup hlk
    refine ⟨T', ?_, ?_⟩
    · simpa only [List.getElem_map, List.getElem_range] using Derivable.var hwfA hlk'
    · have hget : (liftTele Δ_A.length 0 Δ_B)[(liftTele Δ_A.length 0 Δ_B).length - 1 - i]'(by
          rw [liftTele_length]; exact hidx) = (Δ_B[Δ_B.length - 1 - i]).liftN Δ_A.length i := by
        have hidx' : (liftTele Δ_A.length 0 Δ_B).length - 1 - i = Δ_B.length - 1 - i := by
          rw [liftTele_length]
        rw [getElem_congr_idx hidx', liftTele_getElem _ _ Δ_B _ hidx]
        congr 1
        omega
      have htake : (((List.range Δ_B.length).map fun m ↦ ρ (Δ_B.length - 1 - m)).map bvar).take i =
          ((List.range i).map fun m ↦ ρ (Δ_B.length - 1 - m)).map bvar := by
        rw [← List.map_take, ← List.map_take, List.take_range,
          Nat.min_eq_left (Nat.le_of_lt hi')]
      rw [hget, htake, Term.instList_renVars hR.shift _ (Nat.le_of_lt hi')]
      rwa [show Δ_B.length - i = Δ_B.length - 1 - i + 1 by omega]

/-- A typing holds renamed along a renaming of its context. -/
theorem CtxRen.hasType (hE : E.ClosedTypes) {Γ Δ_A Δ_B : Ctx} {ρ : Nat → Nat}
    (hR : CtxRen E S U Γ Δ_A Δ_B ρ) (hwfA : WfCtx E S U (Δ_A ++ Γ)) {t T : Term}
    (h : HasType E S U (Δ_B ++ Γ) t T) :
    HasType E S U (Δ_A ++ Γ) (t.rename ρ) (T.rename ρ) :=
  hR.derivable hE hwfA h rfl

/-- A subsumption holds renamed along a renaming of its context. -/
theorem CtxRen.sub (hE : E.ClosedTypes) {Γ Δ_A Δ_B : Ctx} {ρ : Nat → Nat}
    (hR : CtxRen E S U Γ Δ_A Δ_B ρ) (hwfA : WfCtx E S U (Δ_A ++ Γ)) {A B : Term}
    (h : Sub E S U (Δ_B ++ Γ) A B) :
    Sub E S U (Δ_A ++ Γ) (A.rename ρ) (B.rename ρ) :=
  hR.derivable hE hwfA h rfl

/-- A renaming under which each variable of the source telescope goes to a variable of exactly
the renamed type, into a well-formed context: permutations and weakenings of a telescope are of
this kind. The variables of the context need no hypothesis, since the renaming shifts them. -/
theorem CtxRen.of_lookup (hE : E.ClosedTypes) {Γ Δ_A Δ_B : Ctx} {ρ : Nat → Nat}
    (hwfA : WfCtx E S U (Δ_A ++ Γ)) (hlt : ∀ v < Δ_B.length, ρ v < Δ_A.length)
    (hshift : ∀ k, ρ (Δ_B.length + k) = Δ_A.length + k)
    (hlk : ∀ {i : Nat} {T : Term}, i < Δ_B.length → (Δ_B ++ Γ).Lookup i T →
      (Δ_A ++ Γ).Lookup (ρ i) (T.rename ρ)) :
    CtxRen E S U Γ Δ_A Δ_B ρ where
  lt := hlt
  shift := hshift
  lookup := by
    intro i T h
    have hlk' : (Δ_A ++ Γ).Lookup (ρ i) (T.rename ρ) := by
      by_cases hi : i < Δ_B.length
      · exact hlk hi h
      · have hle : Δ_B.length ≤ i := Nat.le_of_not_lt hi
        obtain ⟨T₀, h₀, rfl⟩ := Ctx.Lookup.of_append Δ_B h hle
        have hρ : ρ i = Δ_A.length + (i - Δ_B.length) := by
          have := hshift (i - Δ_B.length)
          rwa [Nat.add_sub_cancel' hle] at this
        have hT : (T₀.liftN Δ_B.length).rename ρ = T₀.liftN Δ_A.length := by
          rw [Term.liftN_eq_rename, Term.liftN_eq_rename, Term.rename_rename]
          exact Term.rename_ext _ fun v ↦ by simpa [liftVar] using hshift v
        rw [hρ, hT]
        exact Ctx.Lookup.append Δ_A h₀
    obtain ⟨ℓ, hT⟩ := hwfA.lookup_type hE hlk'
    exact ⟨_, hlk', .subConv (RuleSet.DefEq.refl _) hT hT⟩

/-- The identity renames a well-formed context to itself. -/
theorem CtxRen.id (hE : E.ClosedTypes) {Γ Δ : Ctx} (hΓ : WfCtx E S U (Δ ++ Γ)) :
    CtxRen E S U Γ Δ Δ _root_.id :=
  CtxRen.of_lookup hE hΓ (fun _ h ↦ h) (fun _ ↦ rfl) fun _ h ↦ by rwa [Term.rename_id]

/-- A renaming extends under a binder: the type of the new variable of the target lies below
the renamed type of the new variable of the source. -/
theorem CtxRen.cons (hE : E.ClosedTypes) {Γ Δ_A Δ_B : Ctx} {ρ : Nat → Nat}
    (hR : CtxRen E S U Γ Δ_A Δ_B ρ) {A₁ A₂ : Term} {ℓ₁ : Level}
    (hA₁ : HasType E S U (Δ_A ++ Γ) A₁ (Term.sort ℓ₁))
    (hsub : Sub E S U (Δ_A ++ Γ) A₁ (A₂.rename ρ)) :
    CtxRen E S U Γ (A₁ :: Δ_A) (A₂ :: Δ_B) (upR ρ) where
  lt v hv := by
    cases v with
    | zero => exact Nat.zero_lt_succ _
    | succ v => exact Nat.succ_lt_succ (hR.lt v (Nat.lt_of_succ_lt_succ hv))
  shift k := by
    simp only [List.length_cons, Nat.succ_add, upR]
    exact congrArg Nat.succ (hR.shift k)
  lookup := by
    intro i T hlk
    have hren : ∀ B : Term, B.lift.rename (upR ρ) = (B.rename ρ).lift := fun B ↦ by
      simp only [Term.lift_eq_rename, Term.rename_rename]
      exact Term.rename_ext _ fun _ ↦ rfl
    cases hlk with
    | zero => exact ⟨A₁.lift, .zero, by rw [hren]; exact hsub.weaken₀ hE hA₁⟩
    | succ hlk' =>
      obtain ⟨T', hlkA, hsub'⟩ := hR.lookup hlk'
      exact ⟨T'.lift, .succ hlkA, by rw [hren]; exact hsub'.weaken₀ hE hA₁⟩

/-! ### Definitional equality under renamings -/

/-- A renaming that shifts from a depth on, sending `n + k` to `p + k`, preserves definitional
equality: it is a lifting followed by an instantiation of variables. -/
theorem RuleSet.DefEq.rename_bounded {S : RuleSet} {n p : Nat} {ρ : Nat → Nat}
    (hshift : ∀ k, ρ (n + k) = p + k) {a b : Term} (h : S.DefEq a b) :
    S.DefEq (a.rename ρ) (b.rename ρ) := by
  have heq : ∀ t : Term, (t.liftN p n).instList
      (((List.range n).map fun m ↦ ρ (n - 1 - m)).map bvar) = t.rename ρ := fun t ↦ by
    rw [Term.instList_renVars hshift t (Nat.le_refl _), Nat.sub_self, liftN_zero]
  rw [← heq a, ← heq b]
  exact RuleSet.DefEq.instList (RuleSet.DefEq.liftN h p n)
    (Pointwise.refl (fun _ ↦ RuleSet.DefEq.refl _) _)

end Eigenius
