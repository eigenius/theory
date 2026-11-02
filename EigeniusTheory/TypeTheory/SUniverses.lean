module

public import EigeniusTheory.TypeTheory.SFalse
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# The universes of the set-theoretic model from inaccessible cardinals

Chapter 2, Section 2.9.3 (the stratified model), `thm:mltt-k0-consistency`, and
`thm:mltt-k1-consistency`.

For an inaccessible cardinal `κ`, the set `V_κ` of the von Neumann hierarchy is a Grothendieck
universe (`isGrothendieck_vonNeumann`). Its elements are the sets of rank below `κ`. It is
transitive, closed under pairs and power sets since `κ` is a limit, and closed under the unions
of the families indexed by its elements, since such an element has fewer than `κ` elements (`κ`
is a strong limit) and `κ` is regular. Inaccessible cardinals `κ₀ < ⋯ < κ_{N-1}` give the
universes of the levels below `N + 1`, and with them the bounded consistency theorems in the
empty environment and in the environment of `False` (`ChkB.consistency_nil_of_inaccessible`,
`ChkB.consistency_false_of_inaccessible`); a strictly increasing sequence of inaccessible
cardinals gives the chain of the unbounded theorems (`SSet.exists_chain_of_inaccessible`).

Lean proves the existence of finitely many inaccessible cardinals: the cardinality of each Lean
universe below `w`, lifted to `Cardinal.{w}`, is inaccessible there (`Cardinal.univ`,
`Cardinal.IsInaccessible.univ`). The universes `0`, `1`, and `2` give three of them in
`Cardinal.{3}`, so the bounded theorems hold with no hypothesis for the derivations whose
universes lie below `4`, the levels of `Prop`, `Set`, `Type₁`, and `Type₂`
(`ChkB.consistency_nil_univ`, `ChkB.consistency_false_univ`). The bound is fixed in the code,
since Lean does not index its universes by a natural number.
-/

@[expose] public section

namespace Eigenius

universe u

open Cardinal ZFSet

/-- An element of `V_κ` has fewer than `κ` elements, for an inaccessible `κ`. -/
theorem card_lt_of_mem_vonNeumann {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) {x : ZFSet.{u}}
    (hx : x ∈ V_ κ.ord) : x.card < κ :=
  calc x.card ≤ (V_ x.rank).card := card_mono (subset_vonNeumann_self x)
    _ = preBeth x.rank := card_vonNeumann _
    _ < preBeth κ.ord := preBeth_lt_preBeth.2 (mem_vonNeumann.1 hx)
    _ = κ := hκ.preBeth_ord

/-- `V_κ` is a Grothendieck universe, for an inaccessible `κ`. -/
theorem isGrothendieck_vonNeumann {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    IsGrothendieck (V_ κ.ord) := by
  have hl := isSuccLimit_ord hκ.aleph0_lt.le
  refine ⟨isTransitive_vonNeumann _, ?_, fun hx hy ↦ ?_, fun hx ↦ ?_, fun f hx hf ↦ ?_⟩
  · rw [mem_vonNeumann, rank_empty]
    exact hl.bot_lt
  · rw [mem_vonNeumann] at hx hy ⊢
    rw [rank_pair]
    exact max_lt (hl.succ_lt hx) (hl.succ_lt hy)
  · rw [mem_vonNeumann] at hx ⊢
    rw [rank_powerset]
    exact hl.succ_lt hx
  · rw [mem_vonNeumann, rank_iUnion]
    refine Ordinal.lift_iSup_lt_of_lt_cof ?_ fun y ↦ mem_vonNeumann.1 (hf y)
    rw [← Ordinal.lift_cof, cardinalMk_coe_sort, lift_lift, lift_lt]
    exact (card_lt_of_mem_vonNeumann hκ hx).trans_le hκ.le_cof_ord

namespace SSet

/-- The chain of the sets `V_{κ n}` of a sequence `κ` of cardinals. -/
noncomputable def vonNeumannChain (κ : ℕ → Cardinal.{u}) (n : ℕ) : ZFSet.{u} := V_ (κ n).ord

theorem vonNeumannChain_mem {κ : ℕ → Cardinal.{u}} {n : ℕ} (h : κ n < κ (n + 1)) :
    vonNeumannChain κ n ∈ vonNeumannChain κ (n + 1) :=
  vonNeumann_mem_vonNeumann_iff.2 (ord_lt_ord.2 h)

/-- A strictly increasing sequence of inaccessible cardinals gives a chain of Grothendieck
universes, the hypothesis of the unbounded consistency theorems. -/
theorem exists_chain_of_inaccessible (κ : ℕ → Cardinal.{u}) (hκ : ∀ n, (κ n).IsInaccessible)
    (hlt : StrictMono κ) :
    ∃ V : Nat → ZFSet.{u}, (∀ n, IsGrothendieck (V n)) ∧ ∀ n, V n ∈ V (n + 1) :=
  ⟨vonNeumannChain κ, fun n ↦ isGrothendieck_vonNeumann (hκ n),
    fun _ ↦ vonNeumannChain_mem (hlt (Nat.lt_succ_self _))⟩

variable (κ : ℕ → Cardinal.{u}) (N : ℕ)

theorem vonNeumannChain_hV (hκ : ∀ n < N, (κ n).IsInaccessible) (n : ℕ)
    (hn : ((n + 1 : ℕ) : ℕ∞) < ((N + 1 : ℕ) : ℕ∞)) : IsGrothendieck (vonNeumannChain κ n) := by
  have := ENat.natCast_lt_natCast.1 hn
  exact isGrothendieck_vonNeumann (hκ n (by omega))

theorem vonNeumannChain_hVV (hlt : ∀ n, n + 1 < N → κ n < κ (n + 1)) (n : ℕ)
    (hn : ((n + 2 : ℕ) : ℕ∞) < ((N + 1 : ℕ) : ℕ∞)) :
    vonNeumannChain κ n ∈ vonNeumannChain κ (n + 1) := by
  have := ENat.natCast_lt_natCast.1 hn
  exact vonNeumannChain_mem (hlt n (by omega))

end SSet

/-- Theorems `thm:mltt-k0-consistency` and `thm:mltt-k1-consistency` in the empty environment,
relative to inaccessible cardinals `κ 0 < ⋯ < κ (N - 1)`: no closed term checks in K₀ or K₁
against `Π P:Prop. P` by a derivation whose universes lie below `N + 1`. -/
theorem ChkB.consistency_nil_of_inaccessible (κ : ℕ → Cardinal.{u}) (N : ℕ)
    (hκ : ∀ n < N, (κ n).IsInaccessible) (hlt : ∀ n, n + 1 < N → κ n < κ (n + 1)) (U : Nat)
    (k1 : Bool) (lv : Nat → Nat) (a : Term) :
    ¬ ChkB [] (Env.rules []) U k1 lv ((N + 1 : ℕ) : ℕ∞) [] a (.pi (.sort .zero) (.bvar 0)) :=
  ChkB.consistency_nil (SSet.vonNeumannChain κ) _ (SSet.vonNeumannChain_hV κ N hκ)
    (SSet.vonNeumannChain_hVV κ N hlt) U k1 lv a

/-- Theorem `thm:mltt-k1-consistency` for the environment of `False`, relative to inaccessible
cardinals `κ 0 < ⋯ < κ (N - 1)`: no closed term checks in K₁ against `False` by a derivation
whose universes lie below `N + 1`. -/
theorem ChkB.consistency_false_of_inaccessible (κ : ℕ → Cardinal.{u}) (N : ℕ)
    (hκ : ∀ n < N, (κ n).IsInaccessible) (hlt : ∀ n, n + 1 < N → κ n < κ (n + 1)) (U : Nat)
    (lv : Nat → Nat) (a : Term) :
    ¬ ChkB falseEnv falseEnv.rules U true lv ((N + 1 : ℕ) : ℕ∞) [] a (.const "False" []) :=
  ChkB.consistency_false (SSet.vonNeumannChain κ) _ (SSet.vonNeumannChain_hV κ N hκ)
    (SSet.vonNeumannChain_hVV κ N hlt) U lv a

namespace SSet

/-- The cardinalities of Lean's universes `0`, `1`, and `2` in `Cardinal.{3}`, continued
constantly. -/
noncomputable def univCard : ℕ → Cardinal.{3}
  | 0 => univ.{0, 3}
  | 1 => univ.{1, 3}
  | _ => univ.{2, 3}

theorem univCard_inaccessible (n : ℕ) : (univCard n).IsInaccessible := by
  rcases n with _ | _ | n <;> exact IsInaccessible.univ

theorem univCard_lt : ∀ n, n + 1 < 3 → univCard n < univCard (n + 1)
  | 0, _ => by simpa [univCard, lift_univ] using lift_lt_univ'.{1, 3} univ.{0, 1}
  | 1, _ => by simpa [univCard, lift_univ] using lift_lt_univ'.{2, 3} univ.{1, 2}

end SSet

/-- Theorems `thm:mltt-k0-consistency` and `thm:mltt-k1-consistency` in the empty environment for
the universes `Prop`, `Set`, `Type₁`, and `Type₂`, with no hypothesis: no closed term checks in
K₀ or K₁ against `Π P:Prop. P` by a derivation whose universes lie below `4`. The inaccessible
cardinals are those of Lean's universes `0`, `1`, and `2`. -/
theorem ChkB.consistency_nil_univ (U : Nat) (k1 : Bool) (lv : Nat → Nat) (a : Term) :
    ¬ ChkB [] (Env.rules []) U k1 lv 4 [] a (.pi (.sort .zero) (.bvar 0)) :=
  ChkB.consistency_nil_of_inaccessible SSet.univCard 3 (fun n _ ↦ SSet.univCard_inaccessible n)
    SSet.univCard_lt U k1 lv a

/-- Theorem `thm:mltt-k1-consistency` for the environment of `False` and the universes `Prop`,
`Set`, `Type₁`, and `Type₂`, with no hypothesis: no closed term checks in K₁ against `False` by a
derivation whose universes lie below `4`. The inaccessible cardinals are those of Lean's
universes `0`, `1`, and `2`. -/
theorem ChkB.consistency_false_univ (U : Nat) (lv : Nat → Nat) (a : Term) :
    ¬ ChkB falseEnv falseEnv.rules U true lv 4 [] a (.const "False" []) :=
  ChkB.consistency_false_of_inaccessible SSet.univCard 3
    (fun n _ ↦ SSet.univCard_inaccessible n) SSet.univCard_lt U lv a

end Eigenius
