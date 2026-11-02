module

public import EigeniusTheory.TypeTheory.SInd

/-!
# The size of an inductive family in the set-theoretic model

Chapter 2, Section 2.9.3 (the inductive families of the stratified model).

A data family whose level is `k + 1` at the valuation lies, fiber by fiber, in the universe
`V k`. The fixed point is reached inside `V k` (`IsGrothendieck.lfp_mem`) because the operator of
the constructors keeps families of members of `V k`, by the universe constraint, and is
accessible: an application uses the values of its recursive arguments at the value lists of
their telescopes, which non-dependence bounds independently of the family. This file proves the
facts about codes the argument rests on: the encoded value lists of a telescope whose entries
lie in a Grothendieck universe form a member of it (`teleVals_bounded`), and so do the curried
codes into members of it (`lamTele_bounded`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

namespace IsGrothendieck

variable {W : ZFSet.{u}} (hW : IsGrothendieck W)
include hW

theorem union_mem {x y : ZFSet.{u}} (hx : x ∈ W) (hy : y ∈ W) : x ∪ y ∈ W := by
  refine hW.mem_of_subset (hW.iUnion_mem (fun z : ↥({x, y} : ZFSet.{u}) ↦ (z : ZFSet.{u}))
    (hW.pair_mem hx hy) fun z ↦ ?_) ?_
  · rcases ZFSet.mem_pair.1 z.2 with h | h <;> rw [h] <;> assumption
  · intro z hz
    rcases ZFSet.mem_union.1 hz with h | h
    · exact ZFSet.mem_iUnion.2 ⟨⟨x, ZFSet.mem_pair.2 (Or.inl rfl)⟩, h⟩
    · exact ZFSet.mem_iUnion.2 ⟨⟨y, ZFSet.mem_pair.2 (Or.inr rfl)⟩, h⟩

theorem natCode_mem : ∀ k : Nat, SSet.natCode k ∈ W
  | 0 => hW.empty_mem
  | k + 1 => hW.singleton_mem (natCode_mem k)

theorem listCode_mem : ∀ {vs : List ZFSet.{u}}, (∀ v ∈ vs, v ∈ W) → SSet.listCode vs ∈ W
  | [], _ => hW.empty_mem
  | v :: _, h => hW.kpair_mem (h v (List.mem_cons_self ..))
      (listCode_mem fun w hw ↦ h w (List.mem_cons_of_mem _ hw))

theorem ctorCode_mem (k : Nat) {vs : List ZFSet.{u}} (h : ∀ v ∈ vs, v ∈ W) :
    SSet.ctorCode k vs ∈ W :=
  hW.kpair_mem (hW.natCode_mem k) (hW.listCode_mem h)

/-- The union of the first `n` sets of a sequence. -/
def _root_.Eigenius.SSet.finUnion (R : Nat → ZFSet.{u}) : Nat → ZFSet.{u}
  | 0 => ∅
  | n + 1 => SSet.finUnion R n ∪ R n

theorem finUnion_mem {R : Nat → ZFSet.{u}} : ∀ {n : Nat}, (∀ k < n, R k ∈ W) →
    SSet.finUnion R n ∈ W
  | 0, _ => hW.empty_mem
  | n + 1, h => hW.union_mem (finUnion_mem fun k hk ↦ h k (by omega)) (h n (by omega))

end IsGrothendieck

theorem SSet.mem_finUnion {R : Nat → ZFSet.{u}} {x : ZFSet.{u}} :
    ∀ {n : Nat}, x ∈ SSet.finUnion R n ↔ ∃ k < n, x ∈ R k
  | 0 => by simp [SSet.finUnion]
  | n + 1 => by
    rw [SSet.finUnion, ZFSet.mem_union, SSet.mem_finUnion]
    constructor
    · rintro (⟨k, hk, hx⟩ | hx)
      · exact ⟨k, by omega, hx⟩
      · exact ⟨n, by omega, hx⟩
    · rintro ⟨k, hk, hx⟩
      by_cases hkn : k = n
      · subst hkn
        exact Or.inr hx
      · exact Or.inl ⟨k, by omega, hx⟩

/-- The von Neumann natural numbers. -/
def vonNeumannNat : Nat → ZFSet.{u}
  | 0 => ∅
  | n + 1 => insert (vonNeumannNat n) (vonNeumannNat n)

theorem vonNeumannNat_mem_omega : ∀ n, vonNeumannNat.{u} n ∈ ZFSet.omega.{u}
  | 0 => ZFSet.omega_zero
  | n + 1 => ZFSet.omega_succ (vonNeumannNat_mem_omega n)

theorem vonNeumannNat_mem_of_lt {m : Nat} : ∀ {n : Nat}, m < n →
    vonNeumannNat.{u} m ∈ vonNeumannNat.{u} n
  | n + 1, h => by
    rw [vonNeumannNat, ZFSet.mem_insert_iff]
    by_cases hmn : m = n
    · exact Or.inl (by rw [hmn])
    · exact Or.inr (vonNeumannNat_mem_of_lt (by omega))

theorem vonNeumannNat_injective : Function.Injective vonNeumannNat.{u} := by
  intro m n h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := vonNeumannNat_mem_of_lt.{u} hlt
    rw [h] at this
    exact ZFSet.mem_irrefl _ this
  · have := vonNeumannNat_mem_of_lt.{u} hlt
    rw [h] at this
    exact ZFSet.mem_irrefl _ this

/-- `ω` is infinite. -/
theorem aleph0_le_mk_omega : Cardinal.aleph0 ≤ Cardinal.mk ↥ZFSet.omega.{u} := by
  have h : Cardinal.lift.{u + 1} (Cardinal.mk ℕ) ≤
      Cardinal.lift.{0} (Cardinal.mk ↥ZFSet.omega.{u}) :=
    Cardinal.lift_mk_le'.2 ⟨⟨fun n ↦ ⟨vonNeumannNat n, vonNeumannNat_mem_omega n⟩,
      fun m n h ↦ vonNeumannNat_injective (congrArg Subtype.val h)⟩⟩
  simpa using h

namespace SSet

variable (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n)) (hVV : ∀ n, V n ∈ V (n + 1))

local notation "𝕄" => model V hV hVV

section Tele

variable (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (cv : Name → (Nat → Nat) → ZFSet.{u})
  (lv : Nat → Nat)

/-- Every entry of a telescope interprets, at the value lists of the entries outside it, to a
member of `W`. -/
def TeleIn (W : ZFSet.{u}) (Γ : Ctx) (ρ : Nat → ZFSet.{u}) : List Term → Prop
  | [] => True
  | A :: Θ => TeleIn W Γ ρ Θ ∧ ∀ vs, (𝕄).TeleVals E S U k1 cv lv Γ ρ Θ vs →
      ∃ X ∈ W, (𝕄).interp E S U k1 cv lv (Θ ++ Γ) A (SModel.pushAll (M := 𝕄) ρ vs) = some X ∧
        (KIsProp E S U k1 lv (Θ ++ Γ) A → (𝕄).IsProp X)

variable {V hV hVV E S U k1 cv lv}

theorem TeleVals.mem {W : ZFSet.{u}} (hW : IsGrothendieck W) {Γ : Ctx} {ρ : Nat → ZFSet.{u}} :
    ∀ {Θ : List Term} {vs : List ZFSet.{u}}, TeleIn V hV hVV E S U k1 cv lv W Γ ρ Θ →
      (𝕄).TeleVals E S U k1 cv lv Γ ρ Θ vs → ∀ v ∈ vs, v ∈ W
  | [], [], _, _ => by simp
  | A :: Θ, v :: vs, ⟨hΘ, hA⟩, ⟨hvs, X, hX, hv, _⟩ => by
    obtain ⟨X', hX'W, hX', -⟩ := hA vs hvs
    rw [hX] at hX'
    cases hX'
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hW.mem_of_mem hX'W hv
    · exact TeleVals.mem hW hΘ hvs w hw

open Classical in
/-- The encoded value lists of a telescope whose entries lie in a Grothendieck universe form a
member of it. -/
theorem teleVals_bounded {W : ZFSet.{u}} (hW : IsGrothendieck W) {Γ : Ctx}
    {ρ : Nat → ZFSet.{u}} : ∀ {Θ : List Term}, TeleIn V hV hVV E S U k1 cv lv W Γ ρ Θ →
      ∃ B ∈ W, ∀ vs, (𝕄).TeleVals E S U k1 cv lv Γ ρ Θ vs → listCode vs ∈ B
  | [], _ => by
    refine ⟨{∅}, hW.singleton_mem hW.empty_mem, fun vs hvs ↦ ?_⟩
    cases vs with
    | nil => exact ZFSet.mem_singleton.2 rfl
    | cons _ _ => exact hvs.elim
  | A :: Θ, ⟨hΘ, hA⟩ => by
    obtain ⟨B', hB'W, hB'⟩ := teleVals_bounded hW hΘ
    let X : List ZFSet.{u} → ZFSet.{u} := fun vs ↦
      if h : (𝕄).TeleVals E S U k1 cv lv Γ ρ Θ vs then (hA vs h).choose else ∅
    have hXW : ∀ vs, X vs ∈ W := fun vs ↦ by
      simp only [X]
      split_ifs with h
      · exact (hA vs h).choose_spec.1
      · exact hW.empty_mem
    let f : ↥B' → ZFSet.{u} := fun y ↦
      if h : ∃ vs, (𝕄).TeleVals E S U k1 cv lv Γ ρ Θ vs ∧ listCode vs = y.1 then
        ZFSet.range fun v : ↥(X h.choose) ↦ ZFSet.pair v.1 y.1
      else ∅
    refine ⟨ZFSet.iUnion f, hW.iUnion_mem f hB'W fun y ↦ ?_, fun vs hvs ↦ ?_⟩
    · simp only [f]
      split_ifs with h
      · exact hW.range_mem _ (hXW _) fun v ↦
          hW.kpair_mem (hW.mem_of_mem (hXW _) v.2) (hW.mem_of_mem hB'W y.2)
      · exact hW.empty_mem
    · cases vs with
      | nil => exact hvs.elim
      | cons v vs =>
        obtain ⟨hvs', Y, hY, hv, -⟩ := hvs
        have hy : listCode vs ∈ B' := hB' vs hvs'
        refine ZFSet.mem_iUnion.2 ⟨⟨listCode vs, hy⟩, ?_⟩
        have hex : ∃ ws, (𝕄).TeleVals E S U k1 cv lv Γ ρ Θ ws ∧ listCode ws = listCode vs :=
          ⟨vs, hvs', rfl⟩
        simp only [dite_eq_left hex]
        have hch : hex.choose = vs := listCode_injective hex.choose_spec.2
        have hXv : X hex.choose = Y := by
          rw [hch]
          simp only [X, dite_eq_left hvs']
          exact Option.some.inj ((hA vs hvs').choose_spec.2.1.symm.trans hY)
        rw [ZFSet.mem_range]
        exact ⟨⟨v, by rw [hXv]; exact hv⟩, rfl⟩

open Classical in
/-- The curried codes, on a telescope whose entries lie in a Grothendieck universe, of functions
into members of the universe lie in a member of it. -/
theorem lamTele_bounded {W : ZFSet.{u}} (hW : IsGrothendieck W) {Γ : Ctx}
    {ρ : Nat → ZFSet.{u}} : ∀ {Θ : List Term} (T : List ZFSet.{u} → ZFSet.{u}),
      TeleIn V hV hVV E S U k1 cv lv W Γ ρ Θ →
      (∀ vs, (𝕄).TeleVals E S U k1 cv lv Γ ρ Θ vs → T vs ∈ W) →
      ∃ B ∈ W, ∀ g : List ZFSet.{u} → ZFSet.{u},
        (∀ vs, (𝕄).TeleVals E S U k1 cv lv Γ ρ Θ vs → g vs ∈ T vs) →
        (𝕄).lamTele E S U k1 cv lv Γ ρ Θ g ∈ B
  | [], T, _, hT => ⟨T [], hT [] trivial, fun _ hg ↦ hg [] trivial⟩
  | A :: Θ, T, ⟨hΘ, hA⟩, hT => by
    let T' : List ZFSet.{u} → ZFSet.{u} := fun vs ↦
      if h : (𝕄).TeleVals E S U k1 cv lv Γ ρ Θ vs then
        piD (hA vs h).choose fun v ↦ T (v :: vs)
      else ∅
    have hT' : ∀ vs, (𝕄).TeleVals E S U k1 cv lv Γ ρ Θ vs → T' vs ∈ W := by
      intro vs hvs
      simp only [T', dite_eq_left hvs]
      obtain ⟨hXW, hX, hpX⟩ := (hA vs hvs).choose_spec
      exact piD_mem hW hXW fun v hv ↦ hT (v :: vs) ⟨hvs, _, hX, hv, hpX⟩
    obtain ⟨B, hBW, hB⟩ := lamTele_bounded hW T' hΘ hT'
    refine ⟨B, hBW, fun g hg ↦ hB _ fun vs hvs ↦ ?_⟩
    obtain ⟨hXW, hX, hpX⟩ := (hA vs hvs).choose_spec
    have hget : ((𝕄).interp E S U k1 cv lv (Θ ++ Γ) A (SModel.pushAll (M := 𝕄) ρ vs)).getD
        (𝕄).empty = (hA vs hvs).choose :=
      (congrArg (fun o ↦ Option.getD o (𝕄).empty) hX).trans Option.getD_some
    simp only [T', dite_eq_left hvs]
    rw [hget]
    exact mem_piD.2 ⟨fun v ↦ g (v :: vs), rfl, fun v hv ↦ hg (v :: vs) ⟨hvs, _, hX, hv, hpX⟩⟩

end Tele

/-! ### Constructor arguments -/

section Args

variable (E : Env) (d : IndDecl) (cv : Name → (Nat → Nat) → ZFSet.{u}) (lv : Nat → Nat)

/-- The values of a constructor's arguments with `∅` at the recursive ones, the others in the
interpretations of their types. -/
def PlainVals (ρP : Nat → ZFSet.{u}) : List CtorArg → List ZFSet.{u} → Prop
  | [], [] => True
  | .plain B :: rest, v :: vs => PlainVals ρP rest vs ∧
      ∃ W, (𝕄).interp E E.rules d.nlevels true cv lv (d.argTypes rest ++ d.params) B
        (SModel.pushAll (M := 𝕄) ρP vs) = some W ∧ v ∈ W
  | .recur _ _ :: rest, v :: vs => PlainVals ρP rest vs ∧ v = ∅
  | _, _ => False

/-- The universe constraint read in the model: at the values of the arguments before it, with
`∅` at the recursive ones, the type of a non-recursive argument and the telescope of a recursive
one lie in `W`. -/
def ArgsIn (W : ZFSet.{u}) (ρP : Nat → ZFSet.{u}) : List CtorArg → Prop
  | [] => True
  | .plain B :: rest => ArgsIn W ρP rest ∧ ∀ vs, PlainVals V hV hVV E d cv lv ρP rest vs →
      ∃ X ∈ W, (𝕄).interp E E.rules d.nlevels true cv lv (d.argTypes rest ++ d.params) B
        (SModel.pushAll (M := 𝕄) ρP vs) = some X
  | .recur Θ _ :: rest => ArgsIn W ρP rest ∧ ∀ vs, PlainVals V hV hVV E d cv lv ρP rest vs →
      TeleIn V hV hVV E E.rules d.nlevels true cv lv W (d.argTypes rest ++ d.params)
        (SModel.pushAll (M := 𝕄) ρP vs) Θ

variable {V hV hVV E d cv lv}

theorem projRec_projRec : ∀ (as : List CtorArg) (vs : List ZFSet.{u}),
    projRec as (projRec as vs) = projRec as vs
  | .plain _ :: as, _ :: vs => by simp [projRec, projRec_projRec as vs]
  | .recur _ _ :: as, _ :: vs => by simp [projRec, projRec_projRec as vs]
  | [], _ => rfl
  | .plain _ :: _, [] => rfl
  | .recur _ _ :: _, [] => rfl

theorem PlainVals.projRec_eq {ρP : Nat → ZFSet.{u}} : ∀ {as : List CtorArg} {vs : List ZFSet.{u}},
    PlainVals V hV hVV E d cv lv ρP as vs → projRec as vs = vs
  | [], [], _ => rfl
  | .plain _ :: _, _ :: _, h => by simp [projRec, PlainVals.projRec_eq h.1]
  | .recur _ _ :: _, _ :: _, h => by simp [projRec, PlainVals.projRec_eq h.1, h.2]

/-- The values of a constructor's arguments, projected, are values of its non-recursive
arguments. -/
theorem ArgVals.plainVals {X : List ZFSet.{u} → Set ZFSet.{u}} {ρP : Nat → ZFSet.{u}} :
    ∀ {as : List CtorArg} {vs : List ZFSet.{u}}, ArgVals V hV hVV E d cv lv X ρP as vs →
      PlainVals V hV hVV E d cv lv ρP as (projRec as vs)
  | [], [], _ => trivial
  | .plain _ :: _, _ :: _, ⟨h, W, hW, hv⟩ =>
    ⟨ArgVals.plainVals h, W, hW, hv⟩
  | .recur _ _ :: _, _ :: _, ⟨h, _⟩ => ⟨ArgVals.plainVals h, rfl⟩

open Classical in
/-- The encoded values of a constructor's non-recursive arguments form a member of a Grothendieck
universe in which their types lie. -/
theorem plainVals_bounded {W : ZFSet.{u}} (hW : IsGrothendieck W) {ρP : Nat → ZFSet.{u}} :
    ∀ {as : List CtorArg}, ArgsIn V hV hVV E d cv lv W ρP as →
      ∃ B ∈ W, ∀ vs, PlainVals V hV hVV E d cv lv ρP as vs → listCode vs ∈ B
  | [], _ => by
    refine ⟨{∅}, hW.singleton_mem hW.empty_mem, fun vs hvs ↦ ?_⟩
    cases vs with
    | nil => exact ZFSet.mem_singleton.2 rfl
    | cons _ _ => exact hvs.elim
  | .plain B :: rest, ⟨hrest, hB⟩ => by
    obtain ⟨B', hB'W, hB'⟩ := plainVals_bounded hW hrest
    let X : List ZFSet.{u} → ZFSet.{u} := fun vs ↦
      if h : PlainVals V hV hVV E d cv lv ρP rest vs then (hB vs h).choose else ∅
    have hXW : ∀ vs, X vs ∈ W := fun vs ↦ by
      simp only [X]
      split_ifs with h
      · exact (hB vs h).choose_spec.1
      · exact hW.empty_mem
    let f : ↥B' → ZFSet.{u} := fun y ↦
      if h : ∃ vs, PlainVals V hV hVV E d cv lv ρP rest vs ∧ listCode vs = y.1 then
        ZFSet.range fun v : ↥(X h.choose) ↦ ZFSet.pair v.1 y.1
      else ∅
    refine ⟨ZFSet.iUnion f, hW.iUnion_mem f hB'W fun y ↦ ?_, fun vs hvs ↦ ?_⟩
    · simp only [f]
      split_ifs with h
      · exact hW.range_mem _ (hXW _) fun v ↦
          hW.kpair_mem (hW.mem_of_mem (hXW _) v.2) (hW.mem_of_mem hB'W y.2)
      · exact hW.empty_mem
    · cases vs with
      | nil => exact hvs.elim
      | cons v vs =>
        obtain ⟨hvs', Y, hY, hv⟩ := hvs
        have hy : listCode vs ∈ B' := hB' vs hvs'
        refine ZFSet.mem_iUnion.2 ⟨⟨listCode vs, hy⟩, ?_⟩
        have hex : ∃ ws, PlainVals V hV hVV E d cv lv ρP rest ws ∧ listCode ws = listCode vs :=
          ⟨vs, hvs', rfl⟩
        simp only [dite_eq_left hex]
        have hch : hex.choose = vs := listCode_injective hex.choose_spec.2
        have hXv : X hex.choose = Y := by
          rw [hch]
          simp only [X, dite_eq_left hvs']
          exact Option.some.inj ((hB vs hvs').choose_spec.2.symm.trans hY)
        rw [ZFSet.mem_range]
        exact ⟨⟨v, by rw [hXv]; exact hv⟩, rfl⟩
  | .recur _ _ :: rest, ⟨hrest, _⟩ => by
    obtain ⟨B', hB'W, hB'⟩ := plainVals_bounded hW hrest
    refine ⟨ZFSet.range fun y : ↥B' ↦ ZFSet.pair ∅ y.1,
      hW.range_mem _ hB'W fun y ↦ hW.kpair_mem hW.empty_mem (hW.mem_of_mem hB'W y.2),
      fun vs hvs ↦ ?_⟩
    cases vs with
    | nil => exact hvs.elim
    | cons v vs =>
      obtain ⟨hvs', rfl⟩ := hvs
      exact ZFSet.mem_range.2 ⟨⟨listCode vs, hB' vs hvs'⟩, rfl⟩

open Classical in
/-- At a family of members of a Grothendieck universe, the encoded values of a constructor's
arguments form a member of the universe, for a data family. -/
theorem argVals_bounded {W : ZFSet.{u}} (hW : IsGrothendieck W) {ρP : Nat → ZFSet.{u}}
    (hdata : d.level.eval lv ≠ 0) {X : List ZFSet.{u} → Set ZFSet.{u}}
    (hX : ∀ is, ∃ Z ∈ W, (Z : Set ZFSet.{u}) = X is) :
    ∀ {as : List CtorArg}, ArgsIn V hV hVV E d cv lv W ρP as →
      ∃ B ∈ W, ∀ vs, ArgVals V hV hVV E d cv lv X ρP as vs → listCode vs ∈ B
  | [], _ => by
    refine ⟨{∅}, hW.singleton_mem hW.empty_mem, fun vs hvs ↦ ?_⟩
    cases vs with
    | nil => exact ZFSet.mem_singleton.2 rfl
    | cons _ _ => exact hvs.elim
  | .plain B :: rest, ⟨hrest, hB⟩ => by
    obtain ⟨B', hB'W, hB'⟩ := argVals_bounded hW hdata hX hrest
    let Y : List ZFSet.{u} → ZFSet.{u} := fun vs ↦
      if h : ArgVals V hV hVV E d cv lv X ρP rest vs then
        (hB (projRec rest vs) (ArgVals.plainVals h)).choose else ∅
    have hYW : ∀ vs, Y vs ∈ W := fun vs ↦ by
      simp only [Y]
      split_ifs with h
      · exact (hB _ (ArgVals.plainVals h)).choose_spec.1
      · exact hW.empty_mem
    let f : ↥B' → ZFSet.{u} := fun y ↦
      if h : ∃ vs, ArgVals V hV hVV E d cv lv X ρP rest vs ∧ listCode vs = y.1 then
        ZFSet.range fun v : ↥(Y h.choose) ↦ ZFSet.pair v.1 y.1
      else ∅
    refine ⟨ZFSet.iUnion f, hW.iUnion_mem f hB'W fun y ↦ ?_, fun vs hvs ↦ ?_⟩
    · simp only [f]
      split_ifs with h
      · exact hW.range_mem _ (hYW _) fun v ↦
          hW.kpair_mem (hW.mem_of_mem (hYW _) v.2) (hW.mem_of_mem hB'W y.2)
      · exact hW.empty_mem
    · cases vs with
      | nil => exact hvs.elim
      | cons v vs =>
        obtain ⟨hvs', Z, hZ, hv⟩ := hvs
        refine ZFSet.mem_iUnion.2 ⟨⟨listCode vs, hB' vs hvs'⟩, ?_⟩
        have hex : ∃ ws, ArgVals V hV hVV E d cv lv X ρP rest ws ∧ listCode ws = listCode vs :=
          ⟨vs, hvs', rfl⟩
        simp only [dite_eq_left hex]
        have hch : hex.choose = vs := listCode_injective hex.choose_spec.2
        have hYv : Y hex.choose = Z := by
          rw [hch]
          simp only [Y, dite_eq_left hvs']
          exact Option.some.inj ((hB _ (ArgVals.plainVals hvs')).choose_spec.2.symm.trans hZ)
        rw [ZFSet.mem_range]
        exact ⟨⟨v, by rw [hYv]; exact hv⟩, rfl⟩
  | .recur Θ idx :: rest, ⟨hrest, hΘ⟩ => by
    obtain ⟨B', hB'W, hB'⟩ := argVals_bounded hW hdata hX hrest
    -- the fiber of `X` at the values of the indices, at the values of the telescope
    let T : List ZFSet.{u} → List ZFSet.{u} → ZFSet.{u} := fun vs θs ↦
      if h : ∃ is, (𝕄).interpList E E.rules d.nlevels true cv lv
          (Θ ++ (d.argTypes rest ++ d.params))
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP vs) θs) idx = some is then
        (hX h.choose).choose
      else ∅
    have hTW : ∀ vs θs, T vs θs ∈ W := fun vs θs ↦ by
      simp only [T]
      split_ifs with h
      · exact (hX h.choose).choose_spec.1
      · exact hW.empty_mem
    -- the codes of the recursive argument at the values of the arguments before it
    let R : List ZFSet.{u} → ZFSet.{u} := fun vs ↦
      if h : ArgVals V hV hVV E d cv lv X ρP rest vs then
        (lamTele_bounded hW (T vs) (hΘ _ (ArgVals.plainVals h)) fun θs _ ↦ hTW vs θs).choose
      else ∅
    have hRW : ∀ vs, R vs ∈ W := fun vs ↦ by
      simp only [R]
      split_ifs with h
      · exact (lamTele_bounded hW (T vs) (hΘ _ (ArgVals.plainVals h))
          fun θs _ ↦ hTW vs θs).choose_spec.1
      · exact hW.empty_mem
    let f : ↥B' → ZFSet.{u} := fun y ↦
      if h : ∃ vs, ArgVals V hV hVV E d cv lv X ρP rest vs ∧ listCode vs = y.1 then
        ZFSet.range fun v : ↥(R h.choose) ↦ ZFSet.pair v.1 y.1
      else ∅
    refine ⟨ZFSet.iUnion f, hW.iUnion_mem f hB'W fun y ↦ ?_, fun vs hvs ↦ ?_⟩
    · simp only [f]
      split_ifs with h
      · exact hW.range_mem _ (hRW _) fun v ↦
          hW.kpair_mem (hW.mem_of_mem (hRW _) v.2) (hW.mem_of_mem hB'W y.2)
      · exact hW.empty_mem
    · cases vs with
      | nil => exact hvs.elim
      | cons v vs =>
        obtain ⟨hvs', hrec⟩ := hvs
        refine ZFSet.mem_iUnion.2 ⟨⟨listCode vs, hB' vs hvs'⟩, ?_⟩
        have hex : ∃ ws, ArgVals V hV hVV E d cv lv X ρP rest ws ∧ listCode ws = listCode vs :=
          ⟨vs, hvs', rfl⟩
        simp only [dite_eq_left hex]
        have hch : hex.choose = vs := listCode_injective hex.choose_spec.2
        have hvR : v ∈ R vs := by
          simp only [R, dite_eq_left hvs']
          unfold RecVals at hrec
          rw [ite_eq_right hdata] at hrec
          obtain ⟨g, rfl, hg⟩ := hrec
          refine (lamTele_bounded hW (T vs) (hΘ _ (ArgVals.plainVals hvs'))
            fun θs _ ↦ hTW vs θs).choose_spec.2 g fun θs hθs ↦ ?_
          obtain ⟨is, his, hgis⟩ := hg θs hθs
          have hexis : ∃ is, (𝕄).interpList E E.rules d.nlevels true cv lv
              (Θ ++ (d.argTypes rest ++ d.params))
              (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP vs) θs) idx = some is :=
            ⟨is, his⟩
          simp only [T, dite_eq_left hexis]
          have hisch : hexis.choose = is := Option.some.inj (hexis.choose_spec.symm.trans his)
          have hmem := (hX hexis.choose).choose_spec.2
          rw [← SetLike.mem_coe, hmem, hisch]
          exact hgis
        rw [ZFSet.mem_range]
        exact ⟨⟨v, by rw [hch]; exact hvR⟩, rfl⟩

/-- The operator of the constructors of a data family keeps families of members of a
Grothendieck universe in which the types of the constructors' arguments lie. -/
theorem indOp_mem {W : ZFSet.{u}} (hW : IsGrothendieck W) {ρP : Nat → ZFSet.{u}}
    (hdata : d.level.eval lv ≠ 0)
    (hA : ∀ (k : Nat) (hk : k < d.ctors.length), ArgsIn V hV hVV E d cv lv W ρP (d.ctors[k]).args)
    {X : List ZFSet.{u} → Set ZFSet.{u}} (hX : ∀ is, ∃ Z ∈ W, (Z : Set ZFSet.{u}) = X is)
    (is : List ZFSet.{u}) :
    ∃ Z ∈ W, (Z : Set ZFSet.{u}) = indOp V hV hVV E d cv lv ρP X is := by
  have hB : ∀ k, ∃ B ∈ W, ∀ (hk : k < d.ctors.length) (vs : List ZFSet.{u}),
      ArgVals V hV hVV E d cv lv X ρP (d.ctors[k]).args vs → listCode vs ∈ B := fun k ↦ by
    by_cases hk : k < d.ctors.length
    · obtain ⟨B, hBW, hB⟩ := argVals_bounded hW hdata hX (hA k hk)
      exact ⟨B, hBW, fun _ vs hvs ↦ hB vs hvs⟩
    · exact ⟨∅, hW.empty_mem, fun hk' ↦ absurd hk' hk⟩
  choose B hBW hBmem using hB
  let R : Nat → ZFSet.{u} := fun k ↦ ZFSet.range fun y : ↥(B k) ↦ ZFSet.pair (natCode k) y.1
  have hRW : ∀ k, R k ∈ W := fun k ↦ hW.range_mem _ (hBW k) fun y ↦
    hW.kpair_mem (hW.natCode_mem k) (hW.mem_of_mem (hBW k) y.2)
  refine ⟨(finUnion R d.ctors.length).sep fun x ↦ x ∈ indOp V hV hVV E d cv lv ρP X is,
    hW.mem_of_subset (hW.finUnion_mem fun k _ ↦ hRW k) ZFSet.sep_subset, ?_⟩
  ext x
  simp only [SetLike.mem_coe, ZFSet.mem_sep, and_iff_right_iff_imp]
  intro hx
  obtain ⟨k, hk, vs, hvs, -, rfl⟩ := hx
  rw [ite_eq_right hdata]
  exact mem_finUnion.2 ⟨k, hk, ZFSet.mem_range.2 ⟨⟨listCode vs, hBmem k hk vs hvs⟩, rfl⟩⟩

variable (V hV hVV E d cv lv) in
/-- The elements of the family that the recursive arguments of a constructor application use:
at a value list of a recursive argument's telescope, the value of the argument there, in the
fiber at the values of its indices. -/
def UsedIn (ρP : Nat → ZFSet.{u}) :
    List CtorArg → List ZFSet.{u} → List ZFSet.{u} → ZFSet.{u} → Prop
  | .recur Θ idx :: rest, v :: vs, j, y => UsedIn ρP rest vs j y ∨
      ∃ θs, (𝕄).TeleVals E E.rules d.nlevels true cv lv (d.argTypes rest ++ d.params)
          (SModel.pushAll (M := 𝕄) ρP (projRec rest vs)) Θ θs ∧
        (𝕄).interpList E E.rules d.nlevels true cv lv (Θ ++ (d.argTypes rest ++ d.params))
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP vs) θs) idx = some j ∧
        (𝕄).appVals v θs = some y
  | .plain _ :: rest, _ :: vs, j, y => UsedIn ρP rest vs j y
  | _, _, _, _ => False

/-- The values of a constructor's arguments at a family remain values at the part of the family
its recursive arguments use, for a data family. -/
theorem ArgVals.restrict {ρP : Nat → ZFSet.{u}} (hdata : d.level.eval lv ≠ 0)
    {X Y : List ZFSet.{u} → Set ZFSet.{u}} : ∀ {as : List CtorArg} {vs : List ZFSet.{u}},
      (∀ j y, UsedIn V hV hVV E d cv lv ρP as vs j y → y ∈ X j → y ∈ Y j) →
      ArgVals V hV hVV E d cv lv X ρP as vs → ArgVals V hV hVV E d cv lv Y ρP as vs
  | [], [], _, _ => trivial
  | .plain _ :: _, _ :: _, hY, ⟨h, hv⟩ => ⟨ArgVals.restrict hdata hY h, hv⟩
  | .recur Θ idx :: rest, v :: vs, hY, ⟨h, hrec⟩ => by
    refine ⟨ArgVals.restrict hdata (fun j y hu hy ↦ hY j y (.inl hu) hy) h, ?_⟩
    unfold RecVals at hrec ⊢
    rw [ite_eq_right hdata] at hrec ⊢
    obtain ⟨g, rfl, hg⟩ := hrec
    refine ⟨g, rfl, fun θs hθs ↦ ?_⟩
    obtain ⟨is, his, hgis⟩ := hg θs hθs
    exact ⟨is, his, hY is (g θs) (.inr ⟨θs, hθs, his, SModel.appVals_lamTele _ hθs⟩) hgis⟩

variable (V hV hVV E d cv lv) in
open Classical in
/-- The element of the family that a constructor application uses at an encoded position and
value list of a recursive argument's telescope, with the values of the indices. -/
noncomputable def decodeUse (ρP : Nat → ZFSet.{u}) :
    List CtorArg → List ZFSet.{u} → ZFSet.{u} → Option (List ZFSet.{u} × ZFSet.{u})
  | .recur Θ idx :: rest, v :: vs, c =>
      if h : ∃ θs, c = ZFSet.pair (natCode rest.length) (listCode θs) then
        ((𝕄).interpList E E.rules d.nlevels true cv lv (Θ ++ (d.argTypes rest ++ d.params))
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP vs) h.choose) idx).bind
          fun j ↦ ((𝕄).appVals v h.choose).map fun y ↦ (j, y)
      else decodeUse ρP rest vs c
  | .plain _ :: rest, _ :: vs, c => decodeUse ρP rest vs c
  | _, _, _ => none

/-- The positions and value lists of the recursive arguments' telescopes, encoded, form a member
of a Grothendieck universe in which the types of the arguments lie, independent of the family,
and determine the elements the arguments use. -/
theorem aritySet_exists {W : ZFSet.{u}} (hW : IsGrothendieck W) {ρP : Nat → ZFSet.{u}} :
    ∀ {as : List CtorArg}, ArgsIn V hV hVV E d cv lv W ρP as →
      ∃ AS ∈ W, (∀ c ∈ AS, ∃ r < as.length, ∃ z, c = ZFSet.pair (natCode r) z) ∧
        ∀ (X : List ZFSet.{u} → Set ZFSet.{u}) (vs : List ZFSet.{u}),
          ArgVals V hV hVV E d cv lv X ρP as vs → ∀ j y,
            UsedIn V hV hVV E d cv lv ρP as vs j y →
            ∃ c ∈ AS, decodeUse V hV hVV E d cv lv ρP as vs c = some (j, y)
  | [], _ => ⟨∅, hW.empty_mem, fun c hc ↦ absurd hc (ZFSet.notMem_empty c),
      fun _ vs hvs ↦ by cases vs <;> exact fun _ _ hu ↦ hu.elim⟩
  | .plain _ :: rest, ⟨hrest, _⟩ => by
    obtain ⟨AS, hASW, hfirst, huse⟩ := aritySet_exists hW hrest
    refine ⟨AS, hASW, fun c hc ↦ ?_, fun X vs hvs j y hu ↦ ?_⟩
    · obtain ⟨r, hr, z, rfl⟩ := hfirst c hc
      exact ⟨r, by simp; omega, z, rfl⟩
    · cases vs with
      | nil => exact hvs.elim
      | cons v vs => exact huse X vs hvs.1 j y hu
  | .recur Θ idx :: rest, ⟨hrest, hΘ⟩ => by
    obtain ⟨AS, hASW, hfirst, huse⟩ := aritySet_exists hW hrest
    obtain ⟨PS, hPSW, hPS⟩ := plainVals_bounded hW hrest
    classical
    let TS : ↥PS → ZFSet.{u} := fun y ↦
      if h : ∃ ws, PlainVals V hV hVV E d cv lv ρP rest ws ∧ listCode ws = y.1 then
        (teleVals_bounded hW (hΘ h.choose h.choose_spec.1)).choose
      else ∅
    have hTSW : ∀ y, TS y ∈ W := fun y ↦ by
      simp only [TS]
      split_ifs with h
      · exact (teleVals_bounded hW (hΘ h.choose h.choose_spec.1)).choose_spec.1
      · exact hW.empty_mem
    let NS : ↥PS → ZFSet.{u} := fun y ↦
      ZFSet.range fun z : ↥(TS y) ↦ ZFSet.pair (natCode rest.length) z.1
    have hNSW : ∀ y, NS y ∈ W := fun y ↦ hW.range_mem _ (hTSW y) fun z ↦
      hW.kpair_mem (hW.natCode_mem _) (hW.mem_of_mem (hTSW y) z.2)
    refine ⟨AS ∪ ZFSet.iUnion NS, hW.union_mem hASW (hW.iUnion_mem NS hPSW hNSW),
      fun c hc ↦ ?_, fun X vs hvs j y hu ↦ ?_⟩
    · rcases ZFSet.mem_union.1 hc with hc | hc
      · obtain ⟨r, hr, z, rfl⟩ := hfirst c hc
        exact ⟨r, by simp; omega, z, rfl⟩
      · obtain ⟨y, hy⟩ := ZFSet.mem_iUnion.1 hc
        obtain ⟨z, rfl⟩ := ZFSet.mem_range.1 hy
        exact ⟨rest.length, by simp, z.1, rfl⟩
    · cases vs with
      | nil => exact hvs.elim
      | cons v vs =>
        obtain ⟨hvs', -⟩ := hvs
        rcases hu with hu | ⟨θs, hθs, hj, hy⟩
        · -- an element used further in
          obtain ⟨c, hc, hdec⟩ := huse X vs hvs' j y hu
          refine ⟨c, ZFSet.mem_union.2 (Or.inl hc), ?_⟩
          obtain ⟨r, hr, z, rfl⟩ := hfirst _ hc
          have hne : ¬ ∃ θs, ZFSet.pair (natCode r) z =
              ZFSet.pair (natCode rest.length) (listCode θs) := by
            rintro ⟨θs, h⟩
            have := natCode_injective (ZFSet.pair_inj.1 h).1
            omega
          simp only [decodeUse, dite_eq_right hne]
          exact hdec
        · -- an element used here
          have hpv := ArgVals.plainVals hvs'
          have hy₀ : listCode (projRec rest vs) ∈ PS := hPS _ hpv
          have hex : ∃ ws, PlainVals V hV hVV E d cv lv ρP rest ws ∧
              listCode ws = (⟨listCode (projRec rest vs), hy₀⟩ : ↥PS).1 := ⟨_, hpv, rfl⟩
          have hch : hex.choose = projRec rest vs := listCode_injective hex.choose_spec.2
          have hθ : listCode θs ∈ TS ⟨listCode (projRec rest vs), hy₀⟩ := by
            simp only [TS, dite_eq_left hex]
            exact (teleVals_bounded hW (hΘ hex.choose hex.choose_spec.1)).choose_spec.2 θs
              (by rw [hch]; exact hθs)
          refine ⟨ZFSet.pair (natCode rest.length) (listCode θs), ZFSet.mem_union.2 (Or.inr
            (ZFSet.mem_iUnion.2 ⟨⟨_, hy₀⟩, ZFSet.mem_range.2 ⟨⟨_, hθ⟩, rfl⟩⟩)), ?_⟩
          have hex' : ∃ θs', ZFSet.pair (natCode rest.length) (listCode θs) =
              ZFSet.pair (natCode rest.length) (listCode θs') := ⟨θs, rfl⟩
          have hch' : hex'.choose = θs :=
            (listCode_injective (ZFSet.pair_inj.1 hex'.choose_spec).2).symm
          simp only [decodeUse, dite_eq_left hex', hch', hj, Option.bind_some, hy, Option.map_some]

/-- The fibers of a data family lie in a Grothendieck universe that contains `ω` and in which the
types of its constructors' arguments lie: the operator of its constructors keeps families of
members of the universe and is accessible, an application using the elements its recursive
arguments name, encoded among the arities of the constructors. -/
theorem indFam_mem {W : ZFSet.{u}} (hW : IsGrothendieck W) (hω : ZFSet.omega ∈ W)
    {ρP : Nat → ZFSet.{u}} (hdata : d.level.eval lv ≠ 0)
    (hA : ∀ (k : Nat) (hk : k < d.ctors.length), ArgsIn V hV hVV E d cv lv W ρP (d.ctors[k]).args)
    (is : List ZFSet.{u}) :
    ∃ Z ∈ W, (Z : Set ZFSet.{u}) = indFam V hV hVV E d cv lv ρP is := by
  have hAS : ∀ k, ∃ AS ∈ W, ∀ (hk : k < d.ctors.length) (X : List ZFSet.{u} → Set ZFSet.{u})
      (vs : List ZFSet.{u}), ArgVals V hV hVV E d cv lv X ρP (d.ctors[k]).args vs → ∀ j y,
        UsedIn V hV hVV E d cv lv ρP (d.ctors[k]).args vs j y →
        ∃ c ∈ AS, decodeUse V hV hVV E d cv lv ρP (d.ctors[k]).args vs c = some (j, y) :=
    fun k ↦ by
      by_cases hk : k < d.ctors.length
      · obtain ⟨AS, hASW, -, huse⟩ := aritySet_exists hW (hA k hk)
        exact ⟨AS, hASW, fun _ ↦ huse⟩
      · exact ⟨∅, hW.empty_mem, fun hk' ↦ absurd hk' hk⟩
  choose AS hASW hAS using hAS
  let RA : Nat → ZFSet.{u} := fun k ↦ ZFSet.range fun c : ↥(AS k) ↦ ZFSet.pair (natCode k) c.1
  have hRAW : ∀ k, RA k ∈ W := fun k ↦ hW.range_mem _ (hASW k) fun c ↦
    hW.kpair_mem (hW.natCode_mem k) (hW.mem_of_mem (hASW k) c.2)
  let A : ZFSet.{u} := ZFSet.omega ∪ finUnion RA d.ctors.length
  have hAW : A ∈ W := hW.union_mem hω (hW.finUnion_mem fun k _ ↦ hRAW k)
  have hAinf : Cardinal.aleph0 ≤ Cardinal.mk ↥A :=
    aleph0_le_mk_omega.trans (Cardinal.mk_le_of_injective
      (f := fun x : ↥ZFSet.omega.{u} ↦ (⟨x.1, ZFSet.mem_union.2 (Or.inl x.2)⟩ : ↥A))
      fun x y h ↦ Subtype.ext (by have := congrArg Subtype.val h; exact this))
  refine hW.lfp_mem (indOpHom V hV hVV E d cv lv ρP) hAW hAinf
    (fun X hX i ↦ indOp_mem hW hdata hA hX i) (fun X i x hx ↦ ?_) is
  obtain ⟨k, hk, vs, hvs, his, rfl⟩ := hx
  let Y : List ZFSet.{u} → Set ZFSet.{u} := fun j ↦
    {y | y ∈ X j ∧ UsedIn V hV hVV E d cv lv ρP (d.ctors[k]).args vs j y}
  refine ⟨Y, fun j y hy ↦ hy.1, ?_,
    ⟨k, hk, vs, ArgVals.restrict hdata (fun j y hu hy ↦ ⟨hy, hu⟩) hvs, his, rfl⟩⟩
  have hcode : ∀ p : Σ j, Y j, ∃ c ∈ AS k,
      decodeUse V hV hVV E d cv lv ρP (d.ctors[k]).args vs c = some (p.1, p.2.1) :=
    fun p ↦ hAS k hk X vs hvs p.1 p.2.1 p.2.2.2
  choose c hc hdec using hcode
  refine Cardinal.mk_le_of_injective (f := fun p ↦ (⟨ZFSet.pair (natCode k) (c p),
    ZFSet.mem_union.2 (Or.inr (mem_finUnion.2 ⟨k, hk, ZFSet.mem_range.2
      ⟨⟨c p, hc p⟩, rfl⟩⟩))⟩ : ↥A)) ?_
  intro p q hpq
  have hcpq : c p = c q := (ZFSet.pair_inj.1 (congrArg Subtype.val hpq)).2
  have h := (hdec p).symm.trans (hcpq ▸ hdec q)
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact Sigma.subtype_ext h.1 h.2

end Args

end SSet

end Eigenius
