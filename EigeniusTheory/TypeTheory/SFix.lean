module

public import EigeniusTheory.TypeTheory.SSet
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Least fixed points in a Grothendieck universe

Chapter 2, Section 2.9.3 (the inductive families of the stratified model).

An inductive family is interpreted by the least fixed point of the operator of its
constructors, a family of sets indexed by the values of the indices. Its fibers lie in a
Grothendieck universe `V` when the operator takes families of members of `V` to families of
members of `V` and is accessible: an element of a value of the operator uses at most `#A`
elements of the argument, for an infinite `A ∈ V`. The approximants of the least fixed point
(Mathlib's `OrdinalApprox.lfpApprox`) reach it at the successor `λ` of `#A`, which is regular,
and the fibers of every approximant up to `λ` are members of `V`: a union over the earlier
approximants is indexed by the power set of `A`, whose size is at least `λ`
(`IsGrothendieck.lfp_mem`).
-/

@[expose] public section

namespace Eigenius

universe u

open Cardinal Ordinal OrdinalApprox

/-- The subsets of a set inject into its power set. -/
theorem two_pow_le_mk_powerset (A : ZFSet.{u}) : 2 ^ #↥A ≤ #↥A.powerset := by
  rw [← mk_set]
  refine mk_le_of_injective (f := fun S : Set ↥A ↦
    ⟨A.sep fun x ↦ ∃ h : x ∈ A, (⟨x, h⟩ : ↥A) ∈ S, ZFSet.mem_powerset.2 ZFSet.sep_subset⟩) ?_
  intro S T h
  ext ⟨x, hx⟩
  have := congrArg (fun z : ↥A.powerset ↦ x ∈ (z : ZFSet.{u})) h
  simp only [ZFSet.mem_sep, eq_iff_iff] at this
  exact ⟨fun hS ↦ (this.1 ⟨hx, hx, hS⟩).2.elim fun _ h ↦ h,
    fun hT ↦ (this.2 ⟨hx, hx, hT⟩).2.elim fun _ h ↦ h⟩

variable {I : Type (u + 1)}

/-- An element of an approximant enters the fixed point at an earlier one. -/
theorem mem_lfpApprox {Φ : (I → Set ZFSet.{u}) →o (I → Set ZFSet.{u})} {a : Ordinal.{u + 1}}
    {i : I} {x : ZFSet.{u}} :
    x ∈ lfpApprox Φ ⊥ a i ↔ ∃ b < a, x ∈ Φ (lfpApprox Φ ⊥ b) i := by
  rw [lfpApprox]
  simp only [Pi.sup_apply, iSup_apply, Pi.bot_apply, Set.bot_eq_empty, Set.sup_eq_union,
    Set.iSup_eq_iUnion, Set.empty_union, Set.mem_iUnion, exists_prop]

namespace IsGrothendieck

variable {V : ZFSet.{u}} (hV : IsGrothendieck V)
include hV

/-- The least fixed point of an accessible operator that keeps families of members of a
Grothendieck universe has its fibers in the universe. -/
theorem lfp_mem (Φ : (I → Set ZFSet.{u}) →o (I → Set ZFSet.{u})) {A : ZFSet.{u}} (hA : A ∈ V)
    (hAinf : ℵ₀ ≤ #↥A)
    (hΦ : ∀ X : I → Set ZFSet.{u}, (∀ i, ∃ Z ∈ V, (Z : Set ZFSet.{u}) = X i) →
      ∀ i, ∃ Z ∈ V, (Z : Set ZFSet.{u}) = Φ X i)
    (hacc : ∀ (X : I → Set ZFSet.{u}) (i : I) (x : ZFSet.{u}), x ∈ Φ X i →
      ∃ Y ≤ X, #(Σ j, Y j) ≤ #↥A ∧ x ∈ Φ Y i) (i : I) :
    ∃ Z ∈ V, (Z : Set ZFSet.{u}) = OrderHom.lfp Φ i := by
  have hreg := isRegular_succ hAinf
  set o := (Order.succ #↥A).ord with ho
  -- the approximants up to `o` have their fibers in `V`
  have hstage : ∀ a ≤ o, ∀ i, ∃ Z ∈ V, (Z : Set ZFSet.{u}) = lfpApprox Φ ⊥ a i := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro ha i
      by_cases ha0 : a = 0
      · subst ha0
        refine ⟨∅, hV.empty_mem, ?_⟩
        ext x
        simp only [SetLike.mem_coe, ZFSet.notMem_empty, false_iff, mem_lfpApprox]
        rintro ⟨b, hb, -⟩
        exact absurd hb (by simp)
      -- the power set of `A` maps onto the ordinals below `a`
      have hne : Nonempty (Set.Iio a) :=
        ⟨⟨0, pos_iff_ne_zero.2 ha0⟩⟩
      have hcard : a.card ≤ #↥A.powerset :=
        ((card_le_card ha).trans (card_ord _).le).trans
          ((Order.succ_le_of_lt (cantor _)).trans (two_pow_le_mk_powerset A))
      have hle : lift.{u + 1} #(Set.Iio a) ≤ lift.{u + 2} #↥A.powerset := by
        rw [mk_Iio_ordinal, Cardinal.lift_lift, Cardinal.lift_le]
        exact hcard
      obtain ⟨e⟩ := lift_mk_le'.1 hle
      let g : ↥A.powerset → Set.Iio a := Function.invFun e
      have hg : Function.Surjective g := Function.invFun_surjective e.injective
      choose Zf hZfV hZf using fun b : Set.Iio a ↦
        hΦ (lfpApprox Φ ⊥ b) (fun j ↦ ih b b.2 (b.2.le.trans ha) j) i
      refine ⟨ZFSet.iUnion fun p : ↥A.powerset ↦ Zf (g p),
        hV.iUnion_mem _ (hV.powerset_mem hA) fun p ↦ hZfV _, ?_⟩
      ext x
      simp only [SetLike.mem_coe, ZFSet.mem_iUnion, mem_lfpApprox]
      constructor
      · rintro ⟨p, hp⟩
        refine ⟨(g p).1, (g p).2, ?_⟩
        rw [← hZf]
        exact hp
      · rintro ⟨b, hb, hx⟩
        obtain ⟨p, hp⟩ := hg ⟨b, hb⟩
        refine ⟨p, ?_⟩
        rw [hp]
        change x ∈ (Zf ⟨b, hb⟩ : Set ZFSet.{u})
        rw [hZf]
        exact hx
  -- the approximant at `o` is a fixed point
  have hfix : Φ (lfpApprox Φ ⊥ o) ≤ lfpApprox Φ ⊥ o := by
    intro i x hx
    obtain ⟨Y, hY, hYcard, hxY⟩ := hacc _ i x hx
    have hent : ∀ p : Σ j, Y j, ∃ b < o, (p.2 : ZFSet.{u}) ∈ Φ (lfpApprox Φ ⊥ b) p.1 :=
      fun p ↦ mem_lfpApprox.1 (hY p.1 p.2.2)
    choose β hβ hβmem using hent
    have hsup : ⨆ p, β p + 1 < o := by
      refine iSup_add_one_lt_of_lt_cof ?_ hβ
      rw [hreg.cof_ord]
      exact hYcard.trans_lt (Order.lt_succ _)
    have hYc : Y ≤ lfpApprox Φ ⊥ (⨆ p, β p + 1) := by
      intro j y hy
      exact mem_lfpApprox.2 ⟨β ⟨j, ⟨y, hy⟩⟩,
        (lt_add_one _).trans_le (Ordinal.le_iSup (fun p ↦ β p + 1) ⟨j, ⟨y, hy⟩⟩),
        hβmem ⟨j, ⟨y, hy⟩⟩⟩
    exact apply_lfpApprox_le_lfpApprox_of_lt Φ hsup i (Φ.mono hYc i hxY)
  have heq : lfpApprox Φ ⊥ o = OrderHom.lfp Φ :=
    le_antisymm (lfpApprox_le_of_mem_fixedPoints Φ (OrderHom.isFixedPt_lfp Φ) bot_le o)
      (OrderHom.lfp_le Φ hfix)
  obtain ⟨Z, hZV, hZ⟩ := hstage o le_rfl i
  exact ⟨Z, hZV, hZ.trans (congrFun heq i)⟩

end IsGrothendieck

end Eigenius
