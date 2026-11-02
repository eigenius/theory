module

public import Mathlib.Algebra.MvPolynomial.Eval
public import EigeniusTheory.Justification.Support

/-!
# Support as a provenance semiring

Chapter 3, Section 3.6.3 (`def:jl-semirings`, `def:jl-prov`, `thm:jl-supp-hom`,
`thm:jl-min-hom`, `thm:jl-lineage`), after Green, Karvounarakis, and Tannen (2007).

Relative to a proposition, application acts as a product and sum as a sum over alternative
derivations. `Why X` is the semiring of finite sets of finite subsets of `X`, with union as the
sum and pairwise union as the product; `Pos X` is its quotient by absorption, the antichains,
reached by the homomorphism `Min`; `Lin X` records which elements were used. The provenance
polynomial `prov` evaluates the clauses of support in the free commutative semiring on the
leaves, `MvPolynomial (Leaf Name) ℕ`, and support is its image under the homomorphism sending
each indeterminate to the singleton alternative. The lineage query `lo` is the image of support
in `Lin`, which does not factor through `Min`.
-/

@[expose] public section

namespace Eigenius

open ConstantSpec (minimals mem_minimals exists_minimal_subset)

/-! ### The semiring `Why(X)` -/

/-- `Why(X)`: finite sets of finite subsets of `X` (`def:jl-semirings`), the alternatives of a
justification. -/
@[ext]
structure Why (X : Type) where
  /-- The alternatives. -/
  alts : Finset (Finset X)

namespace Why

variable {X : Type}

instance : Zero (Why X) := ⟨⟨∅⟩⟩
instance : One (Why X) := ⟨⟨{∅}⟩⟩

@[simp] theorem alts_zero : (0 : Why X).alts = ∅ := rfl
@[simp] theorem alts_one : (1 : Why X).alts = {∅} := rfl
@[simp] theorem mk_empty : (⟨∅⟩ : Why X) = 0 := rfl
@[simp] theorem mk_singleton_empty : (⟨{∅}⟩ : Why X) = 1 := rfl

variable [DecidableEq X]

instance : Add (Why X) := ⟨fun S T ↦ ⟨S.alts ∪ T.alts⟩⟩
instance : Mul (Why X) := ⟨fun S T ↦ ⟨Finset.image₂ (· ∪ ·) S.alts T.alts⟩⟩

@[simp] theorem alts_add (S T : Why X) : (S + T).alts = S.alts ∪ T.alts := rfl
@[simp] theorem alts_mul (S T : Why X) :
    (S * T).alts = Finset.image₂ (· ∪ ·) S.alts T.alts := rfl

/-- `Why(X)` is a commutative semiring: `S + T = S ∪ T`, `S · T = {a ∪ b | a ∈ S, b ∈ T}`,
`0 = ∅`, and `1 = {∅}`. -/
instance : CommSemiring (Why X) where
  add_assoc _ _ _ := Why.ext (Finset.union_assoc _ _ _)
  zero_add _ := Why.ext (Finset.empty_union _)
  add_zero _ := Why.ext (Finset.union_empty _)
  add_comm _ _ := Why.ext (Finset.union_comm _ _)
  nsmul := nsmulRec
  mul_assoc _ _ _ := Why.ext (Finset.image₂_assoc fun a b c ↦ Finset.union_assoc a b c)
  one_mul _ := Why.ext (by simp [Finset.image₂_singleton_left])
  mul_one _ := Why.ext (by simp [Finset.image₂_singleton_right])
  zero_mul _ := Why.ext Finset.image₂_empty_left
  mul_zero _ := Why.ext Finset.image₂_empty_right
  left_distrib _ _ _ := Why.ext Finset.image₂_union_right
  right_distrib _ _ _ := Why.ext Finset.image₂_union_left
  mul_comm _ _ := Why.ext (Finset.image₂_comm fun a b ↦ Finset.union_comm a b)

/-- A sum of alternatives is their union. -/
theorem alts_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Why X) :
    (∑ i ∈ s, f i).alts = s.biUnion fun i ↦ (f i).alts := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.biUnion_insert, alts_add, ih]

/-- The homomorphism `h : ℕ[X] → Why(X)` with `h(λ) = {{λ}}` (Theorem `thm:jl-supp-hom`). -/
noncomputable def ofPoly : MvPolynomial X ℕ →+* Why X :=
  MvPolynomial.eval₂Hom (Nat.castRingHom (Why X)) fun x ↦ ⟨{{x}}⟩

@[simp] theorem ofPoly_X (x : X) : ofPoly (MvPolynomial.X x) = ⟨{{x}}⟩ :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-! ### Idempotence and absorption -/

/-- `S + S = S`: the sum of `Why(X)` is idempotent. -/
theorem add_self (S : Why X) : S + S = S := Why.ext (Finset.union_self _)

/-- `S ⊆ S · S`: every alternative is a product with itself. -/
theorem alts_subset_mul_self (S : Why X) : S.alts ⊆ (S * S).alts := fun a ha ↦ by
  rw [alts_mul]
  exact Finset.mem_image₂.mpr ⟨a, ha, a, ha, Finset.union_self a⟩

end Why

/-! ### `Min` and the antichains `Pos(X)` -/

section Minimals

variable {X : Type} [DecidableEq X]

/-- Two sets with the same elements below every element have the same minimal elements. -/
theorem minimals_eq_of_subset {A B : Finset (Finset X)} (hAB : A ⊆ B)
    (h : ∀ b ∈ B, ∃ a ∈ A, a ⊆ b) : minimals A = minimals B := by
  ext c
  simp only [mem_minimals]
  constructor
  · rintro ⟨hc, hmin⟩
    refine ⟨hAB hc, fun d hd hdc ↦ ?_⟩
    obtain ⟨a, ha, had⟩ := h d hd
    have := hmin a ha (had.trans hdc)
    subst this
    exact Finset.Subset.antisymm hdc had
  · rintro ⟨hc, hmin⟩
    obtain ⟨a, ha, hac⟩ := h c hc
    have := hmin a (hAB ha) hac
    subst this
    exact ⟨ha, fun d hd hdc ↦ hmin d (hAB hd) hdc⟩

theorem minimals_minimals (S : Finset (Finset X)) : minimals (minimals S) = minimals S :=
  minimals_eq_of_subset (Finset.filter_subset _ _) fun _ hb ↦ exists_minimal_subset hb

theorem minimals_union_left (S T : Finset (Finset X)) :
    minimals (minimals S ∪ T) = minimals (S ∪ T) := by
  refine minimals_eq_of_subset (Finset.union_subset_union_left (Finset.filter_subset _ _))
    fun b hb ↦ ?_
  rcases Finset.mem_union.mp hb with hb | hb
  · obtain ⟨m, hm, hmb⟩ := exists_minimal_subset hb
    exact ⟨m, Finset.mem_union_left _ hm, hmb⟩
  · exact ⟨b, Finset.mem_union_right _ hb, subset_rfl⟩

theorem minimals_union_right (S T : Finset (Finset X)) :
    minimals (S ∪ minimals T) = minimals (S ∪ T) := by
  rw [Finset.union_comm S, minimals_union_left, Finset.union_comm]

theorem minimals_image₂_left (S T : Finset (Finset X)) :
    minimals (Finset.image₂ (· ∪ ·) (minimals S) T) = minimals (Finset.image₂ (· ∪ ·) S T) := by
  refine minimals_eq_of_subset (Finset.image₂_subset_right (Finset.filter_subset _ _))
    fun b hb ↦ ?_
  obtain ⟨a, ha, c, hc, rfl⟩ := Finset.mem_image₂.mp hb
  obtain ⟨m, hm, hma⟩ := exists_minimal_subset ha
  exact ⟨m ∪ c, Finset.mem_image₂_of_mem hm hc, Finset.union_subset_union_left hma⟩

theorem minimals_image₂_right (S T : Finset (Finset X)) :
    minimals (Finset.image₂ (· ∪ ·) S (minimals T)) = minimals (Finset.image₂ (· ∪ ·) S T) := by
  rw [Finset.image₂_comm fun a b ↦ Finset.union_comm a b, minimals_image₂_left,
    Finset.image₂_comm fun a b ↦ Finset.union_comm a b]

theorem minimals_empty : minimals (∅ : Finset (Finset X)) = ∅ := rfl

theorem minimals_singleton_empty : minimals ({∅} : Finset (Finset X)) = {∅} := by
  ext c
  simp only [mem_minimals, Finset.mem_singleton]
  constructor
  · exact fun h ↦ h.1
  · rintro rfl
    exact ⟨rfl, fun _ hd _ ↦ hd⟩

end Minimals

/-- `Pos(X)`: the finite antichains of finite subsets of `X`, as the fixed points of `Min`
(`def:jl-semirings`). -/
@[ext]
structure Pos (X : Type) [DecidableEq X] where
  /-- The alternatives, pairwise incomparable. -/
  alts : Finset (Finset X)
  /-- No alternative contains another. -/
  minimals_alts : minimals alts = alts

namespace Pos

variable {X : Type} [DecidableEq X]

instance : Zero (Pos X) := ⟨⟨∅, minimals_empty⟩⟩
instance : One (Pos X) := ⟨⟨{∅}, minimals_singleton_empty⟩⟩
instance : Add (Pos X) := ⟨fun S T ↦ ⟨minimals (S.alts ∪ T.alts), minimals_minimals _⟩⟩
instance : Mul (Pos X) :=
  ⟨fun S T ↦ ⟨minimals (Finset.image₂ (· ∪ ·) S.alts T.alts), minimals_minimals _⟩⟩

@[simp] theorem alts_zero : (0 : Pos X).alts = ∅ := rfl
@[simp] theorem alts_one : (1 : Pos X).alts = {∅} := rfl
@[simp] theorem alts_add (S T : Pos X) : (S + T).alts = minimals (S.alts ∪ T.alts) := rfl
@[simp] theorem alts_mul (S T : Pos X) :
    (S * T).alts = minimals (Finset.image₂ (· ∪ ·) S.alts T.alts) := rfl

/-- `Pos(X)` is a commutative semiring with `S + T = Min(S ∪ T)` and `S · T = Min(S · T)`. -/
instance : CommSemiring (Pos X) where
  add_assoc S T U := Pos.ext (by
    simp only [alts_add]
    rw [minimals_union_left, minimals_union_right, Finset.union_assoc])
  zero_add S := Pos.ext (by simp only [alts_add, alts_zero, Finset.empty_union, S.minimals_alts])
  add_zero S := Pos.ext (by simp only [alts_add, alts_zero, Finset.union_empty, S.minimals_alts])
  add_comm S T := Pos.ext (by simp only [alts_add, Finset.union_comm])
  nsmul := nsmulRec
  mul_assoc S T U := Pos.ext (by
    simp only [alts_mul]
    rw [minimals_image₂_left, minimals_image₂_right,
      Finset.image₂_assoc fun a b c ↦ Finset.union_assoc a b c])
  one_mul S := Pos.ext (by
    simp only [alts_mul, alts_one, Finset.image₂_singleton_left, Finset.empty_union,
      Finset.image_id', S.minimals_alts])
  mul_one S := Pos.ext (by
    simp only [alts_mul, alts_one, Finset.image₂_singleton_right, Finset.union_empty,
      Finset.image_id', S.minimals_alts])
  zero_mul S := Pos.ext (by
    simp only [alts_mul, alts_zero, Finset.image₂_empty_left, minimals_empty])
  mul_zero S := Pos.ext (by
    simp only [alts_mul, alts_zero, Finset.image₂_empty_right, minimals_empty])
  left_distrib S T U := Pos.ext (by
    simp only [alts_mul, alts_add]
    rw [minimals_image₂_right, Finset.image₂_union_right, minimals_union_left,
      minimals_union_right])
  right_distrib S T U := Pos.ext (by
    simp only [alts_mul, alts_add]
    rw [minimals_image₂_left, Finset.image₂_union_left, minimals_union_left,
      minimals_union_right])
  mul_comm S T := Pos.ext (by
    simp only [alts_mul]
    rw [Finset.image₂_comm fun a b ↦ Finset.union_comm a b])

end Pos

namespace Why

variable {X : Type} [DecidableEq X]

/-- `Min : Why(X) → Pos(X)` as a semiring homomorphism (Lemma `thm:jl-min-hom`). -/
def toPos : Why X →+* Pos X where
  toFun S := ⟨minimals S.alts, minimals_minimals _⟩
  map_one' := Pos.ext minimals_singleton_empty
  map_mul' S T := Pos.ext (by
    simp only [alts_mul, Pos.alts_mul]
    rw [minimals_image₂_left, minimals_image₂_right])
  map_zero' := Pos.ext minimals_empty
  map_add' S T := Pos.ext (by
    simp only [alts_add, Pos.alts_add]
    rw [minimals_union_left, minimals_union_right])

@[simp] theorem toPos_alts (S : Why X) : (toPos S).alts = minimals S.alts := rfl

/-- `Min` fixes the antichains, so it is surjective (Lemma `thm:jl-min-hom`). -/
theorem toPos_surjective : Function.Surjective (toPos : Why X → Pos X) := fun P ↦
  ⟨⟨P.alts⟩, Pos.ext P.minimals_alts⟩

/-- Absorption in `Why(X)`: `Min(S)` is reached from `S` by discarding the non-minimal
alternatives, and `Min` does not see them. -/
theorem toPos_mk_minimals (S : Why X) : toPos ⟨minimals S.alts⟩ = toPos S :=
  Pos.ext (minimals_minimals _)

/-- A function on `Why(X)` is invariant under absorption exactly when it factors through `Min`
(Lemma `thm:jl-min-hom`). -/
theorem factors_iff {β : Type} (Q : Why X → β) :
    (∀ S, Q S = Q ⟨minimals S.alts⟩) ↔ ∃ Q' : Pos X → β, Q = Q' ∘ toPos := by
  constructor
  · intro h
    exact ⟨fun P ↦ Q ⟨P.alts⟩, funext fun S ↦ h S⟩
  · rintro ⟨Q', rfl⟩ S
    show Q' (toPos S) = Q' (toPos ⟨minimals S.alts⟩)
    rw [toPos_mk_minimals]

end Why

/-! ### Lineage `Lin(X)` -/

/-- `Lin(X)`: the finite subsets of `X` and a zero `⊥` (`def:jl-semirings`); the sum and the
product are the union, with `⊥` the zero and `∅` the unit. -/
inductive Lin (X : Type) : Type
  /-- The zero: no derivation. -/
  | bot
  /-- The elements used. -/
  | of (s : Finset X)

namespace Lin

variable {X : Type} [DecidableEq X]

instance : Zero (Lin X) := ⟨bot⟩
instance : One (Lin X) := ⟨of ∅⟩
instance : Add (Lin X) := ⟨fun a b ↦ match a, b with
  | bot, b => b
  | a, bot => a
  | of s, of t => of (s ∪ t)⟩
instance : Mul (Lin X) := ⟨fun a b ↦ match a, b with
  | bot, _ => bot
  | _, bot => bot
  | of s, of t => of (s ∪ t)⟩

@[simp] theorem bot_add (a : Lin X) : bot + a = a := by cases a <;> rfl
@[simp] theorem add_bot (a : Lin X) : a + bot = a := by cases a <;> rfl
@[simp] theorem of_add_of (s t : Finset X) : of s + of t = of (s ∪ t) := rfl
@[simp] theorem bot_mul (a : Lin X) : bot * a = bot := rfl
@[simp] theorem mul_bot (a : Lin X) : a * bot = bot := by cases a <;> rfl
@[simp] theorem of_mul_of (s t : Finset X) : of s * of t = of (s ∪ t) := rfl

instance : CommSemiring (Lin X) where
  add_assoc a b c := by
    rcases a with _ | s <;> rcases b with _ | t <;> rcases c with _ | u <;>
      first | rfl | exact congrArg of (Finset.union_assoc _ _ _)
  zero_add a := bot_add a
  add_zero a := add_bot a
  add_comm a b := by
    rcases a with _ | s <;> rcases b with _ | t <;>
      first | rfl | exact congrArg of (Finset.union_comm _ _)
  nsmul := nsmulRec
  mul_assoc a b c := by
    rcases a with _ | s <;> rcases b with _ | t <;> rcases c with _ | u <;>
      first | rfl | exact congrArg of (Finset.union_assoc _ _ _)
  one_mul a := by
    rcases a with _ | s
    · rfl
    · exact congrArg of (Finset.empty_union _)
  mul_one a := by
    rcases a with _ | s
    · rfl
    · exact congrArg of (Finset.union_empty _)
  zero_mul a := bot_mul a
  mul_zero a := mul_bot a
  left_distrib a b c := by
    rcases a with _ | s <;> rcases b with _ | t <;> rcases c with _ | u <;>
      first | rfl | exact congrArg of (Finset.union_union_distrib_left _ _ _)
  right_distrib a b c := by
    rcases a with _ | s <;> rcases b with _ | t <;> rcases c with _ | u <;>
      first | rfl | exact congrArg of (Finset.union_union_distrib_right _ _ _)
  mul_comm a b := by
    rcases a with _ | s <;> rcases b with _ | t <;>
      first | rfl | exact congrArg of (Finset.union_comm _ _)

end Lin

namespace Why

variable {X : Type} [DecidableEq X]

/-- The union of the alternatives, each extended by a fixed set. -/
theorem sup_union_const {s : Finset (Finset X)} (hs : s.Nonempty) (t : Finset X) :
    (s.sup fun a ↦ a ∪ t) = s.sup id ∪ t := by
  show s.sup (id ⊔ fun _ ↦ t) = _
  rw [Finset.sup_sup, Finset.sup_const hs, Finset.sup_eq_union]

/-- The lineage of a set of alternatives: the union of its alternatives, `⊥` when there is none
(Proposition `thm:jl-lineage`). -/
def toLin (S : Why X) : Lin X :=
  if S.alts = ∅ then Lin.bot else Lin.of (S.alts.sup id)

theorem toLin_of_ne {S : Why X} (h : S.alts ≠ ∅) : toLin S = Lin.of (S.alts.sup id) := by
  simp only [toLin, h, ↓reduceIte]

@[simp] theorem toLin_zero : toLin (0 : Why X) = Lin.bot := by simp [toLin]

/-- `S ↦ ⋃ S` is a semiring homomorphism `Why(X) → Lin(X)` (Proposition `thm:jl-lineage`). -/
def lin : Why X →+* Lin X where
  toFun := toLin
  map_one' := by
    rw [toLin_of_ne (by simp)]
    simp [show (1 : Lin X) = Lin.of ∅ from rfl]
  map_mul' S T := by
    by_cases hS : S.alts = ∅
    · rw [show S = 0 from Why.ext hS]; simp
    by_cases hT : T.alts = ∅
    · rw [show T = 0 from Why.ext hT]; simp
    have hST : (S * T).alts ≠ ∅ := by
      rw [alts_mul, ← Finset.nonempty_iff_ne_empty, Finset.image₂_nonempty_iff]
      exact ⟨Finset.nonempty_iff_ne_empty.mpr hS, Finset.nonempty_iff_ne_empty.mpr hT⟩
    rw [toLin_of_ne hST, toLin_of_ne hS, toLin_of_ne hT, Lin.of_mul_of, alts_mul,
      ConstantSpec.sup_image₂]
    congr 1
    calc (S.alts.sup fun a ↦ T.alts.sup fun b ↦ id (a ∪ b))
        = S.alts.sup fun a ↦ a ∪ T.alts.sup id := by
          refine Finset.sup_congr rfl fun a _ ↦ ?_
          simp only [id]
          rw [show (fun b ↦ a ∪ b) = fun b ↦ b ∪ a from funext fun b ↦ Finset.union_comm a b,
            sup_union_const (Finset.nonempty_iff_ne_empty.mpr hT), Finset.union_comm]
      _ = S.alts.sup id ∪ T.alts.sup id :=
          sup_union_const (Finset.nonempty_iff_ne_empty.mpr hS) _
  map_zero' := toLin_zero
  map_add' S T := by
    by_cases hS : S.alts = ∅
    · rw [show S = 0 from Why.ext hS]; simp
    by_cases hT : T.alts = ∅
    · rw [show T = 0 from Why.ext hT]; simp
    have hST : (S + T).alts ≠ ∅ := by
      rw [alts_add]
      exact Finset.nonempty_iff_ne_empty.mp
        (Finset.Nonempty.mono Finset.subset_union_left (Finset.nonempty_iff_ne_empty.mpr hS))
    rw [toLin_of_ne hST, toLin_of_ne hS, toLin_of_ne hT, Lin.of_add_of, alts_add,
      Finset.sup_union, Finset.sup_eq_union]

/-- Lineage does not factor through `Min` (Proposition `thm:jl-lineage`): the alternatives
`{x}` and `{x, y}` have the lineage `{x, y}`, their minimal part `{x}` the lineage `{x}`. -/
theorem lin_not_factors {x y : X} (hxy : x ≠ y) :
    ∃ S : Why X, lin S ≠ lin ⟨minimals S.alts⟩ := by
  refine ⟨⟨{{x}, {x, y}}⟩, ?_⟩
  have hmin : minimals ({{x}, {x, y}} : Finset (Finset X)) = {{x}} := by
    ext c
    simp only [mem_minimals, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hc | hc, hmin⟩
      · exact hc
      · exfalso
        subst hc
        have h1 := hmin {x} (Or.inl rfl) (Finset.singleton_subset_iff.mpr (by simp))
        have : y ∈ ({x} : Finset X) := by rw [h1]; simp
        exact hxy (Finset.mem_singleton.mp this).symm
    · rintro rfl
      refine ⟨Or.inl rfl, fun d hd hdx ↦ ?_⟩
      rcases hd with rfl | rfl
      · rfl
      · exfalso
        have : y ∈ ({x} : Finset X) := hdx (by simp)
        exact hxy (Finset.mem_singleton.mp this).symm
  show toLin _ ≠ toLin _
  rw [hmin, toLin_of_ne (by simp), toLin_of_ne (by simp)]
  intro h
  have h' := Lin.of.inj h
  simp only [Finset.sup_insert, Finset.sup_singleton, id, Finset.sup_eq_union] at h'
  have : y ∈ ({x} ∪ {x, y} : Finset X) := by simp
  rw [h'] at this
  exact hxy (Finset.mem_singleton.mp this).symm

end Why

/-! ### The provenance polynomial -/

namespace PropositionSystem

variable {K : PropositionSystem} {Name : Type}

/-- The polynomial for `P` in `app s t` from a member `F` of `Evid(s)`, given the polynomials of
`s` and `t` (`def:jl-prov`). -/
noncomputable def provApp (evT : Finset K.Prp) (pS pT : K.Prp → MvPolynomial (Leaf Name) ℕ)
    (P F : K.Prp) : MvPolynomial (Leaf Name) ℕ :=
  match K.impl? F with
  | some (A, B) => if B = P ∧ A ∈ evT then pS F * pT A else 0
  | none => 0

/-- The polynomial for `P` in `inst j a` from a member `F` of `Evid(j)`. -/
noncomputable def provInst (a : K.Term) (pJ : K.Prp → MvPolynomial (Leaf Name) ℕ) (P F : K.Prp) :
    MvPolynomial (Leaf Name) ℕ :=
  match K.pi? F with
  | some (T, B) => if K.HasType a T ∧ B a = P then pJ F else 0
  | none => 0

end PropositionSystem

namespace ConstantSpec

open PropositionSystem

variable {K : PropositionSystem} {Name : Type} [DecidableEq Name] (C : ConstantSpec K Name)

/-- The provenance polynomial `prov(j, P) ∈ ℕ[X]` (`def:jl-prov`): the clauses of support with
the indeterminate `λ` for `{{λ}}`, `0` for `∅`, `+` for the union of alternative sets, and `·`
for the pairwise union. -/
noncomputable def prov : JTerm Name K.Term → K.Prp → MvPolynomial (Leaf Name) ℕ
  | .decl r, P => if C.cs (.decl, r) = some P then MvPolynomial.X (.decl, r) else 0
  | .obs r, P => if C.cs (.obs, r) = some P then MvPolynomial.X (.obs, r) else 0
  | .ver r, P => if C.cs (.ver, r) = some P then MvPolynomial.X (.ver, r) else 0
  | .app s t, P => ∑ F ∈ C.evid s, provApp (C.evid t) (prov s) (prov t) P F
  | .sum s t, P => prov s P + prov t P
  | .inst j a, P => ∑ F ∈ C.evid j, provInst a (prov j) P F

/-- Support as an element of `Why(Leaf)`. -/
abbrev suppW (j : JTerm Name K.Term) (P : K.Prp) : Why (Leaf Name) :=
  ⟨C.supp j P⟩

/-- Theorem `thm:jl-supp-hom`: support is the homomorphic image of the provenance polynomial,
`supp(j, P) = h(prov(j, P))`. -/
theorem suppW_eq_ofPoly_prov (j : JTerm Name K.Term) (P : K.Prp) :
    C.suppW j P = Why.ofPoly (C.prov j P) := by
  induction j generalizing P with
  | decl r =>
    show (⟨if C.cs (LeafKind.decl, r) = some P then {{(LeafKind.decl, r)}} else ∅⟩ : Why _) =
      Why.ofPoly (if C.cs (LeafKind.decl, r) = some P then MvPolynomial.X (LeafKind.decl, r)
        else 0)
    split_ifs <;> simp
  | obs r =>
    show (⟨if C.cs (LeafKind.obs, r) = some P then {{(LeafKind.obs, r)}} else ∅⟩ : Why _) =
      Why.ofPoly (if C.cs (LeafKind.obs, r) = some P then MvPolynomial.X (LeafKind.obs, r)
        else 0)
    split_ifs <;> simp
  | ver r =>
    show (⟨if C.cs (LeafKind.ver, r) = some P then {{(LeafKind.ver, r)}} else ∅⟩ : Why _) =
      Why.ofPoly (if C.cs (LeafKind.ver, r) = some P then MvPolynomial.X (LeafKind.ver, r)
        else 0)
    split_ifs <;> simp
  | app s t ihs iht =>
    apply Why.ext
    simp only [supp_app, prov, map_sum, Why.alts_sum]
    refine Finset.biUnion_congr rfl fun F _ ↦ ?_
    unfold suppApp provApp
    rcases hF : K.impl? F with _ | ⟨A, B⟩
    · simp
    · dsimp only
      split_ifs with h
      · rw [map_mul, Why.alts_mul, ← ihs F, ← iht A]
      · simp
  | sum s t ihs iht =>
    apply Why.ext
    simp only [supp_sum, prov, map_add, Why.alts_add]
    rw [← ihs P, ← iht P]
  | inst j a ih =>
    apply Why.ext
    simp only [supp_inst, prov, map_sum, Why.alts_sum]
    refine Finset.biUnion_congr rfl fun F _ ↦ ?_
    unfold suppInst provInst
    rcases hF : K.pi? F with _ | ⟨T, B⟩
    · simp
    · dsimp only
      split_ifs with h
      · rw [← ih F]
      · simp

/-- Theorem `thm:jl-supp-hom`, the sum clause in `Why(X)`. -/
theorem suppW_sum (s t : JTerm Name K.Term) (P : K.Prp) :
    C.suppW (.sum s t) P = C.suppW s P + C.suppW t P :=
  rfl

/-- Theorem `thm:jl-supp-hom`, the application clause in `Why(X)`: the sum over the members
`F ≡ A ⇒ P` of `Evid(s)` with `A ∈ Evid(t)` of the products `supp(s, F) · supp(t, A)`. -/
theorem suppW_app (s t : JTerm Name K.Term) (P : K.Prp) :
    C.suppW (.app s t) P = ∑ F ∈ C.evid s, (match K.impl? F with
      | some (A, B) => if B = P ∧ A ∈ C.evid t then C.suppW s F * C.suppW t A else 0
      | none => 0) := by
  apply Why.ext
  simp only [supp_app, Why.alts_sum]
  refine Finset.biUnion_congr rfl fun F _ ↦ ?_
  unfold suppApp
  rcases hF : K.impl? F with _ | ⟨A, B⟩
  · simp
  · dsimp only
    split_ifs <;> simp

/-- Exposure is the lineage of support (Proposition `thm:jl-lineage`): `lo(j, P)` is the union
of the alternatives, and `⊥` records that there is none. -/
theorem lin_suppW (j : JTerm Name K.Term) (P : K.Prp) :
    Why.lin (C.suppW j P) = if C.supp j P = ∅ then Lin.bot else Lin.of (C.lo j P) := by
  show Why.toLin _ = _
  unfold Why.toLin
  simp only [lo, Finset.sup_eq_biUnion]

end ConstantSpec

end Eigenius
