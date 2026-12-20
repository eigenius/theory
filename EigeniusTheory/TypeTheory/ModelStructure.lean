module

public import Mathlib.Data.Set.Basic
public import EigeniusTheory.TypeTheory.Level

/-!
# The semantic domain of the model

Chapter 2, Section 2.9.3 (the remark on the typed-equality route after `thm:mltt-k0-consistency`).

A model of a typed definitional equality, as in the remark, is set-theoretic: functions and
pairs are coded by their traces, a semantic type is a proposition or a tagged set of elements,
`𝒰_n` is the set of semantic types in `V_n`, and `Π̂` and `Σ̂` are the codes of dependent
functions and pairs. `ModelStructure` records the operations and equations of that domain that
the interpretation and the soundness theorem of the fragment K₀ᴶ with the typed equality use,
so that these are proved once, relative to the structure; the set-theoretic construction is not
formalized.

A code need not record its domain. Every β-equation of K₀ᴶ carries the typing of the argument
against the domain of the abstraction, so `app (lam A f) x = f x` for `x ∈ El A` suffices, and
Aczel's trace coding, under which the code of a function whose values are all `∅` is `∅`, is an
instance. Propositions are the semantic types with at most one element; the proof `refl a`
denotes the distinguished value `empty`, and `Id a b` has that element exactly when `a = b`.
This is what the chapter uses of `El(p) ⊆ {∅}`.
-/

@[expose] public section

namespace Eigenius

universe u

/-- A model structure: the semantic domain of the term-directed model. -/
structure ModelStructure where
  /-- The universal domain of values. -/
  Val : Type u
  /-- The value `∅`, the denotation of proofs. -/
  empty : Val
  /-- The code `lam(f)` of a function `f` on the elements of the semantic type `A`. -/
  lam : Val → (Val → Val) → Val
  /-- Application of a code. -/
  app : Val → Val → Val
  /-- The code of a pair. -/
  pair : Val → Val → Val
  /-- The projections. -/
  fst : Val → Val
  snd : Val → Val
  /-- The elements of a semantic type, `El`. -/
  El : Val → Set Val
  /-- The value is a semantic type: a proposition or a tagged type. -/
  IsTy : Val → Prop
  /-- The value is a proposition. -/
  IsProp : Val → Prop
  /-- The universes: `sortVal 0` is `Prop`, `sortVal (n + 1)` is `𝒰_n`. -/
  sortVal : Nat → Val
  /-- `Π̂(A, F)`. -/
  pi : Val → (Val → Val) → Val
  /-- `Σ̂(A, F)`. -/
  sigma : Val → (Val → Val) → Val
  /-- `Id a b`: `{∅}` when `a = b` and `∅` otherwise. -/
  ident : Val → Val → Val
  /-- Empty record type at universe level `n + 1`. -/
  recEmpty : Nat → Val
  /-- Dependent record type extension `⟨l : A, F⟩`. -/
  recCons : String → Val → (Val → Val) → Val
  /-- Empty record value `⟨⟩`. -/
  rvalEmpty : Val
  /-- Record value extension `⟨l = a, r⟩`. -/
  rvalCons : String → Val → Val → Val
  /-- Field projection `r.l`. -/
  proj : Val → String → Val
  /-- `app(lam(f), x) = f(x)` on the domain. -/
  app_lam : ∀ (A : Val) (f : Val → Val) (x : Val), x ∈ El A → app (lam A f) x = f x
  /-- A code depends on its function only on the domain. -/
  lam_ext : ∀ (A : Val) (f g : Val → Val), (∀ x ∈ El A, f x = g x) → lam A f = lam A g
  fst_pair : ∀ a b, fst (pair a b) = a
  snd_pair : ∀ a b, snd (pair a b) = b
  /-- Each universe is a semantic type and an element of the next, and the universes are
  cumulative. -/
  isTy_sort : ∀ n, IsTy (sortVal n)
  sort_mem : ∀ n, sortVal n ∈ El (sortVal (n + 1))
  El_sort_mono : ∀ m n, m ≤ n → (m = 0 → n = 0) → El (sortVal m) ⊆ El (sortVal n)
  /-- The elements of a universe are semantic types; those of `Prop` are propositions, which
  have at most one element. -/
  isTy_of_mem_sort : ∀ n A, A ∈ El (sortVal n) → IsTy A
  isProp_of_mem_sort_zero : ∀ A, A ∈ El (sortVal 0) → IsProp A
  prop_subsingleton : ∀ A, IsProp A → ∀ x ∈ El A, ∀ y ∈ El A, x = y
  /-- `Π̂(A, F)`: a semantic type when its components are, whose elements are the codes of the
  dependent functions on `El A`, determined by `F` on `El A`, in the universe of the
  impredicative maximum. -/
  isTy_pi : ∀ A F, IsTy A → (∀ x ∈ El A, IsTy (F x)) → IsTy (pi A F)
  El_pi : ∀ A F, IsTy A → (∀ x ∈ El A, IsTy (F x)) →
    El (pi A F) = {u | ∃ g, u = lam A g ∧ ∀ x ∈ El A, g x ∈ El (F x)}
  pi_ext : ∀ A F G, (∀ x ∈ El A, F x = G x) → pi A F = pi A G
  pi_mem : ∀ A F m n, A ∈ El (sortVal m) → (∀ x ∈ El A, F x ∈ El (sortVal n)) →
    pi A F ∈ El (sortVal (Level.natImax m n))
  pi_mem_inv : ∀ A F n, pi A F ∈ El (sortVal n) → IsTy A ∧ ∀ x ∈ El A, IsTy (F x)
  /-- `Σ̂(A, F)`: likewise, with the codes of dependent pairs and the maximum. -/
  isTy_sigma : ∀ A F, IsTy A → (∀ x ∈ El A, IsTy (F x)) → IsTy (sigma A F)
  El_sigma : ∀ A F, IsTy A → (∀ x ∈ El A, IsTy (F x)) →
    El (sigma A F) = {u | ∃ a b, u = pair a b ∧ a ∈ El A ∧ b ∈ El (F a)}
  sigma_ext : ∀ A F G, (∀ x ∈ El A, F x = G x) → sigma A F = sigma A G
  sigma_mem : ∀ A F m n, A ∈ El (sortVal m) → (∀ x ∈ El A, F x ∈ El (sortVal n)) →
    sigma A F ∈ El (sortVal (Nat.max m n))
  sigma_mem_inv : ∀ A F n, sigma A F ∈ El (sortVal n) → IsTy A ∧ ∀ x ∈ El A, IsTy (F x)
  /-- `Id a b` is a proposition with the element `∅` exactly when `a = b`. -/
  ident_mem : ∀ a b, ident a b ∈ El (sortVal 0)
  El_ident : ∀ a b, El (ident a b) = {x | x = empty ∧ a = b}

namespace ModelStructure

variable (M : ModelStructure.{u})

theorem isTy_ident (a b : M.Val) : M.IsTy (M.ident a b) :=
  M.isTy_of_mem_sort 0 _ (M.ident_mem a b)

theorem isProp_ident (a b : M.Val) : M.IsProp (M.ident a b) :=
  M.isProp_of_mem_sort_zero _ (M.ident_mem a b)

/-- An element of `Id a b` is `∅`, and `a = b`. -/
theorem eq_of_mem_ident {a b x : M.Val} (h : x ∈ M.El (M.ident a b)) : x = M.empty ∧ a = b := by
  rw [M.El_ident] at h
  exact h

theorem empty_mem_ident {a b : M.Val} (h : a = b) : M.empty ∈ M.El (M.ident a b) := by
  rw [M.El_ident]
  exact ⟨rfl, h⟩

/-- An element of `Π̂(A, F)` is a code on `El A` with values in the codomains. -/
theorem mem_pi_iff {A : M.Val} {F : M.Val → M.Val} (hA : M.IsTy A)
    (hF : ∀ x ∈ M.El A, M.IsTy (F x)) {u : M.Val} :
    u ∈ M.El (M.pi A F) ↔ ∃ g, u = M.lam A g ∧ ∀ x ∈ M.El A, g x ∈ M.El (F x) := by
  rw [M.El_pi A F hA hF]
  exact Iff.rfl

/-- An element of `Σ̂(A, F)` is a pair code with components in the components. -/
theorem mem_sigma_iff {A : M.Val} {F : M.Val → M.Val} (hA : M.IsTy A)
    (hF : ∀ x ∈ M.El A, M.IsTy (F x)) {u : M.Val} :
    u ∈ M.El (M.sigma A F) ↔ ∃ a b, u = M.pair a b ∧ a ∈ M.El A ∧ b ∈ M.El (F a) := by
  rw [M.El_sigma A F hA hF]
  exact Iff.rfl

/-- Applying an element of `Π̂(A, F)` to an element of `A` gives an element of the codomain. -/
theorem app_mem {A : M.Val} {F : M.Val → M.Val} (hA : M.IsTy A) (hF : ∀ x ∈ M.El A, M.IsTy (F x))
    {u x : M.Val} (hu : u ∈ M.El (M.pi A F)) (hx : x ∈ M.El A) : M.app u x ∈ M.El (F x) := by
  obtain ⟨g, rfl, hg⟩ := (M.mem_pi_iff hA hF).mp hu
  rw [M.app_lam _ _ _ hx]
  exact hg x hx

end ModelStructure

end Eigenius
