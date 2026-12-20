module

public import EigeniusTheory.TypeTheory.KStrata
public import EigeniusTheory.TypeTheory.Interpretation
public import Mathlib.Data.ENat.Basic

/-!
# The stratified model

Chapter 2, Section 2.9.3 (the stratified model).

The stratified model interprets K₀ and K₁ with joinability as their conversion, the flag `k1`
selecting the fragment whose derivations the sorts are read from. A proof denotes `∅`; a
data abstraction denotes a code that records its domain, and application is defined exactly at
the arguments in the domain of a code. `SModel` records the operations and equations of the
semantic domain: propositions are semantic types whose elements are `∅`, the propositional
`Π̂` and `Σ̂` are propositions, the data `Π̂` and `Σ̂` have the codes of dependent functions and
pairs as elements. Since a proof does not record a domain, impredicativity does not meet the
codes that do. The universes are those of the levels below a bound (`bound`), and of every level
in an unbounded structure (`SModel.Unbounded`).

The interpretation `⟦t⟧_Γ ρ` is partial. It asks of a variable, a constant, an abstraction, an
application, a pair, a projection, and `J` whether it is a proof (`KIsProof`), and denotes `∅`
if it is; it asks of a `Π`- and a `Σ`-type whether it is a proposition (`KIsProp`), choosing the
former. An abstraction is defined when its body is defined at every element of its domain. The
interpretation depends on the term only through its erasure up to level equivalence and on the
context only up to joinability (`interp_congr`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-- A stratified model structure: the semantic domain of the stratified model. -/
structure SModel where
  /-- The universal domain of values. -/
  Val : Type u
  /-- The value `∅`, the denotation of proofs. -/
  empty : Val
  /-- The code `lam(A, f)` of a data function `f` on the elements of `A`, recording `A`. -/
  lam : Val → (Val → Val) → Val
  /-- Application of a code, defined at the elements of its domain. -/
  app : Val → Val → Option Val
  /-- The code of a pair and the projections. -/
  pair : Val → Val → Val
  fst : Val → Val
  snd : Val → Val
  /-- The elements of a semantic type, `El`. -/
  El : Val → Set Val
  /-- The value is a proposition. -/
  IsProp : Val → Prop
  /-- The universes: `sortVal 0` is `Prop`, `sortVal (n + 1)` is `𝒰_n`. -/
  sortVal : Nat → Val
  /-- The levels with a universe are those below `bound`. -/
  bound : ℕ∞
  /-- The data and the propositional `Π̂(A, F)`. -/
  piD : Val → (Val → Val) → Val
  piP : Val → (Val → Val) → Val
  /-- The data and the propositional `Σ̂(A, F)`. -/
  sigmaD : Val → (Val → Val) → Val
  sigmaP : Val → (Val → Val) → Val
  /-- `Id a b`: `{∅}` when `a = b` and `∅` otherwise. -/
  ident : Val → Val → Val
  /-- Empty record type at level `n + 1`, whose elements are functional partial maps into
  `sortVal (n + 1)`. -/
  recEmpty : Nat → Val
  /-- Dependent record type extension `⟨l : A, F⟩`. -/
  recCons : Name → Val → (Val → Val) → Val
  /-- Empty record value `⟨⟩`. -/
  rvalEmpty : Val
  /-- Record value extension `⟨l = a, r⟩`. -/
  rvalCons : Name → Val → Val → Val
  /-- Field projection `r.l`. -/
  proj : Val → Name → Val
  /-- `HasField m l v`: the record value `m` maps label `l` to `v`. -/
  HasField : Val → Name → Val → Prop
  /-- `app(lam(A, f), x) = f(x)` on the domain, and undefined outside it. -/
  app_lam : ∀ (A : Val) (f : Val → Val) (x : Val), x ∈ El A → app (lam A f) x = some (f x)
  app_lam_dom : ∀ (A : Val) (f : Val → Val) (x y : Val), app (lam A f) x = some y → x ∈ El A
  /-- A code depends on its function only on the domain. -/
  lam_ext : ∀ (A : Val) (f g : Val → Val), (∀ x ∈ El A, f x = g x) → lam A f = lam A g
  fst_pair : ∀ a b, fst (pair a b) = a
  snd_pair : ∀ a b, snd (pair a b) = b
  /-- Each universe is an element of the next, and the universes are cumulative above `Prop`,
  below the bound. -/
  sort_mem : ∀ n, ((n + 1 : ℕ) : ℕ∞) < bound → sortVal n ∈ El (sortVal (n + 1))
  El_sort_mono : ∀ m n : ℕ, m ≤ n → (m = 0 → n = 0) → (n : ℕ∞) < bound →
    El (sortVal m) ⊆ El (sortVal n)
  /-- The elements of `Prop` are propositions, whose elements are `∅`. -/
  isProp_of_mem_sort_zero : ∀ A, A ∈ El (sortVal 0) → IsProp A
  eq_empty_of_isProp : ∀ A, IsProp A → ∀ x ∈ El A, x = empty
  /-- The data `Π̂(A, F)`: the codes of the dependent functions on `El A`, in the universe of the
  maximum below the bound. -/
  El_piD : ∀ A F, El (piD A F) = {u | ∃ g, u = lam A g ∧ ∀ x ∈ El A, g x ∈ El (F x)}
  piD_ext : ∀ A F G, (∀ x ∈ El A, F x = G x) → piD A F = piD A G
  piD_mem : ∀ A F m n, A ∈ El (sortVal m) → (∀ x ∈ El A, F x ∈ El (sortVal n)) → n ≠ 0 →
    ((Nat.max m n : ℕ) : ℕ∞) < bound → piD A F ∈ El (sortVal (Nat.max m n))
  /-- The propositional `Π̂(A, F)`: `∅` is its element when it is one of every `F x`. -/
  El_piP : ∀ A F, El (piP A F) = {u | u = empty ∧ ∀ x ∈ El A, empty ∈ El (F x)}
  piP_ext : ∀ A F G, (∀ x ∈ El A, F x = G x) → piP A F = piP A G
  piP_mem : ∀ A F m, A ∈ El (sortVal m) → (∀ x ∈ El A, F x ∈ El (sortVal 0)) →
    piP A F ∈ El (sortVal 0)
  /-- The data `Σ̂(A, F)`: the codes of the dependent pairs, in the universe of the maximum below
  the bound. -/
  El_sigmaD : ∀ A F, El (sigmaD A F) = {u | ∃ a b, u = pair a b ∧ a ∈ El A ∧ b ∈ El (F a)}
  sigmaD_ext : ∀ A F G, (∀ x ∈ El A, F x = G x) → sigmaD A F = sigmaD A G
  sigmaD_mem : ∀ A F m n, A ∈ El (sortVal m) → (∀ x ∈ El A, F x ∈ El (sortVal n)) →
    m ≠ 0 ∨ n ≠ 0 → ((Nat.max m n : ℕ) : ℕ∞) < bound → sigmaD A F ∈ El (sortVal (Nat.max m n))
  /-- The propositional `Σ̂(A, F)`: `∅` is its element when some `F x` has it. -/
  El_sigmaP : ∀ A F, El (sigmaP A F) = {u | u = empty ∧ ∃ x ∈ El A, empty ∈ El (F x)}
  sigmaP_ext : ∀ A F G, (∀ x ∈ El A, F x = G x) → sigmaP A F = sigmaP A G
  sigmaP_mem : ∀ A F, A ∈ El (sortVal 0) → (∀ x ∈ El A, F x ∈ El (sortVal 0)) →
    sigmaP A F ∈ El (sortVal 0)
  /-- `Id a b` is a proposition with the element `∅` exactly when `a = b`. -/
  ident_mem : ∀ a b, ident a b ∈ El (sortVal 0)
  El_ident : ∀ a b, El (ident a b) = {x | x = empty ∧ a = b}
  /-- Record projection computation (`Rec-β`), hit and miss. -/
  proj_rvalCons_eq : ∀ l a r, proj (rvalCons l a r) l = a
  proj_rvalCons_ne : ∀ {k l} a r, k ≠ l → proj (rvalCons k a r) l = proj r l
  /-- Field membership on record values. -/
  hasField_rvalCons_eq : ∀ l a r, HasField (rvalCons l a r) l a
  hasField_rvalCons_ne : ∀ {k l} a r v, k ≠ l →
    (HasField (rvalCons k a r) l v ↔ HasField r l v)
  proj_of_hasField : ∀ {n m l v}, m ∈ El (recEmpty n) → HasField m l v → proj m l = v
  /-- Record value membership in empty record types and transitivity of universes. -/
  rvalEmpty_mem_recEmpty : ∀ n, rvalEmpty ∈ El (recEmpty n)
  rvalCons_mem_recEmpty : ∀ {n l a r}, a ∈ El (sortVal (n + 1)) → r ∈ El (recEmpty n) →
    rvalCons l a r ∈ El (recEmpty n)
  mem_sortVal_of_mem : ∀ {m n A a}, m ≤ n + 1 → ((n + 1 : ℕ) : ℕ∞) < bound →
    A ∈ El (sortVal m) → a ∈ El A → a ∈ El (sortVal (n + 1))
  /-- Empty and extended record types: membership, monotonicity, extensionality, and universe
  closure. -/
  recEmpty_mem : ∀ n, ((n + 2 : ℕ) : ℕ∞) < bound → recEmpty n ∈ El (sortVal (n + 2))
  El_recEmpty_mono : ∀ {m n}, m ≤ n → ((n + 1 : ℕ) : ℕ∞) < bound →
    El (recEmpty m) ⊆ El (recEmpty n)
  El_recCons : ∀ l A F, El (recCons l A F) = {m | ∃ v ∈ El A, HasField m l v ∧ m ∈ El (F v)}
  recCons_ext : ∀ l A F G, (∀ v ∈ El A, F v = G v) → recCons l A F = recCons l A G
  recCons_mem : ∀ l A F m n, A ∈ El (sortVal m) →
    (∀ v ∈ El A, F v ∈ El (sortVal (n + 2))) → m ≤ n + 1 → ((n + 2 : ℕ) : ℕ∞) < bound →
    recCons l A F ∈ El (sortVal (n + 2))

namespace SModel

/-- A stratified model structure with a universe at every level. -/
class Unbounded (M : SModel.{u}) : Prop where
  bound_eq : M.bound = ⊤

theorem lt_bound (M : SModel.{u}) [M.Unbounded] (n : ℕ) : (n : ℕ∞) < M.bound := by
  rw [Unbounded.bound_eq]
  exact ENat.natCast_lt_top n

variable (M : SModel.{u})

/-! ### The interpretation -/

open Classical in
/-- `∅` at a proof, the given value otherwise. -/
noncomputable def ifProof (P : Prop) (x : Option M.Val) : Option M.Val :=
  if P then some M.empty else x

open Classical in
/-- A family of partial values on the elements of `a`, as a function when it is defined on all
of them. -/
noncomputable def fam (a : M.Val) (F : M.Val → Option M.Val) : Option (M.Val → M.Val) :=
  if ∀ v ∈ M.El a, (F v).isSome then some fun v ↦ (F v).getD M.empty else none

open Classical in
/-- The `Π̂`-former of a proposition or of a data type. -/
noncomputable def piV (P : Prop) (a : M.Val) (F : M.Val → M.Val) : M.Val :=
  if P then M.piP a F else M.piD a F

open Classical in
/-- The `Σ̂`-former of a proposition or of a data type. -/
noncomputable def sigmaV (P : Prop) (a : M.Val) (F : M.Val → M.Val) : M.Val :=
  if P then M.sigmaP a F else M.sigmaD a F

variable (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (cv : Name → (Nat → Nat) → M.Val)
  (lv : Nat → Nat)

/-- The interpretation `⟦t⟧_Γ ρ` of the stratified model, relative to the valuation `cv` of the
constants and the level valuation `lv`. -/
noncomputable def interp : Ctx → Term → (Nat → M.Val) → Option M.Val
  | Γ, .bvar i, ρ => M.ifProof (KIsProof E S U k1 lv Γ (.bvar i)) (some (ρ i))
  | _, .sort ℓ, _ => some (M.sortVal (ℓ.eval lv))
  | Γ, .const c ls, _ =>
    M.ifProof (KIsProof E S U k1 lv Γ (.const c ls))
      (some (cv c (ModelStructure.levelsVal lv ls)))
  | Γ, .pi A B, ρ =>
    (interp Γ A ρ).bind fun a ↦ (M.fam a fun v ↦ interp (A :: Γ) B (SemEnv.push ρ v)).map
      (M.piV (KIsProp E S U k1 lv Γ (.pi A B)) a)
  | Γ, .lam A b, ρ => M.ifProof (KIsProof E S U k1 lv Γ (.lam A b)) <|
    (interp Γ A ρ).bind fun a ↦ (M.fam a fun v ↦ interp (A :: Γ) b (SemEnv.push ρ v)).map
      (M.lam a)
  | Γ, .app f a, ρ => M.ifProof (KIsProof E S U k1 lv Γ (.app f a)) <|
    (interp Γ f ρ).bind fun u ↦ (interp Γ a ρ).bind (M.app u)
  | Γ, .sigma A B, ρ =>
    (interp Γ A ρ).bind fun a ↦ (M.fam a fun v ↦ interp (A :: Γ) B (SemEnv.push ρ v)).map
      (M.sigmaV (KIsProp E S U k1 lv Γ (.sigma A B)) a)
  | Γ, .pair a b, ρ => M.ifProof (KIsProof E S U k1 lv Γ (.pair a b)) <|
    (interp Γ a ρ).bind fun x ↦ (interp Γ b ρ).map (M.pair x)
  | Γ, .fst p, ρ => M.ifProof (KIsProof E S U k1 lv Γ (.fst p)) ((interp Γ p ρ).map M.fst)
  | Γ, .snd p, ρ => M.ifProof (KIsProof E S U k1 lv Γ (.snd p)) ((interp Γ p ρ).map M.snd)
  | Γ, .ident _ a b, ρ => (interp Γ a ρ).bind fun x ↦ (interp Γ b ρ).map (M.ident x)
  | _, .refl _, _ => some M.empty
  | Γ, .jelim a C d b p, ρ =>
    M.ifProof (KIsProof E S U k1 lv Γ (.jelim a C d b p)) (interp Γ d ρ)
  | Γ, .ann a _, ρ => interp Γ a ρ
  | _, .recEmpty w, _ => some (M.recEmpty (w.eval lv))
  | Γ, .recCons l A R, ρ =>
    (interp Γ A ρ).bind fun a ↦ (M.fam a fun v ↦ interp (A :: Γ) R (SemEnv.push ρ v)).map
      (M.recCons l a)
  | Γ, .rvalEmpty, _ => M.ifProof (KIsProof E S U k1 lv Γ .rvalEmpty) (some M.rvalEmpty)
  | Γ, .rvalCons l a r, ρ => M.ifProof (KIsProof E S U k1 lv Γ (.rvalCons l a r)) <|
    (interp Γ a ρ).bind fun x ↦ (interp Γ r ρ).map (M.rvalCons l x)
  | Γ, .proj r l, ρ =>
    M.ifProof (KIsProof E S U k1 lv Γ (.proj r l)) ((interp Γ r ρ).map (M.proj · l))

/-! ### Congruence -/

variable {M}

theorem ifProof_congr {P P' : Prop} {x x' : Option M.Val} (hP : P ↔ P') (hx : ¬ P → x = x') :
    M.ifProof P x = M.ifProof P' x' := by
  unfold ifProof
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left (hP.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hP.mpr h), hx h]

theorem fam_congr {a : M.Val} {F G : M.Val → Option M.Val} (h : ∀ v, F v = G v) :
    M.fam a F = M.fam a G := by
  rw [show F = G from funext h]

theorem piV_congr {P P' : Prop} (hP : P ↔ P') : M.piV P = M.piV P' := by
  rw [propext hP]

theorem sigmaV_congr {P P' : Prop} (hP : P ↔ P') : M.sigmaV P = M.sigmaV P' := by
  rw [propext hP]

variable (M) {E S U k1}
variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

/-- The interpretation depends on the context only up to joinability. -/
theorem interp_ctxJoin : ∀ (t : Term) {Γ Γ' : Ctx}, CtxJoin S Γ Γ' → ∀ ρ : Nat → M.Val,
    M.interp E S U k1 cv lv Γ t ρ = M.interp E S U k1 cv lv Γ' t ρ
  | .bvar i, Γ, Γ', hc, ρ => by
    simp only [interp]
    exact ifProof_congr (KIsProof.congr_iff hS hL hc (LEquiv.refl _)) fun _ ↦ rfl
  | .sort _, _, _, _, _ => rfl
  | .const c ls, Γ, Γ', hc, ρ => by
    simp only [interp]
    exact ifProof_congr (KIsProof.congr_iff hS hL hc (LEquiv.refl _)) fun _ ↦ rfl
  | .pi A B, Γ, Γ', hc, ρ => by
    simp only [interp]
    rw [interp_ctxJoin A hc ρ, piV_congr (KIsProp.congr_iff hS hL hc (LEquiv.refl _))]
    congr 1
    funext a
    rw [fam_congr fun v ↦ interp_ctxJoin B (.cons (RuleSet.DefEq.refl A) hc) _]
  | .lam A b, Γ, Γ', hc, ρ => by
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL hc (LEquiv.refl _)) fun _ ↦ ?_
    rw [interp_ctxJoin A hc ρ]
    congr 1
    funext a
    rw [fam_congr fun v ↦ interp_ctxJoin b (.cons (RuleSet.DefEq.refl A) hc) _]
  | .app f a, Γ, Γ', hc, ρ => by
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL hc (LEquiv.refl _)) fun _ ↦ ?_
    rw [interp_ctxJoin f hc ρ, interp_ctxJoin a hc ρ]
  | .sigma A B, Γ, Γ', hc, ρ => by
    simp only [interp]
    rw [interp_ctxJoin A hc ρ, sigmaV_congr (KIsProp.congr_iff hS hL hc (LEquiv.refl _))]
    congr 1
    funext a
    rw [fam_congr fun v ↦ interp_ctxJoin B (.cons (RuleSet.DefEq.refl A) hc) _]
  | .pair a b, Γ, Γ', hc, ρ => by
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL hc (LEquiv.refl _)) fun _ ↦ ?_
    rw [interp_ctxJoin a hc ρ, interp_ctxJoin b hc ρ]
  | .fst p, Γ, Γ', hc, ρ => by
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL hc (LEquiv.refl _)) fun _ ↦ ?_
    rw [interp_ctxJoin p hc ρ]
  | .snd p, Γ, Γ', hc, ρ => by
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL hc (LEquiv.refl _)) fun _ ↦ ?_
    rw [interp_ctxJoin p hc ρ]
  | .ident _ a b, Γ, Γ', hc, ρ => by
    simp only [interp]
    rw [interp_ctxJoin a hc ρ, interp_ctxJoin b hc ρ]
  | .refl _, _, _, _, _ => rfl
  | .jelim _ _ d _ _, Γ, Γ', hc, ρ => by
    simp only [interp]
    exact ifProof_congr (KIsProof.congr_iff hS hL hc (LEquiv.refl _)) fun _ ↦
      interp_ctxJoin d hc ρ
  | .ann a _, Γ, Γ', hc, ρ => by
    simp only [interp]
    exact interp_ctxJoin a hc ρ
  | .recEmpty _, _, _, _, _ => rfl
  | .recCons _ A R, Γ, Γ', hc, ρ => by
    simp only [interp]
    rw [interp_ctxJoin A hc ρ]
    congr 1
    funext a
    rw [fam_congr fun v ↦ interp_ctxJoin R (.cons (RuleSet.DefEq.refl A) hc) _]
  | .rvalEmpty, Γ, Γ', hc, ρ => by
    simp only [interp]
    exact ifProof_congr (KIsProof.congr_iff hS hL hc (LEquiv.refl _)) fun _ ↦ rfl
  | .rvalCons _ a r, Γ, Γ', hc, ρ => by
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL hc (LEquiv.refl _)) fun _ ↦ ?_
    rw [interp_ctxJoin a hc ρ, interp_ctxJoin r hc ρ]
  | .proj r _, Γ, Γ', hc, ρ => by
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL hc (LEquiv.refl _)) fun _ ↦ ?_
    rw [interp_ctxJoin r hc ρ]

/-- A term and its erasure have one value. -/
theorem interp_erase : ∀ (t : Term) (Γ : Ctx) (ρ : Nat → M.Val),
    M.interp E S U k1 cv lv Γ t.erase ρ = M.interp E S U k1 cv lv Γ t ρ
  | .bvar _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .pi A B, Γ, ρ => by
    simp only [erase, interp]
    rw [interp_erase A Γ ρ, piV_congr (KIsProp.congr_iff (X := .pi A.erase B.erase) (X' := .pi A B)
      hS hL (CtxJoin.refl Γ) (by simp [erase, erase_erase, LEquiv.refl]))]
    congr 1
    funext a
    congr 1
    refine fam_congr fun v ↦ ?_
    rw [interp_ctxJoin M cv lv hS hL _ (.cons (RuleSet.DefEq.erase A).symm (CtxJoin.refl Γ)),
      interp_erase B]
  | .lam A b, Γ, ρ => by
    simp only [erase, interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (by simp [erase, erase_erase, LEquiv.refl])) fun _ ↦ ?_
    rw [interp_erase A Γ ρ]
    congr 1
    funext a
    congr 1
    refine fam_congr fun v ↦ ?_
    rw [interp_ctxJoin M cv lv hS hL _ (.cons (RuleSet.DefEq.erase A).symm (CtxJoin.refl Γ)),
      interp_erase b]
  | .app f a, Γ, ρ => by
    simp only [erase, interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (by simp [erase, erase_erase, LEquiv.refl])) fun _ ↦ ?_
    rw [interp_erase f Γ ρ, interp_erase a Γ ρ]
  | .sigma A B, Γ, ρ => by
    simp only [erase, interp]
    rw [interp_erase A Γ ρ, sigmaV_congr (KIsProp.congr_iff (X := .sigma A.erase B.erase)
      (X' := .sigma A B) hS hL (CtxJoin.refl Γ) (by simp [erase, erase_erase, LEquiv.refl]))]
    congr 1
    funext a
    congr 1
    refine fam_congr fun v ↦ ?_
    rw [interp_ctxJoin M cv lv hS hL _ (.cons (RuleSet.DefEq.erase A).symm (CtxJoin.refl Γ)),
      interp_erase B]
  | .pair a b, Γ, ρ => by
    simp only [erase, interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (by simp [erase, erase_erase, LEquiv.refl])) fun _ ↦ ?_
    rw [interp_erase a Γ ρ, interp_erase b Γ ρ]
  | .fst p, Γ, ρ => by
    simp only [erase, interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (by simp [erase, erase_erase, LEquiv.refl])) fun _ ↦ ?_
    rw [interp_erase p Γ ρ]
  | .snd p, Γ, ρ => by
    simp only [erase, interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (by simp [erase, erase_erase, LEquiv.refl])) fun _ ↦ ?_
    rw [interp_erase p Γ ρ]
  | .ident A a b, Γ, ρ => by
    simp only [erase, interp]
    rw [interp_erase a Γ ρ, interp_erase b Γ ρ]
  | .refl _, _, _ => rfl
  | .jelim a C d b p, Γ, ρ => by
    simp only [erase, interp]
    exact ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (by simp [erase, erase_erase, LEquiv.refl])) fun _ ↦ interp_erase d Γ ρ
  | .ann a A, Γ, ρ => by
    simp only [erase, interp]
    exact interp_erase a Γ ρ
  | .recEmpty _, _, _ => rfl
  | .recCons _ A R, Γ, ρ => by
    simp only [erase, interp]
    rw [interp_erase A Γ ρ]
    congr 1
    funext a
    congr 1
    refine fam_congr fun v ↦ ?_
    rw [interp_ctxJoin M cv lv hS hL _ (.cons (RuleSet.DefEq.erase A).symm (CtxJoin.refl Γ)),
      interp_erase R]
  | .rvalEmpty, _, _ => rfl
  | .rvalCons _ a r, Γ, ρ => by
    simp only [erase, interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (by simp [erase, erase_erase, LEquiv.refl])) fun _ ↦ ?_
    rw [interp_erase a Γ ρ, interp_erase r Γ ρ]
  | .proj r _, Γ, ρ => by
    simp only [erase, interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (by simp [erase, erase_erase, LEquiv.refl])) fun _ ↦ ?_
    rw [interp_erase r Γ ρ]

/-- Level-equivalent terms have one value. -/
theorem interp_lequiv {t t' : Term} (h : LEquiv t t') :
    ∀ (Γ : Ctx) (ρ : Nat → M.Val),
      M.interp E S U k1 cv lv Γ t ρ = M.interp E S U k1 cv lv Γ t' ρ := by
  induction h with
  | bvar i =>
    intro Γ ρ
    simp only [interp]
  | sort hℓ =>
    intro Γ ρ
    simp only [interp]
    rw [Level.equiv_def.mp hℓ lv]
  | const c hls =>
    intro Γ ρ
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (Term.LEquiv.erase (.const c hls))) fun _ ↦ ?_
    rw [ModelStructure.levelsVal_congr lv hls]
  | pi hA hB ihA ihB =>
    intro Γ ρ
    simp only [interp]
    rw [ihA Γ ρ, piV_congr (KIsProp.congr_iff hS hL (CtxJoin.refl Γ)
      (Term.LEquiv.erase (.pi hA hB)))]
    congr 1
    funext a
    congr 1
    refine fam_congr fun v ↦ ?_
    rw [ihB, interp_ctxJoin M cv lv hS hL _ (.cons (RuleSet.DefEq.of_lequiv hA) (CtxJoin.refl Γ))]
  | lam hA hb ihA ihb =>
    intro Γ ρ
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (Term.LEquiv.erase (.lam hA hb))) fun _ ↦ ?_
    rw [ihA Γ ρ]
    congr 1
    funext a
    congr 1
    refine fam_congr fun v ↦ ?_
    rw [ihb, interp_ctxJoin M cv lv hS hL _ (.cons (RuleSet.DefEq.of_lequiv hA) (CtxJoin.refl Γ))]
  | app hf ha ihf iha =>
    intro Γ ρ
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (Term.LEquiv.erase (.app hf ha))) fun _ ↦ ?_
    rw [ihf Γ ρ, iha Γ ρ]
  | sigma hA hB ihA ihB =>
    intro Γ ρ
    simp only [interp]
    rw [ihA Γ ρ, sigmaV_congr (KIsProp.congr_iff hS hL (CtxJoin.refl Γ)
      (Term.LEquiv.erase (.sigma hA hB)))]
    congr 1
    funext a
    congr 1
    refine fam_congr fun v ↦ ?_
    rw [ihB, interp_ctxJoin M cv lv hS hL _ (.cons (RuleSet.DefEq.of_lequiv hA) (CtxJoin.refl Γ))]
  | pair ha hb iha ihb =>
    intro Γ ρ
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (Term.LEquiv.erase (.pair ha hb))) fun _ ↦ ?_
    rw [iha Γ ρ, ihb Γ ρ]
  | fst hp ih =>
    intro Γ ρ
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (Term.LEquiv.erase (.fst hp))) fun _ ↦ ?_
    rw [ih Γ ρ]
  | snd hp ih =>
    intro Γ ρ
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (Term.LEquiv.erase (.snd hp))) fun _ ↦ ?_
    rw [ih Γ ρ]
  | ident _ _ _ _ iha ihb =>
    intro Γ ρ
    simp only [interp]
    rw [iha Γ ρ, ihb Γ ρ]
  | reflC _ _ =>
    intro Γ ρ
    rfl
  | jelim ha hC hd hb hp _ _ ihd _ _ =>
    intro Γ ρ
    simp only [interp]
    exact ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (Term.LEquiv.erase (.jelim ha hC hd hb hp))) fun _ ↦ ihd Γ ρ
  | ann _ _ iha _ =>
    intro Γ ρ
    simp only [interp]
    exact iha Γ ρ
  | recEmpty hw =>
    intro Γ ρ
    simp only [interp]
    rw [Level.equiv_def.mp hw lv]
  | recCons _ hA hR ihA ihR =>
    intro Γ ρ
    simp only [interp]
    rw [ihA Γ ρ]
    congr 1
    funext a
    congr 1
    refine fam_congr fun v ↦ ?_
    rw [ihR, interp_ctxJoin M cv lv hS hL _ (.cons (RuleSet.DefEq.of_lequiv hA) (CtxJoin.refl Γ))]
  | rvalEmpty =>
    intro Γ ρ
    rfl
  | rvalCons _ ha hr iha ihr =>
    intro Γ ρ
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (Term.LEquiv.erase (.rvalCons _ ha hr))) fun _ ↦ ?_
    rw [iha Γ ρ, ihr Γ ρ]
  | proj _ hr ihr =>
    intro Γ ρ
    simp only [interp]
    refine ifProof_congr (KIsProof.congr_iff hS hL (CtxJoin.refl Γ)
      (Term.LEquiv.erase (.proj _ hr))) fun _ ↦ ?_
    rw [ihr Γ ρ]

/-- The interpretation depends on the term through its erasure up to level equivalence and on
the context up to joinability. -/
theorem interp_congr {Γ Γ' : Ctx} {t t' : Term} (hc : CtxJoin S Γ Γ')
    (ht : LEquiv t.erase t'.erase) (ρ : Nat → M.Val) :
    M.interp E S U k1 cv lv Γ t ρ = M.interp E S U k1 cv lv Γ' t' ρ := by
  rw [← interp_erase M cv lv hS hL t, interp_lequiv M cv lv hS hL ht, interp_erase M cv lv hS hL,
    interp_ctxJoin M cv lv hS hL t' hc]

end SModel

end Eigenius
