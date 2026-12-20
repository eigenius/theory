module

public import EigeniusTheory.TypeTheory.SValidity
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# The stratified model in set theory

Chapter 2, Section 2.9.3 (the stratified model) and `thm:mltt-declarative-consistency`.

An instance of the stratified model structure `SModel` in `ZFSet`, from sets `V 0 ∈ V 1 ∈ ⋯`
that are Grothendieck universes, the sets `V_{κ_n}` of the chapter's inaccessible cardinals
`κ₀ < κ₁ < ⋯`. A semantic type is the set of its elements, and a proposition is a subset of
`{∅}`. A data abstraction denotes the graph `{(x, f x) | x ∈ A}` of its function on its domain,
a set of Kuratowski pairs from which the domain is read off, and application is defined at the
first components of the graph. `Prop` denotes the set of subsets of `{∅}` and the universe
`𝒰_n` the set `V n`. The data `Π̂(A, F)` is the set of graphs of the dependent functions and the
data `Σ̂(A, F)` the set of pairs; the propositional `Π̂` and `Σ̂` and the identity types are
subsets of `{∅}`. Every chain satisfies the axioms of `SModel` (`SSet.model`), and a chain whose
universes of the levels below a bound `B` are Grothendieck universes, each a member of the next,
satisfies them for the levels below `B` (`SSet.modelOf`).

The chain is a hypothesis, as the inaccessible cardinals are in the chapter. With it, the empty
environment has a model (`SSet.envModelNil`), and no closed term of the declarative system in the
empty environment has the type `Π P:Prop. P` (`HasType.consistency_nil`); with the universes of
the levels below `B`, no closed term checks against that type by a derivation whose universes lie
below `B` (`ChkB.consistency_nil`). `SUniverses` builds the universes from inaccessible
cardinals, and those of the levels below `4` from Lean's universes.
-/

@[expose] public section

namespace Eigenius

universe u

/-- A Grothendieck universe: a transitive set that contains `∅` and is closed under pairs,
power sets, and unions of families indexed by its elements. -/
structure IsGrothendieck (V : ZFSet.{u}) : Prop where
  isTransitive : V.IsTransitive
  empty_mem : ∅ ∈ V
  pair_mem : ∀ {x y : ZFSet.{u}}, x ∈ V → y ∈ V → ({x, y} : ZFSet.{u}) ∈ V
  powerset_mem : ∀ {x : ZFSet.{u}}, x ∈ V → x.powerset ∈ V
  iUnion_mem : ∀ {x : ZFSet.{u}} (f : x → ZFSet.{u}), x ∈ V → (∀ y, f y ∈ V) →
    ZFSet.iUnion f ∈ V

namespace IsGrothendieck

variable {V : ZFSet.{u}}

theorem mem_of_mem (hV : IsGrothendieck V) {x y : ZFSet.{u}} (hx : x ∈ V) (hy : y ∈ x) :
    y ∈ V :=
  hV.isTransitive.mem_trans hy hx

theorem mem_of_subset (hV : IsGrothendieck V) {x y : ZFSet.{u}} (hy : y ∈ V) (h : x ⊆ y) :
    x ∈ V :=
  hV.mem_of_mem (hV.powerset_mem hy) (ZFSet.mem_powerset.2 h)

theorem singleton_mem (hV : IsGrothendieck V) {x : ZFSet.{u}} (hx : x ∈ V) :
    ({x} : ZFSet.{u}) ∈ V :=
  hV.mem_of_subset (hV.pair_mem hx hx) fun _ hz ↦
    ZFSet.mem_pair.2 (Or.inl (ZFSet.mem_singleton.1 hz))

/-- The Kuratowski pair of two elements is an element. -/
theorem kpair_mem (hV : IsGrothendieck V) {x y : ZFSet.{u}} (hx : x ∈ V) (hy : y ∈ V) :
    ZFSet.pair x y ∈ V :=
  hV.pair_mem (hV.singleton_mem hx) (hV.pair_mem hx hy)

theorem range_mem (hV : IsGrothendieck V) {x : ZFSet.{u}} (f : x → ZFSet.{u}) (hx : x ∈ V)
    (hf : ∀ y, f y ∈ V) : ZFSet.range f ∈ V := by
  refine hV.mem_of_subset (hV.iUnion_mem (fun y ↦ {f y}) hx fun y ↦ hV.singleton_mem (hf y)) ?_
  intro z hz
  obtain ⟨y, rfl⟩ := ZFSet.mem_range.1 hz
  exact ZFSet.mem_iUnion.2 ⟨y, ZFSet.mem_singleton.2 rfl⟩

/-- Binary union of elements of a Grothendieck universe lies in the universe. -/
theorem binUnion_mem (hV : IsGrothendieck V) {x y : ZFSet.{u}} (hx : x ∈ V) (hy : y ∈ V) :
    x ∪ y ∈ V := by
  refine hV.mem_of_subset (hV.iUnion_mem (fun z : ({x, y} : ZFSet.{u}) ↦ z.1)
    (hV.pair_mem hx hy) fun z ↦ by
      rcases ZFSet.mem_pair.1 z.2 with h | h <;> rw [h] <;> assumption) ?_
  intro z hz
  rcases ZFSet.mem_union.1 hz with hzx | hzy
  · exact ZFSet.mem_iUnion.2 ⟨⟨x, ZFSet.mem_pair.2 (Or.inl rfl)⟩, hzx⟩
  · exact ZFSet.mem_iUnion.2 ⟨⟨y, ZFSet.mem_pair.2 (Or.inr rfl)⟩, hzy⟩

/-- Every Grothendieck universe contains the finite von Neumann ordinals, i.e., `ω ⊆ V`. -/
theorem omega_subset (hV : IsGrothendieck V) : ZFSet.omega.{u} ⊆ V := by
  intro x hx
  induction x using Quotient.inductionOn with
  | h y =>
    obtain ⟨⟨n⟩, hn⟩ := hx
    rw [show (⟦y⟧ : ZFSet.{u}) = ZFSet.mk (PSet.ofNat n) from ZFSet.sound hn]
    clear hn
    induction n with
    | zero => exact hV.empty_mem
    | succ n ih =>
      have hins : (ZFSet.mk (PSet.ofNat (n + 1)) : ZFSet.{u}) =
          {ZFSet.mk (PSet.ofNat n)} ∪ ZFSet.mk (PSet.ofNat n) := by
        show insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n)) = _
        ext z
        simp only [ZFSet.mem_insert_iff, ZFSet.mem_union, ZFSet.mem_singleton]
      rw [hins]
      exact hV.binUnion_mem (hV.singleton_mem ih) ih

end IsGrothendieck

namespace SSet

/-! ### The operations -/

/-- The code `lam(A, f)` of a data function: the graph `{(x, f x) | x ∈ A}` of `f` on `A`, from
which the domain `A` is read off. -/
noncomputable def lam (A : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun x : A ↦ ZFSet.pair x.1 (f x.1)

open Classical in
/-- Application of a code: the second component of its pair at `x`, defined when there is
one. -/
noncomputable def app (c x : ZFSet.{u}) : Option ZFSet.{u} :=
  if h : ∃ y, ZFSet.pair x y ∈ c then some h.choose else none

open Classical in
/-- The first component of a pair. -/
noncomputable def fst (p : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ a b, p = ZFSet.pair a b then h.choose else ∅

open Classical in
/-- The second component of a pair. -/
noncomputable def snd (p : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ a b, p = ZFSet.pair a b then h.choose_spec.choose else ∅

/-- The data `Σ̂(A, F)`: the pairs `(a, b)` with `a ∈ A` and `b ∈ F a`. -/
noncomputable def sigmaD (A : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun a : A ↦ ZFSet.range fun b : F a.1 ↦ ZFSet.pair a.1 b.1

/-- The data `Π̂(A, F)`: the codes on `A` of the dependent functions with values in `F`, which
are sets of elements of `Σ̂(A, F)`. -/
noncomputable def piD (A : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  (sigmaD A F).powerset.sep fun c ↦ ∃ g, c = lam A g ∧ ∀ x ∈ A, g x ∈ F x

/-- The propositional `Π̂(A, F)`: `∅` is its element when it is one of every `F x`. -/
noncomputable def piP (A : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ({∅} : ZFSet.{u}).sep fun _ ↦ ∀ x ∈ A, ∅ ∈ F x

/-- The propositional `Σ̂(A, F)`: `∅` is its element when it is one of some `F x`. -/
noncomputable def sigmaP (A : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ({∅} : ZFSet.{u}).sep fun _ ↦ ∃ x ∈ A, ∅ ∈ F x

/-- `Id a b`: `{∅}` when `a = b`, and `∅` otherwise. -/
noncomputable def ident (a b : ZFSet.{u}) : ZFSet.{u} :=
  ({∅} : ZFSet.{u}).sep fun _ ↦ a = b

/-- The universes: `Prop` is the set of subsets of `{∅}`, and `𝒰_n` is `V n`. -/
noncomputable def sortVal (V : Nat → ZFSet.{u}) : Nat → ZFSet.{u}
  | 0 => ({∅} : ZFSet.{u}).powerset
  | n + 1 => V n

/-! ### Record types and values -/

/-- The finite von Neumann ordinal `n` in `ZFSet`. -/
def vnNat : Nat → ZFSet.{u}
  | 0 => ∅
  | n + 1 => {vnNat n} ∪ vnNat n

theorem vnNat_mem_of_lt {m n : Nat} (h : m < n) : vnNat.{u} m ∈ vnNat n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [vnNat, ZFSet.mem_union, ZFSet.mem_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hlt | rfl
    · exact Or.inr (ih hlt)
    · exact Or.inl rfl

theorem vnNat_injective : Function.Injective vnNat.{u} := by
  intro m n h
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hmem : vnNat.{u} m ∈ vnNat n := vnNat_mem_of_lt hlt
    rw [h] at hmem
    exact (ZFSet.mem_irrefl _ hmem).elim
  · rfl
  · have hmem : vnNat.{u} n ∈ vnNat m := vnNat_mem_of_lt hgt
    rw [← h] at hmem
    exact (ZFSet.mem_irrefl _ hmem).elim

theorem vnNat_eq_ofNat : ∀ n : Nat, vnNat.{u} n = ZFSet.mk (PSet.ofNat n)
  | 0 => rfl
  | n + 1 => by
    rw [vnNat, vnNat_eq_ofNat n]
    show _ = insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n))
    ext z
    simp only [ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_insert_iff]

theorem vnNat_mem_omega (n : Nat) : vnNat.{u} n ∈ ZFSet.omega.{u} := by
  rw [vnNat_eq_ofNat]
  exact ⟨⟨n⟩, PSet.Equiv.refl _⟩

/-- Injective encoding of lists of natural numbers into `ℕ`. -/
def listNatEncode : List Nat → Nat
  | [] => 0
  | n :: ns => Nat.pair n (listNatEncode ns) + 1

theorem listNatEncode_injective : Function.Injective listNatEncode := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [listNatEncode] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [listNatEncode] at h
    | cons y ys =>
      simp only [listNatEncode, Nat.succ.injEq] at h
      have hp := congrArg Nat.unpair h
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
      rw [hp.1, ih hp.2]

/-- Injective encoding of field labels (`Name`) as elements of `ω`. -/
def nameCode (l : Name) : ZFSet.{u} :=
  vnNat (listNatEncode (l.toList.map Char.toNat))

theorem nameCode_injective : Function.Injective nameCode.{u} := by
  intro l₁ l₂ h
  have h₁ := listNatEncode_injective (vnNat_injective h)
  have h₂ : l₁.toList = l₂.toList :=
    List.map_injective_iff.2 (fun a b hab ↦ Char.ext (UInt32.toNat_inj.1 hab)) h₁
  have h₃ := congrArg String.ofList h₂
  simpa only [String.ofList_toList] using h₃

theorem nameCode_mem_omega (l : Name) : nameCode.{u} l ∈ ZFSet.omega.{u} :=
  vnNat_mem_omega _

/-- Functionality of a set of Kuratowski pairs (a partial map). -/
def IsFunc (m : ZFSet.{u}) : Prop :=
  ∀ x y₁ y₂, ZFSet.pair x y₁ ∈ m → ZFSet.pair x y₂ ∈ m → y₁ = y₂

/-- The empty record type over universe `W`: all functional partial maps `ω ⇀ W`. -/
noncomputable def recEmpty (W : ZFSet.{u}) : ZFSet.{u} :=
  (sigmaD ZFSet.omega fun _ ↦ W).powerset.sep IsFunc

/-- Dependent record type extension `⟨l : A, F⟩`. -/
noncomputable def recCons (l : Name) (A : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun v : A ↦ (F v.1).sep fun m ↦ ZFSet.pair (nameCode l) v.1 ∈ m

/-- The empty record value `⟨⟩`. -/
def rvalEmpty : ZFSet.{u} := ∅

/-- Record value extension `⟨l = a, r⟩`, overwriting any existing binding at `l` to preserve
functionality. -/
noncomputable def rvalCons (l : Name) (a r : ZFSet.{u}) : ZFSet.{u} :=
  {ZFSet.pair (nameCode l) a} ∪ (r.sep fun p ↦ fst p ≠ nameCode l)

open Classical in
/-- Field projection `r.l`. -/
noncomputable def proj (m : ZFSet.{u}) (l : Name) : ZFSet.{u} :=
  if h : ∃ y, ZFSet.pair (nameCode l) y ∈ m then h.choose else ∅

/-- Record field membership: `m` binds label `l` to `v`. -/
def HasField (m : ZFSet.{u}) (l : Name) (v : ZFSet.{u}) : Prop :=
  ZFSet.pair (nameCode l) v ∈ m

/-! ### Their equations -/

theorem mem_lam {A : ZFSet.{u}} {f : ZFSet.{u} → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ lam A f ↔ ∃ x ∈ A, z = ZFSet.pair x (f x) := by
  simp only [lam, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem pair_mem_lam {A : ZFSet.{u}} {f : ZFSet.{u} → ZFSet.{u}} {x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ lam A f ↔ x ∈ A ∧ y = f x := by
  rw [mem_lam]
  constructor
  · rintro ⟨x', hx', h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h
    exact ⟨hx', rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem app_lam (A : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) (x : ZFSet.{u}) (hx : x ∈ A) :
    app (lam A f) x = some (f x) := by
  have h : ∃ y, ZFSet.pair x y ∈ lam A f := ⟨f x, pair_mem_lam.2 ⟨hx, rfl⟩⟩
  rw [app, dite_eq_left h, (pair_mem_lam.1 h.choose_spec).2]

theorem app_lam_dom (A : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) (x y : ZFSet.{u})
    (h : app (lam A f) x = some y) : x ∈ A := by
  by_cases h' : ∃ y, ZFSet.pair x y ∈ lam A f
  · exact (pair_mem_lam.1 h'.choose_spec).1
  · rw [app, dite_eq_right h'] at h
    cases h

theorem lam_ext (A : ZFSet.{u}) (f g : ZFSet.{u} → ZFSet.{u}) (h : ∀ x ∈ A, f x = g x) :
    lam A f = lam A g := by
  ext z
  rw [mem_lam, mem_lam]
  exact exists_congr fun x ↦ and_congr_right fun hx ↦ by rw [h x hx]

theorem fst_pair (a b : ZFSet.{u}) : fst (ZFSet.pair a b) = a := by
  have h : ∃ a' b', ZFSet.pair a b = ZFSet.pair a' b' := ⟨a, b, rfl⟩
  rw [fst, dite_eq_left h]
  obtain ⟨b', hb'⟩ := h.choose_spec
  exact (ZFSet.pair_inj.1 hb').1.symm

theorem snd_pair (a b : ZFSet.{u}) : snd (ZFSet.pair a b) = b := by
  have h : ∃ a' b', ZFSet.pair a b = ZFSet.pair a' b' := ⟨a, b, rfl⟩
  rw [snd, dite_eq_left h]
  exact (ZFSet.pair_inj.1 h.choose_spec.choose_spec).2.symm

theorem mem_sigmaD {A : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ sigmaD A F ↔ ∃ a b, z = ZFSet.pair a b ∧ a ∈ A ∧ b ∈ F a := by
  simp only [sigmaD, ZFSet.mem_iUnion, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
    exact ⟨a, b, rfl, ha, hb⟩
  · rintro ⟨a, b, rfl, ha, hb⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem mem_piD {A : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}} {c : ZFSet.{u}} :
    c ∈ piD A F ↔ ∃ g, c = lam A g ∧ ∀ x ∈ A, g x ∈ F x := by
  rw [piD, ZFSet.mem_sep, ZFSet.mem_powerset]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨g, rfl, hg⟩ := h
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_lam.1 hz
  exact mem_sigmaD.2 ⟨x, g x, rfl, hx, hg x hx⟩

theorem mem_piP {A : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}} {c : ZFSet.{u}} :
    c ∈ piP A F ↔ c = ∅ ∧ ∀ x ∈ A, ∅ ∈ F x := by
  rw [piP, ZFSet.mem_sep, ZFSet.mem_singleton]

theorem mem_sigmaP {A : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}} {c : ZFSet.{u}} :
    c ∈ sigmaP A F ↔ c = ∅ ∧ ∃ x ∈ A, ∅ ∈ F x := by
  rw [sigmaP, ZFSet.mem_sep, ZFSet.mem_singleton]

theorem mem_ident {a b c : ZFSet.{u}} : c ∈ ident a b ↔ c = ∅ ∧ a = b := by
  rw [ident, ZFSet.mem_sep, ZFSet.mem_singleton]

theorem piD_ext (A : ZFSet.{u}) (F G : ZFSet.{u} → ZFSet.{u}) (h : ∀ x ∈ A, F x = G x) :
    piD A F = piD A G := by
  ext c
  simp only [mem_piD]
  exact exists_congr fun g ↦ and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ by rw [h x hx]

theorem piP_ext (A : ZFSet.{u}) (F G : ZFSet.{u} → ZFSet.{u}) (h : ∀ x ∈ A, F x = G x) :
    piP A F = piP A G := by
  ext c
  simp only [mem_piP]
  exact and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ by rw [h x hx]

theorem sigmaD_ext (A : ZFSet.{u}) (F G : ZFSet.{u} → ZFSet.{u}) (h : ∀ x ∈ A, F x = G x) :
    sigmaD A F = sigmaD A G := by
  ext c
  simp only [mem_sigmaD]
  exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
    and_congr_right fun ha ↦ by rw [h a ha]

theorem sigmaP_ext (A : ZFSet.{u}) (F G : ZFSet.{u} → ZFSet.{u}) (h : ∀ x ∈ A, F x = G x) :
    sigmaP A F = sigmaP A G := by
  ext c
  simp only [mem_sigmaP]
  exact and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun hx ↦ by rw [h x hx]

theorem mem_recEmpty {W m : ZFSet.{u}} :
    m ∈ recEmpty W ↔ m ⊆ sigmaD ZFSet.omega (fun _ ↦ W) ∧ IsFunc m := by
  rw [recEmpty, ZFSet.mem_sep, ZFSet.mem_powerset]

theorem mem_recCons {l : Name} {A : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}} {m : ZFSet.{u}} :
    m ∈ recCons l A F ↔ ∃ v ∈ A, HasField m l v ∧ m ∈ F v := by
  simp only [recCons, ZFSet.mem_iUnion, ZFSet.mem_sep, HasField]
  constructor
  · rintro ⟨⟨v, hv⟩, hm, hpair⟩
    exact ⟨v, hv, hpair, hm⟩
  · rintro ⟨v, hv, hpair, hm⟩
    exact ⟨⟨v, hv⟩, hm, hpair⟩

theorem recCons_ext (l : Name) (A : ZFSet.{u}) (F G : ZFSet.{u} → ZFSet.{u})
    (h : ∀ v ∈ A, F v = G v) : recCons l A F = recCons l A G := by
  ext m
  simp only [mem_recCons]
  exact exists_congr fun v ↦ and_congr_right fun hv ↦ and_congr_right fun _ ↦ by rw [h v hv]

theorem pair_mem_rvalCons_eq (l : Name) (a r y : ZFSet.{u}) :
    ZFSet.pair (nameCode l) y ∈ rvalCons l a r ↔ y = a := by
  simp only [rvalCons, ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_sep, ZFSet.pair_inj,
    true_and]
  constructor
  · rintro (rfl | ⟨-, hne⟩)
    · rfl
    · rw [fst_pair] at hne
      exact absurd rfl hne
  · rintro rfl
    exact Or.inl rfl

theorem pair_mem_rvalCons_ne {k l : Name} (a r y : ZFSet.{u}) (hne : k ≠ l) :
    ZFSet.pair (nameCode l) y ∈ rvalCons k a r ↔ ZFSet.pair (nameCode l) y ∈ r := by
  have hnc : nameCode.{u} l ≠ nameCode k := fun h ↦ hne (nameCode_injective h).symm
  simp only [rvalCons, ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_sep, ZFSet.pair_inj,
    fst_pair]
  constructor
  · rintro (⟨heq, -⟩ | ⟨hr, -⟩)
    · exact absurd heq hnc
    · exact hr
  · intro hr
    exact Or.inr ⟨hr, hnc⟩

theorem proj_rvalCons_eq (l : Name) (a r : ZFSet.{u}) : proj (rvalCons l a r) l = a := by
  have h : ∃ y, ZFSet.pair (nameCode l) y ∈ rvalCons l a r :=
    ⟨a, (pair_mem_rvalCons_eq l a r a).2 rfl⟩
  rw [proj, dite_eq_left h]
  exact (pair_mem_rvalCons_eq l a r _).1 h.choose_spec

open Classical in
theorem proj_rvalCons_ne {k l : Name} (a r : ZFSet.{u}) (hne : k ≠ l) :
    proj (rvalCons k a r) l = proj r l := by
  have heq : (fun y ↦ ZFSet.pair (nameCode.{u} l) y ∈ rvalCons k a r) =
      (fun y ↦ ZFSet.pair (nameCode.{u} l) y ∈ r) :=
    funext fun y ↦ propext (pair_mem_rvalCons_ne a r y hne)
  unfold proj
  change (if h : Exists (fun y ↦ ZFSet.pair (nameCode.{u} l) y ∈ rvalCons k a r) then
      h.choose else ∅) =
    if h : Exists (fun y ↦ ZFSet.pair (nameCode.{u} l) y ∈ r) then h.choose else ∅
  rw [heq]

theorem proj_of_hasField {W m : ZFSet.{u}} {l : Name} {v : ZFSet.{u}} (hm : m ∈ recEmpty W)
    (hv : HasField m l v) : proj m l = v := by
  have h : ∃ y, ZFSet.pair (nameCode l) y ∈ m := ⟨v, hv⟩
  rw [proj, dite_eq_left h]
  exact (mem_recEmpty.1 hm).2 _ _ _ h.choose_spec hv

theorem rvalEmpty_mem_recEmpty (W : ZFSet.{u}) : rvalEmpty ∈ recEmpty W := by
  rw [mem_recEmpty]
  exact ⟨ZFSet.empty_subset _, fun _ _ _ h ↦ absurd h (ZFSet.notMem_empty _)⟩

theorem rvalCons_mem_recEmpty {W : ZFSet.{u}} {l : Name} {a r : ZFSet.{u}} (ha : a ∈ W)
    (hr : r ∈ recEmpty W) : rvalCons l a r ∈ recEmpty W := by
  obtain ⟨hrsub, hrfunc⟩ := mem_recEmpty.1 hr
  rw [mem_recEmpty]
  refine ⟨fun p hp ↦ ?_, fun x y₁ y₂ h₁ h₂ ↦ ?_⟩
  · rcases ZFSet.mem_union.1 hp with hp | hp
    · rw [ZFSet.mem_singleton.1 hp]
      exact mem_sigmaD.2 ⟨nameCode l, a, rfl, nameCode_mem_omega l, ha⟩
    · exact hrsub (ZFSet.mem_sep.1 hp).1
  · rcases ZFSet.mem_union.1 h₁ with h₁ | h₁ <;> rcases ZFSet.mem_union.1 h₂ with h₂ | h₂
    · rw [ZFSet.mem_singleton] at h₁ h₂
      exact (ZFSet.pair_inj.1 h₁).2.trans (ZFSet.pair_inj.1 h₂).2.symm
    · rw [ZFSet.mem_singleton] at h₁
      obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 h₁
      have hne := (ZFSet.mem_sep.1 h₂).2
      rw [fst_pair] at hne
      exact absurd rfl hne
    · rw [ZFSet.mem_singleton] at h₂
      obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 h₂
      have hne := (ZFSet.mem_sep.1 h₁).2
      rw [fst_pair] at hne
      exact absurd rfl hne
    · exact hrfunc x y₁ y₂ (ZFSet.mem_sep.1 h₁).1 (ZFSet.mem_sep.1 h₂).1

theorem recEmpty_mono {W₁ W₂ : ZFSet.{u}} (h : W₁ ⊆ W₂) : recEmpty W₁ ⊆ recEmpty W₂ := by
  intro m hm
  obtain ⟨hsub, hfunc⟩ := mem_recEmpty.1 hm
  refine mem_recEmpty.2 ⟨fun p hp ↦ ?_, hfunc⟩
  obtain ⟨k, v, rfl, hk, hv⟩ := mem_sigmaD.1 (hsub hp)
  exact mem_sigmaD.2 ⟨k, v, rfl, hk, h hv⟩

/-! ### The universes -/

section Universes

variable {W : ZFSet.{u}} (hW : IsGrothendieck W)
include hW

theorem sigmaD_mem {A : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}} (hA : A ∈ W)
    (hF : ∀ x ∈ A, F x ∈ W) : sigmaD A F ∈ W :=
  hW.iUnion_mem _ hA fun a ↦ hW.range_mem _ (hF a.1 a.2) fun b ↦
    hW.kpair_mem (hW.mem_of_mem hA a.2) (hW.mem_of_mem (hF a.1 a.2) b.2)

theorem piD_mem {A : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}} (hA : A ∈ W)
    (hF : ∀ x ∈ A, F x ∈ W) : piD A F ∈ W :=
  hW.mem_of_subset (hW.powerset_mem (sigmaD_mem hW hA hF)) ZFSet.sep_subset

theorem prop_mem : ({∅} : ZFSet.{u}).powerset ∈ W :=
  hW.powerset_mem (hW.singleton_mem hW.empty_mem)

theorem recEmpty_mem {W₀ : ZFSet.{u}} (hW₀ : IsGrothendieck W₀) (hsub : W₀ ∈ W) :
    recEmpty W₀ ∈ W := by
  have hω : ZFSet.omega.{u} ∈ W :=
    hW.mem_of_subset hsub hW₀.omega_subset
  have hsig : sigmaD ZFSet.omega (fun _ ↦ W₀) ∈ W :=
    sigmaD_mem hW hω fun _ _ ↦ hsub
  exact hW.mem_of_subset (hW.powerset_mem hsig) ZFSet.sep_subset

theorem recCons_mem {l : Name} {A : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}} (hA : A ∈ W)
    (hF : ∀ v ∈ A, F v ∈ W) : recCons l A F ∈ W :=
  hW.iUnion_mem _ hA fun v ↦ hW.mem_of_subset (hF v.1 v.2) ZFSet.sep_subset

end Universes

section Chain

variable {V : Nat → ZFSet.{u}} (hV : ∀ n, IsGrothendieck (V n)) (hVV : ∀ n, V n ∈ V (n + 1))
include hV hVV

/-- The universes above `Prop` are cumulative. -/
theorem subset_of_le {m n : Nat} (h : m ≤ n) : V m ⊆ V n := by
  induction h with
  | refl => exact fun _ hx ↦ hx
  | step _ ih => exact fun _ hx ↦ (hV _).mem_of_mem (hVV _) (ih hx)

/-- An element of a universe at a level at most `n + 1` is an element of `V n`. -/
theorem mem_of_mem_sortVal {m n : Nat} {x : ZFSet.{u}} (hx : x ∈ sortVal V m) (h : m ≤ n + 1) :
    x ∈ V n := by
  cases m with
  | zero =>
    exact (hV n).mem_of_mem (prop_mem (hV n)) hx
  | succ m => exact subset_of_le hV hVV (Nat.le_of_succ_le_succ h) hx

end Chain

section BoundedChain

variable {V : Nat → ZFSet.{u}} {B : ℕ∞}
  (hV : ∀ n, ((n + 1 : ℕ) : ℕ∞) < B → IsGrothendieck (V n))
  (hVV : ∀ n, ((n + 2 : ℕ) : ℕ∞) < B → V n ∈ V (n + 1))
include hV hVV

/-- The universes above `Prop` of the levels below the bound are cumulative. -/
theorem subset_of_le_bound {m n : Nat} (h : m ≤ n) (hn : ((n + 1 : ℕ) : ℕ∞) < B) :
    V m ⊆ V n := by
  induction h with
  | refl => exact fun _ hx ↦ hx
  | @step k _ ih =>
    have hk : ((k + 1 : ℕ) : ℕ∞) < B := lt_of_le_of_lt (by norm_cast; omega) hn
    exact fun _ hx ↦ (hV _ hn).mem_of_mem (hVV _ hn) (ih hk hx)

/-- An element of a universe at a level at most `n + 1`, with `n + 1` below the bound, is an
element of `V n`. -/
theorem mem_of_mem_sortVal_bound {m n : Nat} {x : ZFSet.{u}} (hx : x ∈ sortVal V m)
    (h : m ≤ n + 1) (hn : ((n + 1 : ℕ) : ℕ∞) < B) : x ∈ V n := by
  cases m with
  | zero => exact (hV n hn).mem_of_mem (prop_mem (hV n hn)) hx
  | succ m => exact subset_of_le_bound hV hVV (Nat.le_of_succ_le_succ h) hn hx

end BoundedChain

/-! ### The model -/

/-- The stratified model structure in `ZFSet` over the universes `V 0 ∈ V 1 ∈ ⋯` of the levels
below a bound `B`: `V n`, the universe of the level `n + 1`, is a Grothendieck universe where
that level lies below `B`, and an element of the next where the next lies below `B`. -/
@[reducible] noncomputable def modelOf (V : Nat → ZFSet.{u}) (B : ℕ∞)
    (hV : ∀ n, ((n + 1 : ℕ) : ℕ∞) < B → IsGrothendieck (V n))
    (hVV : ∀ n, ((n + 2 : ℕ) : ℕ∞) < B → V n ∈ V (n + 1)) : SModel.{u + 1} where
  Val := ZFSet.{u}
  empty := ∅
  lam := lam
  app := app
  pair := ZFSet.pair
  fst := fst
  snd := snd
  El A := {x | x ∈ A}
  IsProp A := A ⊆ {∅}
  sortVal := sortVal V
  bound := B
  piD := piD
  piP := piP
  sigmaD := sigmaD
  sigmaP := sigmaP
  ident := ident
  recEmpty n := recEmpty (V n)
  recCons := recCons
  rvalEmpty := rvalEmpty
  rvalCons := rvalCons
  proj := proj
  HasField := HasField
  app_lam := app_lam
  app_lam_dom := app_lam_dom
  lam_ext := lam_ext
  fst_pair := fst_pair
  snd_pair := snd_pair
  sort_mem n hn := by
    cases n with
    | zero => exact prop_mem (hV 0 hn)
    | succ n => exact hVV n hn
  El_sort_mono m n hmn h0 hn := by
    cases m with
    | zero =>
      obtain rfl := h0 rfl
      exact fun _ hx ↦ hx
    | succ m =>
      cases n with
      | zero => omega
      | succ n => exact fun _ hx ↦ subset_of_le_bound hV hVV (Nat.le_of_succ_le_succ hmn) hn hx
  isProp_of_mem_sort_zero _ hA := ZFSet.mem_powerset.1 hA
  eq_empty_of_isProp _ hA _ hx := ZFSet.mem_singleton.1 (hA hx)
  El_piD _ _ := Set.ext fun _ ↦ mem_piD
  piD_ext := piD_ext
  piD_mem A F m n hA hF hn hb := by
    change A ∈ sortVal V m at hA
    change ∀ x ∈ A, F x ∈ sortVal V n at hF
    change piD A F ∈ sortVal V (Nat.max m n)
    have hm : m ≤ Nat.max m n := Nat.le_max_left m n
    have hn' : n ≤ Nat.max m n := Nat.le_max_right m n
    generalize Nat.max m n = k at hm hn' hb ⊢
    cases k with
    | zero => omega
    | succ k =>
      exact piD_mem (hV k hb) (mem_of_mem_sortVal_bound hV hVV hA hm hb)
        fun x hx ↦ mem_of_mem_sortVal_bound hV hVV (hF x hx) hn' hb
  El_piP _ _ := Set.ext fun _ ↦ mem_piP
  piP_ext := piP_ext
  piP_mem _ _ _ _ _ := ZFSet.mem_powerset.2 ZFSet.sep_subset
  El_sigmaD _ _ := Set.ext fun _ ↦ mem_sigmaD
  sigmaD_ext := sigmaD_ext
  sigmaD_mem A F m n hA hF hmn hb := by
    change A ∈ sortVal V m at hA
    change ∀ x ∈ A, F x ∈ sortVal V n at hF
    change sigmaD A F ∈ sortVal V (Nat.max m n)
    have hm : m ≤ Nat.max m n := Nat.le_max_left m n
    have hn' : n ≤ Nat.max m n := Nat.le_max_right m n
    generalize Nat.max m n = k at hm hn' hb ⊢
    cases k with
    | zero => omega
    | succ k =>
      exact sigmaD_mem (hV k hb) (mem_of_mem_sortVal_bound hV hVV hA hm hb)
        fun x hx ↦ mem_of_mem_sortVal_bound hV hVV (hF x hx) hn' hb
  El_sigmaP _ _ := Set.ext fun _ ↦ mem_sigmaP
  sigmaP_ext := sigmaP_ext
  sigmaP_mem _ _ _ _ := ZFSet.mem_powerset.2 ZFSet.sep_subset
  ident_mem _ _ := ZFSet.mem_powerset.2 ZFSet.sep_subset
  El_ident _ _ := Set.ext fun _ ↦ mem_ident
  proj_rvalCons_eq := proj_rvalCons_eq
  proj_rvalCons_ne a r hne := proj_rvalCons_ne a r hne
  hasField_rvalCons_eq l a r := (pair_mem_rvalCons_eq l a r a).2 rfl
  hasField_rvalCons_ne a r v hne := pair_mem_rvalCons_ne a r v hne
  proj_of_hasField hm hv := proj_of_hasField hm hv
  rvalEmpty_mem_recEmpty n := rvalEmpty_mem_recEmpty (V n)
  rvalCons_mem_recEmpty ha hr := rvalCons_mem_recEmpty ha hr
  mem_sortVal_of_mem hmn hn hA ha :=
    (hV _ hn).mem_of_mem (mem_of_mem_sortVal_bound hV hVV hA hmn hn) ha
  recEmpty_mem n hn :=
    recEmpty_mem (hV (n + 1) hn) (hV n (lt_of_le_of_lt (by norm_cast; omega) hn)) (hVV n hn)
  El_recEmpty_mono hmn hn := recEmpty_mono (subset_of_le_bound hV hVV hmn hn)
  El_recCons _ _ _ := Set.ext fun _ ↦ mem_recCons
  recCons_ext := recCons_ext
  recCons_mem l A F m n hA hF hmn hn := by
    change A ∈ sortVal V m at hA
    change ∀ v ∈ A, F v ∈ V (n + 1) at hF
    change recCons l A F ∈ V (n + 1)
    have hA' : A ∈ V (n + 1) :=
      mem_of_mem_sortVal_bound hV hVV hA (by omega) hn
    exact recCons_mem (hV (n + 1) hn) hA' hF

/-- The stratified model structure in `ZFSet` over the universes `V 0 ∈ V 1 ∈ ⋯`, a universe at
every level. -/
@[reducible] noncomputable def model (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n))
    (hVV : ∀ n, V n ∈ V (n + 1)) : SModel.{u + 1} :=
  modelOf V ⊤ (fun n _ ↦ hV n) (fun n _ ↦ hVV n)

instance (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n)) (hVV : ∀ n, V n ∈ V (n + 1)) :
    (model V hV hVV).Unbounded :=
  ⟨rfl⟩

/-- The model of the empty environment, which has no constants. -/
noncomputable def envModelNilOf (V : Nat → ZFSet.{u}) (B : ℕ∞)
    (hV : ∀ n, ((n + 1 : ℕ) : ℕ∞) < B → IsGrothendieck (V n))
    (hVV : ∀ n, ((n + 2 : ℕ) : ℕ∞) < B → V n ∈ V (n + 1)) (U : Nat) (k1 : Bool) :
    SEnvModel [] U k1 (modelOf V B hV hVV) where
  cv _ _ := (∅ : ZFSet.{u})
  const_mem hc := by simp [Env.type?, Env.find?] at hc
  body_val hc := by simp [Env.find?] at hc
  iota_sound _ hι := by
    obtain ⟨d, ⟨hd, -⟩, -⟩ := hι
    simp [Env.find?] at hd
  kg_ent hc := by
    obtain ⟨k, hk, -⟩ := hc
    simp [Env.find?] at hk
  kg_anc hc := by
    obtain ⟨k, hk, -⟩ := hc
    simp [Env.find?] at hk
  kg_join hj := by
    obtain ⟨k, hk, -⟩ := hj
    simp [Env.find?] at hk
  kg_sing hs := by
    obtain ⟨k, hk, -⟩ := hs
    simp [Env.find?] at hk
  kg_cls_sub_set hc := by
    obtain ⟨k, hk, -⟩ := hc
    simp [Env.find?] at hk
  kg_cls_mem hc := by
    obtain ⟨k, hk, -⟩ := hc
    simp [Env.find?] at hk
  kg_cls_ent hc := by
    obtain ⟨k, hk, -⟩ := hc
    simp [Env.find?] at hk
  kg_ref hr := by
    obtain ⟨k, hk, -⟩ := hr
    simp [Env.find?] at hk

/-- `Π P:Prop. P` has no element in the model: its codomain at `∅ ∈ Prop` is `∅`, whether or not
the bound variable is read as a proof. -/
theorem El_interp_false_of (V : Nat → ZFSet.{u}) (B : ℕ∞)
    (hV : ∀ n, ((n + 1 : ℕ) : ℕ∞) < B → IsGrothendieck (V n))
    (hVV : ∀ n, ((n + 2 : ℕ) : ℕ∞) < B → V n ∈ V (n + 1)) {E : Env} {S : RuleSet} {U : Nat}
    {k1 : Bool} {cv : Name → (Nat → Nat) → (modelOf V B hV hVV).Val} {lv : Nat → Nat}
    {ρ : Nat → (modelOf V B hV hVV).Val} {W : (modelOf V B hV hVV).Val}
    (h : (modelOf V B hV hVV).interp E S U k1 cv lv [] (.pi (.sort .zero) (.bvar 0)) ρ = some W) :
    (modelOf V B hV hVV).El W = ∅ := by
  simp only [SModel.interp, Option.bind_some] at h
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
  have hemp :
      (modelOf V B hV hVV).empty ∈ (modelOf V B hV hVV).El ((modelOf V B hV hVV).sortVal 0) := by
    change (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}).powerset
    exact ZFSet.mem_powerset.2 (ZFSet.empty_subset _)
  have hnot : (modelOf V B hV hVV).empty ∉ (modelOf V B hV hVV).El (modelOf V B hV hVV).empty :=
    ZFSet.notMem_empty (∅ : ZFSet.{u})
  have hg0 : g (modelOf V B hV hVV).empty = (modelOf V B hV hVV).empty := by
    have h' := SModel.fam_some hg _ hemp
    simp only [SemEnv.push_zero] at h'
    unfold SModel.ifProof at h'
    split_ifs at h' <;> exact (Option.some.inj h').symm
  refine Set.eq_empty_iff_forall_notMem.2 fun c hc ↦ ?_
  unfold SModel.piV at hc
  split_ifs at hc
  · rw [SModel.El_piP] at hc
    have h' := hc.2 _ hemp
    rw [hg0] at h'
    exact hnot h'
  · rw [SModel.El_piD] at hc
    obtain ⟨f, -, hf⟩ := hc
    have h' := hf _ hemp
    rw [hg0] at h'
    exact ZFSet.notMem_empty (f (modelOf V B hV hVV).empty) h'

/-- The model of the empty environment, which has no constants, a universe at every level. -/
noncomputable def envModelNil (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n))
    (hVV : ∀ n, V n ∈ V (n + 1)) (U : Nat) (k1 : Bool) : SEnvModel [] U k1 (model V hV hVV) :=
  envModelNilOf V ⊤ _ _ U k1

/-- `Π P:Prop. P` has no element in the model with a universe at every level. -/
theorem El_interp_false (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n))
    (hVV : ∀ n, V n ∈ V (n + 1)) {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}
    {cv : Name → (Nat → Nat) → (model V hV hVV).Val} {lv : Nat → Nat}
    {ρ : Nat → (model V hV hVV).Val} {W : (model V hV hVV).Val}
    (h : (model V hV hVV).interp E S U k1 cv lv [] (.pi (.sort .zero) (.bvar 0)) ρ = some W) :
    (model V hV hVV).El W = ∅ :=
  El_interp_false_of V ⊤ _ _ h

end SSet

/-- Theorem `thm:mltt-declarative-consistency` in the set-theoretic model, relative to a chain of
Grothendieck universes: no closed term of the declarative system in the empty environment has the
type `Π P:Prop. P`. -/
theorem HasType.consistency_nil
    (hV : ∃ V : Nat → ZFSet.{u}, (∀ n, IsGrothendieck (V n)) ∧ ∀ n, V n ∈ V (n + 1))
    (U : Nat) (a : Term) : ¬ HasType [] (Env.rules []) U [] a (.pi (.sort .zero) (.bvar 0)) := by
  obtain ⟨V, hV, hVV⟩ := hV
  refine HasType.consistency_of_kernel .empty (fun c n A hc ↦ ?_) (fun c n A body hc ↦ ?_)
    (fun d hd ↦ ?_) (SSet.envModelNil V hV hVV U true) (fun _ ↦ 0) (fun _ ↦ (∅ : ZFSet.{u}))
    fun _ hW ↦ SSet.El_interp_false V hV hVV hW
  · simp [Env.type?, Env.find?] at hc
  · simp [Env.find?] at hc
  · simp [Env.InForce, Env.find?] at hd

/-- Theorems `thm:mltt-k0-consistency` and `thm:mltt-k1-consistency` in the empty environment
with bounded universes, relative to the universes of the levels below a bound `B`: no closed term
checks in K₀ or K₁ against `Π P:Prop. P` by a derivation whose universes lie below `B`. -/
theorem ChkB.consistency_nil (V : Nat → ZFSet.{u}) (B : ℕ∞)
    (hV : ∀ n, ((n + 1 : ℕ) : ℕ∞) < B → IsGrothendieck (V n))
    (hVV : ∀ n, ((n + 2 : ℕ) : ℕ∞) < B → V n ∈ V (n + 1)) (U : Nat) (k1 : Bool)
    (lv : Nat → Nat) (a : Term) :
    ¬ ChkB [] (Env.rules []) U k1 lv B [] a (.pi (.sort .zero) (.bvar 0)) := by
  have hK : ∀ k : Bool, Env.KTyped [] (Env.rules []) k := fun _ c n A hc ↦ by
    simp [Env.type?, Env.find?] at hc
  exact SEnvModel.consistencyB .empty (Env.AnnotatedBy.refl .empty (hK true)) (hK k1)
    (fun c n A body hc ↦ by simp [Env.find?] at hc) (fun d hd ↦ by
      simp [Env.InForce, Env.find?] at hd) (SSet.envModelNilOf V B hV hVV U k1) lv le_rfl
    (fun _ ↦ (∅ : ZFSet.{u})) fun _ hW ↦ SSet.El_interp_false_of V B hV hVV hW
