module

public import EigeniusTheory.TypeTheory.AnnotatedReduction
public import EigeniusTheory.TypeTheory.KUnique

/-!
# Sort agreement in K₀ and K₁

Chapter 2, Section 2.9.3 (`lem:mltt-k0-sorts`, and `lem:mltt-k1-sorts` for K₁).

Two typed terms of K₀, or of K₁, whose erasures are equal up to level equivalence agree on which
of their types are propositions: the universes reached by observing them along one path of
applications and projections are zero at the same level valuations. An observation (`ObsSort`)
follows a path through the type of a term: an application to an argument checked against a type
below the domain of a `Π`-type, a first projection, or a second projection at the first
projection of the term, and ends at a type joinable with a universe. The statement is proved for
the terms under simultaneous substitutions of joinable arguments, by induction on a derivation of
the first term (`Bidir.sortsMotive`), with the second term's annotations peeled off
(`ObsSort.peel`): an annotation changes the type of its term only along subsumption, which an
observation follows to the type below (`Bidir.obsSubMotive`), and every other former reads its
type off its subterms, so that the agreement passes from the subterms to the term. Cumulativity
does not change whether a universe is `Prop`. No observation reaches a universe from a join, a
singleton, or a graph type (`ObsSort.not_mkApp`), so the subsumptions of Chapter 5 into and out of
them hold vacuously. At a `Π`-case of K₁ the argument keeps its place,
since the domains are joinable, and the rest of the path follows the codomain premise
instantiated by the argument annotated by the domain of the right side, by induction on the
length of the path. The substitution is what the abstraction needs: an observation of
`λ x:A. b` at an argument is an observation of `b` with the argument, annotated by the type it
checks against and then by the domain, for `x`.

For types (`Chk.sort_zeq`, `Inf.sort_zeq`) this says that two types with the erasure of one
another are both propositions or both not. For joinable types (`Inf.sort_zeq_of_defEq`), the
erasures reduce to terms equal up to level equivalence; for rules compatible with erasure, as
the rules of every environment are (`Env.rules_eraseCompat`), the reductions are sequences of
erased steps (`RuleSet.RedStar.ered`), which lift to annotated reductions of the types
(`Inf.lift_ered`, for an annotated reduction whose steps preserve inference and to which erased
steps lift), and these keep the universes. Over an environment annotating a well-formed one,
with its declarations typed as the kernel checks them, the hypotheses hold, by annotated
reduction (`Inf.sort_zeq_of_defEq_env`).
-/

@[expose] public section

namespace Eigenius

open Term

/-! ### Levels that are zero together -/

namespace Level

/-- Two levels are zero at the same valuations. -/
def ZEq (a b : Level) : Prop :=
  ∀ ρ : Nat → Nat, a.eval ρ = 0 ↔ b.eval ρ = 0

theorem ZEq.refl (a : Level) : a.ZEq a := fun _ ↦ Iff.rfl

theorem ZEq.symm {a b : Level} (h : a.ZEq b) : b.ZEq a := fun ρ ↦ (h ρ).symm

theorem ZEq.trans {a b c : Level} (h₁ : a.ZEq b) (h₂ : b.ZEq c) : a.ZEq c :=
  fun ρ ↦ (h₁ ρ).trans (h₂ ρ)

theorem ZEq.of_equiv {a b : Level} (h : a ≈ b) : a.ZEq b := fun ρ ↦ by
  rw [Level.equiv_def.mp h ρ]

theorem ZEq.of_cumLe {a b : Level} (h : a.CumLe b) : a.ZEq b :=
  fun ρ ↦ ⟨(h ρ).2, fun h₀ ↦ Nat.le_zero.mp (h₀ ▸ (h ρ).1)⟩

theorem ZEq.imax {a b a' b' : Level} (h : b.ZEq b') : (imax a b).ZEq (imax a' b') := by
  intro ρ
  simp only [eval, natImax]
  have := h ρ
  by_cases hb : b.eval ρ = 0 <;> by_cases hb' : b'.eval ρ = 0 <;> simp_all

theorem ZEq.max {a b a' b' : Level} (h₁ : a.ZEq a') (h₂ : b.ZEq b') :
    (max a b).ZEq (max a' b') := by
  intro ρ
  simp only [eval, Nat.max_def]
  have := h₁ ρ
  have := h₂ ρ
  split <;> split <;> omega

theorem ZEq.succ (a b : Level) : (succ a).ZEq (succ b) := by
  intro ρ
  simp [eval]

end Level

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-! ### Observations -/

/-- A step of an observation path: an application to an argument, a first or second projection of a
`Σ`-type, or a labeled projection of a record type. -/
inductive ObsStep where
  | app (c : Term)
  | fst
  | snd
  | proj (l : Name)

/-- Two steps are parallel when they are of one kind and their arguments/labels match. -/
def ObsStep.Par (S : RuleSet) : ObsStep → ObsStep → Prop
  | .app c, .app c' => S.DefEq c c'
  | .fst, .fst => True
  | .snd, .snd => True
  | .proj l, .proj l' => l = l'
  | _, _ => False

/-- A type `X` is an observable sort at level `k` if it is joinable with `Sort k`, or (in `K₁`)
joinable with a declared `Class` universe (which behaves as a sub-universe of `Sort 1`). -/
def ObsTypeSort (E : Env) (S : RuleSet) (k1 : Bool) (X : Term) (k : Level) : Prop :=
  S.DefEq X (sort k) ∨
    (k1 = true ∧ ∃ cls, S.DefEq X (const cls []) ∧ E.KGCls S cls ∧ k = .succ .zero)

theorem Env.TypeSort.toObs {X : Term} {k : Level} (h : E.TypeSort S U k1 X k) :
    ObsTypeSort E S k1 X k := by
  rcases h with ⟨hX, _⟩ | ⟨hk, rfl, cls, hc, hX⟩
  · exact Or.inl hX
  · exact Or.inr ⟨hk, cls, hX, hc, rfl⟩

theorem Env.TypeSort.subSort {Γ : Ctx} {X Y : Term} {ℓ : Level} (hS : S.Stable)
    (hL : S.LevelCompat) (h : E.TypeSort S U k1 Y ℓ) (hXY : S.DefEq X Y) :
    SubK E S U k1 Γ X (Term.sort ℓ) := by
  rcases h with ⟨hY, _⟩ | ⟨hk, rfl, cls, hc, hY⟩
  · exact .subConv (hXY.trans hS hL hY)
  · exact .subClassSet hk (hXY.trans hS hL hY) (RuleSet.DefEq.refl _) hc (Level.CumLe.refl _)
      trivial

theorem ObsTypeSort.congr (hS : S.Stable) (hL : S.LevelCompat) {X X' : Term} {k : Level}
    (h : ObsTypeSort E S k1 X k) (hX : S.DefEq X X') : ObsTypeSort E S k1 X' k := by
  rcases h with h₀ | ⟨hk, cls, h₀, hc, rfl⟩
  · exact Or.inl (hX.symm.trans hS hL h₀)
  · exact Or.inr ⟨hk, cls, hX.symm.trans hS hL h₀, hc, rfl⟩

theorem ObsTypeSort.zeq (hS : S.Stable) (hL : S.LevelCompat) {X X' : Term} {k k' : Level}
    (h : ObsTypeSort E S k1 X k) (h' : ObsTypeSort E S k1 X' k') (hX : S.DefEq X X') :
    k.ZEq k' := by
  rcases h with h₀ | ⟨_, cls, h₀, hc, rfl⟩ <;> rcases h' with h₀' | ⟨_, cls', h₀', hc', rfl⟩
  · exact .of_equiv (RuleSet.DefEq.sort_inj ((h₀.symm.trans hS hL hX).trans hS hL h₀'))
  · exact absurd (RuleSet.DefEq.head_eq ((h₀.symm.trans hS hL hX).trans hS hL h₀') rfl rfl nofun
      (fun _ e ↦ by cases e; exact hc'.arity)) nofun
  · exact absurd (RuleSet.DefEq.head_eq ((h₀.symm.trans hS hL hX).trans hS hL h₀') rfl rfl
      (fun _ e ↦ by cases e; exact hc.arity) nofun) nofun
  · exact .refl _

/-- `ObsSort E S U k1 Γ u X P k`: observing the term `u` at the type `X` along the path `P`, in
the context `Γ`, reaches a type joinable with `Sort k` (or `Class` at `Sort 1`). -/
inductive ObsSort (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) :
    Ctx → Term → Term → List ObsStep → Level → Prop
  | nil {Γ : Ctx} {u X : Term} {k : Level} :
      ObsTypeSort E S k1 X k → ObsSort E S U k1 Γ u X [] k
  | app {Γ : Ctx} {u X A B A' c : Term} {P : List ObsStep} {k : Level} :
      S.DefEq X (pi A B) → Chk E S U k1 Γ c A' → SubK E S U k1 Γ A' A →
      ObsSort E S U k1 Γ (app u c) (B.inst c) P k → ObsSort E S U k1 Γ u X (.app c :: P) k
  | fst {Γ : Ctx} {u X A B : Term} {P : List ObsStep} {k : Level} :
      S.DefEq X (sigma A B) → ObsSort E S U k1 Γ (fst u) A P k →
      ObsSort E S U k1 Γ u X (.fst :: P) k
  | snd {Γ : Ctx} {u X A B : Term} {P : List ObsStep} {k : Level} :
      S.DefEq X (sigma A B) → ObsSort E S U k1 Γ (snd u) (B.inst (fst u)) P k →
      ObsSort E S U k1 Γ u X (.snd :: P) k
  | proj {Γ : Ctx} {u X R A : Term} {l : Name} {w : Level} {P : List ObsStep} {k : Level} :
      S.DefEq X R → R.IsRecTy w → recFieldType? u l R = some A →
      ObsSort E S U k1 Γ (proj u l) A P k → ObsSort E S U k1 Γ u X (.proj l :: P) k
  | sing {Γ : Ctx} {u X T b : Term} {s : Name} {l : Level} {P : List ObsStep} {k : Level} :
      S.DefEq X (mkSing s l T b) → E.KGSing S s →
      ObsSort E S U k1 Γ u T P k → ObsSort E S U k1 Γ u X P k
  | join {Γ : Ctx} {u X T₁ T₂ : Term} {j : Name} {l : Level} {P : List ObsStep} {k₁ k₂ : Level} :
      S.DefEq X (mkJoin j l T₁ T₂) → E.KGJoin S j →
      ObsSort E S U k1 Γ u T₁ P k₁ → ObsSort E S U k1 Γ u T₂ P k₂ → k₁.ZEq k₂ →
      ObsSort E S U k1 Γ u X P k₁

/-! ### Separation of formers -/

namespace RuleSet.DefEq

variable {S : RuleSet}

/-- Joinable terms headed by formers other than constants have one head. -/
theorem former_eq {a b : Term} {hd hd' : Head} (h : S.DefEq a b) (ha : head? a = some hd)
    (hb : head? b = some hd') (hc : ∀ c, hd ≠ .const c) (hc' : ∀ c, hd' ≠ .const c) :
    hd = hd' :=
  head_eq h ha hb (fun c e ↦ (hc c e).elim) (fun c e ↦ (hc' c e).elim)

theorem sort_pi {l : Level} {A B : Term} (h : S.DefEq (Term.sort l) (Term.pi A B)) : False := by
  have := former_eq h rfl rfl (by intro c e; cases e) (by intro c e; cases e)
  cases this

theorem sort_sigma {l : Level} {A B : Term} (h : S.DefEq (Term.sort l) (Term.sigma A B)) :
    False := by
  have := former_eq h rfl rfl (by intro c e; cases e) (by intro c e; cases e)
  cases this

theorem pi_sigma {A B A' B' : Term} (h : S.DefEq (Term.pi A B) (Term.sigma A' B')) : False := by
  have := former_eq h rfl rfl (by intro c e; cases e) (by intro c e; cases e)
  cases this

theorem ident_sort {A a b : Term} {l : Level} (h : S.DefEq (Term.ident A a b) (Term.sort l)) :
    False := by
  have := former_eq h rfl rfl (by intro c e; cases e) (by intro c e; cases e)
  cases this

theorem ident_pi {A a b A' B' : Term} (h : S.DefEq (Term.ident A a b) (Term.pi A' B')) :
    False := by
  have := former_eq h rfl rfl (by intro c e; cases e) (by intro c e; cases e)
  cases this

theorem ident_sigma {A a b A' B' : Term} (h : S.DefEq (Term.ident A a b) (Term.sigma A' B')) :
    False := by
  have := former_eq h rfl rfl (by intro c e; cases e) (by intro c e; cases e)
  cases this

end RuleSet.DefEq

private theorem ObsTypeSort.ne_former (hS : S.Stable) (hL : S.LevelCompat) {X Y : Term} {k : Level}
    {hd : Head} (h : ObsTypeSort E S k1 X k) (hY : head? Y = some hd) (hs : hd ≠ .sort)
    (hno : ∀ c, hd = .const c → S.arity c = none)
    (hcls : ∀ c, hd = .const c → ∀ cls, E.KGCls S cls → c ≠ cls) : ¬ S.DefEq X Y := by
  intro hXY
  rcases h with h₀ | ⟨_, cls, h₀, hc, _⟩
  · exact hs (RuleSet.DefEq.head_eq (h₀.symm.trans hS hL hXY) rfl hY nofun hno).symm
  · have he := RuleSet.DefEq.head_eq (h₀.symm.trans hS hL hXY) rfl hY
      (fun _ e ↦ by cases e; exact hc.arity) hno
    exact hcls cls he.symm cls hc rfl

private theorem ObsTypeSort.ne_mkSing (hS : S.Stable) (hL : S.LevelCompat) {X T b : Term}
    {s : Name} {l k : Level} (h : ObsTypeSort E S k1 X k) (hs : E.KGSing S s) :
    ¬ S.DefEq X (mkSing s l T b) := by
  intro hXY
  rcases h with h₀ | ⟨_, cls, h₀, hc, _⟩
  · exact absurd (hXY.symm.trans hS hL h₀) (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  · exact RuleSet.DefEq.mkApp_two_ne_const hs.arity hc.arity (hXY.symm.trans hS hL h₀)

private theorem ObsTypeSort.ne_mkJoin (hS : S.Stable) (hL : S.LevelCompat) {X T₁ T₂ : Term}
    {j : Name} {l k : Level} (h : ObsTypeSort E S k1 X k) (hj : E.KGJoin S j) :
    ¬ S.DefEq X (mkJoin j l T₁ T₂) := by
  intro hXY
  rcases h with h₀ | ⟨_, cls, h₀, hc, _⟩
  · exact absurd (hXY.symm.trans hS hL h₀) (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  · exact RuleSet.DefEq.mkApp_two_ne_const hj.arity hc.arity (hXY.symm.trans hS hL h₀)

private theorem ObsTypeSort.ne_isRecTy (hS : S.Stable) (hL : S.LevelCompat) {X R : Term}
    {w k : Level} (h : ObsTypeSort E S k1 X k) (hR : R.IsRecTy w) : ¬ S.DefEq X R := by
  intro hXR
  rcases h with h₀ | ⟨_, cls, h₀, hc, _⟩
  · exact RuleSet.DefEq.isRecTy_ne_former (hd := .sort) hR rfl nofun (fun _ ↦ nofun) nofun
      (hXR.symm.trans hS hL h₀)
  · exact RuleSet.DefEq.isRecTy_ne_former (hd := .const cls) hR rfl nofun (fun _ ↦ nofun)
      (fun _ e ↦ by cases e; exact hc.arity) (hXR.symm.trans hS hL h₀)

namespace ObsSort

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

/-- Observations of joinable terms at joinable types along parallel paths reach universes that
are zero together. -/
theorem zeq {Γ Γ' : Ctx} {u u' X X' : Term} {P P' : List ObsStep} {k k' : Level}
    (h : ObsSort E S U k1 Γ u X P k) (h' : ObsSort E S U k1 Γ' u' X' P' k')
    (hu : S.DefEq u u') (hX : S.DefEq X X') (hP : List.Forall₂ (ObsStep.Par S) P P') :
    k.ZEq k' := by
  induction h generalizing Γ' u' X' P' k' with
  | nil hX₀ =>
    cases hP
    cases h' with
    | nil hX₀' => exact hX₀.zeq hS hL hX₀' hX
    | sing hX₀' hs' _ => exact absurd (hX.trans hS hL hX₀') (hX₀.ne_mkSing hS hL hs')
    | join hX₀' hj' _ _ _ => exact absurd (hX.trans hS hL hX₀') (hX₀.ne_mkJoin hS hL hj')
  | app hX₀ _ _ _ ih =>
    cases hP with
    | cons hpar hP =>
      cases h' with
      | app hX₀' _ _ hrest' =>
        have hpi := (hX₀.symm.trans hS hL hX).trans hS hL hX₀'
        obtain ⟨_, hB⟩ := RuleSet.DefEq.pi_inj hpi
        exact ih hrest' (RuleSet.DefEq.app hu hpar) (RuleSet.DefEq.inst hB hpar 0) hP
      | fst => exact (hpar : False).elim
      | snd => exact (hpar : False).elim
      | proj => exact (hpar : False).elim
      | sing hX₀' hs' _ =>
        exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
          (RuleSet.DefEq.mkSing_ne_former hs'.arity rfl nofun nofun)
      | join hX₀' hj' _ _ _ =>
        exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
          (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
  | fst hX₀ _ ih =>
    cases hP with
    | cons hpar hP =>
      cases h' with
      | fst hX₀' hrest' =>
        have hsig := (hX₀.symm.trans hS hL hX).trans hS hL hX₀'
        obtain ⟨hA, _⟩ := RuleSet.DefEq.sigma_inj hsig
        exact ih hrest' (RuleSet.DefEq.fst hu) hA hP
      | app => exact (hpar : False).elim
      | snd => exact (hpar : False).elim
      | proj => exact (hpar : False).elim
      | sing hX₀' hs' _ =>
        exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
          (RuleSet.DefEq.mkSing_ne_former hs'.arity rfl nofun nofun)
      | join hX₀' hj' _ _ _ =>
        exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
          (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
  | snd hX₀ _ ih =>
    cases hP with
    | cons hpar hP =>
      cases h' with
      | snd hX₀' hrest' =>
        have hsig := (hX₀.symm.trans hS hL hX).trans hS hL hX₀'
        obtain ⟨_, hB⟩ := RuleSet.DefEq.sigma_inj hsig
        exact ih hrest' (RuleSet.DefEq.snd hu)
          (RuleSet.DefEq.inst hB (RuleSet.DefEq.fst hu) 0) hP
      | app => exact (hpar : False).elim
      | fst => exact (hpar : False).elim
      | proj => exact (hpar : False).elim
      | sing hX₀' hs' _ =>
        exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
          (RuleSet.DefEq.mkSing_ne_former hs'.arity rfl nofun nofun)
      | join hX₀' hj' _ _ _ =>
        exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
          (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
  | proj hX₀ hR hf _ ih =>
    cases hP with
    | cons hpar hP =>
      cases h' with
      | proj hX₀' hR' hf' hrest' =>
        have hleq : _ = _ := hpar
        subst hleq
        have hRR' := (hX₀.symm.trans hS hL hX).trans hS hL hX₀'
        have hAA' := RuleSet.DefEq.recFieldType? hu hR hR' hRR' hf hf'
        exact ih hrest' (RuleSet.DefEq.proj _ hu) hAA' hP
      | app => exact (hpar : False).elim
      | fst => exact (hpar : False).elim
      | snd => exact (hpar : False).elim
      | sing hX₀' hs' _ =>
        exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
          (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun (fun _ ↦ nofun)
            (fun _ e ↦ by cases e; exact hs'.arity))
      | join hX₀' hj' _ _ _ =>
        exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
          (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun (fun _ ↦ nofun)
            (fun _ e ↦ by cases e; exact hj'.arity))
  | sing hX₀ hs _ ih =>
    cases h' with
    | nil hX₀' => exact absurd (hX.symm.trans hS hL hX₀) (hX₀'.ne_mkSing hS hL hs)
    | app hX₀' _ _ _ =>
      exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
        (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
    | fst hX₀' _ =>
      exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
        (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
    | snd hX₀' _ =>
      exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
        (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
    | proj hX₀' hR' _ _ =>
      exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
        (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR' rfl nofun (fun _ ↦ nofun)
          (fun _ e ↦ by cases e; exact hs.arity))
    | sing hX₀' hs' hT' =>
      obtain ⟨hTT', _⟩ :=
        RuleSet.DefEq.mkSing_inj hs.arity hs'.arity ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
      exact ih hT' hu hTT' hP
    | join hX₀' hj' _ _ _ =>
      have hheq := RuleSet.DefEq.head_eq ((hX₀.symm.trans hS hL hX).trans hS hL hX₀') rfl rfl
        (fun _ e ↦ by cases e; exact hs.arity) (fun _ e ↦ by cases e; exact hj'.arity)
      exact absurd (Head.const.inj hheq).symm (hj'.ne_sing hs)
  | join hX₀ hj _ _ _ ih₁ _ =>
    cases h' with
    | nil hX₀' => exact absurd (hX.symm.trans hS hL hX₀) (hX₀'.ne_mkJoin hS hL hj)
    | app hX₀' _ _ _ =>
      exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
        (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
    | fst hX₀' _ =>
      exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
        (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
    | snd hX₀' _ =>
      exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
        (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
    | proj hX₀' hR' _ _ =>
      exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
        (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR' rfl nofun (fun _ ↦ nofun)
          (fun _ e ↦ by cases e; exact hj.arity))
    | sing hX₀' hs' _ =>
      have hheq := RuleSet.DefEq.head_eq ((hX₀.symm.trans hS hL hX).trans hS hL hX₀') rfl rfl
        (fun _ e ↦ by cases e; exact hj.arity) (fun _ e ↦ by cases e; exact hs'.arity)
      exact absurd (Head.const.inj hheq) (hj.ne_sing hs')
    | join hX₀' hj' hT₁' _ _ =>
      obtain ⟨hT₁, _⟩ :=
        RuleSet.DefEq.mkJoin_inj hj.arity hj'.arity ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
      exact ih₁ hT₁' hu hT₁ hP

/-- An observation passes to a joinable term at a joinable type along the same path. -/
theorem congr {Γ : Ctx} {u u' X X' : Term} {P : List ObsStep} {k : Level}
    (h : ObsSort E S U k1 Γ u X P k) (hu : S.DefEq u u') (hX : S.DefEq X X') :
    ObsSort E S U k1 Γ u' X' P k := by
  induction h generalizing u' X' with
  | nil hX₀ => exact .nil (hX₀.congr hS hL hX)
  | app hX₀ hc hcA _ ih =>
    exact .app (hX.symm.trans hS hL hX₀) hc hcA
      (ih (RuleSet.DefEq.app hu (RuleSet.DefEq.refl _)) (RuleSet.DefEq.refl _))
  | fst hX₀ _ ih =>
    exact .fst (hX.symm.trans hS hL hX₀) (ih (RuleSet.DefEq.fst hu) (RuleSet.DefEq.refl _))
  | snd hX₀ _ ih =>
    exact .snd (hX.symm.trans hS hL hX₀)
      (ih (RuleSet.DefEq.snd hu)
        (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.fst hu) 0))
  | proj hX₀ hR hf _ ih =>
    rename_i u₀ X₀ R₀ A₀ l w P₀ k₀ _
    have hlab : l ∈ R₀.recLabels := (Term.recFieldType?_isSome_iff u₀ l R₀).1 (by rw [hf]; rfl)
    obtain ⟨A', hf'⟩ := Option.isSome_iff_exists.1 ((Term.recFieldType?_isSome_iff u' l R₀).2 hlab)
    have hAA' := RuleSet.DefEq.recFieldType? hu hR hR (RuleSet.DefEq.refl R₀) hf hf'
    exact .proj (hX.symm.trans hS hL hX₀) hR hf' (ih (RuleSet.DefEq.proj l hu) hAA')
  | sing hX₀ hs _ ih =>
    exact .sing (hX.symm.trans hS hL hX₀) hs (ih hu (RuleSet.DefEq.refl _))
  | join hX₀ hj _ _ h12 ih₁ ih₂ =>
    exact .join (hX.symm.trans hS hL hX₀) hj (ih₁ hu (RuleSet.DefEq.refl _))
      (ih₂ hu (RuleSet.DefEq.refl _)) h12

/-- Inverting an observation at a singleton type. -/
theorem sing_inv {Γ : Ctx} {u X T b : Term} {s : Name} {l : Level} {P : List ObsStep} {k : Level}
    (h : ObsSort E S U k1 Γ u X P k) (hX : S.DefEq X (mkSing s l T b)) (hs : E.KGSing S s) :
    ObsSort E S U k1 Γ u T P k := by
  cases h with
  | nil hX₀ => exact absurd hX (hX₀.ne_mkSing hS hL hs)
  | app hX₀ _ _ _ =>
    exact absurd (hX.symm.trans hS hL hX₀) (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | fst hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀) (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | snd hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀) (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | proj hX₀ hR _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const s) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hs.arity))
  | sing hX₀ hs' hT =>
    obtain ⟨hTT', _⟩ := RuleSet.DefEq.mkSing_inj hs.arity hs'.arity (hX.symm.trans hS hL hX₀)
    exact hT.congr hS hL (RuleSet.DefEq.refl _) hTT'.symm
  | join hX₀ hj _ _ _ =>
    have hheq := RuleSet.DefEq.head_eq (hX.symm.trans hS hL hX₀) rfl rfl
      (fun _ e ↦ by cases e; exact hs.arity) (fun _ e ↦ by cases e; exact hj.arity)
    exact absurd (Head.const.inj hheq).symm (hj.ne_sing hs)

/-- Inverting an observation at a join type. -/
theorem join_inv {Γ : Ctx} {u X T₁ T₂ : Term} {j : Name} {l : Level} {P : List ObsStep} {k : Level}
    (h : ObsSort E S U k1 Γ u X P k) (hX : S.DefEq X (mkJoin j l T₁ T₂)) (hj : E.KGJoin S j) :
    ∃ k₂, ObsSort E S U k1 Γ u T₁ P k ∧ ObsSort E S U k1 Γ u T₂ P k₂ ∧ k.ZEq k₂ := by
  cases h with
  | nil hX₀ => exact absurd hX (hX₀.ne_mkJoin hS hL hj)
  | app hX₀ _ _ _ =>
    exact absurd (hX.symm.trans hS hL hX₀) (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | fst hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀) (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | snd hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀) (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | proj hX₀ hR _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const j) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hj.arity))
  | sing hX₀ hs _ =>
    have hheq := RuleSet.DefEq.head_eq (hX.symm.trans hS hL hX₀) rfl rfl
      (fun _ e ↦ by cases e; exact hj.arity) (fun _ e ↦ by cases e; exact hs.arity)
    exact absurd (Head.const.inj hheq) (hj.ne_sing hs)
  | join hX₀ hj' hT₁ hT₂ h12 =>
    obtain ⟨h1, h2⟩ := RuleSet.DefEq.mkJoin_inj hj.arity hj'.arity (hX.symm.trans hS hL hX₀)
    exact ⟨_, hT₁.congr hS hL (RuleSet.DefEq.refl _) h1.symm,
      hT₂.congr hS hL (RuleSet.DefEq.refl _) h2.symm, h12⟩

/-- No observation reaches a universe from a non-class constant without rules (`Entity`, a class
name, or a refinement constructor). -/
theorem not_const_nonCls {Γ : Ctx} {u X : Term} {P : List ObsStep} {k : Level}
    {c : Name} {ls : List Level} {as : List Term}
    (h : ObsSort E S U k1 Γ u X P k) (hX : S.DefEq X (Term.mkApp (Term.const c ls) as))
    (hc : S.arity c = none) (hnotCls : ∀ cls, E.KGCls S cls → c ≠ cls)
    (hnotSing : ¬ E.KGSing S c) (hnotJoin : ¬ E.KGJoin S c) : False := by
  cases h with
  | nil hX₀ =>
    exact hX₀.ne_former hS hL (head?_mkApp_const c ls as) nofun
      (fun _ e ↦ by cases e; exact hc) (fun _ e ↦ by cases e; exact hnotCls) hX
  | app hX₀ _ _ _ =>
    exact absurd (hX.symm.trans hS hL hX₀) (RuleSet.DefEq.mkApp_const_ne_former hc rfl nofun nofun)
  | fst hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀) (RuleSet.DefEq.mkApp_const_ne_former hc rfl nofun nofun)
  | snd hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀) (RuleSet.DefEq.mkApp_const_ne_former hc rfl nofun nofun)
  | proj hX₀ hR _ _ =>
    exact RuleSet.DefEq.isRecTy_ne_former (hd := .const c) hR (head?_mkApp_const c ls as) nofun
      (fun _ ↦ nofun) (fun _ e ↦ by cases e; exact hc) (hX₀.symm.trans hS hL hX)
  | sing hX₀ hs _ =>
    have hheq := RuleSet.DefEq.head_eq (hX.symm.trans hS hL hX₀) (head?_mkApp_const c ls as) rfl
      (fun _ e ↦ by cases e; exact hc) (fun _ e ↦ by cases e; exact hs.arity)
    exact hnotSing (Head.const.inj hheq ▸ hs)
  | join hX₀ hj _ _ _ =>
    have hheq := RuleSet.DefEq.head_eq (hX.symm.trans hS hL hX₀) (head?_mkApp_const c ls as) rfl
      (fun _ e ↦ by cases e; exact hc) (fun _ e ↦ by cases e; exact hj.arity)
    exact hnotJoin (Head.const.inj hheq ▸ hj)

theorem not_const_nil_nonCls {Γ : Ctx} {u X : Term} {P : List ObsStep} {k : Level}
    {c : Name} {ls : List Level}
    (h : ObsSort E S U k1 Γ u X P k) (hX : S.DefEq X (Term.const c ls))
    (hc : S.arity c = none) (hnotCls : ∀ cls, E.KGCls S cls → c ≠ cls) : False := by
  cases h with
  | nil hX₀ =>
    exact absurd hX (hX₀.ne_former hS hL rfl nofun (fun _ e ↦ by cases e; exact hc)
      (fun _ e ↦ by cases e; exact hnotCls))
  | app hX₀ _ _ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkApp_const_ne_former (as := []) hc rfl nofun nofun)
  | fst hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkApp_const_ne_former (as := []) hc rfl nofun nofun)
  | snd hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkApp_const_ne_former (as := []) hc rfl nofun nofun)
  | proj hX₀ hR _ _ =>
    exact RuleSet.DefEq.isRecTy_ne_former (hd := .const c) hR rfl nofun
      (fun _ ↦ nofun) (fun _ e ↦ by cases e; exact hc) (hX₀.symm.trans hS hL hX)
  | sing hX₀ hs _ =>
    exact RuleSet.DefEq.mkApp_two_ne_const hs.arity hc (hX₀.symm.trans hS hL hX)
  | join hX₀ hj _ _ _ =>
    exact RuleSet.DefEq.mkApp_two_ne_const hj.arity hc (hX₀.symm.trans hS hL hX)

end ObsSort

/-! ### Untyped subsumption for pushing observations -/

/-- Untyped subsumption `SubU`: drops the typing context and typing premises from `SubK`, so that
record and `Π` subsumptions can be instantiated with arbitrary (possibly untypable) projections
when pushing an observation across a join or record subsumption. -/
inductive SubU (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : Term → Term → Prop
  | conv {A B : Term} : S.DefEq A B → SubU E S U k1 A B
  | cum {A B : Term} {l₁ l₂ : Level} :
      S.DefEq A (sort l₁) → S.DefEq B (sort l₂) → l₁.CumLe l₂ → l₁.WF U → l₂.WF U →
      SubU E S U k1 A B
  | pi {A B A₁ B₁ A₂ B₂ : Term} :
      k1 = true → S.DefEq A (pi A₁ B₁) → S.DefEq B (pi A₂ B₂) →
      S.DefEq A₁ A₂ → SubU E S U k1 B₁ B₂ → SubU E S U k1 A B
  | subRec {A B : Term} {w w' : Level} {fs fs' : List (Name × Term)} :
      k1 = true → S.DefEq A (mkRecTy w fs) → S.DefEq B (mkRecTy w' fs') →
      (fs.map Prod.fst).Nodup → (fs'.map Prod.fst).Nodup →
      (∀ (j : Nat) (l : Name) (A' : Term), fs'[j]? = some (l, A') → l ∈ fs.map Prod.fst) →
      (∀ (j : Nat) (l : Name) (A' : Term) (i : Nat) (A : Term),
        fs'[j]? = some (l, A') → fs[i]? = some (l, A) →
        SubU E S U k1 (A.liftN (fs.length - i))
          (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j))) →
      SubU E S U k1 A B
  | classSet {A B : Term} {cls : Name} {ℓ : Level} :
      k1 = true → S.DefEq A (const cls []) → S.DefEq B (sort ℓ) →
      E.KGCls S cls → (Level.succ .zero).CumLe ℓ → ℓ.WF U → SubU E S U k1 A B
  | classEnt {A B : Term} {C e : Name} :
      k1 = true → S.DefEq A (const C []) → S.DefEq B (const e []) → E.KGClass S C e →
      SubU E S U k1 A B
  | classSub {A B : Term} {C D : Name} :
      k1 = true → S.DefEq A (const C []) → S.DefEq B (const D []) → E.KGAnc S C D →
      SubU E S U k1 A B
  | classVar {A B X : Term} {cls e : Name} :
      k1 = true → E.KGClassEnt S cls e → SubU E S U k1 A X → S.DefEq B (const e []) →
      SubU E S U k1 A B
  | ref {A B R R' : Term} {r : Name} {l l' : Level} {cs cs' : List Name} :
      k1 = true → E.KGRef S r → S.DefEq A (mkRefs r l R cs) → S.DefEq B (mkRefs r l' R' cs') →
      cs ≠ [] → cs' ≠ [] → SubU E S U k1 A B
  | joinI {A B T T₁ T₂ : Term} {j : Name} {l : Level} :
      k1 = true → S.DefEq B (mkJoin j l T₁ T₂) → E.KGJoin S j →
      (T = T₁ ∨ T = T₂) → SubU E S U k1 A T → SubU E S U k1 A B
  | joinL {A B T₁ T₂ : Term} {j : Name} {l : Level} :
      k1 = true → S.DefEq A (mkJoin j l T₁ T₂) → E.KGJoin S j →
      SubU E S U k1 T₁ B → SubU E S U k1 T₂ B → SubU E S U k1 A B
  | sing {A B T b : Term} {s : Name} {l : Level} :
      k1 = true → S.DefEq A (mkSing s l T b) → E.KGSing S s →
      SubU E S U k1 T B → SubU E S U k1 A B

/-- `SubU` is closed under untyped substitution. -/
theorem SubU.inst {A B : Term} (h : SubU E S U k1 A B) :
    ∀ (e : Term) (k : Nat), SubU E S U k1 (A.inst e k) (B.inst e k) := by
  induction h with
  | conv hAB => intro e k; exact .conv (RuleSet.DefEq.inst hAB (RuleSet.DefEq.refl e) k)
  | cum hA hB hle h1 h2 =>
    intro e k
    exact .cum (RuleSet.DefEq.inst hA (RuleSet.DefEq.refl e) k)
      (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl e) k) hle h1 h2
  | pi hk hA hB hdom _ ih =>
    intro e k
    exact .pi hk (RuleSet.DefEq.inst hA (RuleSet.DefEq.refl e) k)
      (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl e) k)
      (RuleSet.DefEq.inst hdom (RuleSet.DefEq.refl e) k) (ih e (k + 1))
  | @subRec A B w w' fs fs' hk hA hB hnd hnd' hsub _ ih =>
    intro e k
    have hA' : S.DefEq (A.inst e k) (mkRecTy w (instRec e fs k)) := by
      rw [← Term.inst_mkRecTy]; exact RuleSet.DefEq.inst hA (RuleSet.DefEq.refl e) k
    have hB' : S.DefEq (B.inst e k) (mkRecTy w' (instRec e fs' k)) := by
      rw [← Term.inst_mkRecTy]; exact RuleSet.DefEq.inst hB (RuleSet.DefEq.refl e) k
    have hlab : (instRec e fs k).map Prod.fst = fs.map Prod.fst := Term.instRec_labels e fs k
    have hlab' : (instRec e fs' k).map Prod.fst = fs'.map Prod.fst := Term.instRec_labels e fs' k
    refine .subRec hk hA' hB' (hlab ▸ hnd) (hlab' ▸ hnd') (fun j l A' hj ↦ ?_)
      (fun j l A' i A₁ hj hi ↦ ?_)
    · rw [Term.instRec_getElem?, Option.map_eq_some_iff] at hj
      obtain ⟨⟨l₀, A₀⟩, hj₀, heq⟩ := hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [hlab]; exact hsub j l₀ A₀ hj₀
    · rw [Term.instRec_getElem?, Option.map_eq_some_iff] at hj hi
      obtain ⟨⟨l₂, A₂⟩, hj₀, heq₂⟩ := hj
      obtain ⟨⟨l₁, A₁'⟩, hi₀, heq₁⟩ := hi
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁
      have hlen : (instRec e fs k).length = fs.length := Term.instRec_length e fs k
      have hi_lt : i < fs.length := (List.getElem?_eq_some_iff.1 hi₀).1
      have hj_lt : j < fs'.length := (List.getElem?_eq_some_iff.1 hj₀).1
      have hsub_take : ∀ m < j, ∃ lb, (fs'.map Prod.fst)[m]? = some lb ∧ lb ∈ fs.map Prod.fst := by
        intro m hm
        have hmlt : m < fs'.length := Nat.lt_trans hm hj_lt
        exact ⟨(fs'[m]'hmlt).1, by simp [List.getElem?_eq_getElem hmlt],
          hsub m (fs'[m]'hmlt).1 (fs'[m]'hmlt).2 (List.getElem?_eq_getElem hmlt)⟩
      have hLHS : Term.liftN ((instRec e fs k).length - i) (A₁'.inst e (k + i)) 0 =
          (Term.liftN (fs.length - i) A₁' 0).inst e (k + fs.length) := by
        rw [hlen]
        have h1 := Term.liftN_instN_lo (n := fs.length - i) (e1 := A₁') (e2 := e) (j := k + i)
          (k := 0) (Nat.zero_le _)
        have hadd : fs.length - i + (k + i) = k + fs.length := by omega
        simpa only [Nat.zero_add, hadd] using h1
      have hRHS : (A₂.inst e (k + j)).rename
            (embedRen ((instRec e fs k).map Prod.fst) ((instRec e fs' k).map Prod.fst) j) =
          (A₂.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)).inst e (k + fs.length) := by
        rw [hlab, hlab']
        have := Term.inst_rename_embedRen (ls := fs.map Prod.fst) (ls' := fs'.map Prod.fst)
          (j := j) (t := A₂) (a := e) hsub_take k
        simpa only [List.length_map] using this.symm
      rw [hLHS, hRHS]
      exact ih j _ A₂ i A₁' hj₀ hi₀ e (k + fs.length)
  | classSet hk hA hB hc hcum hℓ =>
    intro e k
    exact .classSet hk (RuleSet.DefEq.inst hA (RuleSet.DefEq.refl e) k)
      (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl e) k) hc hcum hℓ
  | classEnt hk hA hB hc =>
    intro e k
    exact .classEnt hk (RuleSet.DefEq.inst hA (RuleSet.DefEq.refl e) k)
      (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl e) k) hc
  | classSub hk hA hB hc =>
    intro e k
    exact .classSub hk (RuleSet.DefEq.inst hA (RuleSet.DefEq.refl e) k)
      (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl e) k) hc
  | classVar hk hc _ hB ih =>
    intro e k
    exact .classVar hk hc (ih e k) (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl e) k)
  | ref hk hr hA hB hcs hcs' =>
    intro e k
    have hA' := RuleSet.DefEq.inst hA (RuleSet.DefEq.refl e) k
    have hB' := RuleSet.DefEq.inst hB (RuleSet.DefEq.refl e) k
    rw [Term.inst_mkRefs] at hA' hB'
    exact .ref hk hr hA' hB' hcs hcs'
  | joinI hk hB hj hside _ ih =>
    intro e k
    have hB' := RuleSet.DefEq.inst hB (RuleSet.DefEq.refl e) k
    exact .joinI hk (by simpa [Term.mkJoin, Term.inst] using hB') hj
      (by rcases hside with rfl | rfl <;> simp) (ih e k)
  | joinL hk hA hj _ _ ih₁ ih₂ =>
    intro e k
    have hA' := RuleSet.DefEq.inst hA (RuleSet.DefEq.refl e) k
    exact .joinL hk (by simpa [Term.mkJoin, Term.inst] using hA') hj (ih₁ e k) (ih₂ e k)
  | sing hk hA hs _ ih =>
    intro e k
    have hA' := RuleSet.DefEq.inst hA (RuleSet.DefEq.refl e) k
    exact .sing hk (by simpa [Term.mkSing, Term.inst] using hA') hs (ih e k)

/-- `SubU` is closed under `instList`. -/
theorem SubU.instList {A B : Term} (h : SubU E S U k1 A B) :
    ∀ es : List Term, SubU E S U k1 (A.instList es) (B.instList es)
  | [] => h
  | e :: es => (h.inst e es.length).instList es

/-- Every typed subsumption `SubK` forgets to an untyped subsumption `SubU`. -/
theorem SubK.toSubU : ∀ {j : KJudgment}, Bidir E S U k1 j →
    match j with | .sub _ A B => SubU E S U k1 A B | _ => True
  | _, .subConv hAB => .conv hAB
  | _, .subCum hA hB hle h1 h2 => .cum hA hB hle h1 h2
  | _, .subPi hk hA hB _ _ hdom hs₂ => .pi hk hA hB hdom (SubK.toSubU hs₂)
  | _, .subRec hk hA hB hR₁ hR₂ _ hsub hfields =>
    .subRec hk hA hB
      (by simpa [Term.recLabels_mkRecTy] using (Inf.mkRecTy_isRecTy hR₁).nodup)
      (by simpa [Term.recLabels_mkRecTy] using (Inf.mkRecTy_isRecTy hR₂).nodup)
      hsub (fun j l A' i A₁ hj hi ↦ SubK.toSubU (hfields j l A' i A₁ hj hi))
  | _, .subClassSet hk hA hB hc hcum hℓ => .classSet hk hA hB hc hcum hℓ
  | _, .subClassEnt hk hA hB hc => .classEnt hk hA hB hc
  | _, .subClassSub hk hA hB hc => .classSub hk hA hB hc
  | _, .subClassVar hk hc hAX _ _ hB => .classVar hk hc (SubK.toSubU hAX) hB
  | _, .subRef hk hr _ _ hA hB _ _ hcs hcs' _ _ _ _ _ _ => .ref hk hr hA hB hcs hcs'
  | _, .subJoinI hk hB hj _ _ _ hside hAT => .joinI hk hB hj hside (SubK.toSubU hAT)
  | _, .subJoinL hk hA hj _ _ _ _ h1 h2 => .joinL hk hA hj (SubK.toSubU h1) (SubK.toSubU h2)
  | _, .subSing hk hA hs _ _ _ _ hTB => .sing hk hA hs (SubK.toSubU hTB)
  | _, .var _ | _, .sort _ | _, .const _ _ _ | _, .piF _ _ _ _ | _, .infLam _ _ _
  | _, .infApp _ _ _ _ | _, .sigmaF _ _ _ _ | _, .infFst _ _ _ | _, .infSnd _ _ _
  | _, .idF _ _ _ _ | _, .infJ _ _ _ _ _ _ _ | _, .infAnn _ _ _
  | _, .recEmptyF _ _ | _, .recConsF _ _ _ _ _ _ _ | _, .infProj _ _ _ _ _ _
  | _, .chkLam _ _ _ _ _ _ _ _ | _, .chkPair _ _ _ _ _ _ | _, .chkRefl _ _ _ _ _ _ _
  | _, .chkRvalEmpty _ _ _ _ _ | _, .chkRvalConsHit _ _ _ _ _ _ _
  | _, .chkRvalConsExtra _ _ _ _ _ _ _ _ _ _ _ _ _ | _, .chkClassMem _ _ _ _ _
  | _, .chkSub _ _ _ _ | _, .chkSing _ _ _ _ _ _ _ _ | _, .chkJoin _ _ _ _ _ _ _ _ _ _ => trivial

/-- An observation at a type passes across untyped subsumption `SubU` to the type below, reaching
a universe that is zero together with the original. -/
theorem ObsSort.subU (hS : S.Stable) (hL : S.LevelCompat) :
    ∀ (n : Nat) {Γ : Ctx} {X X' u : Term} {P : List ObsStep} {k' : Level},
      P.length ≤ n → SubU E S U k1 X X' → ObsSort E S U k1 Γ u X' P k' →
      ∃ k, ObsSort E S U k1 Γ u X P k ∧ k.ZEq k' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    intro Γ X X' u P k' hlen hsub hobs
    induction hsub generalizing u P k' with
    | conv hXX' =>
      exact ⟨k', hobs.congr hS hL (RuleSet.DefEq.refl _) hXX'.symm, .refl _⟩
    | cum hX hX' hle _ _ =>
      cases hobs with
      | nil hX₀ =>
        exact ⟨_, .nil (Or.inl hX),
          (Level.ZEq.of_cumLe hle).trans (ObsTypeSort.zeq hS hL (Or.inl hX') hX₀
            (RuleSet.DefEq.refl _))⟩
      | app hX₀ _ _ _ => exact (RuleSet.DefEq.sort_pi (hX'.symm.trans hS hL hX₀)).elim
      | fst hX₀ _ => exact (RuleSet.DefEq.sort_sigma (hX'.symm.trans hS hL hX₀)).elim
      | snd hX₀ _ => exact (RuleSet.DefEq.sort_sigma (hX'.symm.trans hS hL hX₀)).elim
      | proj hX₀ hR _ _ =>
        exact absurd (hX₀.symm.trans hS hL hX')
          (RuleSet.DefEq.isRecTy_ne_former (hd := .sort) hR rfl nofun (fun _ ↦ nofun) nofun)
      | sing hX₀ hs _ =>
        exact absurd (hX₀.symm.trans hS hL hX')
          (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
      | join hX₀ hj _ _ _ =>
        exact absurd (hX₀.symm.trans hS hL hX')
          (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
    | @pi X X' A₁ B₁ A₂ B₂ _ hX hX' hdom hs₂ _ =>
      cases hobs with
      | nil hX₀ =>
        exact absurd hX' (hX₀.ne_former hS hL rfl nofun nofun nofun)
      | fst hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX'.symm.trans hS hL hX₀)).elim
      | snd hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX'.symm.trans hS hL hX₀)).elim
      | proj hX₀ hR _ _ =>
        exact absurd (hX₀.symm.trans hS hL hX')
          (RuleSet.DefEq.isRecTy_ne_former (hd := .pi) hR rfl nofun (fun _ ↦ nofun) nofun)
      | sing hX₀ hs _ =>
        exact absurd (hX₀.symm.trans hS hL hX')
          (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
      | join hX₀ hj _ _ _ =>
        exact absurd (hX₀.symm.trans hS hL hX')
          (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
      | @app _ _ A B A' c P' _ hX₀ hc hcA hrest =>
        obtain ⟨hAA₂, hBB₂⟩ := RuleSet.DefEq.pi_inj (hX₀.symm.trans hS hL hX')
        have hlen' : P'.length < n := by simp only [List.length_cons] at hlen; omega
        have hrest' := hrest.congr hS hL (RuleSet.DefEq.refl _)
          (RuleSet.DefEq.inst hBB₂ (RuleSet.DefEq.refl c) 0)
        obtain ⟨k, hobs₁, hk⟩ := ihn P'.length hlen' (Nat.le_refl _) (hs₂.inst c 0) hrest'
        exact ⟨k, .app hX hc (SubK.defEq_right hS hL hcA (hAA₂.trans hS hL hdom.symm)) hobs₁, hk⟩
    | @subRec X X' w₁ w₂ fs₁ fs₂ _ hX hX' hnd₁ hnd₂ hsub_lbl hfields _ =>
      have hR₁s : (mkRecTy w₁ fs₁).IsRecTy w₁ := Term.IsRecTy.mkRecTy_iff.2 hnd₁
      have hR₂s : (mkRecTy w₂ fs₂).IsRecTy w₂ := Term.IsRecTy.mkRecTy_iff.2 hnd₂
      cases hobs with
      | nil hX₀ => exact absurd hX' (hX₀.ne_isRecTy hS hL hR₂s)
      | app hX₀ _ _ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.isRecTy_ne_former (hd := .pi) hR₂s rfl nofun (fun _ ↦ nofun) nofun)
      | fst hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.isRecTy_ne_former (hd := .sigma) hR₂s rfl nofun (fun _ ↦ nofun) nofun)
      | snd hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.isRecTy_ne_former (hd := .sigma) hR₂s rfl nofun (fun _ ↦ nofun) nofun)
      | sing hX₀ hs _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR₂s rfl nofun (fun _ ↦ nofun)
            (fun _ e ↦ by cases e; exact hs.arity))
      | join hX₀ hj _ _ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR₂s rfl nofun (fun _ ↦ nofun)
            (fun _ e ↦ by cases e; exact hj.arity))
      | @proj _ _ R A l w P' _ hX₀ hRs hf hrest =>
        have hRR₂ : S.DefEq R (mkRecTy w₂ fs₂) := hX₀.symm.trans hS hL hX'
        obtain ⟨fs_r, rfl, _⟩ := hRs.exists_mkRecTy
        obtain ⟨_, _, hlab_eq, _⟩ := RuleSet.DefEq.mkRecTy_inj hRR₂
        have hl_r : l ∈ (mkRecTy w fs_r).recLabels :=
          (Term.recFieldType?_isSome_iff u l _).1 (by rw [hf]; rfl)
        rw [Term.recLabels_mkRecTy, hlab_eq] at hl_r
        obtain ⟨p₂, hp₂mem, rfl⟩ := List.mem_map.1 hl_r
        obtain ⟨j, hj, hget₂⟩ := List.getElem_of_mem hp₂mem
        have hget₂' : fs₂[j]? = some p₂ := by rw [List.getElem?_eq_getElem hj, hget₂]
        have hmem₁ : p₂.1 ∈ fs₁.map Prod.fst := hsub_lbl j p₂.1 p₂.2 hget₂'
        obtain ⟨p₁, hp₁mem, hp₁l⟩ := List.mem_map.1 hmem₁
        obtain ⟨i, hi, hget₁⟩ := List.getElem_of_mem hp₁mem
        have hget₁' : fs₁[i]? = some (p₂.1, p₁.2) := by
          rw [List.getElem?_eq_getElem hi, hget₁, ← hp₁l]
        let es : List Term := (fs₁.map Prod.fst).map fun lk ↦ Term.proj u lk
        have heslen : es.length = fs₁.length := by simp [es]
        have hsub_inst := (hfields j p₂.1 p₂.2 i p₁.2 hget₂' hget₁').instList es
        have hLHS : (p₁.2.liftN (fs₁.length - i) 0).instList es =
            p₁.2.instList ((fs₁.take i).map fun p ↦ Term.proj u p.1) := by
          rw [← heslen, Term.instList_liftN_cancel p₁.2 es (by rw [heslen]; exact Nat.le_of_lt hi)]
          congr 1; simp [es, List.map_take, List.map_map]; rfl
        have hRHS : (p₂.2.rename (embedRen (fs₁.map Prod.fst) (fs₂.map Prod.fst) j)).instList es =
            p₂.2.instList ((fs₂.take j).map fun p ↦ Term.proj u p.1) := by
          have hsub_take : ∀ m ∈ (fs₂.map Prod.fst).take j, m ∈ fs₁.map Prod.fst := by
            intro m hm
            obtain ⟨q, hqmem, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hm)
            obtain ⟨k₀, hk₀, hgetq⟩ := List.getElem_of_mem hqmem
            exact hsub_lbl k₀ q.1 q.2 (by rw [List.getElem?_eq_getElem hk₀, hgetq])
          have := Term.instList_rename_embedRen (Nat.le_of_lt (by simpa using hj)) hsub_take
            (fun lk ↦ Term.proj u lk) p₂.2
          simpa only [es, List.map_take, List.map_map, Function.comp_def] using this
        rw [hLHS, hRHS] at hsub_inst
        have hf₁ := Term.recFieldType?_mkRecTy u w₁ hnd₁ hget₁'
        have hf₂ := Term.recFieldType?_mkRecTy u w₂ hnd₂ hget₂'
        have hAA₂ := RuleSet.DefEq.recFieldType? (RuleSet.DefEq.refl u) hRs hR₂s hRR₂ hf hf₂
        have hlen' : P'.length < n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨k, hobs₁, hk⟩ := ihn P'.length hlen' (Nat.le_refl _) hsub_inst
          (hrest.congr hS hL (RuleSet.DefEq.refl _) hAA₂)
        exact ⟨k, .proj hX hR₁s hf₁ hobs₁, hk⟩
    | classSet hk hX hX' hc hcum _ =>
      cases hobs with
      | nil hX₀ =>
        exact ⟨.succ .zero, .nil (Or.inr ⟨hk, _, hX, hc, rfl⟩),
          (Level.ZEq.of_cumLe hcum).trans (ObsTypeSort.zeq hS hL (Or.inl hX') hX₀
            (RuleSet.DefEq.refl _))⟩
      | app hX₀ _ _ _ => exact (RuleSet.DefEq.sort_pi (hX'.symm.trans hS hL hX₀)).elim
      | fst hX₀ _ => exact (RuleSet.DefEq.sort_sigma (hX'.symm.trans hS hL hX₀)).elim
      | snd hX₀ _ => exact (RuleSet.DefEq.sort_sigma (hX'.symm.trans hS hL hX₀)).elim
      | proj hX₀ hR _ _ =>
        exact absurd (hX₀.symm.trans hS hL hX')
          (RuleSet.DefEq.isRecTy_ne_former (hd := .sort) hR rfl nofun (fun _ ↦ nofun) nofun)
      | sing hX₀ hs _ =>
        exact absurd (hX₀.symm.trans hS hL hX')
          (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
      | join hX₀ hj _ _ _ =>
        exact absurd (hX₀.symm.trans hS hL hX')
          (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
    | classEnt _ _ hX' hC =>
      exact (ObsSort.not_const_nil_nonCls hS hL hobs hX' hC.arity_entity
        (fun cls hc ↦ hC.kgConst_entity.ne_cls hc)).elim
    | classSub _ _ hX' hC =>
      exact (ObsSort.not_const_nil_nonCls hS hL hobs hX' hC.arity_right
        (fun cls hc ↦ hC.kgConst_right.ne_cls hc)).elim
    | classVar _ hc _ hX' _ =>
      exact (ObsSort.not_const_nil_nonCls hS hL hobs hX' hc.arity_entity
        (fun cls hcls ↦ hc.kgConst_entity.ne_cls hcls)).elim
    | ref _ hr _ hX' _ hcs' =>
      obtain ⟨C', cs'', hce⟩ := List.exists_cons_of_ne_nil hcs'
      rw [hce] at hX'
      simp only [Term.mkRefs, Term.mkRef_eq_mkApp] at hX'
      exact (ObsSort.not_const_nonCls hS hL hobs hX' hr.arity
        (fun cls hcls ↦ hr.kgConst.ne_cls hcls)
        (fun hs ↦ (hs.ne_ref hr).symm rfl) (fun hj ↦ (hj.ne_ref hr).symm rfl)).elim
    | joinI _ hX' hj hside _ ih =>
      obtain ⟨k₂, hT₁, hT₂, h12⟩ := hobs.join_inv hS hL hX' hj
      rcases hside with rfl | rfl
      · exact ih hlen hT₁
      · obtain ⟨k, hobs₁, hk⟩ := ih hlen hT₂
        exact ⟨k, hobs₁, hk.trans h12.symm⟩
    | joinL _ hX hj _ _ ih₁ ih₂ =>
      obtain ⟨k₁, hobs₁, hk₁⟩ := ih₁ hlen hobs
      obtain ⟨k₂, hobs₂, hk₂⟩ := ih₂ hlen hobs
      exact ⟨k₁, .join hX hj hobs₁ hobs₂ (hk₁.trans hk₂.symm), hk₁⟩
    | sing _ hX hs _ ih =>
      obtain ⟨k, hobs₁, hk⟩ := ih hlen hobs
      exact ⟨k, .sing hX hs hobs₁, hk⟩

namespace ObsSort

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

/-- An observation at a type passes to a type below it, reaching a universe that is zero
together with the original. -/
theorem sub {Γ : Ctx} {u X X' : Term} {P : List ObsStep} {k' : Level}
    (hsub : SubK E S U k1 Γ X X') (h : ObsSort E S U k1 Γ u X' P k') :
    ∃ k, ObsSort E S U k1 Γ u X P k ∧ k.ZEq k' :=
  ObsSort.subU hS hL P.length (Nat.le_refl _) (SubK.toSubU hsub) h

/-- No observation reaches a universe from an identity type. -/
theorem not_ident {Γ : Ctx} {u X A a b : Term} {P : List ObsStep} {k : Level}
    (h : ObsSort E S U k1 Γ u X P k) (hX : S.DefEq X (Term.ident A a b)) : False := by
  cases h with
  | nil hX₀ => exact absurd hX (hX₀.ne_former hS hL rfl nofun nofun nofun)
  | app hX₀ _ _ _ => exact RuleSet.DefEq.ident_pi (hX.symm.trans hS hL hX₀)
  | fst hX₀ _ => exact RuleSet.DefEq.ident_sigma (hX.symm.trans hS hL hX₀)
  | snd hX₀ _ => exact RuleSet.DefEq.ident_sigma (hX.symm.trans hS hL hX₀)
  | proj hX₀ hR _ _ =>
    exact RuleSet.DefEq.isRecTy_ne_former (hd := .ident) hR rfl nofun (fun _ ↦ nofun) nofun
      (hX₀.symm.trans hS hL hX)
  | sing hX₀ hs _ =>
    exact absurd (hX₀.symm.trans hS hL hX) (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | join hX₀ hj _ _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX) (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)

/-- No observation reaches a universe from an empty record type. -/
theorem not_recEmpty {Γ : Ctx} {u X : Term} {w : Level} {P : List ObsStep} {k : Level}
    (h : ObsSort E S U k1 Γ u X P k) (hX : S.DefEq X (Term.recEmpty w)) : False := by
  cases h with
  | nil hX₀ => exact hX₀.ne_isRecTy hS hL (.empty w) hX
  | app hX₀ _ _ _ =>
    exact RuleSet.DefEq.isRecTy_ne_former (hd := .pi) (.empty w) rfl nofun (fun _ ↦ nofun) nofun
      (hX.symm.trans hS hL hX₀)
  | fst hX₀ _ =>
    exact RuleSet.DefEq.isRecTy_ne_former (hd := .sigma) (.empty w) rfl nofun (fun _ ↦ nofun) nofun
      (hX.symm.trans hS hL hX₀)
  | snd hX₀ _ =>
    exact RuleSet.DefEq.isRecTy_ne_former (hd := .sigma) (.empty w) rfl nofun (fun _ ↦ nofun) nofun
      (hX.symm.trans hS hL hX₀)
  | proj hX₀ hR hf _ =>
    have hRR : S.DefEq _ (Term.recEmpty w) := hX₀.symm.trans hS hL hX
    obtain ⟨fs, rfl, _⟩ := hR.exists_mkRecTy
    obtain ⟨_, hlen, _, _⟩ := RuleSet.DefEq.mkRecTy_inj (fs' := []) hRR
    cases fs with
    | nil => simp [Term.mkRecTy, Term.recFieldType?, Term.recFieldTypeAux] at hf
    | cons _ _ => simp at hlen
  | sing hX₀ hs _ =>
    exact RuleSet.DefEq.isRecTy_ne_former (hd := .const _) (.empty w) rfl nofun (fun _ ↦ nofun)
      (fun _ e ↦ by cases e; exact hs.arity) (hX.symm.trans hS hL hX₀)
  | join hX₀ hj _ _ _ =>
    exact RuleSet.DefEq.isRecTy_ne_former (hd := .const _) (.empty w) rfl nofun (fun _ ↦ nofun)
      (fun _ e ↦ by cases e; exact hj.arity) (hX.symm.trans hS hL hX₀)

end ObsSort

/-! ### Simultaneous substitution -/

namespace Term

theorem instRevAt_sigma : ∀ (as : List Term) (A B : Term) (k : Nat),
    instRevAt (sigma A B) as k = sigma (instRevAt A as k) (instRevAt B as (k + 1))
  | [], _, _, _ => rfl
  | a :: as, A, B, k => by
    simp only [instRevAt_cons, Term.inst, Nat.add_right_comm k]
    exact instRevAt_sigma as _ _ k

theorem instRevAt_fst : ∀ (as : List Term) (p : Term) (k : Nat),
    instRevAt (fst p) as k = fst (instRevAt p as k)
  | [], _, _ => rfl
  | a :: as, p, k => by
    simp only [instRevAt_cons, Term.inst]
    exact instRevAt_fst as _ k

theorem instRevAt_snd : ∀ (as : List Term) (p : Term) (k : Nat),
    instRevAt (snd p) as k = snd (instRevAt p as k)
  | [], _, _ => rfl
  | a :: as, p, k => by
    simp only [instRevAt_cons, Term.inst]
    exact instRevAt_snd as _ k

theorem instRevAt_pair : ∀ (as : List Term) (a b : Term) (k : Nat),
    instRevAt (pair a b) as k = pair (instRevAt a as k) (instRevAt b as k)
  | [], _, _, _ => rfl
  | c :: as, a, b, k => by
    simp only [instRevAt_cons, Term.inst]
    exact instRevAt_pair as _ _ k

theorem instRevAt_ident : ∀ (as : List Term) (A a b : Term) (k : Nat),
    instRevAt (ident A a b) as k = ident (instRevAt A as k) (instRevAt a as k) (instRevAt b as k)
  | [], _, _, _, _ => rfl
  | c :: as, A, a, b, k => by
    simp only [instRevAt_cons, Term.inst]
    exact instRevAt_ident as _ _ _ k

theorem instRevAt_recEmpty : ∀ (as : List Term) (w : Level) (k : Nat),
    instRevAt (recEmpty w) as k = recEmpty w
  | [], _, _ => rfl
  | _ :: as, w, k => by simp only [instRevAt_cons, Term.inst]; exact instRevAt_recEmpty as w k

theorem instRevAt_recCons : ∀ (as : List Term) (l : Name) (A R : Term) (k : Nat),
    instRevAt (recCons l A R) as k = recCons l (instRevAt A as k) (instRevAt R as (k + 1))
  | [], _, _, _, _ => rfl
  | _ :: as, l, A, R, k => by
    simp only [instRevAt_cons, Term.inst, Nat.add_right_comm k]
    exact instRevAt_recCons as l _ _ k

theorem instRevAt_rvalEmpty : ∀ (as : List Term) (k : Nat),
    instRevAt rvalEmpty as k = rvalEmpty
  | [], _ => rfl
  | _ :: as, k => by simp only [instRevAt_cons, Term.inst]; exact instRevAt_rvalEmpty as k

theorem instRevAt_rvalCons : ∀ (as : List Term) (l : Name) (a r : Term) (k : Nat),
    instRevAt (rvalCons l a r) as k = rvalCons l (instRevAt a as k) (instRevAt r as k)
  | [], _, _, _, _ => rfl
  | _ :: as, l, a, r, k => by
    simp only [instRevAt_cons, Term.inst]
    exact instRevAt_rvalCons as l _ _ k

theorem instRevAt_proj : ∀ (as : List Term) (r : Term) (l : Name) (k : Nat),
    instRevAt (proj r l) as k = proj (instRevAt r as k) l
  | [], _, _, _ => rfl
  | _ :: as, r, l, k => by
    simp only [instRevAt_cons, Term.inst]
    exact instRevAt_proj as _ l k

theorem IsRecTy.instRevAt : ∀ (as : List Term) {R : Term} {w : Level} (_ : R.IsRecTy w) (k : Nat),
    (Term.instRevAt R as k).IsRecTy w
  | [], _, _, hR, _ => hR
  | a :: as, _, _, hR, k => by
    rw [instRevAt_cons]
    exact IsRecTy.instRevAt as (hR.inst a (k + as.length)) k

theorem recFieldType?_instRevAt : ∀ (as : List Term) (r : Term) (l : Name) {R : Term} {w : Level}
    (_ : R.IsRecTy w) (k : Nat),
    recFieldType? (instRevAt r as k) l (instRevAt R as k) =
      (recFieldType? r l R).map fun A ↦ instRevAt A as k
  | [], _, _, _, _, _, _ => by simp [instRevAt]
  | a :: as, r, l, R, w, hR, k => by
    simp only [instRevAt_cons]
    rw [recFieldType?_instRevAt as _ l (hR.inst a (k + as.length)) k,
      recFieldType?_inst r a l hR (k + as.length), Option.map_map]
    rfl

theorem instRevAt_mkSing (s : Name) (l : Level) (A a : Term) (as : List Term) (k : Nat) :
    instRevAt (mkSing s l A a) as k = mkSing s l (instRevAt A as k) (instRevAt a as k) := by
  rw [mkSing_eq_mkApp, instRevAt_mkApp, instRevAt_const]
  rfl

theorem instRevAt_mkJoin (j : Name) (l : Level) (A B : Term) (as : List Term) (k : Nat) :
    instRevAt (mkJoin j l A B) as k = mkJoin j l (instRevAt A as k) (instRevAt B as k) := by
  rw [mkJoin_eq_mkApp, instRevAt_mkApp, instRevAt_const]
  rfl

/-- Simultaneous substitution commutes with a single substitution below it. -/
theorem instRevAt_inst₀ : ∀ (as : List Term) (t x : Term),
    instRevAt (t.inst x 0) as 0 = (instRevAt t as 1).inst (instRevAt x as 0) 0
  | [], _, _ => rfl
  | a :: as, t, x => by
    have h := inst_inst_hi t x a 0 as.length
    rw [Nat.add_zero] at h
    rw [instRevAt_cons, instRevAt_cons, instRevAt_cons, Nat.zero_add, h,
      instRevAt_inst₀ as, Nat.add_comm 1]

end Term

namespace RuleSet.DefEq

variable {S : RuleSet}

/-- Simultaneous substitution of joinable lists into joinable terms gives joinable terms. -/
theorem instRevAt_congr {t t' : Term} {es es' : List Term} (h : S.DefEq t t')
    (hes : List.Forall₂ S.DefEq es es') (k : Nat) :
    S.DefEq (Term.instRevAt t es k) (Term.instRevAt t' es' k) := by
  induction hes generalizing t t' with
  | nil => exact h
  | cons ha hes ih =>
    rw [instRevAt_cons, instRevAt_cons, hes.length_eq]
    exact ih (RuleSet.DefEq.inst h ha _)

end RuleSet.DefEq

/-- Arguments for a telescope extend by an argument inferring the next entry. -/
theorem KArgsInf.snoc {k1 : Bool} {Γ : Ctx} {Θ es : List Term} {D e : Term}
    (hes : KArgsInf E S U k1 Γ Θ es) (he : Inf E S U k1 Γ e (instRevAt D es 0)) :
    KArgsInf E S U k1 Γ (D :: Θ) (es ++ [e]) := by
  have hlen := hes.len
  refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i es.length with hi' | hi'
  · have h := hes.inf i hi'
    rw [List.getElem_append_left hi', List.take_append_of_le_length (Nat.le_of_lt hi')]
    have hidx : (D :: Θ).length - 1 - i = (Θ.length - 1 - i) + 1 := by
      simp only [List.length_cons]; omega
    rw [getElem_congr_idx hidx, List.getElem_cons_succ]
    exact h
  · have hi'' : i = es.length := by omega
    subst hi''
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero, List.take_left', List.length_cons, hlen,
      Nat.add_sub_cancel]
    rw [instRev_eq_instRevAt]
    exact he

section Substituted

variable (hE : E.ClosedTypes)
include hE

theorem Inf.instRev₀ {Θ es : List Term} {Γ : Ctx} {b B : Term}
    (hes : KArgsInf E S U k1 Γ Θ es) (h : Inf E S U k1 (Θ ++ Γ) b B) :
    Inf E S U k1 Γ (instRevAt b es 0) (instRevAt B es 0) :=
  Inf.instRevTele (Δ := []) hE hes h

theorem Chk.instRev₀ {Θ es : List Term} {Γ : Ctx} {b B : Term}
    (hes : KArgsInf E S U k1 Γ Θ es) (h : Chk E S U k1 (Θ ++ Γ) b B) :
    Chk E S U k1 Γ (instRevAt b es 0) (instRevAt B es 0) :=
  Chk.instRevTele (Δ := []) hE hes h

theorem SubK.instRev₀ {Θ es : List Term} {Γ : Ctx} {A B : Term}
    (hes : KArgsInf E S U k1 Γ Θ es) (h : SubK E S U k1 (Θ ++ Γ) A B) :
    SubK E S U k1 Γ (instRevAt A es 0) (instRevAt B es 0) :=
  Bidir.instRevTele (Δ := []) hE hes rfl h

theorem KType.instRev₀ {Θ es : List Term} {Γ : Ctx} {B : Term}
    (hes : KArgsInf E S U k1 Γ Θ es) (h : KType E S U k1 (Θ ++ Γ) B) :
    KType E S U k1 Γ (instRevAt B es 0) :=
  KType.instRevTele (Δ := []) hE hes h

end Substituted

/-! ### Peeling annotations -/

/-- The annotations at the top of a checked term peel off: its core checks against a type at
which the observation passes, reaching a universe that is zero together with the original. -/
theorem ObsSort.peel (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Θ Γ₀ : Ctx}
    {es : List Term} (hes : KArgsInf E S U k1 Γ₀ Θ es) :
    ∀ {t T : Term} {P : List ObsStep} {k : Level}, Chk E S U k1 (Θ ++ Γ₀) t T →
    ObsSort E S U k1 Γ₀ (instRevAt t es 0) (instRevAt T es 0) P k →
    ∃ W k₀, Chk E S U k1 (Θ ++ Γ₀) t.stripAnn W ∧
      ObsSort E S U k1 Γ₀ (instRevAt t.stripAnn es 0) (instRevAt W es 0) P k₀ ∧ k₀.ZEq k
  | Term.ann u V, T, P, k, h, hobs => by
    have aux : ∀ {j : KJudgment}, Bidir E S U k1 j →
        ∀ {T₁ : Term} {k₁ : Level}, j = .chk (Θ ++ Γ₀) (Term.ann u V) T₁ →
        ObsSort E S U k1 Γ₀ (instRevAt (Term.ann u V) es 0) (instRevAt T₁ es 0) P k₁ →
        ∃ W k₀, Chk E S U k1 (Θ ++ Γ₀) u.stripAnn W ∧
          ObsSort E S U k1 Γ₀ (instRevAt u.stripAnn es 0) (instRevAt W es 0) P k₀ ∧ k₀.ZEq k₁ := by
      intro j hc
      induction hc with
      | chkSub _ _ hinf hsub =>
        intro _ _ hj hobs'
        cases hj
        obtain ⟨rfl, hchk, _⟩ := Inf.ann_inv hinf
        obtain ⟨k₂, hobs₁, hk₂⟩ := ObsSort.sub hS hL (SubK.instRev₀ hE hes hsub) hobs'
        have hobs₂ := hobs₁.congr hS hL (u' := instRevAt u es 0)
          (by rw [instRevAt_ann]; exact RuleSet.DefEq.of_red (.annE _ _)) (RuleSet.DefEq.refl _)
        obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes hchk hobs₂
        exact ⟨W, k₀, hW, hobsW, hk₀.trans hk₂⟩
      | chkSing _ _ _ hC hs _ _ _ _ _ ih =>
        intro _ _ hj hobs'
        cases hj
        have hC' := RuleSet.DefEq.instRevAt hC es 0
        rw [Term.instRevAt_mkSing] at hC'
        exact ih rfl (hobs'.sing_inv hS hL hC' hs)
      | chkJoin _ _ _ hC hj' _ _ _ hside _ _ _ _ ih =>
        intro _ _ hj hobs'
        cases hj
        have hC' := RuleSet.DefEq.instRevAt hC es 0
        rw [Term.instRevAt_mkJoin] at hC'
        obtain ⟨k₂, hT₁, hT₂, h12⟩ := hobs'.join_inv hS hL hC' hj'
        rcases hside with rfl | rfl
        · exact ih rfl hT₁
        · obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ih rfl hT₂
          exact ⟨W, k₀, hW, hobsW, hk₀.trans h12.symm⟩
      | _ => intro _ _ hj _; cases hj
    exact aux h rfl hobs
  | Term.bvar _, _, _, _, h, hobs | Term.sort _, _, _, _, h, hobs
  | Term.const _ _, _, _, _, h, hobs | Term.pi _ _, _, _, _, h, hobs
  | Term.lam _ _, _, _, _, h, hobs | Term.app _ _, _, _, _, h, hobs
  | Term.sigma _ _, _, _, _, h, hobs | Term.pair _ _, _, _, _, h, hobs
  | Term.fst _, _, _, _, h, hobs | Term.snd _, _, _, _, h, hobs
  | Term.ident _ _ _, _, _, _, h, hobs | Term.refl _, _, _, _, h, hobs
  | Term.jelim _ _ _ _ _, _, _, _, h, hobs | Term.recEmpty _, _, _, _, h, hobs
  | Term.recCons _ _ _, _, _, _, h, hobs | Term.rvalEmpty, _, _, _, h, hobs
  | Term.rvalCons _ _ _, _, _, _, h, hobs | Term.proj _ _, _, _, _, h, hobs =>
    ⟨_, _, h, hobs, .refl _⟩

/-! ### Cores of a given erasure, up to level equivalence -/

theorem Term.stripAnn_bvar_of_lequiv : ∀ {t : Term} {i : Nat}, LEquiv t.erase (bvar i) →
    t.stripAnn = bvar i
  | .ann a _, _, h => stripAnn_bvar_of_lequiv (t := a) h
  | .bvar _, _, h => by cases h; rfl
  | .sort _, _, h | .const _ _, _, h | .pi _ _, _, h | .lam _ _, _, h | .app _ _, _, h
  | .sigma _ _, _, h | .pair _ _, _, h | .fst _, _, h | .snd _, _, h | .ident _ _ _, _, h
  | .refl _, _, h | .jelim _ _ _ _ _, _, h | .recEmpty _, _, h | .recCons _ _ _, _, h
  | .rvalEmpty, _, h | .rvalCons _ _ _, _, h | .proj _ _, _, h => by cases h

theorem Term.stripAnn_sort_of_lequiv : ∀ {t : Term} {ℓ : Level}, LEquiv t.erase (sort ℓ) →
    ∃ ℓ', t.stripAnn = sort ℓ' ∧ ℓ' ≈ ℓ
  | .ann a _, _, h => stripAnn_sort_of_lequiv (t := a) h
  | .sort _, _, h => by cases h with | sort h => exact ⟨_, rfl, h⟩
  | .bvar _, _, h | .const _ _, _, h | .pi _ _, _, h | .lam _ _, _, h | .app _ _, _, h
  | .sigma _ _, _, h | .pair _ _, _, h | .fst _, _, h | .snd _, _, h | .ident _ _ _, _, h
  | .refl _, _, h | .jelim _ _ _ _ _, _, h | .recEmpty _, _, h | .recCons _ _ _, _, h
  | .rvalEmpty, _, h | .rvalCons _ _ _, _, h | .proj _ _, _, h => by cases h

theorem Term.stripAnn_const_of_lequiv : ∀ {t : Term} {c : Name} {ls : List Level},
    LEquiv t.erase (const c ls) → ∃ ls', t.stripAnn = const c ls' ∧ Pointwise (· ≈ ·) ls' ls
  | .ann a _, _, _, h => stripAnn_const_of_lequiv (t := a) h
  | .const _ _, _, _, h => by cases h with | const _ h => exact ⟨_, rfl, h⟩
  | .bvar _, _, _, h | .sort _, _, _, h | .pi _ _, _, _, h | .lam _ _, _, _, h
  | .app _ _, _, _, h | .sigma _ _, _, _, h | .pair _ _, _, _, h | .fst _, _, _, h
  | .snd _, _, _, h | .ident _ _ _, _, _, h | .refl _, _, _, h | .jelim _ _ _ _ _, _, _, h
  | .recEmpty _, _, _, h | .recCons _ _ _, _, _, h | .rvalEmpty, _, _, h
  | .rvalCons _ _ _, _, _, h | .proj _ _, _, _, h =>
    by cases h

theorem Term.stripAnn_pi_of_lequiv : ∀ {t X Y : Term}, LEquiv t.erase (pi X Y) →
    ∃ A B, t.stripAnn = pi A B ∧ LEquiv A.erase X ∧ LEquiv B.erase Y
  | .ann a _, _, _, h => stripAnn_pi_of_lequiv (t := a) h
  | .pi _ _, _, _, h => by cases h with | pi h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .lam _ _, _, _, h
  | .app _ _, _, _, h | .sigma _ _, _, _, h | .pair _ _, _, _, h | .fst _, _, _, h
  | .snd _, _, _, h | .ident _ _ _, _, _, h | .refl _, _, _, h | .jelim _ _ _ _ _, _, _, h
  | .recEmpty _, _, _, h | .recCons _ _ _, _, _, h | .rvalEmpty, _, _, h
  | .rvalCons _ _ _, _, _, h | .proj _ _, _, _, h =>
    by cases h

theorem Term.stripAnn_sigma_of_lequiv : ∀ {t X Y : Term}, LEquiv t.erase (sigma X Y) →
    ∃ A B, t.stripAnn = sigma A B ∧ LEquiv A.erase X ∧ LEquiv B.erase Y
  | .ann a _, _, _, h => stripAnn_sigma_of_lequiv (t := a) h
  | .sigma _ _, _, _, h => by cases h with | sigma h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .pi _ _, _, _, h
  | .lam _ _, _, _, h | .app _ _, _, _, h | .pair _ _, _, _, h | .fst _, _, _, h
  | .snd _, _, _, h | .ident _ _ _, _, _, h | .refl _, _, _, h | .jelim _ _ _ _ _, _, _, h
  | .recEmpty _, _, _, h | .recCons _ _ _, _, _, h | .rvalEmpty, _, _, h
  | .rvalCons _ _ _, _, _, h | .proj _ _, _, _, h =>
    by cases h

theorem Term.stripAnn_lam_of_lequiv : ∀ {t X Y : Term}, LEquiv t.erase (lam X Y) →
    ∃ A b, t.stripAnn = lam A b ∧ LEquiv A.erase X ∧ LEquiv b.erase Y
  | .ann a _, _, _, h => stripAnn_lam_of_lequiv (t := a) h
  | .lam _ _, _, _, h => by cases h with | lam h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .pi _ _, _, _, h
  | .app _ _, _, _, h | .sigma _ _, _, _, h | .pair _ _, _, _, h | .fst _, _, _, h
  | .snd _, _, _, h | .ident _ _ _, _, _, h | .refl _, _, _, h | .jelim _ _ _ _ _, _, _, h
  | .recEmpty _, _, _, h | .recCons _ _ _, _, _, h | .rvalEmpty, _, _, h
  | .rvalCons _ _ _, _, _, h | .proj _ _, _, _, h =>
    by cases h

theorem Term.stripAnn_app_of_lequiv : ∀ {t F X : Term}, LEquiv t.erase (app F X) →
    ∃ f a, t.stripAnn = app f a ∧ LEquiv f.erase F ∧ LEquiv a.erase X
  | .ann a _, _, _, h => stripAnn_app_of_lequiv (t := a) h
  | .app _ _, _, _, h => by cases h with | app h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .pi _ _, _, _, h
  | .lam _ _, _, _, h | .sigma _ _, _, _, h | .pair _ _, _, _, h | .fst _, _, _, h
  | .snd _, _, _, h | .ident _ _ _, _, _, h | .refl _, _, _, h | .jelim _ _ _ _ _, _, _, h
  | .recEmpty _, _, _, h | .recCons _ _ _, _, _, h | .rvalEmpty, _, _, h
  | .rvalCons _ _ _, _, _, h | .proj _ _, _, _, h =>
    by cases h

theorem Term.stripAnn_pair_of_lequiv : ∀ {t X Y : Term}, LEquiv t.erase (pair X Y) →
    ∃ a b, t.stripAnn = pair a b ∧ LEquiv a.erase X ∧ LEquiv b.erase Y
  | .ann a _, _, _, h => stripAnn_pair_of_lequiv (t := a) h
  | .pair _ _, _, _, h => by cases h with | pair h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .pi _ _, _, _, h
  | .lam _ _, _, _, h | .app _ _, _, _, h | .sigma _ _, _, _, h | .fst _, _, _, h
  | .snd _, _, _, h | .ident _ _ _, _, _, h | .refl _, _, _, h | .jelim _ _ _ _ _, _, _, h
  | .recEmpty _, _, _, h | .recCons _ _ _, _, _, h | .rvalEmpty, _, _, h
  | .rvalCons _ _ _, _, _, h | .proj _ _, _, _, h =>
    by cases h

theorem Term.stripAnn_fst_of_lequiv : ∀ {t X : Term}, LEquiv t.erase (fst X) →
    ∃ p, t.stripAnn = fst p ∧ LEquiv p.erase X
  | .ann a _, _, h => stripAnn_fst_of_lequiv (t := a) h
  | .fst _, _, h => by cases h with | fst h => exact ⟨_, rfl, h⟩
  | .bvar _, _, h | .sort _, _, h | .const _ _, _, h | .pi _ _, _, h | .lam _ _, _, h
  | .app _ _, _, h | .sigma _ _, _, h | .pair _ _, _, h | .snd _, _, h | .ident _ _ _, _, h
  | .refl _, _, h | .jelim _ _ _ _ _, _, h | .recEmpty _, _, h | .recCons _ _ _, _, h
  | .rvalEmpty, _, h | .rvalCons _ _ _, _, h | .proj _ _, _, h => by cases h

theorem Term.stripAnn_snd_of_lequiv : ∀ {t X : Term}, LEquiv t.erase (snd X) →
    ∃ p, t.stripAnn = snd p ∧ LEquiv p.erase X
  | .ann a _, _, h => stripAnn_snd_of_lequiv (t := a) h
  | .snd _, _, h => by cases h with | snd h => exact ⟨_, rfl, h⟩
  | .bvar _, _, h | .sort _, _, h | .const _ _, _, h | .pi _ _, _, h | .lam _ _, _, h
  | .app _ _, _, h | .sigma _ _, _, h | .pair _ _, _, h | .fst _, _, h | .ident _ _ _, _, h
  | .refl _, _, h | .jelim _ _ _ _ _, _, h | .recEmpty _, _, h | .recCons _ _ _, _, h
  | .rvalEmpty, _, h | .rvalCons _ _ _, _, h | .proj _ _, _, h => by cases h

theorem Term.stripAnn_ident_of_lequiv : ∀ {t X x y : Term}, LEquiv t.erase (ident X x y) →
    ∃ A a b, t.stripAnn = ident A a b ∧ LEquiv A.erase X ∧ LEquiv a.erase x ∧ LEquiv b.erase y
  | .ann a _, _, _, _, h => stripAnn_ident_of_lequiv (t := a) h
  | .ident _ _ _, _, _, _, h => by
    cases h with | ident h₁ h₂ h₃ => exact ⟨_, _, _, rfl, h₁, h₂, h₃⟩
  | .bvar _, _, _, _, h | .sort _, _, _, _, h | .const _ _, _, _, _, h | .pi _ _, _, _, _, h
  | .lam _ _, _, _, _, h | .app _ _, _, _, _, h | .sigma _ _, _, _, _, h
  | .pair _ _, _, _, _, h | .fst _, _, _, _, h | .snd _, _, _, _, h | .refl _, _, _, _, h
  | .jelim _ _ _ _ _, _, _, _, h | .recEmpty _, _, _, _, h | .recCons _ _ _, _, _, _, h
  | .rvalEmpty, _, _, _, h | .rvalCons _ _ _, _, _, _, h | .proj _ _, _, _, _, h => by cases h

theorem Term.stripAnn_jelim_of_lequiv : ∀ {t V X Y Z W : Term},
    LEquiv t.erase (jelim V X Y Z W) →
    ∃ a C d b p, t.stripAnn = jelim a C d b p ∧ LEquiv a.erase V ∧ LEquiv C.erase X ∧
      LEquiv d.erase Y ∧ LEquiv b.erase Z ∧ LEquiv p.erase W
  | .ann a _, _, _, _, _, _, h => stripAnn_jelim_of_lequiv (t := a) h
  | .jelim _ _ _ _ _, _, _, _, _, _, h => by
    cases h with | jelim h₀ h₁ h₂ h₃ h₄ => exact ⟨_, _, _, _, _, rfl, h₀, h₁, h₂, h₃, h₄⟩
  | .bvar _, _, _, _, _, _, h | .sort _, _, _, _, _, _, h | .const _ _, _, _, _, _, _, h
  | .pi _ _, _, _, _, _, _, h | .lam _ _, _, _, _, _, _, h | .app _ _, _, _, _, _, _, h
  | .sigma _ _, _, _, _, _, _, h | .pair _ _, _, _, _, _, _, h | .fst _, _, _, _, _, _, h
  | .snd _, _, _, _, _, _, h | .ident _ _ _, _, _, _, _, _, h | .refl _, _, _, _, _, _, h
  | .recEmpty _, _, _, _, _, _, h | .recCons _ _ _, _, _, _, _, _, h | .rvalEmpty, _, _, _, _, _, h
  | .rvalCons _ _ _, _, _, _, _, _, h | .proj _ _, _, _, _, _, _, h => by
    cases h

theorem Term.stripAnn_recEmpty_of_lequiv : ∀ {t : Term} {w : Level},
    LEquiv t.erase (recEmpty w) → ∃ w', t.stripAnn = recEmpty w' ∧ w' ≈ w
  | .ann a _, _, h => stripAnn_recEmpty_of_lequiv (t := a) h
  | .recEmpty _, _, h => by cases h with | recEmpty h => exact ⟨_, rfl, h⟩
  | .bvar _, _, h | .sort _, _, h | .const _ _, _, h | .pi _ _, _, h | .lam _ _, _, h
  | .app _ _, _, h | .sigma _ _, _, h | .pair _ _, _, h | .fst _, _, h | .snd _, _, h
  | .ident _ _ _, _, h | .refl _, _, h | .jelim _ _ _ _ _, _, h | .recCons _ _ _, _, h
  | .rvalEmpty, _, h | .rvalCons _ _ _, _, h | .proj _ _, _, h => by cases h

theorem Term.stripAnn_recCons_of_lequiv : ∀ {t : Term} {l : Name} {X Y : Term},
    LEquiv t.erase (recCons l X Y) →
    ∃ A R, t.stripAnn = recCons l A R ∧ LEquiv A.erase X ∧ LEquiv R.erase Y
  | .ann a _, _, _, _, h => stripAnn_recCons_of_lequiv (t := a) h
  | .recCons _ _ _, _, _, _, h => by cases h with | recCons _ h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  | .bvar _, _, _, _, h | .sort _, _, _, _, h | .const _ _, _, _, _, h | .pi _ _, _, _, _, h
  | .lam _ _, _, _, _, h | .app _ _, _, _, _, h | .sigma _ _, _, _, _, h | .pair _ _, _, _, _, h
  | .fst _, _, _, _, h | .snd _, _, _, _, h | .ident _ _ _, _, _, _, h | .refl _, _, _, _, h
  | .jelim _ _ _ _ _, _, _, _, h | .recEmpty _, _, _, _, h | .rvalEmpty, _, _, _, h
  | .rvalCons _ _ _, _, _, _, h | .proj _ _, _, _, _, h => by cases h

theorem Term.stripAnn_rvalCons_of_lequiv : ∀ {t : Term} {l : Name} {X Y : Term},
    LEquiv t.erase (rvalCons l X Y) →
    ∃ a r, t.stripAnn = rvalCons l a r ∧ LEquiv a.erase X ∧ LEquiv r.erase Y
  | .ann a _, _, _, _, h => stripAnn_rvalCons_of_lequiv (t := a) h
  | .rvalCons _ _ _, _, _, _, h => by cases h with | rvalCons _ h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  | .bvar _, _, _, _, h | .sort _, _, _, _, h | .const _ _, _, _, _, h | .pi _ _, _, _, _, h
  | .lam _ _, _, _, _, h | .app _ _, _, _, _, h | .sigma _ _, _, _, _, h | .pair _ _, _, _, _, h
  | .fst _, _, _, _, h | .snd _, _, _, _, h | .ident _ _ _, _, _, _, h | .refl _, _, _, _, h
  | .jelim _ _ _ _ _, _, _, _, h | .recEmpty _, _, _, _, h | .recCons _ _ _, _, _, _, h
  | .rvalEmpty, _, _, _, h | .proj _ _, _, _, _, h => by cases h

theorem Term.stripAnn_proj_of_lequiv : ∀ {t : Term} {l : Name} {X : Term},
    LEquiv t.erase (proj X l) → ∃ r, t.stripAnn = proj r l ∧ LEquiv r.erase X
  | .ann a _, _, _, h => stripAnn_proj_of_lequiv (t := a) h
  | .proj _ _, _, _, h => by cases h with | proj _ h₁ => exact ⟨_, rfl, h₁⟩
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .pi _ _, _, _, h
  | .lam _ _, _, _, h | .app _ _, _, _, h | .sigma _ _, _, _, h | .pair _ _, _, _, h
  | .fst _, _, _, h | .snd _, _, _, h | .ident _ _ _, _, _, h | .refl _, _, _, h
  | .jelim _ _ _ _ _, _, _, h | .recEmpty _, _, _, h | .recCons _ _ _, _, _, h
  | .rvalEmpty, _, _, h | .rvalCons _ _ _, _, _, h => by cases h

/-- Terms whose erasures are equal up to level equivalence are joinable. -/
theorem RuleSet.DefEq.of_lequiv_erase {S : RuleSet} (hS : S.Stable) (hL : S.LevelCompat)
    {a b : Term} (h : LEquiv a.erase b.erase) : S.DefEq a b :=
  ((RuleSet.DefEq.erase a).trans hS hL (RuleSet.DefEq.of_lequiv h)).trans hS hL
    (RuleSet.DefEq.erase b).symm

/-- Observations of terms of one erasure, up to level equivalence, at joinable types, under
joinable substitutions, along parallel paths, reach universes that are zero together. -/
theorem ObsSort.zeq_of_erase (hS : S.Stable) (hL : S.LevelCompat) {Γ₀ : Ctx}
    {t t' T T' : Term} {es es' : List Term} {P P' : List ObsStep} {k k' : Level}
    (hobs : ObsSort E S U k1 Γ₀ (instRevAt t es 0) (instRevAt T es 0) P k)
    (hobs' : ObsSort E S U k1 Γ₀ (instRevAt t' es' 0) (instRevAt T' es' 0) P' k')
    (ht : LEquiv t'.erase t.erase) (hT : S.DefEq T T') (hees : List.Forall₂ S.DefEq es es')
    (hpar : List.Forall₂ (ObsStep.Par S) P P') : k.ZEq k' :=
  ObsSort.zeq hS hL hobs hobs'
    (RuleSet.DefEq.instRevAt_congr (RuleSet.DefEq.of_lequiv_erase hS hL ht).symm hees 0)
    (RuleSet.DefEq.instRevAt_congr hT hees 0) hpar

private theorem ObsSort.cls_inv (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {u X : Term}
    {cls : Name} {P : List ObsStep} {k : Level} (hk : k1 = true)
    (h : ObsSort E S U k1 Γ u X P k) (hX : S.DefEq X (const cls [])) (hc : E.KGCls S cls) :
    P = [] ∧ k.ZEq (.succ .zero) := by
  cases h with
  | nil hX₀ =>
    exact ⟨rfl, hX₀.zeq hS hL (Or.inr ⟨hk, cls, hX, hc, rfl⟩) (RuleSet.DefEq.refl _)⟩
  | app hX₀ _ _ _ =>
    exact absurd (RuleSet.DefEq.head_eq (hX.symm.trans hS hL hX₀) rfl rfl
      (fun _ e ↦ by cases e; exact hc.arity) nofun) nofun
  | fst hX₀ _ =>
    exact absurd (RuleSet.DefEq.head_eq (hX.symm.trans hS hL hX₀) rfl rfl
      (fun _ e ↦ by cases e; exact hc.arity) nofun) nofun
  | snd hX₀ _ =>
    exact absurd (RuleSet.DefEq.head_eq (hX.symm.trans hS hL hX₀) rfl rfl
      (fun _ e ↦ by cases e; exact hc.arity) nofun) nofun
  | proj hX₀ hR _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const cls) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hc.arity))
  | sing hX₀ hs _ =>
    exact absurd (hX₀.symm.trans hS hL hX) (RuleSet.DefEq.mkApp_two_ne_const hs.arity hc.arity)
  | join hX₀ hj _ _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX) (RuleSet.DefEq.mkApp_two_ne_const hj.arity hc.arity)

/-- A checked core that is not an introduction form infers a type, at which the observation
passes. -/
theorem ObsSort.core_inf (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Θ Γ₀ : Ctx} {es : List Term} (hes : KArgsInf E S U k1 Γ₀ Θ es) {c W : Term}
    {P : List ObsStep} {k : Level} (hW : Chk E S U k1 (Θ ++ Γ₀) c W)
    (hobs : ObsSort E S U k1 Γ₀ (instRevAt c es 0) (instRevAt W es 0) P k)
    (hl : ∀ A b, c ≠ lam A b) (hp : ∀ a b, c ≠ pair a b) (hr : ∀ a, c ≠ Term.refl a)
    (hre : c ≠ rvalEmpty) (hrc : ∀ l a r, c ≠ rvalCons l a r) :
    ∃ A₀ k₀, Inf E S U k1 (Θ ++ Γ₀) c A₀ ∧
      ObsSort E S U k1 Γ₀ (instRevAt c es 0) (instRevAt A₀ es 0) P k₀ ∧ k₀.ZEq k := by
  have aux : ∀ {j : KJudgment}, Bidir E S U k1 j →
      ∀ {W₁ : Term} {k₁ : Level}, j = .chk (Θ ++ Γ₀) c W₁ →
      ObsSort E S U k1 Γ₀ (instRevAt c es 0) (instRevAt W₁ es 0) P k₁ →
      ∃ A₀ k₀, Inf E S U k1 (Θ ++ Γ₀) c A₀ ∧
        ObsSort E S U k1 Γ₀ (instRevAt c es 0) (instRevAt A₀ es 0) P k₀ ∧ k₀.ZEq k₁ := by
    intro j hc
    induction hc with
    | chkSub _ _ hinf hsub =>
      intro _ _ hj hobs'
      cases hj
      obtain ⟨k₀, hobs₀, hk₀⟩ := ObsSort.sub hS hL (SubK.instRev₀ hE hes hsub) hobs'
      exact ⟨_, k₀, hinf, hobs₀, hk₀⟩
    | chkLam => intro _ _ hj _; cases hj; exact (hl _ _ rfl).elim
    | chkPair => intro _ _ hj _; cases hj; exact (hp _ _ rfl).elim
    | chkRefl => intro _ _ hj _; cases hj; exact (hr _ rfl).elim
    | chkRvalEmpty => intro _ _ hj _; cases hj; exact (hre rfl).elim
    | chkRvalConsHit => intro _ _ hj _; cases hj; exact (hrc _ _ _ rfl).elim
    | chkRvalConsExtra => intro _ _ hj _; cases hj; exact (hrc _ _ _ rfl).elim
    | chkClassMem hk _ _ hC hc' =>
      intro _ _ hj hobs'
      cases hj
      have hC' := RuleSet.DefEq.instRevAt hC es 0
      rw [instRevAt_const] at hC'
      obtain ⟨rfl, hk₁⟩ := hobs'.cls_inv hS hL hk hC' hc'.kgCls
      exact ⟨sort (.succ .zero), .succ .zero, .const hc'.type?_class rfl (by simp),
        .nil (Or.inl (by rw [instRevAt_sort]; exact RuleSet.DefEq.refl _)), hk₁.symm⟩
    | chkSing _ _ _ hC hs _ _ _ _ _ ih =>
      intro _ _ hj hobs'
      cases hj
      have hC' := RuleSet.DefEq.instRevAt hC es 0
      rw [Term.instRevAt_mkSing] at hC'
      exact ih rfl (hobs'.sing_inv hS hL hC' hs)
    | chkJoin _ _ _ hC hj' _ _ _ hside _ _ _ _ ih =>
      intro _ _ hj hobs'
      cases hj
      have hC' := RuleSet.DefEq.instRevAt hC es 0
      rw [Term.instRevAt_mkJoin] at hC'
      obtain ⟨k₂, hT₁, hT₂, h12⟩ := hobs'.join_inv hS hL hC' hj'
      rcases hside with rfl | rfl
      · exact ih rfl hT₁
      · obtain ⟨A₀, k₀, hinf, hobs₀, hk₀⟩ := ih rfl hT₂
        exact ⟨A₀, k₀, hinf, hobs₀, hk₀.trans h12.symm⟩
    | _ => intro _ _ hj _; cases hj
  exact aux hW rfl hobs

/-! ### Sort agreement -/

/-- Sort agreement for a term `t` at `T` in `Γ`: under simultaneous substitutions of joinable
arguments, an observation of `t` at `T` and an observation of a term of the same erasure checked
against any type, along parallel paths, reach universes that are zero together. -/
def SortsAgree (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (t T : Term) : Prop :=
  KWfCtx E S U k1 Γ → ∀ {Θ Γ₀ : Ctx} {es es' : List Term} {t' T' : Term}
    {P P' : List ObsStep} {k k' : Level}, Γ = Θ ++ Γ₀ →
    KArgsInf E S U k1 Γ₀ Θ es → KArgsInf E S U k1 Γ₀ Θ es' →
    List.Forall₂ S.DefEq es es' → LEquiv t'.erase t.erase → Chk E S U k1 Γ t' T' →
    ObsSort E S U k1 Γ₀ (instRevAt t es 0) (instRevAt T es 0) P k →
    ObsSort E S U k1 Γ₀ (instRevAt t' es' 0) (instRevAt T' es' 0) P' k' →
    List.Forall₂ (ObsStep.Par S) P P' → k.ZEq k'


/-- The case of an abstraction: an observation of `λ x:D. b` at a type joinable with a `Π`-type
whose codomain `b` checks against starts with an application to an argument, and continues as an
observation of `b` with the argument, annotated by the domain, for `x`. -/
theorem SortsAgree.lam (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Θ Γ₀ : Ctx} {es es' : List Term} {D D₀ D' D₀' b b' E₀ E₀' X X' : Term}
    {P P' : List ObsStep} {k k' : Level}
    (ihb : SortsAgree E S U k1 (D :: (Θ ++ Γ₀)) b E₀)
    (hΓ : KWfCtx E S U k1 (Θ ++ Γ₀)) (hD : KType E S U k1 (Θ ++ Γ₀) D)
    (hes : KArgsInf E S U k1 Γ₀ Θ es) (hes' : KArgsInf E S U k1 Γ₀ Θ es')
    (hees : List.Forall₂ S.DefEq es es')
    (hDD₀ : S.DefEq D D₀) (hX : S.DefEq X (instRevAt (pi D₀ E₀) es 0))
    (hobs : ObsSort E S U k1 Γ₀ (instRevAt (lam D b) es 0) X P k)
    (hDe : LEquiv D'.erase D.erase) (hbe : LEquiv b'.erase b.erase)
    (hb' : Chk E S U k1 (D' :: (Θ ++ Γ₀)) b' E₀') (hD'D₀' : S.DefEq D' D₀')
    (hX' : S.DefEq X' (instRevAt (pi D₀' E₀') es' 0))
    (hobs' : ObsSort E S U k1 Γ₀ (instRevAt (lam D' b') es' 0) X' P' k')
    (hpar : List.Forall₂ (ObsStep.Par S) P P') : k.ZEq k' := by
  rw [instRevAt_pi] at hX hX'
  cases hobs with
  | nil hX₀ => exact absurd hX (hX₀.ne_former hS hL rfl nofun nofun nofun)
  | fst hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX.symm.trans hS hL hX₀)).elim
  | snd hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX.symm.trans hS hL hX₀)).elim
  | proj hX₀ hR _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .pi) hR rfl nofun (fun _ ↦ nofun) nofun)
  | sing hX₀ hs _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | join hX₀ hj _ _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | @app _ _ A₁ B₁ A₀ c P₁ _ hX₀ hc hcA hrest =>
    cases hpar with
    | @cons _ _ _ Q hpc hpar₁ =>
      cases hobs' with
      | fst _ _ => exact (hpc : False).elim
      | snd _ _ => exact (hpc : False).elim
      | proj _ _ _ _ => exact (hpc : False).elim
      | sing hX₀' hs' _ =>
        exact absurd (hX₀'.symm.trans hS hL hX')
          (RuleSet.DefEq.mkSing_ne_former hs'.arity rfl nofun nofun)
      | join hX₀' hj' _ _ _ =>
        exact absurd (hX₀'.symm.trans hS hL hX')
          (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
      | @app _ _ A₁' B₁' A₀' c' P₁' _ hX₀' hc' hcA' hrest' =>
        obtain ⟨hA₁, hB₁⟩ := RuleSet.DefEq.pi_inj (hX.symm.trans hS hL hX₀)
        obtain ⟨hA₁', hB₁'⟩ := RuleSet.DefEq.pi_inj (hX'.symm.trans hS hL hX₀')
        have hDD' : S.DefEq D' D := RuleSet.DefEq.of_lequiv_erase hS hL hDe
        -- the arguments, annotated by the types they check against and then by the domain
        have hcD : Chk E S U k1 Γ₀ (ann c A₀) (instRevAt D es 0) :=
          (KType.instRev₀ hE hes hD).chkSub (Chk.inf_ann hc) (SubK.defEq_right hS hL hcA
            (hA₁.symm.trans hS hL (RuleSet.DefEq.instRevAt hDD₀ es 0).symm))
        have hc'D : Chk E S U k1 Γ₀ (ann c' A₀') (instRevAt D es' 0) :=
          (KType.instRev₀ hE hes' hD).chkSub (Chk.inf_ann hc') (SubK.defEq_right hS hL hcA'
            (hA₁'.symm.trans hS hL ((RuleSet.DefEq.instRevAt hD'D₀' es' 0).symm.trans hS hL
              (RuleSet.DefEq.instRevAt hDD' es' 0))))
        have hesx := hes.snoc (Chk.inf_ann hcD)
        have hes'x := hes'.snoc (Chk.inf_ann hc'D)
        have hce : S.DefEq c (ann (ann c A₀) (instRevAt D es 0)) := RuleSet.DefEq.of_erase_eq rfl
        have hce' : S.DefEq c' (ann (ann c' A₀') (instRevAt D es' 0)) :=
          RuleSet.DefEq.of_erase_eq rfl
        have hee : S.DefEq (ann (ann c A₀) (instRevAt D es 0))
            (ann (ann c' A₀') (instRevAt D es' 0)) :=
          (hce.symm.trans hS hL hpc).trans hS hL hce'
        have heesx : List.Forall₂ S.DefEq (es ++ [ann (ann c A₀) (instRevAt D es 0)])
            (es' ++ [ann (ann c' A₀') (instRevAt D es' 0)]) :=
          List.rel_append hees (.cons hee .nil)
        have hobsb : ObsSort E S U k1 Γ₀
            (instRevAt b (es ++ [ann (ann c A₀) (instRevAt D es 0)]) 0)
            (instRevAt E₀ (es ++ [ann (ann c A₀) (instRevAt D es 0)]) 0) P₁ k := by
          refine hrest.congr hS hL ?_ ?_
          · rw [instRevAt_lam, instRevAt_append_singleton]
            exact (RuleSet.DefEq.of_red (.beta _ _ _)).trans hS hL
              (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) hce 0)
          · rw [instRevAt_append_singleton]
            exact RuleSet.DefEq.inst hB₁.symm hce 0
        have hobsb' : ObsSort E S U k1 Γ₀
            (instRevAt b' (es' ++ [ann (ann c' A₀') (instRevAt D es' 0)]) 0)
            (instRevAt E₀' (es' ++ [ann (ann c' A₀') (instRevAt D es' 0)]) 0) Q k' := by
          refine hrest'.congr hS hL ?_ ?_
          · rw [instRevAt_lam, instRevAt_append_singleton]
            exact (RuleSet.DefEq.of_red (.beta _ _ _)).trans hS hL
              (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) hce' 0)
          · rw [instRevAt_append_singleton]
            exact RuleSet.DefEq.inst hB₁'.symm hce' 0
        exact ihb (.cons hΓ hD) rfl hesx hes'x heesx hbe (Chk.ctxConv₀ hS hL hb' hDD') hobsb
          hobsb' hpar₁


/-- The case of an abstraction, with the other term's annotations peeled and its abstraction
inferred or checked. -/
theorem SortsAgree.lam_core (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Θ Γ₀ : Ctx} {es es' : List Term} {D D₀ b E₀ X t' T' : Term}
    {P P' : List ObsStep} {k k' : Level}
    (ihb : SortsAgree E S U k1 (D :: (Θ ++ Γ₀)) b E₀)
    (hΓ : KWfCtx E S U k1 (Θ ++ Γ₀)) (hD : KType E S U k1 (Θ ++ Γ₀) D)
    (hes : KArgsInf E S U k1 Γ₀ Θ es) (hes' : KArgsInf E S U k1 Γ₀ Θ es')
    (hees : List.Forall₂ S.DefEq es es')
    (hDD₀ : S.DefEq D D₀) (hX : S.DefEq X (instRevAt (pi D₀ E₀) es 0))
    (hobs : ObsSort E S U k1 Γ₀ (instRevAt (Term.lam D b) es 0) X P k)
    (ht' : LEquiv t'.erase (Term.lam D b).erase) (hchk' : Chk E S U k1 (Θ ++ Γ₀) t' T')
    (hobs' : ObsSort E S U k1 Γ₀ (instRevAt t' es' 0) (instRevAt T' es' 0) P' k')
    (hpar : List.Forall₂ (ObsStep.Par S) P P') : k.ZEq k' := by
  obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
  obtain ⟨D', b', hcore, hDe, hbe⟩ := Term.stripAnn_lam_of_lequiv ht'
  rw [hcore] at hW hobsW
  have aux : ∀ {j : KJudgment}, Bidir E S U k1 j →
      ∀ {W₁ : Term} {k₁ : Level}, j = .chk (Θ ++ Γ₀) (Term.lam D' b') W₁ →
      ObsSort E S U k1 Γ₀ (instRevAt (Term.lam D' b') es' 0) (instRevAt W₁ es' 0) P' k₁ →
      k.ZEq k₁ := by
    intro j hc
    induction hc with
    | chkSub _ _ hinf hsub =>
      intro _ _ hj hobsW'
      cases hj
      cases hinf with
      | infLam hA' hC' hb' =>
        obtain ⟨k₂, hobs₁, hk₂⟩ := ObsSort.sub hS hL (SubK.instRev₀ hE hes' hsub) hobsW'
        have hb'chk := Inf.chk_self hb'
          (Inf.valid hE hK hS hL (.cons hΓ ⟨_, _, hA', hC'⟩) hb')
        exact (SortsAgree.lam hE hS hL ihb hΓ hD hes hes' hees hDD₀ hX hobs hDe hbe hb'chk
          (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) hobs₁ hpar).trans hk₂
    | chkLam _ _ hCpi' _ _ _ hAA' hb' =>
      intro _ _ hj hobsW'
      cases hj
      exact SortsAgree.lam hE hS hL ihb hΓ hD hes hes' hees hDD₀ hX hobs hDe hbe hb' hAA'
        (RuleSet.DefEq.instRevAt hCpi' es' 0) hobsW' hpar
    | chkSing _ _ _ hC hs _ _ _ _ _ ih =>
      intro _ _ hj hobsW'
      cases hj
      have hC' := RuleSet.DefEq.instRevAt hC es' 0
      rw [Term.instRevAt_mkSing] at hC'
      exact ih rfl (hobsW'.sing_inv hS hL hC' hs)
    | chkJoin _ _ _ hC hj' _ _ _ hside _ _ _ _ ih =>
      intro _ _ hj hobsW'
      cases hj
      have hC' := RuleSet.DefEq.instRevAt hC es' 0
      rw [Term.instRevAt_mkJoin] at hC'
      obtain ⟨k₂, hT₁, hT₂, h12⟩ := hobsW'.join_inv hS hL hC' hj'
      rcases hside with rfl | rfl
      · exact ih rfl hT₁
      · exact (ih rfl hT₂).trans h12.symm
    | _ => intro _ _ hj _; cases hj
  exact (aux hW rfl hobsW).trans hk₀

/-- Helper for `Rec-β` miss: if `k ∉ R.recLabels`, projecting a record literal `⟨k = a, r⟩` at
any field `m ∈ R.recLabels` is joinable with projecting `r` at `m`, so `recFieldType?` agrees. -/
theorem defEq_recFieldType?_rvalCons_miss (hS : S.Stable) (hL : S.LevelCompat)
    {k l : Name} {a r : Term} :
    ∀ {R : Term}, k ∉ R.recLabels →
      ∀ {es₁ es₂ : List Term}, Pointwise S.DefEq es₁ es₂ →
      ∀ {B₁ : Term}, Term.recFieldTypeAux (rvalCons k a r) l es₁ R = some B₁ →
      ∃ B₂, Term.recFieldTypeAux r l es₂ R = some B₂ ∧ S.DefEq B₁ B₂
  | .recCons m A R', hnot, es₁, es₂, hes, B₁, h => by
    simp only [Term.recLabels, List.mem_cons, not_or] at hnot
    simp only [Term.recFieldTypeAux] at h ⊢
    by_cases hml : m = l
    · rw [ite_eq_left hml] at h ⊢
      obtain rfl := Option.some.inj h
      exact ⟨_, rfl, RuleSet.DefEq.instList (RuleSet.DefEq.refl A) hes⟩
    · rw [ite_eq_right hml] at h ⊢
      have hkm : k ≠ m := fun he ↦ hnot.1 he
      have hm : S.DefEq (proj (rvalCons k a r) m) (proj r m) :=
        RuleSet.DefEq.of_red (.projMiss hkm a r)
      have happ : Pointwise S.DefEq (es₁ ++ [proj (rvalCons k a r) m]) (es₂ ++ [proj r m]) := by
        refine ⟨by simp [hes.1], fun i hi ↦ ?_⟩
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < es₁.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left (hes.1 ▸ hlt)]
          exact hes.2 i hlt
        · have hi' : i = es₁.length := by omega
          subst hi'; simp [hes.1, hm]
      exact defEq_recFieldType?_rvalCons_miss hS hL hnot.2 happ h
  | .recEmpty _, _, _, _, _, _, h | .bvar _, _, _, _, _, _, h | .sort _, _, _, _, _, _, h
  | .const _ _, _, _, _, _, _, h | .pi _ _, _, _, _, _, _, h | .lam _ _, _, _, _, _, _, h
  | .app _ _, _, _, _, _, _, h | .sigma _ _, _, _, _, _, _, h | .pair _ _, _, _, _, _, _, h
  | .fst _, _, _, _, _, _, h | .snd _, _, _, _, _, _, h | .ident _ _ _, _, _, _, _, _, h
  | .refl _, _, _, _, _, _, h | .jelim _ _ _ _ _, _, _, _, _, _, h | .ann _ _, _, _, _, _, _, h
  | .rvalEmpty, _, _, _, _, _, h | .rvalCons _ _ _, _, _, _, _, _, h
  | .proj _ _, _, _, _, _, _, h =>
    by simp [Term.recFieldTypeAux] at h

/-- Step an observation
`ObsSort Γ₀ (instRevAt (rvalCons k a r) es 0) (instRevAt C es 0) (.proj l :: P) k₀`
down to either `a` (when `k = l`) or `r` (when `k ≠ l`), for a `chkRvalConsHit` or
`chkRvalConsExtra` typing. -/
private theorem obs_rvalCons_step (hS : S.Stable) (hL : S.LevelCompat) {Γ₀ : Ctx}
    {es : List Term} {k l : Name} {a r C R A₀ : Term} {w : Level} {P : List ObsStep} {k₀ : Level}
    (hobs : ObsSort E S U k1 Γ₀ (instRevAt (rvalCons k a r) es 0) (instRevAt C es 0)
      (.proj l :: P) k₀)
    (hCR : S.DefEq C R) (hRs : R.IsRecTy w) :
    ∀ {R_tail : Term} (_ : (R = recCons k A₀ R_tail) ∨ (k ∉ R.recLabels)),
      (k = l → R = recCons k A₀ R_tail →
        ObsSort E S U k1 Γ₀ (instRevAt a es 0) (instRevAt A₀ es 0) P k₀) ∧
      (k ≠ l → ∀ (R_next : Term),
        (R = recCons k A₀ R_tail → R_next = R_tail.inst (ann a A₀)) →
        (k ∉ R.recLabels → R_next = R) →
        ObsSort E S U k1 Γ₀ (instRevAt r es 0) (instRevAt R_next es 0) (.proj l :: P) k₀) := by
  intro R_tail hcase
  have hCσ : S.DefEq (instRevAt C es 0) (instRevAt R es 0) := RuleSet.DefEq.instRevAt hCR es 0
  have hRσ : (instRevAt R es 0).IsRecTy w := Term.IsRecTy.instRevAt es hRs 0
  cases hobs with
  | sing hX₀ hs _ =>
    exact absurd (hCσ.symm.trans hS hL hX₀)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hRσ rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hs.arity))
  | join hX₀ hj _ _ _ =>
    exact absurd (hCσ.symm.trans hS hL hX₀)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hRσ rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hj.arity))
  | @proj _ _ R' A' _ w' _ _ hX₀ hR's hf hrest =>
    have hRR' : S.DefEq (instRevAt R es 0) R' := hCσ.symm.trans hS hL hX₀
    obtain ⟨fs_r, hfs_r, _⟩ := hRσ.exists_mkRecTy
    obtain ⟨fs', rfl, _⟩ := hR's.exists_mkRecTy
    have hlab_eq : (instRevAt R es 0).recLabels = (mkRecTy w' fs').recLabels := by
      rw [hfs_r] at hRR' ⊢
      obtain ⟨_, _, hlab, _⟩ := RuleSet.DefEq.mkRecTy_inj hRR'
      simpa [Term.recLabels_mkRecTy] using hlab
    have hl_in : l ∈ (instRevAt R es 0).recLabels := by
      rw [hlab_eq]
      exact (Term.recFieldType?_isSome_iff _ l _).1 (by rw [hf]; rfl)
    obtain ⟨A_r, hf_r⟩ := Option.isSome_iff_exists.1 ((Term.recFieldType?_isSome_iff _ l _).2 hl_in)
    have hA_eq : S.DefEq A' A_r :=
      RuleSet.DefEq.recFieldType? (RuleSet.DefEq.refl _) hR's hRσ hRR'.symm hf hf_r
    rw [Term.instRevAt_rvalCons] at hf_r hrest
    refine ⟨fun hkl hReq ↦ ?_, fun hkl R_next hhit hextra ↦ ?_⟩
    · subst hkl hReq
      rw [Term.instRevAt_recCons] at hf_r
      simp only [Term.recFieldType?, Term.recFieldTypeAux, ↓reduceIte, Term.instList] at hf_r
      obtain rfl := Option.some.inj hf_r
      exact hrest.congr hS hL (RuleSet.DefEq.of_red (.projHit k _ _)) hA_eq
    · rcases hcase with hReq | hnot
      · have hRn := hhit hReq
        subst hReq hRn
        have hRt_s : R_tail.IsRecTy w := by cases hRs with | cons _ _ _ h _ => exact h
        have hnot_tail : k ∉ R_tail.recLabels := by cases hRs with | cons _ _ _ _ h => exact h
        rw [Term.instRevAt_recCons] at hf_r
        have hRtσ : (instRevAt R_tail es 1).IsRecTy w := Term.IsRecTy.instRevAt es hRt_s 1
        rw [Term.recFieldType?_cons _ l k _ _ hRtσ, ite_eq_right hkl] at hf_r
        have hproj_k : S.DefEq (proj (rvalCons k (instRevAt a es 0) (instRevAt r es 0)) k)
            (ann (instRevAt a es 0) (instRevAt A₀ es 0)) :=
          (RuleSet.DefEq.of_red (.projHit k _ _)).trans hS hL
            (RuleSet.DefEq.of_red (.annE _ _)).symm
        let R₁ := instRevAt (R_tail.inst (ann a A₀)) es 0
        have hR₁_eq : R₁ =
            (instRevAt R_tail es 1).inst (ann (instRevAt a es 0) (instRevAt A₀ es 0)) 0 := by
          simp only [R₁, Term.instRevAt_inst₀, Term.instRevAt_ann]
        have hR₁_s : R₁.IsRecTy w := hR₁_eq ▸ hRtσ.inst _ 0
        have hinst_eq : S.DefEq ((instRevAt R_tail es 1).inst
            (proj (rvalCons k (instRevAt a es 0) (instRevAt r es 0)) k) 0) R₁ :=
          hR₁_eq ▸ RuleSet.DefEq.inst (RuleSet.DefEq.refl _) hproj_k 0
        have hl_in1 : l ∈ R₁.recLabels := by
          have hl_t : l ∈ ((instRevAt R_tail es 1).inst _ 0).recLabels :=
            (Term.recFieldType?_isSome_iff _ l _).1 (by rw [hf_r]; rfl)
          rw [hR₁_eq, hRtσ.recLabels_inst, ← hRtσ.recLabels_inst (proj _ k) 0]
          exact hl_t
        obtain ⟨A₁, hf₁⟩ :=
          Option.isSome_iff_exists.1 ((Term.recFieldType?_isSome_iff _ l _).2 hl_in1)
        have hA_eq1 : S.DefEq A_r A₁ :=
          RuleSet.DefEq.recFieldType? (RuleSet.DefEq.refl _) (hRtσ.inst _ 0) hR₁_s hinst_eq hf_r hf₁
        have hnot1 : k ∉ R₁.recLabels := by
          rw [hR₁_eq, hRtσ.recLabels_inst]
          have : (instRevAt R_tail es 1).recLabels = R_tail.recLabels := by
            clear * - hRt_s
            induction es generalizing R_tail with
            | nil => rfl
            | cons e es ih =>
              rw [Term.instRevAt_cons, ih (hRt_s.inst e _), hRt_s.recLabels_inst]
          rwa [this]
        obtain ⟨A₂, hf₂, hA₁A₂⟩ :=
          defEq_recFieldType?_rvalCons_miss hS hL hnot1 (es₁ := []) (es₂ := [])
            ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩ hf₁
        exact .proj (RuleSet.DefEq.refl _) hR₁_s hf₂
          (hrest.congr hS hL (RuleSet.DefEq.of_red (.projMiss hkl _ _))
            ((hA_eq.trans hS hL hA_eq1).trans hS hL hA₁A₂))
      · have hRn := hextra hnot
        rw [hRn]
        have hnotσ : k ∉ (instRevAt R es 0).recLabels := by
          have : (instRevAt R es 0).recLabels = R.recLabels := by
            clear * - hRs
            induction es generalizing R with
            | nil => rfl
            | cons e es ih =>
              rw [Term.instRevAt_cons, ih (hRs.inst e _), hRs.recLabels_inst]
          rwa [this]
        obtain ⟨A₂, hf₂, hA_eq2⟩ :=
          defEq_recFieldType?_rvalCons_miss hS hL hnotσ (es₁ := []) (es₂ := [])
            ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩ hf_r
        exact .proj (RuleSet.DefEq.refl _) hRσ hf₂
          (hrest.congr hS hL (RuleSet.DefEq.of_red (.projMiss hkl _ _)) (hA_eq.trans hS hL hA_eq2))

/-- The case of a record cons literal `⟨k = a, r⟩`, covering both `chkRvalConsHit` and
`chkRvalConsExtra` on either side. -/
private theorem SortsAgree.rvalCons_core (hE : E.ClosedTypes) (hS : S.Stable)
    (hL : S.LevelCompat) {Θ Γ₀ : Ctx} {es es' : List Term}
    {k : Name} {a r C R A₀ R_tail R_next t' T' : Term} {w : Level}
    {P P' : List ObsStep} {k₀ k' : Level}
    (iha : R = recCons k A₀ R_tail → SortsAgree E S U k1 (Θ ++ Γ₀) a A₀)
    (ihr : SortsAgree E S U k1 (Θ ++ Γ₀) r R_next)
    (hΓ : KWfCtx E S U k1 (Θ ++ Γ₀))
    (hes : KArgsInf E S U k1 Γ₀ Θ es) (hes' : KArgsInf E S U k1 Γ₀ Θ es')
    (hees : List.Forall₂ S.DefEq es es')
    (hCR : S.DefEq C R) (hRs : R.IsRecTy w)
    (hcase : R = recCons k A₀ R_tail ∨ k ∉ R.recLabels)
    (hhit : R = recCons k A₀ R_tail → R_next = R_tail.inst (ann a A₀))
    (hextra : k ∉ R.recLabels → R_next = R)
    (hobs : ObsSort E S U k1 Γ₀ (instRevAt (rvalCons k a r) es 0) (instRevAt C es 0) P k₀)
    (ht' : LEquiv t'.erase (rvalCons k a r).erase) (hchk' : Chk E S U k1 (Θ ++ Γ₀) t' T')
    (hobs' : ObsSort E S U k1 Γ₀ (instRevAt t' es' 0) (instRevAt T' es' 0) P' k')
    (hpar : List.Forall₂ (ObsStep.Par S) P P') : k₀.ZEq k' := by
  have hCσ : S.DefEq (instRevAt C es 0) (instRevAt R es 0) := RuleSet.DefEq.instRevAt hCR es 0
  have hRσ : (instRevAt R es 0).IsRecTy w := Term.IsRecTy.instRevAt es hRs 0
  have hP_proj : ∃ l P₁, P = .proj l :: P₁ := by
    cases hobs with
    | nil hX₀ => exact absurd hCσ (hX₀.ne_isRecTy hS hL hRσ)
    | app hX₀ _ _ _ =>
      exact absurd (hCσ.symm.trans hS hL hX₀)
        (RuleSet.DefEq.isRecTy_ne_former (hd := .pi) hRσ rfl nofun (fun _ ↦ nofun) nofun)
    | fst hX₀ _ =>
      exact absurd (hCσ.symm.trans hS hL hX₀)
        (RuleSet.DefEq.isRecTy_ne_former (hd := .sigma) hRσ rfl nofun (fun _ ↦ nofun) nofun)
    | snd hX₀ _ =>
      exact absurd (hCσ.symm.trans hS hL hX₀)
        (RuleSet.DefEq.isRecTy_ne_former (hd := .sigma) hRσ rfl nofun (fun _ ↦ nofun) nofun)
    | sing hX₀ hs _ =>
      exact absurd (hCσ.symm.trans hS hL hX₀)
        (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hRσ rfl nofun (fun _ ↦ nofun)
          (fun _ e ↦ by cases e; exact hs.arity))
    | join hX₀ hj _ _ _ =>
      exact absurd (hCσ.symm.trans hS hL hX₀)
        (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hRσ rfl nofun (fun _ ↦ nofun)
          (fun _ e ↦ by cases e; exact hj.arity))
    | proj _ _ _ _ => exact ⟨_, _, rfl⟩
  obtain ⟨l, P₁, rfl⟩ := hP_proj
  cases hpar with
  | @cons _ s' _ Q hpl hpar₁ =>
    cases s' with
    | app _ | fst | snd => exact (hpl : False).elim
    | proj l' =>
      have hll : l = l' := hpl
      subst hll
      obtain ⟨W, k₁, hW, hobsW, hk₁⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
      obtain ⟨a', r', hcore, hae, hre⟩ := Term.stripAnn_rvalCons_of_lequiv ht'
      rw [hcore] at hW hobsW
      obtain ⟨hstep_hit, hstep_miss⟩ := obs_rvalCons_step hS hL hobs hCR hRs hcase
      have aux : ∀ {j : KJudgment}, Bidir E S U k1 j →
          ∀ {W₁ : Term} {k₂ : Level}, j = .chk (Θ ++ Γ₀) (rvalCons k a' r') W₁ →
          ObsSort E S U k1 Γ₀ (instRevAt (rvalCons k a' r') es' 0) (instRevAt W₁ es' 0)
            (.proj l :: Q) k₂ → k₀.ZEq k₂ := by
        intro j hc
        induction hc with
        | chkSub _ _ hinf _ => intro _ _ hj _; cases hj; cases hinf
        | @chkRvalConsHit _ _ _ _ _ _ A' R_tail' _ _ _ _ _ hCR' hR' ha' hr' =>
          intro _ _ hj hobsW'
          cases hj
          obtain ⟨_, w', _, _, _, _, _, _, hRt', hfresh'⟩ := Inf.recCons_inv hR'
          have hR's : (recCons k A' R_tail').IsRecTy w' := .cons _ _ _ hRt' hfresh'
          obtain ⟨hstep_hit', hstep_miss'⟩ :=
            obs_rvalCons_step hS hL hobsW' hCR' hR's (Or.inl rfl)
          by_cases hkl : k = l
          · rcases hcase with hReq | hnot
            · exact iha hReq hΓ rfl hes hes' hees hae ha' (hstep_hit hkl hReq)
                (hstep_hit' hkl rfl) hpar₁
            · subst hkl
              have hlab_in : k ∈ (instRevAt R es 0).recLabels := by
                cases hobs with
                | proj hX₀ hR₁ hf _ =>
                  have hRR₁ : S.DefEq (instRevAt R es 0) _ := hCσ.symm.trans hS hL hX₀
                  obtain ⟨fs_r, hfs_r, _⟩ := hRσ.exists_mkRecTy
                  obtain ⟨fs₁, rfl, _⟩ := hR₁.exists_mkRecTy
                  rw [hfs_r] at hRR₁ ⊢
                  obtain ⟨_, _, hlab, _⟩ := RuleSet.DefEq.mkRecTy_inj hRR₁
                  rw [Term.recLabels_mkRecTy, hlab, ← Term.recLabels_mkRecTy]
                  exact (Term.recFieldType?_isSome_iff _ k _).1 (by rw [hf]; rfl)
                | sing hX₀ hs _ =>
                  exact absurd (hCσ.symm.trans hS hL hX₀)
                    (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hRσ rfl nofun
                      (fun _ ↦ nofun) (fun _ e ↦ by cases e; exact hs.arity))
                | join hX₀ hj _ _ _ =>
                  exact absurd (hCσ.symm.trans hS hL hX₀)
                    (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hRσ rfl nofun
                      (fun _ ↦ nofun) (fun _ e ↦ by cases e; exact hj.arity))
              have hlab_eq : (instRevAt R es 0).recLabels = R.recLabels := by
                clear * - hRs
                induction es generalizing R with
                | nil => rfl
                | cons e es ih =>
                  rw [Term.instRevAt_cons, ih (hRs.inst e _), hRs.recLabels_inst]
              rw [hlab_eq] at hlab_in
              exact (hnot hlab_in).elim
          · exact ihr hΓ rfl hes hes' hees hre hr' (hstep_miss hkl R_next hhit hextra)
              (hstep_miss' hkl _ (fun _ ↦ rfl) (fun h ↦ (h (by simp [Term.recLabels])).elim))
              (.cons rfl hpar₁)
        | @chkRvalConsExtra _ _ _ _ _ _ _ _ _ R' _ _ _ _ _ _ hCR' _ hR's hnot' _ _ _ _ _ hr' _ _ _
            _ _ =>
          intro _ _ hj hobsW'
          cases hj
          obtain ⟨_, hstep_miss'⟩ :=
            obs_rvalCons_step (A₀ := Term.sort .zero) (R_tail := recEmpty .zero) hS hL hobsW'
              hCR' hR's (Or.inr hnot')
          by_cases hkl : k = l
          · subst hkl
            have hCσ' := RuleSet.DefEq.instRevAt hCR' es' 0
            have hRσ' := Term.IsRecTy.instRevAt es' hR's 0
            have hlab_in : k ∈ (instRevAt R' es' 0).recLabels := by
              cases hobsW' with
              | proj hX₀ hR₁ hf _ =>
                have hRR₁ : S.DefEq (instRevAt R' es' 0) _ := hCσ'.symm.trans hS hL hX₀
                obtain ⟨fs_r, hfs_r, _⟩ := hRσ'.exists_mkRecTy
                obtain ⟨fs₁, rfl, _⟩ := hR₁.exists_mkRecTy
                rw [hfs_r] at hRR₁ ⊢
                obtain ⟨_, _, hlab, _⟩ := RuleSet.DefEq.mkRecTy_inj hRR₁
                rw [Term.recLabels_mkRecTy, hlab, ← Term.recLabels_mkRecTy]
                exact (Term.recFieldType?_isSome_iff _ k _).1 (by rw [hf]; rfl)
              | sing hX₀ hs _ =>
                exact absurd (hCσ'.symm.trans hS hL hX₀)
                  (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hRσ' rfl nofun
                    (fun _ ↦ nofun) (fun _ e ↦ by cases e; exact hs.arity))
              | join hX₀ hj _ _ _ =>
                exact absurd (hCσ'.symm.trans hS hL hX₀)
                  (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hRσ' rfl nofun
                    (fun _ ↦ nofun) (fun _ e ↦ by cases e; exact hj.arity))
            have hlab_eq : (instRevAt R' es' 0).recLabels = R'.recLabels := by
              clear * - hR's
              induction es' generalizing R' with
              | nil => rfl
              | cons e es' ih =>
                rw [Term.instRevAt_cons, ih (hR's.inst e _), hR's.recLabels_inst]
            rw [hlab_eq] at hlab_in
            exact (hnot' hlab_in).elim
          · exact ihr hΓ rfl hes hes' hees hre hr' (hstep_miss hkl R_next hhit hextra)
              (hstep_miss' hkl R' (fun h ↦ (hnot' (by rw [h]; simp [Term.recLabels])).elim)
                (fun _ ↦ rfl))
              (.cons rfl hpar₁)
        | chkSing _ _ _ hC hs _ _ _ _ _ ih =>
          intro _ _ hj hobsW'
          cases hj
          have hC' := RuleSet.DefEq.instRevAt hC es' 0
          rw [Term.instRevAt_mkSing] at hC'
          exact ih rfl (hobsW'.sing_inv hS hL hC' hs)
        | chkJoin _ _ _ hC hj' _ _ _ hside _ _ _ _ ih =>
          intro _ _ hj hobsW'
          cases hj
          have hC' := RuleSet.DefEq.instRevAt hC es' 0
          rw [Term.instRevAt_mkJoin] at hC'
          obtain ⟨k₃, hT₁, hT₂, h12⟩ := hobsW'.join_inv hS hL hC' hj'
          rcases hside with rfl | rfl
          · exact ih rfl hT₁
          · exact (ih rfl hT₂).trans h12.symm
        | _ => intro _ _ hj _; cases hj
      exact (aux hW rfl hobsW).trans hk₁

/-- Arguments for the empty telescope. -/
theorem KArgsInf.nil' {k1 : Bool} {Γ : Ctx} : KArgsInf E S U k1 Γ [] [] :=
  ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩

/-- Sort agreement by judgment shape. -/
def KJudgment.SortsMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .inf Γ t T => SortsAgree E S U k1 Γ t T
  | .chk Γ t T => SortsAgree E S U k1 Γ t T
  | .sub _ _ _ => True

theorem Bidir.sortsMotive (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {j : KJudgment} (h : Bidir E S U k1 j) :
    j.SortsMotive E S U k1 := by
  induction h with
  | var hi =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    rw [Term.stripAnn_bvar_of_lequiv ht'] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | var hi' =>
      obtain rfl := Ctx.Lookup.unique hi hi'
      exact (ObsSort.zeq_of_erase hS hL hobs hobs₁ (LEquiv.refl _) (RuleSet.DefEq.refl _) hees
        hpar).trans (hk₁.trans hk₀)
  | sort hℓ =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨ℓ', hcore, hℓ'⟩ := Term.stripAnn_sort_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | sort _ =>
      have hℓ'' : ℓ' ≈ _ := hℓ'
      exact (ObsSort.zeq_of_erase hS hL hobs hobs₁ (.sort hℓ')
        (RuleSet.DefEq.of_lequiv (.sort (Level.succ_congr
          (Level.equiv_def.mpr fun ρ ↦ (Level.equiv_def.mp hℓ'' ρ).symm)))) hees hpar).trans
        (hk₁.trans hk₀)
  | const hc hlen hls =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨ls', hcore, hls'⟩ := Term.stripAnn_const_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | const hc' _ _ =>
      rw [hc] at hc'
      cases hc'
      have hsymm : Pointwise (· ≈ ·) _ ls' := Pointwise.symm
        (fun {a b} (h : a ≈ b) ↦ Level.equiv_def.mpr fun ρ ↦ (Level.equiv_def.mp h ρ).symm) hls'
      exact (ObsSort.zeq_of_erase hS hL hobs hobs₁ (.const _ hls')
        (RuleSet.DefEq.of_lequiv (LEquiv.instL_congr (LEquiv.refl _) hsymm)) hees hpar).trans
        (hk₁.trans hk₀)
  | piF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨A', B', hcore, hAe, hBe⟩ := Term.stripAnn_pi_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | piF hA' hC₁' hB' hC₂' =>
      rw [instRevAt_sort] at hobs hobs₁
      cases hobs with
      | app hX _ _ _ => exact (RuleSet.DefEq.sort_pi hX).elim
      | fst hX _ => exact (RuleSet.DefEq.sort_sigma hX).elim
      | snd hX _ => exact (RuleSet.DefEq.sort_sigma hX).elim
      | proj hX hR _ _ =>
        exact absurd hX.symm
          (RuleSet.DefEq.isRecTy_ne_former (hd := .sort) hR rfl nofun (fun _ ↦ nofun) nofun)
      | sing hX hs _ =>
        exact absurd hX.symm (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
      | join hX hj _ _ _ =>
        exact absurd hX.symm (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
      | nil hX =>
        cases hpar
        cases hobs₁ with
        | sing hX' hs' _ =>
          exact absurd hX'.symm (RuleSet.DefEq.mkSing_ne_former hs'.arity rfl nofun nofun)
        | join hX' hj' _ _ _ =>
          exact absurd hX'.symm (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
        | nil hX' =>
          obtain ⟨T₂, hB'A, hT₂⟩ := Inf.ctxConv₀ hS hL hB' (RuleSet.DefEq.of_lequiv_erase hS hL hAe)
          have hB'chk :=
            KType.chkSub (KType.sort hC₂'.levelWF) hB'A (hC₂'.subSort hS hL hT₂)
          have hz := ihB (.cons hΓ ⟨_, _, hA, hC₁⟩) (Θ := []) rfl KArgsInf.nil'
            KArgsInf.nil' .nil hBe hB'chk (.nil hC₂.toObs) (.nil (Or.inl (RuleSet.DefEq.refl _)))
            .nil
          have hk_l :=
            ObsTypeSort.zeq hS hL (Or.inl (RuleSet.DefEq.refl _)) hX (RuleSet.DefEq.refl _)
          have hk_r :=
            ObsTypeSort.zeq hS hL (Or.inl (RuleSet.DefEq.refl _)) hX' (RuleSet.DefEq.refl _)
          exact (hk_l.symm.trans ((Level.ZEq.imax hz).trans hk_r)).trans (hk₁.trans hk₀)
  | infLam hA hC hb ihA ihb =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    exact SortsAgree.lam_core hE hK hS hL ihb hΓ ⟨_, _, hA, hC⟩ hes hes' hees
      (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) hobs ht' hchk' hobs' hpar
  | infApp hf hC hpi ha ihf ihpi iha =>
    rename_i f a C A B ℓ
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨f', a', hcore, hfe, hae⟩ := Term.stripAnn_app_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | infApp hf' hC' hpi' ha' =>
      rename_i C' A' B' ℓ'
      rw [instRevAt_app, instRevAt_inst₀, instRevAt_ann] at hobs hobs₁
      have hCσ := RuleSet.DefEq.instRevAt hC es 0
      rw [instRevAt_pi, Nat.zero_add] at hCσ
      have hCσ' := RuleSet.DefEq.instRevAt hC' es' 0
      rw [instRevAt_pi, Nat.zero_add] at hCσ'
      have hobsf : ObsSort E S U k1 Γ₀ (instRevAt f es 0) (instRevAt C es 0)
          (.app (instRevAt a es 0) :: P) k :=
        .app hCσ (Chk.instRev₀ hE hes ha) (.subConv (RuleSet.DefEq.refl _))
          (hobs.congr hS hL (RuleSet.DefEq.refl _)
            (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.of_red (.annE _ _)) 0))
      have hobsf' : ObsSort E S U k1 Γ₀ (instRevAt f' es' 0) (instRevAt C' es' 0)
          (.app (instRevAt a' es' 0) :: P') k₁ :=
        .app hCσ' (Chk.instRev₀ hE hes' ha') (.subConv (RuleSet.DefEq.refl _))
          (hobs₁.congr hS hL (RuleSet.DefEq.refl _)
            (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.of_red (.annE _ _)) 0))
      have hpa : ObsStep.Par S (.app (instRevAt a es 0)) (.app (instRevAt a' es' 0)) :=
        RuleSet.DefEq.instRevAt_congr (RuleSet.DefEq.of_lequiv_erase hS hL hae).symm hees 0
      exact (ihf hΓ rfl hes hes' hees hfe (Inf.chk_self hf' (Inf.valid hE hK hS hL hΓ hf'))
        hobsf hobsf' (.cons hpa hpar)).trans (hk₁.trans hk₀)
  | sigmaF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨A', B', hcore, hAe, hBe⟩ := Term.stripAnn_sigma_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | sigmaF hA' hC₁' hB' hC₂' =>
      rw [instRevAt_sort] at hobs hobs₁
      cases hobs with
      | app hX _ _ _ => exact (RuleSet.DefEq.sort_pi hX).elim
      | fst hX _ => exact (RuleSet.DefEq.sort_sigma hX).elim
      | snd hX _ => exact (RuleSet.DefEq.sort_sigma hX).elim
      | proj hX hR _ _ =>
        exact absurd hX.symm
          (RuleSet.DefEq.isRecTy_ne_former (hd := .sort) hR rfl nofun (fun _ ↦ nofun) nofun)
      | sing hX hs _ =>
        exact absurd hX.symm (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
      | join hX hj _ _ _ =>
        exact absurd hX.symm (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
      | nil hX =>
        cases hpar
        cases hobs₁ with
        | sing hX' hs' _ =>
          exact absurd hX'.symm (RuleSet.DefEq.mkSing_ne_former hs'.arity rfl nofun nofun)
        | join hX' hj' _ _ _ =>
          exact absurd hX'.symm (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
        | nil hX' =>
          have hA'chk :=
            KType.chkSub (KType.sort hC₁'.levelWF) hA' (hC₁'.subSort hS hL (RuleSet.DefEq.refl _))
          have hz₁ := ihA hΓ (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil hAe hA'chk
            (.nil hC₁.toObs) (.nil (Or.inl (RuleSet.DefEq.refl _))) .nil
          obtain ⟨T₂, hB'A, hT₂⟩ := Inf.ctxConv₀ hS hL hB' (RuleSet.DefEq.of_lequiv_erase hS hL hAe)
          have hB'chk :=
            KType.chkSub (KType.sort hC₂'.levelWF) hB'A (hC₂'.subSort hS hL hT₂)
          have hz₂ := ihB (.cons hΓ ⟨_, _, hA, hC₁⟩) (Θ := []) rfl KArgsInf.nil'
            KArgsInf.nil' .nil hBe hB'chk (.nil hC₂.toObs) (.nil (Or.inl (RuleSet.DefEq.refl _)))
            .nil
          have hk_l :=
            ObsTypeSort.zeq hS hL (Or.inl (RuleSet.DefEq.refl _)) hX (RuleSet.DefEq.refl _)
          have hk_r :=
            ObsTypeSort.zeq hS hL (Or.inl (RuleSet.DefEq.refl _)) hX' (RuleSet.DefEq.refl _)
          exact (hk_l.symm.trans ((Level.ZEq.max hz₁ hz₂).trans hk_r)).trans (hk₁.trans hk₀)
  | infFst hp hC hsig ihp ihsig =>
    rename_i p C A B ℓ
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨p', hcore, hpe⟩ := Term.stripAnn_fst_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | infFst hp' hC' hsig' =>
      rw [instRevAt_fst] at hobs hobs₁
      have hCσ := RuleSet.DefEq.instRevAt hC es 0
      rw [instRevAt_sigma, Nat.zero_add] at hCσ
      have hCσ' := RuleSet.DefEq.instRevAt hC' es' 0
      rw [instRevAt_sigma, Nat.zero_add] at hCσ'
      exact (ihp hΓ rfl hes hes' hees hpe (Inf.chk_self hp' (Inf.valid hE hK hS hL hΓ hp'))
        (.fst hCσ hobs) (.fst hCσ' hobs₁) (.cons trivial hpar)).trans (hk₁.trans hk₀)
  | infSnd hp hC hsig ihp ihsig =>
    rename_i p C A B ℓ
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨p', hcore, hpe⟩ := Term.stripAnn_snd_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | infSnd hp' hC' hsig' =>
      rw [instRevAt_snd, instRevAt_inst₀, instRevAt_fst] at hobs hobs₁
      have hCσ := RuleSet.DefEq.instRevAt hC es 0
      rw [instRevAt_sigma, Nat.zero_add] at hCσ
      have hCσ' := RuleSet.DefEq.instRevAt hC' es' 0
      rw [instRevAt_sigma, Nat.zero_add] at hCσ'
      exact (ihp hΓ rfl hes hes' hees hpe (Inf.chk_self hp' (Inf.valid hE hK hS hL hΓ hp'))
        (.snd hCσ hobs) (.snd hCσ' hobs₁) (.cons trivial hpar)).trans (hk₁.trans hk₀)
  | idF hA hC ha hb ihA iha ihb =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨A', a', b', hcore, hAe, hae, hbe⟩ := Term.stripAnn_ident_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | idF _ _ _ _ =>
      exact (ObsSort.zeq_of_erase hS hL hobs hobs₁ (.ident hAe hae hbe) (RuleSet.DefEq.refl _)
        hees hpar).trans (hk₁.trans hk₀)
  | infJ hCm hT hM ha hd hb hp ihCm ihM iha ihd ihb ihp =>
    rename_i am Cm dm bm pm _ _ _ _
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨a', C', d', b', p', hcore, hae, hCe, hde, hbe, hpe⟩ :=
      Term.stripAnn_jelim_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | infJ _ _ _ _ _ _ _ =>
      exact (ObsSort.zeq_of_erase hS hL hobs hobs₁ (.jelim hae hCe hde hbe hpe)
        (RuleSet.DefEq.of_lequiv_erase hS hL (a := app (app C' b') p') (b := app (app Cm bm) pm)
          (.app (.app hCe hbe) hpe)).symm hees hpar).trans
        (hk₁.trans hk₀)
  | infAnn hA hC ha ihA iha =>
    rename_i a A _ _
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hobs₁ := hobs.congr hS hL (u' := instRevAt a es 0)
      (by rw [instRevAt_ann]; exact RuleSet.DefEq.of_red (.annE _ _)) (RuleSet.DefEq.refl _)
    exact iha hΓ rfl hes hes' hees ht' hchk' hobs₁ hobs' hpar
  | recEmptyF _ _ =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨w', hcore, hw'⟩ := Term.stripAnn_recEmpty_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | recEmptyF _ _ =>
      have hw'' : w' ≈ _ := hw'
      exact (ObsSort.zeq_of_erase hS hL hobs hobs₁ (.recEmpty hw')
        (RuleSet.DefEq.of_lequiv (.sort (Level.succ_congr (Level.succ_congr
          (Level.equiv_def.mpr fun ρ ↦ (Level.equiv_def.mp hw'' ρ).symm))))) hees hpar).trans
        (hk₁.trans hk₀)
  | recConsF _ _ _ _ _ _ _ _ _ =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨A', R', hcore, _, _⟩ := Term.stripAnn_recCons_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | recConsF _ _ _ _ _ _ _ =>
      rw [instRevAt_sort] at hobs hobs₁
      cases hobs with
      | app hX _ _ _ => exact (RuleSet.DefEq.sort_pi hX).elim
      | fst hX _ => exact (RuleSet.DefEq.sort_sigma hX).elim
      | snd hX _ => exact (RuleSet.DefEq.sort_sigma hX).elim
      | proj hX hR _ _ =>
        exact absurd hX.symm
          (RuleSet.DefEq.isRecTy_ne_former (hd := .sort) hR rfl nofun (fun _ ↦ nofun) nofun)
      | sing hX hs _ =>
        exact absurd hX.symm (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
      | join hX hj _ _ _ =>
        exact absurd hX.symm (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
      | nil hX =>
        cases hpar
        cases hobs₁ with
        | sing hX' hs' _ =>
          exact absurd hX'.symm (RuleSet.DefEq.mkSing_ne_former hs'.arity rfl nofun nofun)
        | join hX' hj' _ _ _ =>
          exact absurd hX'.symm (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
        | nil hX' =>
          have hk_l :=
            ObsTypeSort.zeq hS hL (Or.inl (RuleSet.DefEq.refl _)) hX (RuleSet.DefEq.refl _)
          have hk_r :=
            ObsTypeSort.zeq hS hL (Or.inl (RuleSet.DefEq.refl _)) hX' (RuleSet.DefEq.refl _)
          exact (hk_l.symm.trans ((Level.ZEq.succ _ _).trans hk_r)).trans (hk₁.trans hk₀)
  | @infProj Γ r C R A l w _ hr hCR _ hRs hf ihr _ =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨r', hcore, hre⟩ := Term.stripAnn_proj_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | @infProj _ _ C' R' _ _ _ _ hr' hCR' _ hR's hf' =>
      rw [instRevAt_proj] at hobs hobs₁
      have hCσ := RuleSet.DefEq.instRevAt hCR es 0
      have hRσ := Term.IsRecTy.instRevAt es hRs 0
      have hfσ : recFieldType? (instRevAt r es 0) l (instRevAt R es 0) =
          some (instRevAt A es 0) := by
        rw [Term.recFieldType?_instRevAt es r l hRs 0, hf]; rfl
      have hCσ' := RuleSet.DefEq.instRevAt hCR' es' 0
      have hRσ' := Term.IsRecTy.instRevAt es' hR's 0
      have hfσ' : recFieldType? (instRevAt r' es' 0) l (instRevAt R' es' 0) =
          some (instRevAt A₀ es' 0) := by
        rw [Term.recFieldType?_instRevAt es' r' l hR's 0, hf']; rfl
      exact (ihr hΓ rfl hes hes' hees hre (Inf.chk_self hr' (Inf.valid hE hK hS hL hΓ hr'))
        (.proj hCσ hRσ hfσ hobs) (.proj hCσ' hRσ' hfσ' hobs₁) (.cons rfl hpar)).trans
        (hk₁.trans hk₀)
  | chkLam hC hD hCpi hpi hA hC' hAA' hb ihC ihpi ihA ihb =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    exact SortsAgree.lam_core hE hK hS hL ihb hΓ ⟨_, _, hA, hC'⟩ hes hes' hees hAA'
      (RuleSet.DefEq.instRevAt hCpi es 0) hobs ht' hchk' hobs' hpar
  | chkPair hC hD hCsig hsig ha hb ihC ihsig iha ihb =>
    rename_i a b C D A B ℓ₀ ℓ
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨a', b', hcore, hae, hbe⟩ := Term.stripAnn_pair_of_lequiv ht'
    rw [hcore] at hW hobsW
    have aux : ∀ {j : KJudgment}, Bidir E S U k1 j →
        ∀ {W₁ : Term} {k₁ : Level}, j = .chk (Θ ++ Γ₀) (pair a' b') W₁ →
        ObsSort E S U k1 Γ₀ (instRevAt (pair a' b') es' 0) (instRevAt W₁ es' 0) P' k₁ →
        k.ZEq k₁ := by
      intro j hc
      induction hc with
      | chkSub _ _ hinf _ => intro _ _ hj _; cases hj; cases hinf
      | chkSing _ _ _ hC' hs _ _ _ _ _ ih =>
        intro _ _ hj hobsW'
        cases hj
        have hC'' := RuleSet.DefEq.instRevAt hC' es' 0
        rw [Term.instRevAt_mkSing] at hC''
        exact ih rfl (hobsW'.sing_inv hS hL hC'' hs)
      | chkJoin _ _ _ hC' hj' _ _ _ hside _ _ _ _ ih =>
        intro _ _ hj hobsW'
        cases hj
        have hC'' := RuleSet.DefEq.instRevAt hC' es' 0
        rw [Term.instRevAt_mkJoin] at hC''
        obtain ⟨k₂, hT₁, hT₂, h12⟩ := hobsW'.join_inv hS hL hC'' hj'
        rcases hside with rfl | rfl
        · exact ih rfl hT₁
        · exact (ih rfl hT₂).trans h12.symm
      | @chkPair _ _ _ _ _ A' B' _ _ _ _ hCsig' _ ha' hb' =>
        intro _ k₁ hj hobsW'
        cases hj
        rw [instRevAt_pair] at hobs hobsW'
        have hCσ := RuleSet.DefEq.instRevAt hCsig es 0
        rw [instRevAt_sigma, Nat.zero_add] at hCσ
        have hWσ := RuleSet.DefEq.instRevAt hCsig' es' 0
        rw [instRevAt_sigma, Nat.zero_add] at hWσ
        cases hobs with
        | nil hX => exact absurd hCσ (hX.ne_former hS hL rfl nofun nofun nofun)
        | app hX _ _ _ => exact (RuleSet.DefEq.pi_sigma (hX.symm.trans hS hL hCσ)).elim
        | proj hX hR _ _ =>
          exact absurd (hX.symm.trans hS hL hCσ)
            (RuleSet.DefEq.isRecTy_ne_former (hd := .sigma) hR rfl nofun (fun _ ↦ nofun) nofun)
        | sing hX hs _ =>
          exact absurd (hX.symm.trans hS hL hCσ)
            (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
        | join hX hj' _ _ _ =>
          exact absurd (hX.symm.trans hS hL hCσ)
            (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
        | @fst _ _ A₁ B₁ P₁ _ hX hrest =>
          cases hpar with
          | @cons _ _ _ Q hpc hpar₁ =>
            cases hobsW' with
            | app _ _ _ _ => exact (hpc : False).elim
            | snd _ _ => exact (hpc : False).elim
            | proj _ _ _ _ => exact (hpc : False).elim
            | sing hX' hs' _ =>
              exact absurd (hX'.symm.trans hS hL hWσ)
                (RuleSet.DefEq.mkSing_ne_former hs'.arity rfl nofun nofun)
            | join hX' hj' _ _ _ =>
              exact absurd (hX'.symm.trans hS hL hWσ)
                (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
            | @fst _ _ A₁' B₁' _ _ hX' hrest' =>
              obtain ⟨hA₁, _⟩ := RuleSet.DefEq.sigma_inj (hCσ.symm.trans hS hL hX)
              obtain ⟨hA₁', _⟩ := RuleSet.DefEq.sigma_inj (hWσ.symm.trans hS hL hX')
              exact iha hΓ rfl hes hes' hees hae ha'
                (hrest.congr hS hL (RuleSet.DefEq.of_red (.fstPair _ _)) hA₁.symm)
                (hrest'.congr hS hL (RuleSet.DefEq.of_red (.fstPair _ _)) hA₁'.symm)
                hpar₁
        | @snd _ _ A₁ B₁ P₁ _ hX hrest =>
          cases hpar with
          | @cons _ _ _ Q hpc hpar₁ =>
            cases hobsW' with
            | app _ _ _ _ => exact (hpc : False).elim
            | fst _ _ => exact (hpc : False).elim
            | proj _ _ _ _ => exact (hpc : False).elim
            | sing hX' hs' _ =>
              exact absurd (hX'.symm.trans hS hL hWσ)
                (RuleSet.DefEq.mkSing_ne_former hs'.arity rfl nofun nofun)
            | join hX' hj' _ _ _ =>
              exact absurd (hX'.symm.trans hS hL hWσ)
                (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
            | @snd _ _ A₁' B₁' _ _ hX' hrest' =>
              obtain ⟨_, hB₁⟩ := RuleSet.DefEq.sigma_inj (hCσ.symm.trans hS hL hX)
              obtain ⟨_, hB₁'⟩ := RuleSet.DefEq.sigma_inj (hWσ.symm.trans hS hL hX')
              have hfa : S.DefEq (Term.fst (pair (instRevAt a es 0) (instRevAt b es 0)))
                  (ann (instRevAt a es 0) (instRevAt A es 0)) :=
                (RuleSet.DefEq.of_red (.fstPair _ _)).trans hS hL
                  (RuleSet.DefEq.of_red (.annE _ _)).symm
              have hfa' : S.DefEq (Term.fst (pair (instRevAt a' es' 0) (instRevAt b' es' 0)))
                  (ann (instRevAt a' es' 0) (instRevAt A' es' 0)) :=
                (RuleSet.DefEq.of_red (.fstPair _ _)).trans hS hL
                  (RuleSet.DefEq.of_red (.annE _ _)).symm
              have hobsb : ObsSort E S U k1 Γ₀ (instRevAt b es 0)
                  (instRevAt (B.inst (ann a A)) es 0) P₁ k := by
                rw [instRevAt_inst₀, instRevAt_ann]
                exact hrest.congr hS hL (RuleSet.DefEq.of_red (.sndPair _ _))
                  (RuleSet.DefEq.inst hB₁.symm hfa 0)
              have hobsb' : ObsSort E S U k1 Γ₀ (instRevAt b' es' 0)
                  (instRevAt (B'.inst (ann a' A')) es' 0) Q k₁ := by
                rw [instRevAt_inst₀, instRevAt_ann]
                exact hrest'.congr hS hL (RuleSet.DefEq.of_red (.sndPair _ _))
                  (RuleSet.DefEq.inst hB₁'.symm hfa' 0)
              exact ihb hΓ rfl hes hes' hees hbe hb' hobsb hobsb' hpar₁
      | _ => intro _ _ hj _; cases hj
    exact (aux hW rfl hobsW).trans hk₀
  | chkRefl hC hD hCid hid ha hxa hay ihC ihid iha =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hCσ := RuleSet.DefEq.instRevAt hCid es 0
    rw [instRevAt_ident] at hCσ
    exact (ObsSort.not_ident hS hL hobs hCσ).elim
  | chkRvalEmpty _ _ _ hCe _ _ =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hCσ := RuleSet.DefEq.instRevAt hCe es 0
    rw [instRevAt_recEmpty] at hCσ
    exact (ObsSort.not_recEmpty hS hL hobs hCσ).elim
  | @chkRvalConsHit Γ l a r C D A R ℓ₀ w _ _ _ hCR hR _ _ _ _ iha ihr =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨_, w', _, _, _, _, _, _, hRt, hfresh⟩ := Inf.recCons_inv hR
    exact SortsAgree.rvalCons_core hE hS hL (fun _ ↦ iha) ihr hΓ hes hes' hees hCR
      (.cons l A R hRt hfresh) (Or.inl rfl) (fun _ ↦ rfl)
      (fun h ↦ (h (by simp [Term.recLabels])).elim) hobs ht' hchk' hobs' hpar
  | @chkRvalConsExtra Γ l a r C D T T₀ UT R ℓ₀ u w _ _ _ hCR _ hRs hnot _ _ _ _ _ _ _ _ _ _ ihr =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    exact SortsAgree.rvalCons_core hE hS hL (A₀ := Term.sort .zero) (R_tail := recEmpty w)
      (fun h ↦ (hnot (by rw [h]; simp [Term.recLabels])).elim) ihr hΓ hes hes' hees hCR hRs
      (Or.inr hnot) (fun h ↦ (hnot (by rw [h]; simp [Term.recLabels])).elim) (fun _ ↦ rfl)
      hobs ht' hchk' hobs' hpar
  | chkClassMem hk _ _ hC hc _ =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hCσ := RuleSet.DefEq.instRevAt hC es 0
    rw [instRevAt_const] at hCσ
    obtain ⟨rfl, hk_one⟩ := hobs.cls_inv hS hL hk hCσ hc.kgCls
    cases hpar
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨ls', hcore, hls'⟩ := Term.stripAnn_const_of_lequiv ht'
    have hls_nil : ls' = [] := List.eq_nil_of_length_eq_zero hls'.1
    subst hls_nil
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | const hc' _ _ =>
      rw [hc.type?_class] at hc'
      cases hc'
      simp only [Term.instL, instRevAt_sort] at hobs₁
      cases hobs₁ with
      | nil hX' =>
        have hk_r :=
          ObsTypeSort.zeq hS hL (Or.inl (RuleSet.DefEq.refl _)) hX' (RuleSet.DefEq.refl _)
        exact (hk_one.trans hk_r).trans (hk₁.trans hk₀)
      | sing hX' hs' _ =>
        exact absurd hX'.symm (RuleSet.DefEq.mkSing_ne_former hs'.arity rfl nofun nofun)
      | join hX' hj' _ _ _ =>
        exact absurd hX'.symm (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
  | chkSub hB hD ha hsub ihB iha ihsub =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨k₁, hobs₁, hk₁⟩ := ObsSort.sub hS hL (SubK.instRev₀ hE hes hsub) hobs
    exact hk₁.symm.trans (iha hΓ rfl hes hes' hees ht' hchk' hobs₁ hobs' hpar)
  | chkSing _ _ _ hC hs _ _ _ _ _ iha =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hC' := RuleSet.DefEq.instRevAt hC es 0
    rw [Term.instRevAt_mkSing] at hC'
    exact iha hΓ rfl hes hes' hees ht' hchk' (hobs.sing_inv hS hL hC' hs) hobs' hpar
  | chkJoin _ _ _ hC hj _ _ _ hside _ _ _ _ iha =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hC' := RuleSet.DefEq.instRevAt hC es 0
    rw [Term.instRevAt_mkJoin] at hC'
    obtain ⟨k₂, hT₁, hT₂, h12⟩ := hobs.join_inv hS hL hC' hj
    rcases hside with rfl | rfl
    · exact iha hΓ rfl hes hes' hees ht' hchk' hT₁ hobs' hpar
    · exact h12.trans (iha hΓ rfl hes hes' hees ht' hchk' hT₂ hobs' hpar)
  | subConv _ => trivial
  | subCum _ _ _ _ _ => trivial
  | subPi _ _ _ _ _ _ _ _ _ _ => trivial
  | subRec => trivial
  | subClassSet => trivial
  | subClassEnt _ _ _ _ => trivial
  | subClassSub _ _ _ _ => trivial
  | subClassVar => trivial
  | subRef => trivial
  | subJoinI => trivial
  | subJoinL => trivial
  | subSing => trivial

/-! ### Corollaries -/

/-- Two types of K₀ whose erasures are equal up to level equivalence, checked against universes,
are checked against universes that are zero together. -/
theorem Chk.sort_zeq (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Γ : Ctx} {A A' : Term} {m m' : Level}
    (hΓ : KWfCtx E S U k1 Γ) (h : Chk E S U k1 Γ A (sort m))
    (h' : Chk E S U k1 Γ A' (sort m')) (he : LEquiv A'.erase A.erase) : m.ZEq m' :=
  Bidir.sortsMotive hE hK hS hL h hΓ (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil he h'
    (.nil (Or.inl (RuleSet.DefEq.refl _))) (.nil (Or.inl (RuleSet.DefEq.refl _))) .nil

/-- Two types of K₀/K₁ whose erasures are equal up to level equivalence infer observable sorts
that are zero together. -/
theorem Inf.obsTypeSort_zeq (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Γ : Ctx} {A A' D D' : Term} {m m' : Level}
    (hΓ : KWfCtx E S U k1 Γ) (h : Inf E S U k1 Γ A D) (hD : ObsTypeSort E S k1 D m)
    (h' : Inf E S U k1 Γ A' D') (hD' : ObsTypeSort E S k1 D' m')
    (he : LEquiv A'.erase A.erase) : m.ZEq m' :=
  Bidir.sortsMotive hE hK hS hL h hΓ (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil he
    (Inf.chk_self h' (Inf.valid hE hK hS hL hΓ h')) (.nil hD) (.nil hD') .nil

/-- Two types of K₀/K₁ whose erasures are equal up to level equivalence infer universes (or
`Class` at level `1`) that are zero together. -/
theorem Inf.typeSort_zeq (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Γ : Ctx} {A A' D D' : Term} {m m' : Level}
    (hΓ : KWfCtx E S U k1 Γ) (h : Inf E S U k1 Γ A D) (hD : E.TypeSort S U k1 D m)
    (h' : Inf E S U k1 Γ A' D') (hD' : E.TypeSort S U k1 D' m')
    (he : LEquiv A'.erase A.erase) : m.ZEq m' :=
  Inf.obsTypeSort_zeq hE hK hS hL hΓ h hD.toObs h' hD'.toObs he

/-- Two types of K₀ whose erasures are equal up to level equivalence infer universes that are
zero together. -/
theorem Inf.sort_zeq (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Γ : Ctx} {A A' D D' : Term} {m m' : Level}
    (hΓ : KWfCtx E S U k1 Γ) (h : Inf E S U k1 Γ A D) (hD : S.DefEq D (sort m))
    (h' : Inf E S U k1 Γ A' D') (hD' : S.DefEq D' (sort m'))
    (he : LEquiv A'.erase A.erase) : m.ZEq m' :=
  Bidir.sortsMotive hE hK hS hL h hΓ (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil he
    (Inf.chk_self h' (Inf.valid hE hK hS hL hΓ h')) (.nil (Or.inl hD)) (.nil (Or.inl hD')) .nil

/-! ### Joinable types -/

/-- A step of erased reduction: a step followed by the erasure of the reduct. -/
def RuleSet.ERed (S : RuleSet) (u v : Term) : Prop :=
  ∃ w, S.Red u w ∧ w.erase = v

/-- Rules compatible with erasure: the erasure of a redex is a redex whose reduct has the erasure
of the original reduct. -/
def RuleSet.EraseCompat (S : RuleSet) : Prop :=
  ∀ {t u : Term}, S.R t u → ∃ u', S.R t.erase u' ∧ u'.erase = u.erase

theorem Term.LEquiv.erase : ∀ {t t' : Term}, LEquiv t t' → LEquiv t.erase t'.erase
  | _, _, .bvar i => .bvar i
  | _, _, .sort h => .sort h
  | _, _, .const c h => .const c h
  | _, _, .pi h₁ h₂ => .pi h₁.erase h₂.erase
  | _, _, .lam h₁ h₂ => .lam h₁.erase h₂.erase
  | _, _, .app h₁ h₂ => .app h₁.erase h₂.erase
  | _, _, .sigma h₁ h₂ => .sigma h₁.erase h₂.erase
  | _, _, .pair h₁ h₂ => .pair h₁.erase h₂.erase
  | _, _, .fst h => .fst h.erase
  | _, _, .snd h => .snd h.erase
  | _, _, .ident h₁ h₂ h₃ => .ident h₁.erase h₂.erase h₃.erase
  | _, _, .reflC h => .reflC h.erase
  | _, _, .jelim h₀ h₁ h₂ h₃ h₄ => .jelim h₀.erase h₁.erase h₂.erase h₃.erase h₄.erase
  | _, _, .ann h _ => h.erase
  | _, _, .recEmpty h => .recEmpty h
  | _, _, .recCons l h₁ h₂ => .recCons l h₁.erase h₂.erase
  | _, _, .rvalEmpty => .rvalEmpty
  | _, _, .rvalCons l h₁ h₂ => .rvalCons l h₁.erase h₂.erase
  | _, _, .proj l h => .proj l h.erase

namespace RuleSet

variable {S : RuleSet}

/-- Erased reduction under a context that commutes with erasure. -/
theorem ERed.map {F G : Term → Term} (hred : ∀ {u w}, S.Red u w → S.Red (F u) (F w))
    (herase : ∀ w, (F w).erase = G w.erase) {u v : Term} (h : S.ERed u v) :
    S.ERed (F u) (G v) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨F w, hred hw, herase w⟩

theorem ERedStar.map {F : Term → Term} (hred : ∀ {u w}, S.Red u w → S.Red (F u) (F w))
    (herase : ∀ w, (F w).erase = F w.erase) {u v : Term}
    (h : Relation.ReflTransGen S.ERed u v) : Relation.ReflTransGen S.ERed (F u) (F v) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (ERed.map hred herase hstep)

/-- A step of a term is a sequence of erased steps of its erasure, for rules compatible with
erasure: a redex erases to a redex, and a step inside an annotation is a step of the annotated
term or vanishes. -/
theorem Red.ered (hC : S.EraseCompat) {a b : Term} (h : S.Red a b) :
    Relation.ReflTransGen S.ERed a.erase b.erase := by
  induction h with
  | beta A b a =>
    exact .single ⟨_, .beta _ _ _, by rw [erase_inst, erase_erase, erase_erase, erase_inst]⟩
  | fstPair a b => exact .single ⟨_, .fstPair _ _, erase_erase _⟩
  | sndPair a b => exact .single ⟨_, .sndPair _ _, erase_erase _⟩
  | annE a A => exact .refl
  | jRefl _ _ _ _ _ => exact .single ⟨_, .jRefl _ _ _ _ _, erase_erase _⟩
  | rule hr =>
    obtain ⟨u', hu', he⟩ := hC hr
    exact .single ⟨u', .rule hu', he⟩
  | pi₁ _ ih => exact (ERedStar.map (F := fun x ↦ pi x _) .pi₁
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | pi₂ _ ih => exact (ERedStar.map (F := fun x ↦ pi _ x) .pi₂
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | lam₁ _ ih => exact (ERedStar.map (F := fun x ↦ lam x _) .lam₁
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | lam₂ _ ih => exact (ERedStar.map (F := fun x ↦ lam _ x) .lam₂
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | app₁ _ ih => exact (ERedStar.map (F := fun x ↦ app x _) .app₁
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | app₂ _ ih => exact (ERedStar.map (F := fun x ↦ app _ x) .app₂
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | sigma₁ _ ih => exact (ERedStar.map (F := fun x ↦ sigma x _) .sigma₁
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | sigma₂ _ ih => exact (ERedStar.map (F := fun x ↦ sigma _ x) .sigma₂
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | pair₁ _ ih => exact (ERedStar.map (F := fun x ↦ pair x _) .pair₁
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | pair₂ _ ih => exact (ERedStar.map (F := fun x ↦ pair _ x) .pair₂
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | fst₁ _ ih => exact (ERedStar.map (F := fun x ↦ Term.fst x) .fst₁
      (fun w ↦ by simp [Term.erase]) ih)
  | snd₁ _ ih => exact (ERedStar.map (F := fun x ↦ Term.snd x) .snd₁
      (fun w ↦ by simp [Term.erase]) ih)
  | ident₁ _ ih => exact (ERedStar.map (F := fun x ↦ ident x _ _) .ident₁
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | ident₂ _ ih => exact (ERedStar.map (F := fun x ↦ ident _ x _) .ident₂
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | ident₃ _ ih => exact (ERedStar.map (F := fun x ↦ ident _ _ x) .ident₃
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | refl₁ _ ih => exact (ERedStar.map (F := fun x ↦ Term.refl x) .refl₁
      (fun w ↦ by simp [Term.erase]) ih)
  | jelim₀ _ ih => exact (ERedStar.map (F := fun x ↦ jelim x _ _ _ _) .jelim₀
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | jelim₁ _ ih => exact (ERedStar.map (F := fun x ↦ jelim _ x _ _ _) .jelim₁
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | jelim₂ _ ih => exact (ERedStar.map (F := fun x ↦ jelim _ _ x _ _) .jelim₂
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | jelim₃ _ ih => exact (ERedStar.map (F := fun x ↦ jelim _ _ _ x _) .jelim₃
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | jelim₄ _ ih => exact (ERedStar.map (F := fun x ↦ jelim _ _ _ _ x) .jelim₄
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | ann₁ _ ih => exact ih
  | ann₂ _ _ => exact .refl
  | projHit l a r => exact .single ⟨_, .projHit l _ _, erase_erase _⟩
  | projMiss hne a r =>
    exact .single ⟨_, .projMiss hne _ _, by simp only [Term.erase, erase_erase]⟩
  | recCons₁ _ ih => exact (ERedStar.map (F := fun x ↦ recCons _ x _) .recCons₁
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | recCons₂ _ ih => exact (ERedStar.map (F := fun x ↦ recCons _ _ x) .recCons₂
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | rvalCons₁ _ ih => exact (ERedStar.map (F := fun x ↦ rvalCons _ x _) .rvalCons₁
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | rvalCons₂ _ ih => exact (ERedStar.map (F := fun x ↦ rvalCons _ _ x) .rvalCons₂
      (fun w ↦ by simp [Term.erase, erase_erase]) ih)
  | proj₁ _ ih => exact (ERedStar.map (F := fun x ↦ Term.proj x _) .proj₁
      (fun w ↦ by simp [Term.erase]) ih)

theorem RedStar.ered (hC : S.EraseCompat) {a b : Term} (h : S.RedStar a b) :
    Relation.ReflTransGen S.ERed a.erase b.erase := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (Red.ered hC hstep)

end RuleSet

/-- Many steps of a relation that preserves inference up to joinability preserve it. -/
theorem Inf.relStar (hS : S.Stable) (hL : S.LevelCompat) {R : Ctx → Term → Term → Prop}
    (hsr : ∀ {Γ : Ctx} {t T t' : Term}, KWfCtx E S U k1 Γ → Inf E S U k1 Γ t T →
      R Γ t t' → ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' T)
    {Γ : Ctx} {t T t' : Term} (hΓ : KWfCtx E S U k1 Γ) (h : Inf E S U k1 Γ t T)
    (hst : Relation.ReflTransGen (R Γ) t t') : ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' T := by
  induction hst with
  | refl => exact ⟨T, h, RuleSet.DefEq.refl _⟩
  | tail _ hstep ih =>
    obtain ⟨T₁, h₁, hT₁⟩ := ih
    obtain ⟨T₂, h₂, hT₂⟩ := hsr hΓ h₁ hstep
    exact ⟨T₂, h₂, hT₂.trans hS hL hT₁⟩

/-- Erased reduction of the erasure of an inferring term lifts to annotated reduction from the
term, for an annotated reduction `R` whose steps preserve inference and to which erased steps
lift. -/
theorem Inf.lift_ered (hS : S.Stable) (hL : S.LevelCompat) {Sₑ : RuleSet}
    {R : Ctx → Term → Term → Prop}
    (hlift : ∀ {Γ : Ctx} {t T s : Term}, KWfCtx E S U k1 Γ → Inf E S U k1 Γ t T →
      Sₑ.Red t.erase s → ∃ t', Relation.ReflTransGen (R Γ) t t' ∧ t'.erase = s.erase)
    (hsr : ∀ {Γ : Ctx} {t T t' : Term}, KWfCtx E S U k1 Γ → Inf E S U k1 Γ t T →
      R Γ t t' → ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' T)
    {Γ : Ctx} {t T v : Term} (hΓ : KWfCtx E S U k1 Γ) (h : Inf E S U k1 Γ t T)
    (hv : Relation.ReflTransGen Sₑ.ERed t.erase v) :
    ∃ t' T', Relation.ReflTransGen (R Γ) t t' ∧ t'.erase = v ∧ Inf E S U k1 Γ t' T' ∧
      S.DefEq T' T := by
  induction hv with
  | refl => exact ⟨t, T, .refl, rfl, h, RuleSet.DefEq.refl _⟩
  | tail _ hstep ih =>
    obtain ⟨t₁, T₁, hst₁, he₁, h₁, hT₁⟩ := ih
    obtain ⟨w, hw, rfl⟩ := hstep
    obtain ⟨t₂, hst₂, he₂⟩ := hlift hΓ h₁ (by rw [he₁]; exact hw)
    obtain ⟨T₂, h₂, hT₂⟩ := Inf.relStar hS hL hsr hΓ h₁ hst₂
    exact ⟨t₂, T₂, hst₁.trans hst₂, he₂, h₂, hT₂.trans hS hL hT₁⟩

/-- Sort agreement for joinable types (with observable sorts, covering both universes and
`Class`). -/
theorem Inf.typeSort_zeq_of_defEq (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Sₑ : RuleSet} (hC : Sₑ.EraseCompat) {R : Ctx → Term → Term → Prop}
    (hlift : ∀ {Γ : Ctx} {t T s : Term}, KWfCtx E S U k1 Γ → Inf E S U k1 Γ t T →
      Sₑ.Red t.erase s → ∃ t', Relation.ReflTransGen (R Γ) t t' ∧ t'.erase = s.erase)
    (hsr : ∀ {Γ : Ctx} {t T t' : Term}, KWfCtx E S U k1 Γ → Inf E S U k1 Γ t T →
      R Γ t t' → ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' T)
    {Γ : Ctx} {A B D D' : Term} {m n : Level} (hΓ : KWfCtx E S U k1 Γ)
    (hA : Inf E S U k1 Γ A D) (hD : ObsTypeSort E S k1 D m)
    (hB : Inf E S U k1 Γ B D') (hD' : ObsTypeSort E S k1 D' n) (hAB : Sₑ.DefEq A B) :
    m.ZEq n := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hAB
  obtain ⟨A₁, D₁, -, hA₁e, hA₁, hD₁⟩ :=
    Inf.lift_ered (Sₑ := Sₑ) hS hL hlift hsr hΓ hA (RuleSet.RedStar.ered hC hx)
  obtain ⟨B₁, D₂, -, hB₁e, hB₁, hD₂⟩ :=
    Inf.lift_ered (Sₑ := Sₑ) hS hL hlift hsr hΓ hB (RuleSet.RedStar.ered hC hy)
  exact Inf.obsTypeSort_zeq hE hK hS hL hΓ hA₁ (hD.congr hS hL hD₁.symm)
    hB₁ (hD'.congr hS hL hD₂.symm) (by rw [hA₁e, hB₁e]; exact hxy.erase.symm)

/-- Sort agreement for joinable types: joinable types infer universes that are zero together,
when the rules `Sₑ` of the joinability are compatible with erasure and their erased steps lift
to annotated steps that preserve inference. -/
theorem Inf.sort_zeq_of_defEq (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Sₑ : RuleSet} (hC : Sₑ.EraseCompat) {R : Ctx → Term → Term → Prop}
    (hlift : ∀ {Γ : Ctx} {t T s : Term}, KWfCtx E S U k1 Γ → Inf E S U k1 Γ t T →
      Sₑ.Red t.erase s → ∃ t', Relation.ReflTransGen (R Γ) t t' ∧ t'.erase = s.erase)
    (hsr : ∀ {Γ : Ctx} {t T t' : Term}, KWfCtx E S U k1 Γ → Inf E S U k1 Γ t T →
      R Γ t t' → ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' T)
    {Γ : Ctx} {A B D D' : Term} {m n : Level} (hΓ : KWfCtx E S U k1 Γ)
    (hA : Inf E S U k1 Γ A D) (hD : S.DefEq D (sort m))
    (hB : Inf E S U k1 Γ B D') (hD' : S.DefEq D' (sort n)) (hAB : Sₑ.DefEq A B) :
    m.ZEq n :=
  Inf.typeSort_zeq_of_defEq hE hK hS hL hC hlift hsr hΓ hA (Or.inl hD) hB (Or.inl hD') hAB

/-- The rules of an environment are compatible with erasure: a `δ`-redex is a constant, and the
erasure of an `ι`-redex is an `ι`-redex whose reduct has the erasure of the original reduct. -/
theorem Env.rules_eraseCompat (E : Env) : E.rules.EraseCompat := by
  rintro t u (⟨c, ls, body, hb, hcl, rfl, rfl⟩ | ⟨d, hin, hcl, hdist, hι⟩)
  · exact ⟨_, Or.inl ⟨c, ls, body, hb, hcl, rfl, rfl⟩, rfl⟩
  · obtain ⟨ls, k₀, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, hps', has, rfl, rfl⟩ :=
      hι
    refine ⟨((d.template (d.ctors[k₀]'hk) k₀).instL ls).instRev
      (ps.map erase ++ C.erase :: ms.map erase ++
        d.forceFields (d.ctors[k₀]'hk) (is.map erase) (as.map erase)),
      Or.inr ⟨d, hin, hcl, hdist, ls, k₀, hk, ps.map erase, C.erase, ms.map erase, is.map erase,
        ls', ps'.map erase, as.map erase, hls, by simpa using hps, by simpa using hms,
        by simpa using his, by simpa using hps', by simpa using has, ?_, rfl⟩, ?_⟩
    · simp [erase_mkApp, IndDecl.redexArgs, Term.erase]
    · rw [erase_instRev, erase_instRev, ← IndDecl.forceFields_map]
      simp [List.map_map, Function.comp_def, erase_erase, IndDecl.forceFields_map]

/-- Sort agreement for joinable types (with observable sorts) over an environment annotating a
well-formed one, whose definitions and inductive declarations are typed as the kernel checks
them. -/
theorem Inf.typeSort_zeq_of_defEq_env {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} {A B D D' : Term} {m n : Level} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (hA : Inf E' E'.rules U k1 Γ A D) (hD : ObsTypeSort E' E'.rules k1 D m)
    (hB' : Inf E' E'.rules U k1 Γ B D') (hD' : ObsTypeSort E' E'.rules k1 D' n)
    (hAB : E'.rules.DefEq A B) : m.ZEq n :=
  Inf.typeSort_zeq_of_defEq h₀.wf.closedTypes hK (Env.rules_stable E') (Env.rules_levelCompat E')
    (Env.rules_eraseCompat E) (R := fun Γ ↦ RedA E' E'.rules U k1 E'.RulesA Γ true)
    (fun hΓ' h hred ↦ Inf.lift_env hW h₀ hK hB hI hΓ' h hred)
    (fun hΓ' h hst ↦ Inf.redA_env h₀.wf.closedTypes hK hB hI hΓ' h hst) hΓ hA hD hB' hD'
    ((h₀.defEq hW).mpr hAB)

/-- Sort agreement for joinable types over an environment annotating a well-formed one, whose
definitions and inductive declarations are typed as the kernel checks them. -/
theorem Inf.sort_zeq_of_defEq_env {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} {A B D D' : Term} {m n : Level} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (hA : Inf E' E'.rules U k1 Γ A D) (hD : E'.rules.DefEq D (sort m))
    (hB' : Inf E' E'.rules U k1 Γ B D') (hD' : E'.rules.DefEq D' (sort n))
    (hAB : E'.rules.DefEq A B) : m.ZEq n :=
  Inf.typeSort_zeq_of_defEq_env hW h₀ hK hB hI hΓ hA (Or.inl hD) hB' (Or.inl hD') hAB

/-! ### Typed reducts of formers over an annotated environment -/

private theorem Term.stripAnn_ne_ann : ∀ (t a V : Term), t.stripAnn ≠ ann a V
  | .ann x _, a, V => Term.stripAnn_ne_ann x a V
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .pi _ _, _, _ | .lam _ _, _, _
  | .app _ _, _, _ | .sigma _ _, _, _ | .pair _ _, _, _ | .fst _, _, _ | .snd _, _, _
  | .ident _ _ _, _, _ | .refl _, _, _ | .jelim _ _ _ _ _, _, _ | .recEmpty _, _, _
  | .recCons _ _ _, _, _ | .rvalEmpty, _, _ | .rvalCons _ _ _, _, _ | .proj _ _, _, _ => nofun

private theorem RedAStar.defEq_env {E' : Env} {Γ : Ctx} {m : Bool} {a b : Term}
    (h : Relation.ReflTransGen (RedA E' E'.rules U k1 E'.RulesA Γ m) a b) :
    E'.rules.DefEq a b := by
  induction h with
  | refl => exact RuleSet.DefEq.refl _
  | tail _ hstep ih =>
    exact ih.trans (Env.rules_stable E') (Env.rules_levelCompat E')
      (RedA.defEq (Env.rules_stable E') (Env.rules_levelCompat E') (fun hr ↦ Env.RulesA.defEq hr)
        hstep)

private theorem RuleSet.Red.isRecTy_labels {S : RuleSet} {w : Level} :
    ∀ {x y : Term}, x.IsRecTy w → S.Red x y → y.IsRecTy w ∧ y.recLabels = x.recLabels
  | _, y, .empty w₀, hxy => by
    cases hxy with
    | rule hru =>
      obtain ⟨_, _, _, he, _⟩ := S.shape hru
      exact absurd he.symm (mkApp_const_ne nofun)
  | _, y, .cons l A R hR hnot, hxy => by
    cases hxy with
    | recCons₁ _ => exact ⟨.cons l _ R hR hnot, rfl⟩
    | recCons₂ h₂ =>
      obtain ⟨hR', hlab⟩ := RuleSet.Red.isRecTy_labels hR h₂
      exact ⟨.cons l A _ hR' (hlab ▸ hnot), by simp [Term.recLabels, hlab]⟩
    | rule hru =>
      obtain ⟨_, _, _, he, _⟩ := S.shape hru
      exact absurd he.symm (mkApp_const_ne nofun)

private theorem RuleSet.RedStar.isRecTy {S : RuleSet} {R t : Term} {w : Level}
    (hR : R.IsRecTy w) (h : S.RedStar R t) : t.IsRecTy w := by
  induction h with
  | refl => exact hR
  | tail _ hstep ih => exact (RuleSet.Red.isRecTy_labels ih hstep).1

private theorem Term.LEquiv.isRecTy {x y : Term} {w : Level} (h : Term.LEquiv x y)
    (hy : y.IsRecTy w) : ∃ w', x.IsRecTy w' := by
  induction hy generalizing x with
  | empty w => cases h with | recEmpty _ => exact ⟨_, .empty _⟩
  | cons l A R _ hnot ih =>
    cases h with
    | recCons _ _ hR =>
      obtain ⟨w', hRx⟩ := ih hR
      have hlab : ∀ {a b : Term}, Term.LEquiv a b → a.recLabels = b.recLabels := by
        intro a b hab
        induction hab <;> simp [Term.recLabels, *]
      exact ⟨w', .cons l _ _ hRx (by rw [hlab hR]; exact hnot)⟩

/-- A type joinable with a record type over an annotated environment is joinable with a typed
record type. -/
theorem Inf.typed_recTy_of_defEq_env {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} {D A R : Term} {w : Level} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (hA : Inf E' E'.rules U k1 Γ A D) (hAR : E'.rules.DefEq A R) (hRs : R.IsRecTy w) :
    ∃ w' fs, E'.rules.DefEq A (mkRecTy w' fs) ∧
      Inf E' E'.rules U k1 Γ (mkRecTy w' fs) (Term.sort (.succ (.succ w'))) := by
  have hAD := hA
  obtain ⟨x, y, hx, hy, hxy⟩ := (h₀.defEq hW).mpr hAR
  have hyR : y.IsRecTy w := RuleSet.RedStar.isRecTy hRs hy
  obtain ⟨w₁, hxR⟩ := Term.LEquiv.isRecTy hxy hyR
  obtain ⟨A₀, _, hred, hA₀e, hA₀, _⟩ := Inf.lift_ered (Sₑ := E.rules) (Env.rules_stable E')
    (Env.rules_levelCompat E') (fun hΓ' h hred ↦ Inf.lift_env hW h₀ hK hB hI hΓ' h hred)
    (fun hΓ' h hst ↦ Inf.redA_env h₀.wf.closedTypes hK hB hI hΓ' h hst)
    hΓ hAD (RuleSet.RedStar.ered (Env.rules_eraseCompat E) hx)
  have hAA₀ : E'.rules.DefEq A A₀ := RedAStar.defEq_env hred
  cases hxR with
  | empty =>
    have he' : Term.LEquiv A₀.erase (recEmpty w₁) := by
      rw [hA₀e]; simp [Term.erase, Term.LEquiv.refl]
    obtain ⟨w', hcore, _⟩ := Term.stripAnn_recEmpty_of_lequiv he'
    have hinf := Inf.recEmpty_of_stripAnn hA₀ hcore
    exact ⟨w', [], hAA₀.trans (Env.rules_stable E') (Env.rules_levelCompat E')
      (RuleSet.DefEq.of_erase_eq (by rw [← Term.erase_stripAnn A₀, hcore]; rfl)), hinf⟩
  | cons l X Y _ _ =>
    have he' : Term.LEquiv A₀.erase (recCons l X.erase Y.erase) := by
      rw [hA₀e]; exact Term.LEquiv.refl _
    obtain ⟨X', Y', hcore, _, _⟩ := Term.stripAnn_recCons_of_lequiv he'
    obtain ⟨w', hinf⟩ := Inf.recCons_of_stripAnn hA₀ hcore
    obtain ⟨_, w'', _, hweq, _, _, _, _, hYt, hfresh⟩ := Inf.recCons_inv hinf
    obtain rfl := Level.succ.inj (Level.succ.inj (Term.sort.inj hweq))
    have hR' : (recCons l X' Y').IsRecTy w' := .cons l X' Y' hYt hfresh
    obtain ⟨fs, hfs, _⟩ := hR'.exists_mkRecTy
    rw [hfs] at hinf
    exact ⟨w', fs, hAA₀.trans (Env.rules_stable E') (Env.rules_levelCompat E')
      (RuleSet.DefEq.of_erase_eq (by rw [← Term.erase_stripAnn A₀, hcore, hfs])), hinf⟩

private theorem Inf.stripAnn_app_of_erase_app {Γ : Ctx} {f₀ a₀ : Term} :
    ∀ {P D : Term}, Inf E S U k1 Γ P D → P.erase = Term.app f₀ a₀ →
      ∃ D', Inf E S U k1 Γ P.stripAnn D' ∧ (P.stripAnn).erase = Term.app f₀ a₀
  | .ann x X, _, h, he => by
    obtain ⟨_, hx, _⟩ := Inf.ann_inv h
    have hnot : ∀ (A b : Term), x ≠ lam A b := by rintro _ _ rfl; simp [Term.erase] at he
    have hnp : ∀ (a b : Term), x ≠ pair a b := by rintro _ _ rfl; simp [Term.erase] at he
    have hnr : ∀ (a : Term), x ≠ Term.refl a := by rintro _ rfl; simp [Term.erase] at he
    have hnre : x ≠ rvalEmpty := by rintro rfl; simp [Term.erase] at he
    have hnrc : ∀ (l : Name) (a r : Term), x ≠ rvalCons l a r := by
      rintro _ _ _ rfl; simp [Term.erase] at he
    obtain ⟨D', hinf⟩ := hx.inf_of_not_intro hnot hnp hnr hnre hnrc
    exact Inf.stripAnn_app_of_erase_app (P := x) hinf he
  | .app f a, D, h, he => ⟨D, h, he⟩
  | .bvar _, _, _, he | .sort _, _, _, he | .const _ _, _, _, he | .pi _ _, _, _, he
  | .lam _ _, _, _, he | .sigma _ _, _, _, he | .pair _ _, _, _, he | .fst _, _, _, he
  | .snd _, _, _, he | .ident _ _ _, _, _, he | .refl _, _, _, he | .jelim _ _ _ _ _, _, _, he
  | .recEmpty _, _, _, he | .recCons _ _ _, _, _, he | .rvalEmpty, _, _, he
  | .rvalCons _ _ _, _, _, he | .proj _ _, _, _, he => by simp [Term.erase] at he

private theorem Inf.head_const_ks (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Γ : Ctx} {c : Name} {ls : List Level} :
    ∀ {t T : Term}, Inf E S U k1 Γ t T → t.erase = Term.const c ls →
      (∀ a V, t = ann a V → ∃ A B, S.DefEq T (Term.pi A B) ∧ KType E S U k1 Γ (Term.pi A B)) →
      ∃ T₀, Inf E S U k1 Γ (Term.const c ls) T₀ ∧ SubK E S U k1 Γ T₀ T
  | .const c' ls', T, h, he, _ => by cases he; exact ⟨T, h, .subConv (RuleSet.DefEq.refl _)⟩
  | .ann a V, T, h, he, hT => by
    simp only [Term.erase] at he
    obtain ⟨rfl, hchk, _⟩ := Inf.ann_inv h
    obtain ⟨A, B, hVpi, hpi⟩ := hT _ _ rfl
    cases hchk with
    | chkSub _ _ hinf hsub =>
      obtain ⟨A₁, B₁, hT₁, hpi₁, _, _⟩ := SubK.pi_inv_right hS hL hsub hVpi hpi
      obtain ⟨T₀, hc, hsub₀⟩ := Inf.head_const_ks hE hS hL hinf he fun _ _ _ ↦ ⟨A₁, B₁, hT₁, hpi₁⟩
      exact ⟨T₀, hc, SubK.trans hE hS hL hsub₀ hsub⟩
    | chkLam | chkPair | chkRefl | chkRvalEmpty | chkRvalConsHit | chkRvalConsExtra =>
      simp [Term.erase] at he
    | chkClassMem _ _ _ hC hc =>
      exact absurd (hC.symm.trans hS hL hVpi)
        (RuleSet.DefEq.mkApp_const_ne_former (as := []) hc.kgCls.arity rfl nofun nofun)
    | chkSing _ _ _ hCs hs =>
      exact absurd (hCs.symm.trans hS hL hVpi)
        (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
    | chkJoin _ _ _ hCj hj =>
      exact absurd (hCj.symm.trans hS hL hVpi)
        (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | .bvar _, _, _, he, _ | .sort _, _, _, he, _ | .pi _ _, _, _, he, _ | .lam _ _, _, _, he, _
  | .app _ _, _, _, he, _ | .sigma _ _, _, _, he, _ | .pair _ _, _, _, he, _ | .fst _, _, _, he, _
  | .snd _, _, _, he, _ | .ident _ _ _, _, _, he, _ | .refl _, _, _, he, _
  | .jelim _ _ _ _ _, _, _, he, _ | .recEmpty _, _, _, he, _ | .recCons _ _ _, _, _, he, _
  | .rvalEmpty, _, _, he, _ | .rvalCons _ _ _, _, _, he, _ | .proj _ _, _, _, he, _ => by
    simp [Term.erase] at he

private theorem Inf.app_strip_ks (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Γ : Ctx} {f₀ a₀ : Term} :
    ∀ {t T : Term}, Inf E S U k1 Γ t T → t.erase = Term.app f₀ a₀ →
      (∀ a V, t = ann a V → ∃ A B, S.DefEq T (Term.pi A B) ∧ KType E S U k1 Γ (Term.pi A B)) →
      ∃ f a C A B, f.erase = f₀ ∧ a.erase = a₀ ∧ Inf E S U k1 Γ f C ∧
        S.DefEq C (Term.pi A B) ∧ KType E S U k1 Γ (Term.pi A B) ∧ Chk E S U k1 Γ a A ∧
        SubK E S U k1 Γ (B.inst (ann a A)) T
  | .app f a, T, h, he, _ => by
    simp only [Term.erase, Term.app.injEq] at he
    obtain ⟨C, A, B, ℓ, hf, hCpi, hpi, ha, rfl⟩ := Inf.app_inv h
    exact ⟨f, a, C, A, B, he.1, he.2, hf, hCpi, (Inf.pi_inv hpi).2.2, ha,
      .subConv (RuleSet.DefEq.refl _)⟩
  | .ann a V, T, h, he, hT => by
    simp only [Term.erase] at he
    obtain ⟨rfl, hchk, _⟩ := Inf.ann_inv h
    obtain ⟨A, B, hVpi, hpi⟩ := hT _ _ rfl
    cases hchk with
    | chkSub _ _ hinf hsub =>
      obtain ⟨A₁, B₁, hT₁, hpi₁, _, _⟩ := SubK.pi_inv_right hS hL hsub hVpi hpi
      obtain ⟨f, a', C, A', B', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
        Inf.app_strip_ks hE hS hL hinf he fun _ _ _ ↦ ⟨A₁, B₁, hT₁, hpi₁⟩
      exact ⟨f, a', C, A', B', h₁, h₂, h₃, h₄, h₅, h₆, SubK.trans hE hS hL h₇ hsub⟩
    | chkLam | chkPair | chkRefl | chkRvalEmpty | chkRvalConsHit | chkRvalConsExtra =>
      simp [Term.erase] at he
    | chkClassMem _ _ _ hC hc =>
      exact absurd (hC.symm.trans hS hL hVpi)
        (RuleSet.DefEq.mkApp_const_ne_former (as := []) hc.kgCls.arity rfl nofun nofun)
    | chkSing _ _ _ hCs hs =>
      exact absurd (hCs.symm.trans hS hL hVpi)
        (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
    | chkJoin _ _ _ hCj hj =>
      exact absurd (hCj.symm.trans hS hL hVpi)
        (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | .bvar _, _, _, he, _ | .sort _, _, _, he, _ | .const _ _, _, _, he, _ | .pi _ _, _, _, he, _
  | .lam _ _, _, _, he, _ | .sigma _ _, _, _, he, _ | .pair _ _, _, _, he, _ | .fst _, _, _, he, _
  | .snd _, _, _, he, _ | .ident _ _ _, _, _, he, _ | .refl _, _, _, he, _
  | .jelim _ _ _ _ _, _, _, he, _ | .recEmpty _, _, _, he, _ | .recCons _ _ _, _, _, he, _
  | .rvalEmpty, _, _, he, _ | .rvalCons _ _ _, _, _, he, _ | .proj _ _, _, _, he, _ => by
    simp [Term.erase] at he

private theorem Inf.join_inv_ks (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {X D : Term} (hX : Inf E S U k1 Γ X D) (hna : ∀ a V, X ≠ ann a V) {j : Name} {l : Level}
    {T₁ T₂ : Term} (he : X.erase = mkJoin j l T₁ T₂) (hj : E.KGJoin S j) :
    ∃ A' B', A'.erase = T₁ ∧ B'.erase = T₂ ∧ Chk E S U k1 Γ A' (Term.sort (.succ l)) ∧
      Chk E S U k1 Γ B' (Term.sort (.succ l)) ∧ l.WF U := by
  cases X with
  | app F B' =>
    simp only [Term.erase, mkJoin, Term.app.injEq] at he
    obtain ⟨C, A₀, B₀, ℓ, hF, hCpi, hpi₀, hB', _⟩ := Inf.app_inv hX
    have hK₀ := (Inf.pi_inv hpi₀).2.2
    obtain ⟨G, A', C', A₁, B₁, hGe, hA'e, hG, hC'pi, hK₁, hA', hsub₁⟩ :=
      Inf.app_strip_ks hE hS hL hF he.1 fun _ _ _ ↦ ⟨A₀, B₀, hCpi, hK₀⟩
    obtain ⟨T₀, hc, hsub₀⟩ :=
      Inf.head_const_ks hE hS hL hG hGe fun _ _ _ ↦ ⟨A₁, B₁, hC'pi, hK₁⟩
    obtain ⟨n, A, htype, _, hls, rfl⟩ := Inf.const_inv hc
    rw [hj.type?] at htype
    cases htype
    have hl : l.WF U := hls l (List.mem_singleton_self l)
    have hT₀ : KGDecl.joinType.instL [l] = Term.pi (Term.sort (.succ l))
        (Term.pi (Term.sort (.succ l)) (Term.sort (.succ l))) := by
      simp [KGDecl.joinType, instL, Level.inst]
    rw [hT₀] at hsub₀
    obtain ⟨A₂, B₂, hT₀pi, _, hA₂, hB₂⟩ := SubK.pi_inv_right hS hL hsub₀ hC'pi hK₁
    obtain ⟨hSA₂, hSB₂⟩ := RuleSet.DefEq.pi_inj hT₀pi
    have hsort : KType E S U k1 Γ (Term.sort (.succ l)) := KType.sort hl
    have hX₁ := SubK.subst₀ hE hB₂ (Chk.inf_ann hA')
    obtain ⟨A₄, B₄, hX₁pi, _, hA₄, _⟩ :=
      SubK.pi_inv_right hS hL (SubK.trans hE hS hL hX₁ hsub₁) hCpi hK₀
    obtain ⟨hSA₄, _⟩ := RuleSet.DefEq.pi_inj
      ((RuleSet.DefEq.inst hSB₂ (RuleSet.DefEq.refl (ann A' A₁)) 0).trans hS hL hX₁pi)
    exact ⟨A', B', hA'e, he.2,
      Chk.conv' hS hL hA' (hA₂.symm.trans hS hL hSA₂.symm) hsort,
      Chk.conv' hS hL hB' (hA₄.symm.trans hS hL hSA₄.symm) hsort, hl⟩
  | ann a V => exact absurd rfl (hna a V)
  | _ => simp [Term.erase, mkJoin] at he

/-- A type joinable with a `Π`-type over an annotated environment is joinable with a typed
`Π`-type. -/
theorem Inf.typed_pi_of_defEq_env {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} {D A A₁ B₁ : Term} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (hA : Inf E' E'.rules U k1 Γ A D) (hpi : E'.rules.DefEq A (Term.pi A₁ B₁)) :
    ∃ A' B' ℓ, E'.rules.DefEq A (Term.pi A' B') ∧
      Inf E' E'.rules U k1 Γ (Term.pi A' B') (Term.sort ℓ) := by
  have hAD := hA
  obtain ⟨x, y, hx, hy, hxy⟩ := (h₀.defEq hW).mpr hpi
  obtain ⟨A₂, B₂, rfl, _, _⟩ := RuleSet.RedStar.pi_inv hy
  cases hxy with
  | pi _ _ =>
    rename_i A₃ B₃ _ _
    obtain ⟨A₀, _, hred, hA₀e, hA₀, _⟩ := Inf.lift_ered (Sₑ := E.rules) (Env.rules_stable E')
      (Env.rules_levelCompat E') (fun hΓ' h hred ↦ Inf.lift_env hW h₀ hK hB hI hΓ' h hred)
      (fun hΓ' h hst ↦ Inf.redA_env h₀.wf.closedTypes hK hB hI hΓ' h hst)
      hΓ hAD (RuleSet.RedStar.ered (Env.rules_eraseCompat E) hx)
    have he' : Term.LEquiv A₀.erase (Term.pi A₃.erase B₃.erase) := by
      rw [hA₀e]; exact Term.LEquiv.refl _
    obtain ⟨A', B', hcore, _, _⟩ := Term.stripAnn_pi_of_lequiv he'
    obtain ⟨ℓ, hinf⟩ := Inf.pi_of_stripAnn hA₀ hcore
    have hAA₀ : E'.rules.DefEq A A₀ := RedAStar.defEq_env hred
    exact ⟨A', B', ℓ, hAA₀.trans (Env.rules_stable E') (Env.rules_levelCompat E')
      (RuleSet.DefEq.of_erase_eq (by rw [← Term.erase_stripAnn A₀, hcore])), hinf⟩

/-- A type joinable with a join over an annotated environment is joinable with a typed join. -/
theorem Inf.typed_join_of_defEq_env {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} {D A T₁ T₂ : Term} {j : Name} {l : Level} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (hA : Inf E' E'.rules U k1 Γ A D) (hj : E'.KGJoin E'.rules j)
    (hAJ : E'.rules.DefEq A (mkJoin j l T₁ T₂)) :
    ∃ l' A₁ A₂, l'.WF U ∧ E'.rules.DefEq A (mkJoin j l' A₁ A₂) ∧
      Chk E' E'.rules U k1 Γ A₁ (Term.sort (.succ l')) ∧
      Chk E' E'.rules U k1 Γ A₂ (Term.sort (.succ l')) := by
  have hAD := hA
  obtain ⟨x, y, hx, hy, hxy⟩ := (h₀.defEq hW).mpr hAJ
  have harE : E.rules.arity j = none := by
    obtain ⟨k, hfind, _⟩ := hj
    rcases Env.Annotates.find?_corr h₀.ann j with ⟨h', _⟩ | ⟨_, _, h', hd, hann⟩
    · rw [hfind] at h'; cases h'
    · rw [hfind] at h'; cases h'; cases hann; exact Env.arity_kg hd
  have hy' : E.rules.RedStar (mkApp (const j [l]) [T₁, T₂]) y := hy
  obtain ⟨as', rfl, has'⟩ :=
    RuleSet.RedStar.mkApp_const_inv (fun _ hn ↦ by rw [harE] at hn; cases hn) hy'
  cases as' with
  | nil => exact absurd has'.1 (by simp)
  | cons y₁ ys =>
    cases ys with
    | nil => exact absurd has'.1 (by simp)
    | cons y₂ ys' =>
      cases ys' with
      | cons _ _ => exact absurd has'.1 (by simp)
      | nil =>
        simp only [mkApp] at hxy
        cases hxy with
        | app hxy₁ hxy₂ =>
          cases hxy₁ with
          | app hxy₀ hxy₁' =>
            cases hxy₀ with
            | const _ hls =>
              rename_i ls'
              cases ls' with
              | nil => exact absurd hls.1 (by simp)
              | cons l' ls'' =>
                cases ls'' with
                | cons _ _ => exact absurd hls.1 (by simp)
                | nil =>
                  obtain ⟨A₀, _, hred, hA₀e, hA₀, _⟩ := Inf.lift_ered (Sₑ := E.rules)
                    (Env.rules_stable E') (Env.rules_levelCompat E')
                    (fun hΓ' h hred ↦ Inf.lift_env hW h₀ hK hB hI hΓ' h hred)
                    (fun hΓ' h hst ↦ Inf.redA_env h₀.wf.closedTypes hK hB hI hΓ' h hst)
                    hΓ hAD (RuleSet.RedStar.ered (Env.rules_eraseCompat E) hx)
                  obtain ⟨D', hinf, hcore_e⟩ := Inf.stripAnn_app_of_erase_app hA₀ hA₀e
                  obtain ⟨A₁, A₂, hA₁e, hA₂e, hC₁, hC₂, hl'⟩ :=
                    Inf.join_inv_ks h₀.wf.closedTypes (Env.rules_stable E')
                      (Env.rules_levelCompat E') hinf (Term.stripAnn_ne_ann A₀) hcore_e hj
                  have hAA₀ : E'.rules.DefEq A A₀ := RedAStar.defEq_env hred
                  exact ⟨l', A₁, A₂, hl',
                    hAA₀.trans (Env.rules_stable E') (Env.rules_levelCompat E')
                      (RuleSet.DefEq.of_erase_eq (by
                        rw [← Term.erase_stripAnn A₀, hcore_e, mkJoin, Term.erase, Term.erase,
                          Term.erase, hA₁e, hA₂e])),
                    hC₁, hC₂⟩

private theorem Inf.ref_inv_ks (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {X D : Term} (hX : Inf E S U k1 Γ X D) (hna : ∀ a V, X ≠ ann a V) {r : Name} {l : Level}
    {T₁ T₂ : Term} (he : X.erase = mkRef r l T₁ T₂) (hr : E.KGRef S r) :
    ∃ A' B', A'.erase = T₁ ∧ B'.erase = T₂ ∧ Chk E S U k1 Γ A' (Term.sort (.succ l)) ∧
      Chk E S U k1 Γ B' (Term.sort (.succ .zero)) ∧ l.WF U := by
  cases X with
  | app F B' =>
    simp only [Term.erase, mkRef, Term.app.injEq] at he
    obtain ⟨C, A₀, B₀, ℓ, hF, hCpi, hpi₀, hB', _⟩ := Inf.app_inv hX
    have hK₀ := (Inf.pi_inv hpi₀).2.2
    obtain ⟨G, A', C', A₁, B₁, hGe, hA'e, hG, hC'pi, hK₁, hA', hsub₁⟩ :=
      Inf.app_strip_ks hE hS hL hF he.1 fun _ _ _ ↦ ⟨A₀, B₀, hCpi, hK₀⟩
    obtain ⟨T₀, hc, hsub₀⟩ :=
      Inf.head_const_ks hE hS hL hG hGe fun _ _ _ ↦ ⟨A₁, B₁, hC'pi, hK₁⟩
    obtain ⟨n, A, htype, _, hls, rfl⟩ := Inf.const_inv hc
    rw [hr.type?] at htype
    cases htype
    have hl : l.WF U := hls l (List.mem_singleton_self l)
    have hT₀ : KGDecl.refType.instL [l] = Term.pi (Term.sort (.succ l))
        (Term.pi (Term.sort (.succ .zero)) (Term.sort (.succ l))) := by
      simp [KGDecl.refType, instL, Level.inst]
    rw [hT₀] at hsub₀
    obtain ⟨A₂, B₂, hT₀pi, _, hA₂, hB₂⟩ := SubK.pi_inv_right hS hL hsub₀ hC'pi hK₁
    obtain ⟨hSA₂, hSB₂⟩ := RuleSet.DefEq.pi_inj hT₀pi
    have hsort : KType E S U k1 Γ (Term.sort (.succ l)) := KType.sort hl
    have hset : KType E S U k1 Γ (Term.sort (.succ .zero)) := KType.sort trivial
    have hX₁ := SubK.subst₀ hE hB₂ (Chk.inf_ann hA')
    obtain ⟨A₄, B₄, hX₁pi, _, hA₄, _⟩ :=
      SubK.pi_inv_right hS hL (SubK.trans hE hS hL hX₁ hsub₁) hCpi hK₀
    obtain ⟨hSA₄, _⟩ := RuleSet.DefEq.pi_inj
      ((RuleSet.DefEq.inst hSB₂ (RuleSet.DefEq.refl (ann A' A₁)) 0).trans hS hL hX₁pi)
    exact ⟨A', B', hA'e, he.2,
      Chk.conv' hS hL hA' (hA₂.symm.trans hS hL hSA₂.symm) hsort,
      Chk.conv' hS hL hB' (hA₄.symm.trans hS hL hSA₄.symm) hset, hl⟩
  | ann a V => exact absurd rfl (hna a V)
  | _ => simp [Term.erase, mkRef] at he

/-- A type joinable with a refinement over an annotated environment is joinable with a typed
refinement. -/
theorem Inf.typed_ref_of_defEq_env {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} {D A T₁ T₂ : Term} {r : Name} {l : Level} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (hA : Inf E' E'.rules U k1 Γ A D) (hr : E'.KGRef E'.rules r)
    (hAR : E'.rules.DefEq A (mkRef r l T₁ T₂)) :
    ∃ l' A₁ A₂, l'.WF U ∧ E'.rules.DefEq A (mkRef r l' A₁ A₂) ∧
      Chk E' E'.rules U k1 Γ A₁ (Term.sort (.succ l')) ∧
      Chk E' E'.rules U k1 Γ A₂ (Term.sort (.succ .zero)) := by
  have hAD := hA
  obtain ⟨x, y, hx, hy, hxy⟩ := (h₀.defEq hW).mpr hAR
  have harE : E.rules.arity r = none := by
    obtain ⟨k, hfind, _⟩ := hr
    rcases Env.Annotates.find?_corr h₀.ann r with ⟨h', _⟩ | ⟨_, _, h', hd, hann⟩
    · rw [hfind] at h'; cases h'
    · rw [hfind] at h'; cases h'; cases hann; exact Env.arity_kg hd
  have hy' : E.rules.RedStar (mkApp (const r [l]) [T₁, T₂]) y := hy
  obtain ⟨as', rfl, has'⟩ :=
    RuleSet.RedStar.mkApp_const_inv (fun _ hn ↦ by rw [harE] at hn; cases hn) hy'
  cases as' with
  | nil => exact absurd has'.1 (by simp)
  | cons y₁ ys =>
    cases ys with
    | nil => exact absurd has'.1 (by simp)
    | cons y₂ ys' =>
      cases ys' with
      | cons _ _ => exact absurd has'.1 (by simp)
      | nil =>
        simp only [mkApp] at hxy
        cases hxy with
        | app hxy₁ hxy₂ =>
          cases hxy₁ with
          | app hxy₀ hxy₁' =>
            cases hxy₀ with
            | const _ hls =>
              rename_i ls'
              cases ls' with
              | nil => exact absurd hls.1 (by simp)
              | cons l' ls'' =>
                cases ls'' with
                | cons _ _ => exact absurd hls.1 (by simp)
                | nil =>
                  obtain ⟨A₀, _, hred, hA₀e, hA₀, _⟩ := Inf.lift_ered (Sₑ := E.rules)
                    (Env.rules_stable E') (Env.rules_levelCompat E')
                    (fun hΓ' h hred ↦ Inf.lift_env hW h₀ hK hB hI hΓ' h hred)
                    (fun hΓ' h hst ↦ Inf.redA_env h₀.wf.closedTypes hK hB hI hΓ' h hst)
                    hΓ hAD (RuleSet.RedStar.ered (Env.rules_eraseCompat E) hx)
                  obtain ⟨D', hinf, hcore_e⟩ := Inf.stripAnn_app_of_erase_app hA₀ hA₀e
                  obtain ⟨A₁, A₂, hA₁e, hA₂e, hC₁, hC₂, hl'⟩ :=
                    Inf.ref_inv_ks h₀.wf.closedTypes (Env.rules_stable E')
                      (Env.rules_levelCompat E') hinf (Term.stripAnn_ne_ann A₀) hcore_e hr
                  have hAA₀ : E'.rules.DefEq A A₀ := RedAStar.defEq_env hred
                  exact ⟨l', A₁, A₂, hl',
                    hAA₀.trans (Env.rules_stable E') (Env.rules_levelCompat E')
                      (RuleSet.DefEq.of_erase_eq (by
                        rw [← Term.erase_stripAnn A₀, hcore_e, mkRef, Term.erase, Term.erase,
                          Term.erase, hA₁e, hA₂e])),
                    hC₁, hC₂⟩

private theorem Inf.sing_inv_ks (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {X D : Term} (hX : Inf E S U k1 Γ X D) (hna : ∀ a V, X ≠ ann a V) {s : Name} {l : Level}
    {T b : Term} (he : X.erase = mkSing s l T b) (hs : E.KGSing S s) :
    ∃ T' b', T'.erase = T ∧ b'.erase = b ∧ Chk E S U k1 Γ T' (Term.sort (.succ l)) ∧
      Chk E S U k1 Γ b' T' ∧ l.WF U := by
  cases X with
  | app F B' =>
    simp only [Term.erase, mkSing, Term.app.injEq] at he
    obtain ⟨C, A₀, B₀, ℓ, hF, hCpi, hpi₀, hB', _⟩ := Inf.app_inv hX
    have hK₀ := (Inf.pi_inv hpi₀).2.2
    obtain ⟨G, A', C', A₁, B₁, hGe, hA'e, hG, hC'pi, hK₁, hA', hsub₁⟩ :=
      Inf.app_strip_ks hE hS hL hF he.1 fun _ _ _ ↦ ⟨A₀, B₀, hCpi, hK₀⟩
    obtain ⟨T₀, hc, hsub₀⟩ :=
      Inf.head_const_ks hE hS hL hG hGe fun _ _ _ ↦ ⟨A₁, B₁, hC'pi, hK₁⟩
    obtain ⟨n, A, htype, _, hls, rfl⟩ := Inf.const_inv hc
    rw [hs.type?] at htype
    cases htype
    have hl : l.WF U := hls l (List.mem_singleton_self l)
    have hT₀ : KGDecl.singType.instL [l] = Term.pi (Term.sort (.succ l))
        (Term.pi (bvar 0) (Term.sort (.succ l))) := by
      simp [KGDecl.singType, instL, Level.inst]
    rw [hT₀] at hsub₀
    obtain ⟨A₂, B₂, hT₀pi, _, hA₂, hB₂⟩ := SubK.pi_inv_right hS hL hsub₀ hC'pi hK₁
    obtain ⟨hSA₂, hSB₂⟩ := RuleSet.DefEq.pi_inj hT₀pi
    have hsort : KType E S U k1 Γ (Term.sort (.succ l)) := KType.sort hl
    have hA'S : Chk E S U k1 Γ A' (Term.sort (.succ l)) :=
      Chk.conv' hS hL hA' (hA₂.symm.trans hS hL hSA₂.symm) hsort
    have hX₁ := SubK.subst₀ hE hB₂ (Chk.inf_ann hA')
    obtain ⟨A₄, B₄, hX₁pi, _, hA₄, _⟩ :=
      SubK.pi_inv_right hS hL (SubK.trans hE hS hL hX₁ hsub₁) hCpi hK₀
    have hinst : (Term.pi (bvar 0) (Term.sort (.succ l))).inst (ann A' A₁) =
        Term.pi (ann A' A₁) (Term.sort (.succ l)) := by
      simp [inst]
    have h₄ := (RuleSet.DefEq.inst hSB₂ (RuleSet.DefEq.refl (ann A' A₁)) 0).trans hS hL hX₁pi
    rw [hinst] at h₄
    obtain ⟨hSA₄, _⟩ := RuleSet.DefEq.pi_inj h₄
    have hA₀ : S.DefEq A₀ A' := (hA₄.symm.trans hS hL hSA₄.symm).trans hS hL
      (RuleSet.DefEq.of_erase_eq rfl)
    exact ⟨A', B', hA'e, he.2, hA'S,
      Chk.conv' hS hL hB' hA₀ (Chk.ktype_of_sort hS hL hA'S (RuleSet.DefEq.refl _) hl), hl⟩
  | ann a V => exact absurd rfl (hna a V)
  | _ => simp [Term.erase, mkSing] at he

/-- A type joinable with a singleton over an annotated environment is joinable with a typed
singleton. -/
theorem Inf.typed_sing_of_defEq_env {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} {D A T b : Term} {s : Name} {l : Level} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (hA : Inf E' E'.rules U k1 Γ A D) (hs : E'.KGSing E'.rules s)
    (hAS : E'.rules.DefEq A (mkSing s l T b)) :
    ∃ l' T' b', l'.WF U ∧ E'.rules.DefEq A (mkSing s l' T' b') ∧
      Chk E' E'.rules U k1 Γ T' (Term.sort (.succ l')) ∧ Chk E' E'.rules U k1 Γ b' T' := by
  have hAD := hA
  obtain ⟨x, y, hx, hy, hxy⟩ := (h₀.defEq hW).mpr hAS
  have harE : E.rules.arity s = none := by
    obtain ⟨k, hfind, _⟩ := hs
    rcases Env.Annotates.find?_corr h₀.ann s with ⟨h', _⟩ | ⟨_, _, h', hd, hann⟩
    · rw [hfind] at h'; cases h'
    · rw [hfind] at h'; cases h'; cases hann; exact Env.arity_kg hd
  have hy' : E.rules.RedStar (mkApp (const s [l]) [T, b]) y := hy
  obtain ⟨as', rfl, has'⟩ :=
    RuleSet.RedStar.mkApp_const_inv (fun _ hn ↦ by rw [harE] at hn; cases hn) hy'
  cases as' with
  | nil => exact absurd has'.1 (by simp)
  | cons y₁ ys =>
    cases ys with
    | nil => exact absurd has'.1 (by simp)
    | cons y₂ ys' =>
      cases ys' with
      | cons _ _ => exact absurd has'.1 (by simp)
      | nil =>
        simp only [mkApp] at hxy
        cases hxy with
        | app hxy₁ hxy₂ =>
          cases hxy₁ with
          | app hxy₀ hxy₁' =>
            cases hxy₀ with
            | const _ hls =>
              rename_i ls'
              cases ls' with
              | nil => exact absurd hls.1 (by simp)
              | cons l' ls'' =>
                cases ls'' with
                | cons _ _ => exact absurd hls.1 (by simp)
                | nil =>
                  obtain ⟨A₀, _, hred, hA₀e, hA₀, _⟩ := Inf.lift_ered (Sₑ := E.rules)
                    (Env.rules_stable E') (Env.rules_levelCompat E')
                    (fun hΓ' h hred ↦ Inf.lift_env hW h₀ hK hB hI hΓ' h hred)
                    (fun hΓ' h hst ↦ Inf.redA_env h₀.wf.closedTypes hK hB hI hΓ' h hst)
                    hΓ hAD (RuleSet.RedStar.ered (Env.rules_eraseCompat E) hx)
                  obtain ⟨D', hinf, hcore_e⟩ := Inf.stripAnn_app_of_erase_app hA₀ hA₀e
                  obtain ⟨T', b', hT'e, hb'e, hCT, hCb, hl'⟩ :=
                    Inf.sing_inv_ks h₀.wf.closedTypes (Env.rules_stable E')
                      (Env.rules_levelCompat E') hinf (Term.stripAnn_ne_ann A₀) hcore_e hs
                  have hAA₀ : E'.rules.DefEq A A₀ := RedAStar.defEq_env hred
                  exact ⟨l', T', b', hl',
                    hAA₀.trans (Env.rules_stable E') (Env.rules_levelCompat E')
                      (RuleSet.DefEq.of_erase_eq (by
                        rw [← Term.erase_stripAnn A₀, hcore_e, mkSing, Term.erase, Term.erase,
                          Term.erase, hT'e, hb'e])),
                    hCT, hCb⟩

end Eigenius
