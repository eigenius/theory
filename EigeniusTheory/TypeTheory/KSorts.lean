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

/-- A step of an observation path: an application to an argument, a first projection, or a
second projection. -/
inductive ObsStep where
  | app (c : Term)
  | fst
  | snd

/-- Two steps are parallel when they are of one kind and their arguments are joinable. -/
def ObsStep.Par (S : RuleSet) : ObsStep → ObsStep → Prop
  | .app c, .app c' => S.DefEq c c'
  | .fst, .fst => True
  | .snd, .snd => True
  | _, _ => False

/-- `ObsSort E S U k1 Γ u X P k`: observing the term `u` at the type `X` along the path `P`, in
the context `Γ`, reaches a type joinable with `Sort k`. An application step names a `Π`-type that
`X` reduces to and an argument checked against a type below its domain; a projection step names a
`Σ`-type. -/
inductive ObsSort (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) :
    Ctx → Term → Term → List ObsStep → Level → Prop
  | nil {Γ : Ctx} {u X : Term} {k : Level} : S.DefEq X (sort k) → ObsSort E S U k1 Γ u X [] k
  | app {Γ : Ctx} {u X A B A' c : Term} {P : List ObsStep} {k : Level} :
      S.DefEq X (pi A B) → Chk E S U k1 Γ c A' → SubK E S U k1 Γ A' A →
      ObsSort E S U k1 Γ (app u c) (B.inst c) P k → ObsSort E S U k1 Γ u X (.app c :: P) k
  | fst {Γ : Ctx} {u X A B : Term} {P : List ObsStep} {k : Level} :
      S.DefEq X (sigma A B) → ObsSort E S U k1 Γ (fst u) A P k →
      ObsSort E S U k1 Γ u X (.fst :: P) k
  | snd {Γ : Ctx} {u X A B : Term} {P : List ObsStep} {k : Level} :
      S.DefEq X (sigma A B) → ObsSort E S U k1 Γ (snd u) (B.inst (fst u)) P k →
      ObsSort E S U k1 Γ u X (.snd :: P) k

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
    | nil hX₀' =>
      exact .of_equiv (RuleSet.DefEq.sort_inj
        ((hX₀.symm.trans hS hL hX).trans hS hL hX₀'))
  | app hX₀ _ _ _ ih =>
    cases hP with
    | cons hpar hP =>
      cases h' with
      | app hX₀' _ _ hrest' =>
        have hpi := (hX₀.symm.trans hS hL hX).trans hS hL hX₀'
        obtain ⟨-, hB⟩ := RuleSet.DefEq.pi_inj hpi
        exact ih hrest' (RuleSet.DefEq.app hu hpar) (RuleSet.DefEq.inst hB hpar 0) hP
      | fst => exact (hpar : False).elim
      | snd => exact (hpar : False).elim
  | fst hX₀ _ ih =>
    cases hP with
    | cons hpar hP =>
      cases h' with
      | fst hX₀' hrest' =>
        have hsig := (hX₀.symm.trans hS hL hX).trans hS hL hX₀'
        obtain ⟨hA, -⟩ := RuleSet.DefEq.sigma_inj hsig
        exact ih hrest' (RuleSet.DefEq.fst hu) hA hP
      | app => exact (hpar : False).elim
      | snd => exact (hpar : False).elim
  | snd hX₀ _ ih =>
    cases hP with
    | cons hpar hP =>
      cases h' with
      | snd hX₀' hrest' =>
        have hsig := (hX₀.symm.trans hS hL hX).trans hS hL hX₀'
        obtain ⟨-, hB⟩ := RuleSet.DefEq.sigma_inj hsig
        exact ih hrest' (RuleSet.DefEq.snd hu)
          (RuleSet.DefEq.inst hB (RuleSet.DefEq.fst hu) 0) hP
      | app => exact (hpar : False).elim
      | fst => exact (hpar : False).elim

/-- An observation passes to a joinable term at a joinable type along the same path. -/
theorem congr {Γ : Ctx} {u u' X X' : Term} {P : List ObsStep} {k : Level}
    (h : ObsSort E S U k1 Γ u X P k) (hu : S.DefEq u u') (hX : S.DefEq X X') :
    ObsSort E S U k1 Γ u' X' P k := by
  induction h generalizing u' X' with
  | nil hX₀ => exact .nil (hX.symm.trans hS hL hX₀)
  | app hX₀ hc hcA _ ih =>
    exact .app (hX.symm.trans hS hL hX₀) hc hcA
      (ih (RuleSet.DefEq.app hu (RuleSet.DefEq.refl _)) (RuleSet.DefEq.refl _))
  | fst hX₀ _ ih =>
    exact .fst (hX.symm.trans hS hL hX₀) (ih (RuleSet.DefEq.fst hu) (RuleSet.DefEq.refl _))
  | snd hX₀ _ ih =>
    exact .snd (hX.symm.trans hS hL hX₀)
      (ih (RuleSet.DefEq.snd hu)
        (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.fst hu) 0))

end ObsSort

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

/-- No observation reaches a universe from a constant without rules applied to arguments: a
join, a singleton, or a graph type. -/
theorem ObsSort.not_mkApp (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {u X : Term}
    {P : List ObsStep} {k : Level} {c : Name} {ls : List Level} {as : List Term}
    (h : ObsSort E S U k1 Γ u X P k) (hX : S.DefEq X (Term.mkApp (Term.const c ls) as))
    (hc : S.arity c = none) : False := by
  cases h with
  | nil hX₀ =>
    exact absurd (hX.symm.trans hS hL hX₀) (RuleSet.DefEq.mkApp_const_ne_former hc rfl nofun nofun)
  | app hX₀ _ _ =>
    exact absurd (hX.symm.trans hS hL hX₀) (RuleSet.DefEq.mkApp_const_ne_former hc rfl nofun nofun)
  | fst hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀) (RuleSet.DefEq.mkApp_const_ne_former hc rfl nofun nofun)
  | snd hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀) (RuleSet.DefEq.mkApp_const_ne_former hc rfl nofun nofun)

/-- The statement of the passage of an observation to a type below, by judgment shape, for paths
of length at most `n`. -/
def KJudgment.ObsSubMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (n : Nat) :
    KJudgment → Prop
  | .sub Γ X X' => ∀ {u : Term} {P : List ObsStep} {k' : Level}, P.length ≤ n →
      ObsSort E S U k1 Γ u X' P k' → ∃ k, ObsSort E S U k1 Γ u X P k ∧ k.ZEq k'
  | _ => True

/-- An observation at a type passes to a type below it along the same path, reaching a universe
that is zero together with the original. Cumulativity relates universes of one zero-ness; at a
`Π`-case of K₁ the argument checks against a type below the domain of the left side, the
domains being joinable, and the codomain premise, instantiated by the argument annotated by the
domain of the right side, carries the rest of the path, by induction on its length. -/
theorem Bidir.obsSubMotive (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) :
    ∀ (n : Nat) {j : KJudgment}, Bidir E S U k1 j → j.ObsSubMotive E S U k1 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    intro j h
    induction h with
    | subConv hXX' =>
      intro u P k' _ hobs
      exact ⟨k', hobs.congr hS hL (RuleSet.DefEq.refl _) hXX'.symm, .refl _⟩
    | subCum hX hX' hle _ _ =>
      intro u P k' _ hobs
      cases hobs with
      | nil hX₀ =>
        exact ⟨_, .nil hX, (Level.ZEq.of_cumLe hle).trans
          (.of_equiv (RuleSet.DefEq.sort_inj (hX'.symm.trans hS hL hX₀)))⟩
      | app hX₀ _ _ _ => exact (RuleSet.DefEq.sort_pi (hX'.symm.trans hS hL hX₀)).elim
      | fst hX₀ _ => exact (RuleSet.DefEq.sort_sigma (hX'.symm.trans hS hL hX₀)).elim
      | snd hX₀ _ => exact (RuleSet.DefEq.sort_sigma (hX'.symm.trans hS hL hX₀)).elim
    | @subPi Γ X X' A₁ B₁ A₂ B₂ ℓ ℓ' hk hX hX' hP₁ hP₂ hdom hs₂ _ _ _ =>
      subst hk
      intro u P k' hlen hobs
      cases hobs with
      | nil hX₀ => exact (RuleSet.DefEq.sort_pi (hX₀.symm.trans hS hL hX')).elim
      | fst hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX'.symm.trans hS hL hX₀)).elim
      | snd hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX'.symm.trans hS hL hX₀)).elim
      | @app _ _ A B A' c P' _ hX₀ hc hcA hrest =>
        obtain ⟨hAA₂, hBB₂⟩ := RuleSet.DefEq.pi_inj (hX₀.symm.trans hS hL hX')
        obtain ⟨hA₂K, -, -⟩ := Inf.pi_inv hP₂
        have hcA₂ := SubK.defEq_right hS hL hcA hAA₂
        have ht := Chk.inf_ann (hA₂K.chkSub (Chk.inf_ann hc) hcA₂)
        have hct : S.DefEq c (ann (ann c A') A₂) := RuleSet.DefEq.of_erase_eq rfl
        have hrest' := hrest.congr hS hL (RuleSet.DefEq.app (RuleSet.DefEq.refl _) hct)
          (RuleSet.DefEq.inst hBB₂ hct 0)
        have hlen' : P'.length < n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨k, hobs₁, hk⟩ :=
          ihn P'.length hlen' (SubK.subst₀ hE hs₂ ht) (Nat.le_refl _) hrest'
        exact ⟨k, .app hX hc (SubK.defEq_right hS hL hcA₂ hdom.symm)
          (hobs₁.congr hS hL (RuleSet.DefEq.app (RuleSet.DefEq.refl _) hct.symm)
            (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) hct.symm 0)), hk⟩
    | subClassEnt _ _ hX' hC =>
      intro u P k' _ hobs
      cases hobs with
      | nil hX₀ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_entity rfl nofun nofun)
      | app hX₀ _ _ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_entity rfl nofun nofun)
      | fst hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_entity rfl nofun nofun)
      | snd hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_entity rfl nofun nofun)
    | subClassSub _ _ hX' hC =>
      intro u P k' _ hobs
      cases hobs with
      | nil hX₀ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_right rfl nofun nofun)
      | app hX₀ _ _ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_right rfl nofun nofun)
      | fst hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_right rfl nofun nofun)
      | snd hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_right rfl nofun nofun)
    | subJoinI _ hX' hj _ _ _ _ _ _ _ _ =>
      intro u P k' _ hobs
      rw [Term.mkJoin_eq_mkApp] at hX'
      exact (ObsSort.not_mkApp hS hL hobs hX' hj.arity).elim
    | subJoinL _ _ _ _ _ _ hX' hc _ _ _ _ _ _ =>
      intro u P k' _ hobs
      exact (ObsSort.not_mkApp hS hL hobs hX' hc.arity).elim
    | subSing _ _ _ _ _ _ hX' hc _ _ _ _ =>
      intro u P k' _ hobs
      exact (ObsSort.not_mkApp hS hL hobs hX' hc.arity).elim
    | _ => trivial

namespace ObsSort

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

/-- An observation at a type passes to a type below it, reaching a universe that is zero
together with the original. -/
theorem sub (hE : E.ClosedTypes) {Γ : Ctx} {u X X' : Term} {P : List ObsStep} {k' : Level}
    (hsub : SubK E S U k1 Γ X X') (h : ObsSort E S U k1 Γ u X' P k') :
    ∃ k, ObsSort E S U k1 Γ u X P k ∧ k.ZEq k' :=
  Bidir.obsSubMotive hE hS hL _ hsub (Nat.le_refl _) h

/-- No observation reaches a universe from an identity type. -/
theorem not_ident {Γ : Ctx} {u X A a b : Term} {P : List ObsStep} {k : Level}
    (h : ObsSort E S U k1 Γ u X P k) (hX : S.DefEq X (Term.ident A a b)) : False := by
  cases h with
  | nil hX₀ => exact RuleSet.DefEq.ident_sort (hX.symm.trans hS hL hX₀)
  | app hX₀ _ _ => exact RuleSet.DefEq.ident_pi (hX.symm.trans hS hL hX₀)
  | fst hX₀ _ => exact RuleSet.DefEq.ident_sigma (hX.symm.trans hS hL hX₀)
  | snd hX₀ _ => exact RuleSet.DefEq.ident_sigma (hX.symm.trans hS hL hX₀)

theorem not_mkSing_instRev {Γ : Ctx} {u X : Term} {P : List ObsStep} {k : Level}
    {es : List Term} {s : Name} {l : Level} {A b : Term}
    (h : ObsSort E S U k1 Γ u (instRevAt X es 0) P k) (hX : S.DefEq X (mkSing s l A b))
    (hs : S.arity s = none) : False := by
  have := RuleSet.DefEq.instRevAt hX es 0
  rw [Term.mkSing_eq_mkApp, instRevAt_mkApp, instRevAt_const] at this
  exact ObsSort.not_mkApp hS hL h this hs

theorem not_mkJoin_instRev {Γ : Ctx} {u X : Term} {P : List ObsStep} {k : Level}
    {es : List Term} {j : Name} {l : Level} {A B : Term}
    (h : ObsSort E S U k1 Γ u (instRevAt X es 0) P k) (hX : S.DefEq X (mkJoin j l A B))
    (hj : S.arity j = none) : False := by
  have := RuleSet.DefEq.instRevAt hX es 0
  rw [Term.mkJoin_eq_mkApp, instRevAt_mkApp, instRevAt_const] at this
  exact ObsSort.not_mkApp hS hL h this hj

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
    cases h with
    | chkSub _ _ _ hinf hsub =>
      obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv hinf
      obtain ⟨k₁, hobs₁, hk₁⟩ := ObsSort.sub hS hL hE (SubK.instRev₀ hE hes hsub) hobs
      have hobs₂ := hobs₁.congr hS hL (u' := instRevAt u es 0)
        (by rw [instRevAt_ann]; exact RuleSet.DefEq.of_red (.annE _ _)) (RuleSet.DefEq.refl _)
      obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes hchk hobs₂
      exact ⟨W, k₀, hW, hobsW, hk₀.trans hk₁⟩
    | chkSing _ _ _ _ hC hs _ _ _ => exact (ObsSort.not_mkSing_instRev hS hL hobs hC hs.arity).elim
    | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
      exact (ObsSort.not_mkJoin_instRev hS hL hobs hC hj.arity).elim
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

/-- A checked core that is neither an abstraction, a pair, nor a reflexivity proof infers a type,
at which the observation passes. -/
theorem ObsSort.core_inf (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Θ Γ₀ : Ctx} {es : List Term} (hes : KArgsInf E S U k1 Γ₀ Θ es) {c W : Term}
    {P : List ObsStep} {k : Level} (hW : Chk E S U k1 (Θ ++ Γ₀) c W)
    (hobs : ObsSort E S U k1 Γ₀ (instRevAt c es 0) (instRevAt W es 0) P k)
    (hl : ∀ A b, c ≠ lam A b) (hp : ∀ a b, c ≠ pair a b) (hr : ∀ a, c ≠ Term.refl a) :
    ∃ A₀ k₀, Inf E S U k1 (Θ ++ Γ₀) c A₀ ∧
      ObsSort E S U k1 Γ₀ (instRevAt c es 0) (instRevAt A₀ es 0) P k₀ ∧ k₀.ZEq k := by
  cases hW with
  | chkSub _ _ _ hinf hsub =>
    obtain ⟨k₀, hobs₀, hk₀⟩ := ObsSort.sub hS hL hE (SubK.instRev₀ hE hes hsub) hobs
    exact ⟨_, k₀, hinf, hobs₀, hk₀⟩
  | chkLam => exact (hl _ _ rfl).elim
  | chkPair => exact (hp _ _ rfl).elim
  | chkRefl => exact (hr _ rfl).elim
  | chkSing _ _ _ _ hC hs _ _ _ => exact (ObsSort.not_mkSing_instRev hS hL hobs hC hs.arity).elim
  | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
    exact (ObsSort.not_mkJoin_instRev hS hL hobs hC hj.arity).elim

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
  | nil hX₀ => exact (RuleSet.DefEq.sort_pi (hX₀.symm.trans hS hL hX)).elim
  | fst hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX.symm.trans hS hL hX₀)).elim
  | snd hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX.symm.trans hS hL hX₀)).elim
  | @app _ _ A₁ B₁ A₀ c P₁ _ hX₀ hc hcA hrest =>
    cases hpar with
    | @cons _ _ _ Q hpc hpar₁ =>
      cases hobs' with
      | fst _ _ => exact (hpc : False).elim
      | snd _ _ => exact (hpc : False).elim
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
  cases hW with
  | chkSub _ _ _ hinf hsub =>
    cases hinf with
    | infLam hA' hC' hℓ' hb' =>
      obtain ⟨k₁, hobs₁, hk₁⟩ := ObsSort.sub hS hL hE (SubK.instRev₀ hE hes' hsub) hobsW
      have hb'chk := Inf.chk_self hb'
        (Inf.valid hE hK hS hL (.cons hΓ ⟨_, _, hA', hC', hℓ'⟩) hb')
      exact (SortsAgree.lam hE hS hL ihb hΓ hD hes hes' hees hDD₀ hX hobs hDe hbe hb'chk
        (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) hobs₁ hpar).trans (hk₁.trans hk₀)
  | chkLam _ _ _ hCpi' _ _ _ _ hAA' hb' =>
    exact (SortsAgree.lam hE hS hL ihb hΓ hD hes hes' hees hDD₀ hX hobs hDe hbe hb' hAA'
      (RuleSet.DefEq.instRevAt hCpi' es' 0) hobsW hpar).trans hk₀
  | chkSing _ _ _ _ hC hs _ _ _ =>
    exact (ObsSort.not_mkSing_instRev hS hL hobsW hC hs.arity).elim
  | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
    exact (ObsSort.not_mkJoin_instRev hS hL hobsW hC hj.arity).elim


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
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun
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
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun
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
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun
    cases hinf with
    | const hc' _ _ =>
      rw [hc] at hc'
      cases hc'
      have hsymm : Pointwise (· ≈ ·) _ ls' := Pointwise.symm
        (fun {a b} (h : a ≈ b) ↦ Level.equiv_def.mpr fun ρ ↦ (Level.equiv_def.mp h ρ).symm) hls'
      exact (ObsSort.zeq_of_erase hS hL hobs hobs₁ (.const _ hls')
        (RuleSet.DefEq.of_lequiv (LEquiv.instL_congr (LEquiv.refl _) hsymm)) hees hpar).trans
        (hk₁.trans hk₀)
  | piF hA hC₁ hℓ₁ hB hC₂ hℓ₂ ihA ihB =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨A', B', hcore, hAe, hBe⟩ := Term.stripAnn_pi_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun
    cases hinf with
    | piF hA' hC₁' hℓ₁' hB' hC₂' hℓ₂' =>
      rw [instRevAt_sort] at hobs hobs₁
      cases hobs with
      | app hX _ _ => exact (RuleSet.DefEq.sort_pi hX).elim
      | fst hX _ => exact (RuleSet.DefEq.sort_sigma hX).elim
      | snd hX _ => exact (RuleSet.DefEq.sort_sigma hX).elim
      | nil hX =>
        cases hpar
        cases hobs₁ with
        | nil hX' =>
          obtain ⟨T₂, hB'A, hT₂⟩ := Inf.ctxConv₀ hS hL hB' (RuleSet.DefEq.of_lequiv_erase hS hL hAe)
          have hB'chk := KType.chkSub (KType.sort hℓ₂') hB'A (.subConv (hT₂.trans hS hL hC₂'))
          have hz := ihB (.cons hΓ ⟨_, _, hA, hC₁, hℓ₁⟩) (Θ := []) rfl KArgsInf.nil'
            KArgsInf.nil' .nil hBe hB'chk (.nil hC₂) (.nil (RuleSet.DefEq.refl _)) .nil
          exact ((Level.ZEq.of_equiv (RuleSet.DefEq.sort_inj hX)).symm.trans
            ((Level.ZEq.imax hz).trans (.of_equiv (RuleSet.DefEq.sort_inj hX')))).trans
            (hk₁.trans hk₀)
  | infLam hA hC hℓ hb ihA ihb =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    exact SortsAgree.lam_core hE hK hS hL ihb hΓ ⟨_, _, hA, hC, hℓ⟩ hes hes' hees
      (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) hobs ht' hchk' hobs' hpar
  | infApp hf hC hpi ha ihf ihpi iha =>
    rename_i f a C A B ℓ
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨f', a', hcore, hfe, hae⟩ := Term.stripAnn_app_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun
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
  | sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂ ihA ihB =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨A', B', hcore, hAe, hBe⟩ := Term.stripAnn_sigma_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun
    cases hinf with
    | sigmaF hA' hC₁' hℓ₁' hB' hC₂' hℓ₂' =>
      rw [instRevAt_sort] at hobs hobs₁
      cases hobs with
      | app hX _ _ => exact (RuleSet.DefEq.sort_pi hX).elim
      | fst hX _ => exact (RuleSet.DefEq.sort_sigma hX).elim
      | snd hX _ => exact (RuleSet.DefEq.sort_sigma hX).elim
      | nil hX =>
        cases hpar
        cases hobs₁ with
        | nil hX' =>
          have hA'chk := KType.chkSub (KType.sort hℓ₁') hA' (.subConv hC₁')
          have hz₁ := ihA hΓ (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil hAe hA'chk
            (.nil hC₁) (.nil (RuleSet.DefEq.refl _)) .nil
          obtain ⟨T₂, hB'A, hT₂⟩ := Inf.ctxConv₀ hS hL hB' (RuleSet.DefEq.of_lequiv_erase hS hL hAe)
          have hB'chk := KType.chkSub (KType.sort hℓ₂') hB'A (.subConv (hT₂.trans hS hL hC₂'))
          have hz₂ := ihB (.cons hΓ ⟨_, _, hA, hC₁, hℓ₁⟩) (Θ := []) rfl KArgsInf.nil'
            KArgsInf.nil' .nil hBe hB'chk (.nil hC₂) (.nil (RuleSet.DefEq.refl _)) .nil
          exact ((Level.ZEq.of_equiv (RuleSet.DefEq.sort_inj hX)).symm.trans
            ((Level.ZEq.max hz₁ hz₂).trans (.of_equiv (RuleSet.DefEq.sort_inj hX')))).trans
            (hk₁.trans hk₀)
  | infFst hp hC hsig ihp ihsig =>
    rename_i p C A B ℓ
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨p', hcore, hpe⟩ := Term.stripAnn_fst_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun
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
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun
    cases hinf with
    | infSnd hp' hC' hsig' =>
      rw [instRevAt_snd, instRevAt_inst₀, instRevAt_fst] at hobs hobs₁
      have hCσ := RuleSet.DefEq.instRevAt hC es 0
      rw [instRevAt_sigma, Nat.zero_add] at hCσ
      have hCσ' := RuleSet.DefEq.instRevAt hC' es' 0
      rw [instRevAt_sigma, Nat.zero_add] at hCσ'
      exact (ihp hΓ rfl hes hes' hees hpe (Inf.chk_self hp' (Inf.valid hE hK hS hL hΓ hp'))
        (.snd hCσ hobs) (.snd hCσ' hobs₁) (.cons trivial hpar)).trans (hk₁.trans hk₀)
  | idF hA hC hℓ ha hb ihA iha ihb =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨A', a', b', hcore, hAe, hae, hbe⟩ := Term.stripAnn_ident_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun
    cases hinf with
    | idF _ _ _ _ _ =>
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
      ObsSort.core_inf hE hS hL hes' hW hobsW nofun nofun nofun
    cases hinf with
    | infJ _ _ _ _ _ _ _ =>
      exact (ObsSort.zeq_of_erase hS hL hobs hobs₁ (.jelim hae hCe hde hbe hpe)
        (RuleSet.DefEq.of_lequiv_erase hS hL (a := app (app C' b') p') (b := app (app Cm bm) pm)
          (.app (.app hCe hbe) hpe)).symm hees hpar).trans
        (hk₁.trans hk₀)
  | infAnn hA hC hℓ ha ihA iha =>
    rename_i a A _ _
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hobs₁ := hobs.congr hS hL (u' := instRevAt a es 0)
      (by rw [instRevAt_ann]; exact RuleSet.DefEq.of_red (.annE _ _)) (RuleSet.DefEq.refl _)
    exact iha hΓ rfl hes hes' hees ht' hchk' hobs₁ hobs' hpar
  | chkLam hC hD hℓ₀ hCpi hpi hA hC' hℓ' hAA' hb ihC ihpi ihA ihb =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    exact SortsAgree.lam_core hE hK hS hL ihb hΓ ⟨_, _, hA, hC', hℓ'⟩ hes hes' hees hAA'
      (RuleSet.DefEq.instRevAt hCpi es 0) hobs ht' hchk' hobs' hpar
  | chkPair hC hD hℓ₀ hCsig hsig ha hb ihC ihsig iha ihb =>
    rename_i a b C D A B ℓ₀ ℓ
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsSort.peel hE hS hL hes' hchk' hobs'
    obtain ⟨a', b', hcore, hae, hbe⟩ := Term.stripAnn_pair_of_lequiv ht'
    rw [hcore] at hW hobsW
    cases hW with
    | chkSub _ _ _ hinf _ => cases hinf
    | chkSing _ _ _ _ hC hs _ _ _ =>
      exact (ObsSort.not_mkSing_instRev hS hL hobsW hC hs.arity).elim
    | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
      exact (ObsSort.not_mkJoin_instRev hS hL hobsW hC hj.arity).elim
    | @chkPair _ _ _ _ _ A' B' _ _ _ _ _ hCsig' _ ha' hb' =>
      rw [instRevAt_pair] at hobs hobsW
      have hCσ := RuleSet.DefEq.instRevAt hCsig es 0
      rw [instRevAt_sigma, Nat.zero_add] at hCσ
      have hWσ := RuleSet.DefEq.instRevAt hCsig' es' 0
      rw [instRevAt_sigma, Nat.zero_add] at hWσ
      cases hobs with
      | nil hX => exact (RuleSet.DefEq.sort_sigma (hX.symm.trans hS hL hCσ)).elim
      | app hX _ _ => exact (RuleSet.DefEq.pi_sigma (hX.symm.trans hS hL hCσ)).elim
      | @fst _ _ A₁ B₁ P₁ _ hX hrest =>
        cases hpar with
        | @cons _ _ _ Q hpc hpar₁ =>
          cases hobsW with
          | app _ _ _ => exact (hpc : False).elim
          | snd _ _ => exact (hpc : False).elim
          | @fst _ _ A₁' B₁' _ _ hX' hrest' =>
            obtain ⟨hA₁, -⟩ := RuleSet.DefEq.sigma_inj (hCσ.symm.trans hS hL hX)
            obtain ⟨hA₁', -⟩ := RuleSet.DefEq.sigma_inj (hWσ.symm.trans hS hL hX')
            exact (iha hΓ rfl hes hes' hees hae ha'
              (hrest.congr hS hL (RuleSet.DefEq.of_red (.fstPair _ _)) hA₁.symm)
              (hrest'.congr hS hL (RuleSet.DefEq.of_red (.fstPair _ _)) hA₁'.symm)
              hpar₁).trans hk₀
      | @snd _ _ A₁ B₁ P₁ _ hX hrest =>
        cases hpar with
        | @cons _ _ _ Q hpc hpar₁ =>
          cases hobsW with
          | app _ _ _ => exact (hpc : False).elim
          | fst _ _ => exact (hpc : False).elim
          | @snd _ _ A₁' B₁' _ _ hX' hrest' =>
            obtain ⟨-, hB₁⟩ := RuleSet.DefEq.sigma_inj (hCσ.symm.trans hS hL hX)
            obtain ⟨-, hB₁'⟩ := RuleSet.DefEq.sigma_inj (hWσ.symm.trans hS hL hX')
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
                (instRevAt (B'.inst (ann a' A')) es' 0) Q k₀ := by
              rw [instRevAt_inst₀, instRevAt_ann]
              exact hrest'.congr hS hL (RuleSet.DefEq.of_red (.sndPair _ _))
                (RuleSet.DefEq.inst hB₁'.symm hfa' 0)
            exact (ihb hΓ rfl hes hes' hees hbe hb' hobsb hobsb' hpar₁).trans hk₀
  | chkRefl hC hD hℓ₀ hCid hid ha hxa hay ihC ihid iha =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hCσ := RuleSet.DefEq.instRevAt hCid es 0
    rw [instRevAt_ident] at hCσ
    exact (ObsSort.not_ident hS hL hobs hCσ).elim
  | chkSub hB hD hℓ₀ ha hsub ihB iha ihsub =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨k₁, hobs₁, hk₁⟩ := ObsSort.sub hS hL hE (SubK.instRev₀ hE hes hsub) hobs
    exact hk₁.symm.trans (iha hΓ rfl hes hes' hees ht' hchk' hobs₁ hobs' hpar)
  | chkSing _ _ _ _ hC hs _ _ _ _ _ _ =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    exact (ObsSort.not_mkSing_instRev hS hL hobs hC hs.arity).elim
  | chkJoin _ _ _ _ hC hj _ _ _ _ _ _ _ _ _ =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    exact (ObsSort.not_mkJoin_instRev hS hL hobs hC hj.arity).elim
  | subConv _ => trivial
  | subCum _ _ _ _ _ => trivial
  | subPi _ _ _ _ _ _ _ _ _ _ => trivial
  | subClassEnt _ _ _ _ => trivial
  | subClassSub _ _ _ _ => trivial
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
    (.nil (RuleSet.DefEq.refl _)) (.nil (RuleSet.DefEq.refl _)) .nil

/-- Two types of K₀ whose erasures are equal up to level equivalence infer universes that are
zero together. -/
theorem Inf.sort_zeq (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Γ : Ctx} {A A' D D' : Term} {m m' : Level}
    (hΓ : KWfCtx E S U k1 Γ) (h : Inf E S U k1 Γ A D) (hD : S.DefEq D (sort m))
    (h' : Inf E S U k1 Γ A' D') (hD' : S.DefEq D' (sort m'))
    (he : LEquiv A'.erase A.erase) : m.ZEq m' :=
  Bidir.sortsMotive hE hK hS hL h hΓ (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil he
    (Inf.chk_self h' (Inf.valid hE hK hS hL hΓ h')) (.nil hD) (.nil hD') .nil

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

/-- Sort agreement for joinable types: joinable types infer universes that are zero together,
when the rules `Sₑ` of the joinability are compatible with erasure and their erased steps lift
to annotated steps that preserve inference. The erasures of the two types reduce to terms equal
up to level equivalence; the reductions lift to annotated reductions of the types, which keep
the universes, to two types of erasures equal up to level equivalence, and these agree by
`Inf.sort_zeq`. -/
theorem Inf.sort_zeq_of_defEq (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Sₑ : RuleSet} (hC : Sₑ.EraseCompat) {R : Ctx → Term → Term → Prop}
    (hlift : ∀ {Γ : Ctx} {t T s : Term}, KWfCtx E S U k1 Γ → Inf E S U k1 Γ t T →
      Sₑ.Red t.erase s → ∃ t', Relation.ReflTransGen (R Γ) t t' ∧ t'.erase = s.erase)
    (hsr : ∀ {Γ : Ctx} {t T t' : Term}, KWfCtx E S U k1 Γ → Inf E S U k1 Γ t T →
      R Γ t t' → ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' T)
    {Γ : Ctx} {A B D D' : Term} {m n : Level} (hΓ : KWfCtx E S U k1 Γ)
    (hA : Inf E S U k1 Γ A D) (hD : S.DefEq D (sort m))
    (hB : Inf E S U k1 Γ B D') (hD' : S.DefEq D' (sort n)) (hAB : Sₑ.DefEq A B) :
    m.ZEq n := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hAB
  obtain ⟨A₁, D₁, -, hA₁e, hA₁, hD₁⟩ :=
    Inf.lift_ered (Sₑ := Sₑ) hS hL hlift hsr hΓ hA (RuleSet.RedStar.ered hC hx)
  obtain ⟨B₁, D₂, -, hB₁e, hB₁, hD₂⟩ :=
    Inf.lift_ered (Sₑ := Sₑ) hS hL hlift hsr hΓ hB (RuleSet.RedStar.ered hC hy)
  exact Inf.sort_zeq hE hK hS hL hΓ hA₁ (hD₁.trans hS hL hD) hB₁ (hD₂.trans hS hL hD')
    (by rw [hA₁e, hB₁e]; exact hxy.erase.symm)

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

/-- Sort agreement for joinable types over an environment annotating a well-formed one, whose
definitions and inductive declarations are typed as the kernel checks them. -/
theorem Inf.sort_zeq_of_defEq_env {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} {A B D D' : Term} {m n : Level} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (hA : Inf E' E'.rules U k1 Γ A D) (hD : E'.rules.DefEq D (sort m))
    (hB' : Inf E' E'.rules U k1 Γ B D') (hD' : E'.rules.DefEq D' (sort n))
    (hAB : E'.rules.DefEq A B) : m.ZEq n :=
  Inf.sort_zeq_of_defEq h₀.wf.closedTypes hK (Env.rules_stable E') (Env.rules_levelCompat E')
    (Env.rules_eraseCompat E) (R := fun Γ ↦ RedA E' E'.rules U k1 E'.RulesA Γ true)
    (fun hΓ' h hred ↦ Inf.lift_env hW h₀ hK hB hI hΓ' h hred)
    (fun hΓ' h hst ↦ Inf.redA_env h₀.wf.closedTypes hK hB hI hΓ' h hst) hΓ hA hD hB' hD'
    ((h₀.defEq hW).mpr hAB)

end Eigenius
