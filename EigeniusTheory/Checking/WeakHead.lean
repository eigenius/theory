module

public import EigeniusTheory.Checking.Conversion

/-!
# Weak-head reduction

Chapter 6, Section 6.2 (`def:checking-wh`, `lem:checking-wh`, `lem:checking-whnf-stable`).

Weak-head reduction contracts a redex at a prefix of the spine of a term, or takes a weak-head
step of the major premise of `J` or of a constant with rules applied to all its arguments
(`WhStep`). The rules of an environment have the shape it relies on (`WHShape`): a rule with
arguments matches a constructor application, a constant without rules applied to arguments, in
its last argument, and fires on every application of the constant to as many arguments whose
last argument applies the same constructor to as many arguments.

Weak-head reduction is contained in reduction and deterministic (`WhStep.toRed`, `WhStep.det`,
`lem:checking-wh`). A term without weak-head step is a weak-head normal form in the sense of
`Rigid`: a step of it is a step of a component, and its reduct is again without weak-head step
and reflects the spines of constants (`Whnf.step`), so every reduct is taken componentwise
(`Whnf.rigid`, `lem:checking-whnf-stable`). A reduct of a term without weak-head step, and a term
identical to one up to the equivalence of levels, has no weak-head step (`Whnf.redStar`,
`Whnf.lequiv`). On a strongly normalizing term weak-head reduction
reaches a normal form, and the relation from a term to it is a weak-head normalization strategy
in the sense of the conversion test (`whStrategy`).
-/

@[expose] public section

namespace Eigenius

open Term Relation

namespace Term

theorem eq_lam_of_formIdx {t : Term} (h : t.formIdx = 4) : ∃ A b, t = lam A b := by
  cases t <;> simp_all [formIdx]

theorem eq_pair_of_formIdx {t : Term} (h : t.formIdx = 7) : ∃ a b, t = pair a b := by
  cases t <;> simp_all [formIdx]

theorem eq_refl_of_formIdx {t : Term} (h : t.formIdx = 11) : ∃ a, t = refl a := by
  cases t <;> simp_all [formIdx]

theorem eq_rvalCons_of_formIdx {t : Term} (h : t.formIdx = 17) :
    ∃ k a r, t = rvalCons k a r := by
  cases t <;> simp_all [formIdx]

end Term

namespace RuleSet

variable {S : RuleSet}

/-! ### Weak-head steps -/

/-- A step at the root of a term: a computation rule of `def:mltt-defeq` other than nothing, at
the term itself. -/
inductive RootStep (S : RuleSet) : Term → Term → Prop
  | beta (A b a : Term) : RootStep S (app (lam A b) a) (b.inst a)
  | fstPair (a b : Term) : RootStep S (fst (pair a b)) a
  | sndPair (a b : Term) : RootStep S (snd (pair a b)) b
  | annE (a A : Term) : RootStep S (ann a A) a
  | jRefl (a C d b a' : Term) : RootStep S (jelim a C d b (refl a')) d
  | projHit (l : Name) (a r : Term) : RootStep S (proj (rvalCons l a r) l) a
  | projMiss {k l : Name} (hne : k ≠ l) (a r : Term) :
      RootStep S (proj (rvalCons k a r) l) (proj r l)
  | rule {t u : Term} : S.R t u → RootStep S t u

/-- Weak-head reduction (`def:checking-wh`): a root step at a prefix of the spine, or a weak-head
step of the major premise of `J` or of a constant with rules applied to all its arguments. -/
inductive WhStep (S : RuleSet) : Term → Term → Prop
  | root {t u : Term} : RootStep S t u → WhStep S t u
  | app {f f' a : Term} : WhStep S f f' → WhStep S (app f a) (app f' a)
  | fst {p p' : Term} : WhStep S p p' → WhStep S (fst p) (fst p')
  | snd {p p' : Term} : WhStep S p p' → WhStep S (snd p) (snd p')
  | proj {r r' : Term} {l : Name} : WhStep S r r' → WhStep S (proj r l) (proj r' l)
  | jelim {a C d b p p' : Term} : WhStep S p p' →
      WhStep S (jelim a C d b p) (jelim a C d b p')
  | major {f m m' : Term} {c : Name} {ls : List Level} {as : List Term} :
      f = mkApp (const c ls) as → S.arity c = some (as.length + 1) → WhStep S m m' →
      WhStep S (app f m) (app f m')

/-- A term in weak-head normal form: no weak-head step applies to it. -/
def Whnf (S : RuleSet) (w : Term) : Prop :=
  ∀ u, ¬ S.WhStep w u

/-- The shape of the rules that weak-head reduction relies on: a rule with arguments matches a
constructor application in its last argument, and fires on every application of the constant to
as many arguments whose last argument applies the same constructor to as many arguments. -/
structure WHShape (S : RuleSet) : Prop where
  last : ∀ {c : Name} {ls : List Level} {as : List Term} {a u : Term},
    S.R (app (mkApp (const c ls) as) a) u →
    ∃ k ls' bs, a = mkApp (const k ls') bs ∧ S.arity k = none
  stable : ∀ {c : Name} {ls : List Level} {as as' : List Term} {k : Name} {ls' : List Level}
    {bs bs' : List Term} {u : Term},
    S.R (app (mkApp (const c ls) as) (mkApp (const k ls') bs)) u → as'.length = as.length →
    bs'.length = bs.length → ∃ u', S.R (app (mkApp (const c ls) as') (mkApp (const k ls') bs')) u'

theorem RootStep.toRed {t u : Term} (h : S.RootStep t u) : S.Red t u := by
  cases h with
  | beta A b a => exact .beta A b a
  | fstPair => exact .fstPair _ _
  | sndPair => exact .sndPair _ _
  | annE => exact .annE _ _
  | jRefl => exact .jRefl _ _ _ _ _
  | projHit l => exact .projHit l _ _
  | projMiss hne => exact .projMiss hne _ _
  | rule h => exact .rule h

/-- `lem:checking-wh` (1): weak-head reduction is contained in reduction. -/
theorem WhStep.toRed {t u : Term} (h : S.WhStep t u) : S.Red t u := by
  induction h with
  | root h => exact h.toRed
  | app _ ih => exact .app₁ ih
  | fst _ ih => exact .fst₁ ih
  | snd _ ih => exact .snd₁ ih
  | proj _ ih => exact .proj₁ ih
  | jelim _ ih => exact .jelim₄ ih
  | major _ _ _ ih => exact .app₂ ih

theorem WhStep.toRedStar {t u : Term} (h : ReflTransGen S.WhStep t u) : S.RedStar t u := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h.toRed

/-! ### Terms without weak-head steps -/

theorem rule_not_former {t u : Term} (h : S.R t u) (ht : ¬ IsConstOrApp t) : False := by
  obtain ⟨c, ls, args, he, -⟩ := S.shape h
  exact mkApp_const_ne ht he.symm

theorem whnf_bvar (i : Nat) : S.Whnf (bvar i) := by
  intro u h
  cases h with | root h => cases h with | rule h => exact rule_not_former h nofun

theorem whnf_sort (ℓ : Level) : S.Whnf (sort ℓ) := by
  intro u h
  cases h with | root h => cases h with | rule h => exact rule_not_former h nofun

theorem whnf_pi (A B : Term) : S.Whnf (pi A B) := by
  intro u h
  cases h with | root h => cases h with | rule h => exact rule_not_former h nofun

theorem whnf_lam (A b : Term) : S.Whnf (lam A b) := by
  intro u h
  cases h with | root h => cases h with | rule h => exact rule_not_former h nofun

theorem whnf_sigma (A B : Term) : S.Whnf (sigma A B) := by
  intro u h
  cases h with | root h => cases h with | rule h => exact rule_not_former h nofun

theorem whnf_pair (a b : Term) : S.Whnf (pair a b) := by
  intro u h
  cases h with | root h => cases h with | rule h => exact rule_not_former h nofun

theorem whnf_ident (A a b : Term) : S.Whnf (ident A a b) := by
  intro u h
  cases h with | root h => cases h with | rule h => exact rule_not_former h nofun

theorem whnf_refl (a : Term) : S.Whnf (refl a) := by
  intro u h
  cases h with | root h => cases h with | rule h => exact rule_not_former h nofun

theorem whnf_recEmpty (w : Level) : S.Whnf (recEmpty w) := by
  intro u h
  cases h with | root h => cases h with | rule h => exact rule_not_former h nofun

theorem whnf_recCons (l : Name) (A R : Term) : S.Whnf (recCons l A R) := by
  intro u h
  cases h with | root h => cases h with | rule h => exact rule_not_former h nofun

theorem whnf_rvalEmpty : S.Whnf rvalEmpty := by
  intro u h
  cases h with | root h => cases h with | rule h => exact rule_not_former h nofun

theorem whnf_rvalCons (l : Name) (a r : Term) : S.Whnf (rvalCons l a r) := by
  intro u h
  cases h with | root h => cases h with | rule h => exact rule_not_former h nofun

/-- A constant applied to fewer arguments than it has premises, or a constant without rules
applied to arguments, has no weak-head step. -/
theorem whnf_mkApp_const {c : Name} {ls : List Level} :
    ∀ {as : List Term}, (∀ n, S.arity c = some n → as.length < n) →
      S.Whnf (mkApp (const c ls) as) := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro hno u h
    cases h with
    | root h =>
      cases h with
      | rule h =>
        obtain ⟨c', ls', args, he, har⟩ := S.shape h
        obtain ⟨rfl, -, rfl⟩ := mkApp_const_inj (args := []) he
        exact absurd (hno _ har) (by simp)
  | append_singleton as a ih =>
    intro hno u h
    rw [mkApp_concat] at h
    generalize hf : mkApp (const c ls) as = f at h
    cases h with
    | root h =>
      cases h with
      | beta A b a => exact mkApp_const_ne_lam hf
      | rule h =>
        obtain ⟨c', ls', args, he, har⟩ := S.shape h
        rw [← hf, ← mkApp_concat] at he
        obtain ⟨rfl, -, rfl⟩ := mkApp_const_inj he
        exact absurd (hno _ har) (by simp)
    | app h =>
      subst hf
      exact ih (fun n hn ↦ by have := hno n hn; simp at this; omega) _ h
    | major hf' har _ =>
      rw [← hf] at hf'
      obtain ⟨rfl, -, rfl⟩ := mkApp_const_inj hf'
      exact absurd (hno _ har) (by simp)

/-! ### Determinacy -/

/-- `lem:checking-wh` (1): weak-head reduction is deterministic. -/
theorem WhStep.det (hW : S.WHShape) {t u u' : Term} (h : S.WhStep t u) (h' : S.WhStep t u') :
    u = u' := by
  induction h generalizing u' with
  | root h =>
    cases h with
    | beta A b a =>
      cases h' with
      | root h' =>
        cases h' with
        | beta => rfl
        | rule h' =>
          obtain ⟨c, ls, args, he, -⟩ := S.shape h'
          obtain ⟨as, -, hl⟩ := mkApp_const_eq_app he.symm
          exact absurd hl.symm mkApp_const_ne_lam
      | app h' => exact absurd h' (whnf_lam A b _)
      | major hf _ _ => exact absurd hf.symm mkApp_const_ne_lam
    | fstPair a b =>
      cases h' with
      | root h' =>
        cases h' with
        | fstPair => rfl
        | rule h' => exact (rule_not_former h' nofun).elim
      | fst h' => exact absurd h' (whnf_pair _ _ _)
    | sndPair a b =>
      cases h' with
      | root h' =>
        cases h' with
        | sndPair => rfl
        | rule h' => exact (rule_not_former h' nofun).elim
      | snd h' => exact absurd h' (whnf_pair _ _ _)
    | annE a A =>
      cases h' with
      | root h' =>
        cases h' with
        | annE => rfl
        | rule h' => exact (rule_not_former h' nofun).elim
    | jRefl a C d b a' =>
      cases h' with
      | root h' =>
        cases h' with
        | jRefl => rfl
        | rule h' => exact (rule_not_former h' nofun).elim
      | jelim h' => exact absurd h' (whnf_refl a' _)
    | projHit l a r =>
      cases h' with
      | root h' =>
        cases h' with
        | projHit => rfl
        | projMiss hne => exact absurd rfl hne
        | rule h' => exact (rule_not_former h' nofun).elim
      | proj h' => exact absurd h' (whnf_rvalCons _ _ _ _)
    | projMiss hne a r =>
      cases h' with
      | root h' =>
        cases h' with
        | projHit => exact absurd rfl hne
        | projMiss => rfl
        | rule h' => exact (rule_not_former h' nofun).elim
      | proj h' => exact absurd h' (whnf_rvalCons _ _ _ _)
    | rule h =>
      cases h' with
      | root h' =>
        cases h' with
        | rule h' => exact S.det h h'
        | beta A b a =>
          obtain ⟨c, ls, args, he, -⟩ := S.shape h
          obtain ⟨as, -, hl⟩ := mkApp_const_eq_app he.symm
          exact absurd hl.symm mkApp_const_ne_lam
        | _ => exact (rule_not_former h nofun).elim
      | app h' =>
        obtain ⟨c, ls, args, he, har⟩ := S.shape h
        obtain ⟨as, rfl, rfl⟩ := mkApp_const_eq_app he.symm
        exact absurd h' (whnf_mkApp_const (fun n hn ↦ by
          rw [har] at hn; cases hn; simp) _)
      | major hf _ hm =>
        subst hf
        obtain ⟨k, ls', bs, rfl, hk⟩ := hW.last h
        exact absurd hm (whnf_mkApp_const (fun n hn ↦ by rw [hk] at hn; cases hn) _)
      | _ => exact (rule_not_former h nofun).elim
  | app h ih =>
    cases h' with
    | root h' =>
      cases h' with
      | beta A b a => exact absurd h (whnf_lam A b _)
      | rule h' =>
        obtain ⟨c, ls, args, he, har⟩ := S.shape h'
        obtain ⟨as, rfl, rfl⟩ := mkApp_const_eq_app he.symm
        exact absurd h (whnf_mkApp_const (fun n hn ↦ by
          rw [har] at hn; cases hn; simp) _)
    | app h' => rw [ih h']
    | major hf har _ =>
      subst hf
      exact absurd h (whnf_mkApp_const (fun n hn ↦ by rw [har] at hn; cases hn; omega) _)
  | fst h ih =>
    cases h' with
    | root h' =>
      cases h' with
      | fstPair => exact absurd h (whnf_pair _ _ _)
      | rule h' => exact (rule_not_former h' nofun).elim
    | fst h' => rw [ih h']
  | snd h ih =>
    cases h' with
    | root h' =>
      cases h' with
      | sndPair => exact absurd h (whnf_pair _ _ _)
      | rule h' => exact (rule_not_former h' nofun).elim
    | snd h' => rw [ih h']
  | proj h ih =>
    cases h' with
    | root h' =>
      cases h' with
      | projHit => exact absurd h (whnf_rvalCons _ _ _ _)
      | projMiss => exact absurd h (whnf_rvalCons _ _ _ _)
      | rule h' => exact (rule_not_former h' nofun).elim
    | proj h' => rw [ih h']
  | jelim h ih =>
    cases h' with
    | root h' =>
      cases h' with
      | jRefl a C d b a' => exact absurd h (whnf_refl a' _)
      | rule h' => exact (rule_not_former h' nofun).elim
    | jelim h' => rw [ih h']
  | major hf har hm ih =>
    cases h' with
    | root h' =>
      cases h' with
      | beta A b a => exact absurd hf.symm mkApp_const_ne_lam
      | rule h' =>
        subst hf
        obtain ⟨k, ls', bs, rfl, hk⟩ := hW.last h'
        exact absurd hm (whnf_mkApp_const (fun n hn ↦ by rw [hk] at hn; cases hn) _)
    | app h' =>
      subst hf
      exact absurd h' (whnf_mkApp_const (fun n hn ↦ by rw [har] at hn; cases hn; omega) _)
    | major hf' _ hm' => rw [ih hm']

/-! ### Stability of weak-head normal forms -/

/-- Spines of constants are reflected along a step: a reduct that applies a constant to arguments
comes from an application of the constant to as many arguments. -/
def SpineRefl (w w' : Term) : Prop :=
  ∀ c ls bs, w' = mkApp (const c ls) bs → ∃ as, w = mkApp (const c ls) as ∧ as.length = bs.length

theorem spineRefl_of_not {w w' : Term} (h : ¬ IsConstOrApp w') : SpineRefl w w' :=
  fun _ _ _ he ↦ absurd he.symm (mkApp_const_ne h)

/-- `lem:checking-whnf-stable`, one step: a step of a term without weak-head step is a step of a
component, and its reduct has no weak-head step and reflects the spines of constants. -/
theorem Whnf.step (hW : S.WHShape) {w w' : Term} (h : S.Red w w') (hw : S.Whnf w) :
    S.Whnf w' ∧ S.CompRed w w' ∧ SpineRefl w w' := by
  induction h with
  | beta A b a => exact absurd (WhStep.root (.beta A b a)) (hw _)
  | fstPair a b => exact absurd (WhStep.root (.fstPair a b)) (hw _)
  | sndPair a b => exact absurd (WhStep.root (.sndPair a b)) (hw _)
  | annE a A => exact absurd (WhStep.root (.annE a A)) (hw _)
  | jRefl a C d b a' => exact absurd (WhStep.root (.jRefl a C d b a')) (hw _)
  | projHit l a r => exact absurd (WhStep.root (.projHit l a r)) (hw _)
  | projMiss hne a r => exact absurd (WhStep.root (.projMiss hne a r)) (hw _)
  | rule hr => exact absurd (WhStep.root (.rule hr)) (hw _)
  | pi₁ h => exact ⟨whnf_pi _ _, ⟨rfl, rfl, nofun, .cons (.single h) (.cons .refl .nil)⟩,
      spineRefl_of_not nofun⟩
  | pi₂ h => exact ⟨whnf_pi _ _, ⟨rfl, rfl, nofun, .cons .refl (.cons (.single h) .nil)⟩,
      spineRefl_of_not nofun⟩
  | lam₁ h => exact ⟨whnf_lam _ _, ⟨rfl, rfl, nofun, .cons (.single h) (.cons .refl .nil)⟩,
      spineRefl_of_not nofun⟩
  | lam₂ h => exact ⟨whnf_lam _ _, ⟨rfl, rfl, nofun, .cons .refl (.cons (.single h) .nil)⟩,
      spineRefl_of_not nofun⟩
  | sigma₁ h => exact ⟨whnf_sigma _ _, ⟨rfl, rfl, nofun, .cons (.single h) (.cons .refl .nil)⟩,
      spineRefl_of_not nofun⟩
  | sigma₂ h => exact ⟨whnf_sigma _ _, ⟨rfl, rfl, nofun, .cons .refl (.cons (.single h) .nil)⟩,
      spineRefl_of_not nofun⟩
  | pair₁ h => exact ⟨whnf_pair _ _, ⟨rfl, rfl, nofun, .cons (.single h) (.cons .refl .nil)⟩,
      spineRefl_of_not nofun⟩
  | pair₂ h => exact ⟨whnf_pair _ _, ⟨rfl, rfl, nofun, .cons .refl (.cons (.single h) .nil)⟩,
      spineRefl_of_not nofun⟩
  | ident₁ h => exact ⟨whnf_ident _ _ _,
      ⟨rfl, rfl, nofun, .cons (.single h) (.cons .refl (.cons .refl .nil))⟩, spineRefl_of_not nofun⟩
  | ident₂ h => exact ⟨whnf_ident _ _ _,
      ⟨rfl, rfl, nofun, .cons .refl (.cons (.single h) (.cons .refl .nil))⟩, spineRefl_of_not nofun⟩
  | ident₃ h => exact ⟨whnf_ident _ _ _,
      ⟨rfl, rfl, nofun, .cons .refl (.cons .refl (.cons (.single h) .nil))⟩, spineRefl_of_not nofun⟩
  | refl₁ h =>
    exact ⟨whnf_refl _, ⟨rfl, rfl, nofun, .cons (.single h) .nil⟩, spineRefl_of_not nofun⟩
  | recCons₁ h => exact ⟨whnf_recCons _ _ _,
      ⟨rfl, rfl, nofun, .cons (.single h) (.cons .refl .nil)⟩, spineRefl_of_not nofun⟩
  | recCons₂ h => exact ⟨whnf_recCons _ _ _,
      ⟨rfl, rfl, nofun, .cons .refl (.cons (.single h) .nil)⟩, spineRefl_of_not nofun⟩
  | rvalCons₁ h => exact ⟨whnf_rvalCons _ _ _,
      ⟨rfl, rfl, nofun, .cons (.single h) (.cons .refl .nil)⟩, spineRefl_of_not nofun⟩
  | rvalCons₂ h => exact ⟨whnf_rvalCons _ _ _,
      ⟨rfl, rfl, nofun, .cons .refl (.cons (.single h) .nil)⟩, spineRefl_of_not nofun⟩
  | ann₁ _ _ => exact absurd (WhStep.root (.annE _ _)) (hw _)
  | ann₂ _ _ => exact absurd (WhStep.root (.annE _ _)) (hw _)
  | @app₁ f f' a hf ih =>
    obtain ⟨hf'w, hfc, hfs⟩ := ih fun u hu ↦ hw _ (.app hu)
    refine ⟨?_, ⟨rfl, rfl, nofun, .cons (.single hf) (.cons .refl .nil)⟩, ?_⟩
    · intro u hu
      cases hu with
      | root hr =>
        cases hr with
        | beta A b =>
          obtain ⟨A₀, b₀, rfl⟩ := eq_lam_of_formIdx hfc.1
          exact hw _ (.root (.beta A₀ b₀ a))
        | rule hr =>
          obtain ⟨c, ls, args, he, -⟩ := S.shape hr
          obtain ⟨as, -, rfl⟩ := mkApp_const_eq_app he.symm
          obtain ⟨k, ls', bs, rfl, -⟩ := hW.last hr
          obtain ⟨as₀, rfl, hlen⟩ := hfs c ls as rfl
          obtain ⟨u', hu'⟩ := hW.stable hr hlen rfl
          exact hw _ (.root (.rule hu'))
      | app h => exact hf'w _ h
      | major hf' har hm =>
        subst hf'
        obtain ⟨as₀, rfl, hlen⟩ := hfs _ _ _ rfl
        exact hw _ (.major rfl (by rw [har, hlen]) hm)
    · intro c ls bs he
      obtain ⟨bs₀, rfl, rfl⟩ := mkApp_const_eq_app he.symm
      obtain ⟨as₀, rfl, hlen⟩ := hfs c ls bs₀ rfl
      exact ⟨as₀ ++ [a], (mkApp_concat ..).symm, by simp [hlen]⟩
  | @app₂ f a a' ha ih =>
    -- in a full application of a constant with rules, the argument is in weak-head normal form
    have hfull : ∀ c ls as, f = mkApp (const c ls) as → S.arity c = some (as.length + 1) →
        S.Whnf a := fun c ls as hf har u hu ↦ hw _ (.major hf har hu)
    refine ⟨?_, ⟨rfl, rfl, nofun, .cons .refl (.cons (.single ha) .nil)⟩, ?_⟩
    · intro u hu
      cases hu with
      | root hr =>
        cases hr with
        | beta A b => exact hw _ (.root (.beta A b a))
        | rule hr =>
          obtain ⟨c, ls, args, he, har⟩ := S.shape hr
          obtain ⟨as, rfl, rfl⟩ := mkApp_const_eq_app he.symm
          obtain ⟨k, ls', bs, rfl, -⟩ := hW.last hr
          obtain ⟨-, -, has⟩ := ih (hfull c ls as rfl (by simpa using har))
          obtain ⟨bs₀, rfl, hlen⟩ := has k ls' bs rfl
          obtain ⟨u', hu'⟩ := hW.stable hr rfl hlen
          exact hw _ (.root (.rule hu'))
      | app h => exact hw _ (.app h)
      | major hf har hm => exact (ih (hfull _ _ _ hf har)).1 _ hm
    · intro c ls bs he
      obtain ⟨bs₀, rfl, rfl⟩ := mkApp_const_eq_app he.symm
      exact ⟨bs₀ ++ [a], (mkApp_concat ..).symm, by simp⟩
  | @fst₁ p p' hp ih =>
    obtain ⟨hp'w, hpc, -⟩ := ih fun u hu ↦ hw _ (.fst hu)
    refine ⟨?_, ⟨rfl, rfl, nofun, .cons (.single hp) .nil⟩, spineRefl_of_not nofun⟩
    intro u hu
    cases hu with
    | root hr =>
      cases hr with
      | fstPair =>
        obtain ⟨a₀, b₀, rfl⟩ := eq_pair_of_formIdx hpc.1
        exact hw _ (.root (.fstPair a₀ b₀))
      | rule hr => exact rule_not_former hr nofun
    | fst h => exact hp'w _ h
  | @snd₁ p p' hp ih =>
    obtain ⟨hp'w, hpc, -⟩ := ih fun u hu ↦ hw _ (.snd hu)
    refine ⟨?_, ⟨rfl, rfl, nofun, .cons (.single hp) .nil⟩, spineRefl_of_not nofun⟩
    intro u hu
    cases hu with
    | root hr =>
      cases hr with
      | sndPair =>
        obtain ⟨a₀, b₀, rfl⟩ := eq_pair_of_formIdx hpc.1
        exact hw _ (.root (.sndPair a₀ b₀))
      | rule hr => exact rule_not_former hr nofun
    | snd h => exact hp'w _ h
  | @proj₁ r r' l hr ih =>
    obtain ⟨hr'w, hrc, -⟩ := ih fun u hu ↦ hw _ (.proj hu)
    refine ⟨?_, ⟨rfl, rfl, nofun, .cons (.single hr) .nil⟩, spineRefl_of_not nofun⟩
    intro u hu
    cases hu with
    | root hr =>
      cases hr with
      | projHit =>
        obtain ⟨k₀, a₀, r₀, rfl⟩ := eq_rvalCons_of_formIdx hrc.1
        obtain rfl : k₀ = _ := Option.some.inj hrc.2.1
        exact hw _ (.root (.projHit _ a₀ r₀))
      | projMiss hne =>
        obtain ⟨k₀, a₀, r₀, rfl⟩ := eq_rvalCons_of_formIdx hrc.1
        obtain rfl : k₀ = _ := Option.some.inj hrc.2.1
        exact hw _ (.root (.projMiss hne a₀ r₀))
      | rule hr => exact rule_not_former hr nofun
    | proj h => exact hr'w _ h
  | @jelim₀ a a' C d b p h _ =>
    refine ⟨?_, ⟨rfl, rfl, nofun, .cons (.single h) (.cons .refl (.cons .refl (.cons .refl
      (.cons .refl .nil))))⟩, spineRefl_of_not nofun⟩
    intro u hu
    cases hu with
    | root hr =>
      cases hr with
      | jRefl => exact hw _ (.root (.jRefl _ _ _ _ _))
      | rule hr => exact rule_not_former hr nofun
    | jelim h' => exact hw _ (.jelim h')
  | @jelim₁ a C C' d b p h _ =>
    refine ⟨?_, ⟨rfl, rfl, nofun, .cons .refl (.cons (.single h) (.cons .refl (.cons .refl
      (.cons .refl .nil))))⟩, spineRefl_of_not nofun⟩
    intro u hu
    cases hu with
    | root hr =>
      cases hr with
      | jRefl => exact hw _ (.root (.jRefl _ _ _ _ _))
      | rule hr => exact rule_not_former hr nofun
    | jelim h' => exact hw _ (.jelim h')
  | @jelim₂ a C d d' b p h _ =>
    refine ⟨?_, ⟨rfl, rfl, nofun, .cons .refl (.cons .refl (.cons (.single h) (.cons .refl
      (.cons .refl .nil))))⟩, spineRefl_of_not nofun⟩
    intro u hu
    cases hu with
    | root hr =>
      cases hr with
      | jRefl => exact hw _ (.root (.jRefl _ _ _ _ _))
      | rule hr => exact rule_not_former hr nofun
    | jelim h' => exact hw _ (.jelim h')
  | @jelim₃ a C d b b' p h _ =>
    refine ⟨?_, ⟨rfl, rfl, nofun, .cons .refl (.cons .refl (.cons .refl (.cons (.single h)
      (.cons .refl .nil))))⟩, spineRefl_of_not nofun⟩
    intro u hu
    cases hu with
    | root hr =>
      cases hr with
      | jRefl => exact hw _ (.root (.jRefl _ _ _ _ _))
      | rule hr => exact rule_not_former hr nofun
    | jelim h' => exact hw _ (.jelim h')
  | @jelim₄ a C d b p p' hp ih =>
    obtain ⟨hp'w, hpc, -⟩ := ih fun u hu ↦ hw _ (.jelim hu)
    refine ⟨?_, ⟨rfl, rfl, nofun, .cons .refl (.cons .refl (.cons .refl (.cons .refl
      (.cons (.single hp) .nil))))⟩, spineRefl_of_not nofun⟩
    intro u hu
    cases hu with
    | root hr =>
      cases hr with
      | jRefl =>
        obtain ⟨a₀, rfl⟩ := eq_refl_of_formIdx hpc.1
        exact hw _ (.root (.jRefl _ _ _ _ a₀))
      | rule hr => exact rule_not_former hr nofun
    | jelim h => exact hp'w _ h

/-- Componentwise reducts compose. -/
theorem CompRed.trans {w u v : Term} (h₁ : S.CompRed w u) (h₂ : S.CompRed u v) :
    S.CompRed w v := by
  obtain ⟨hf₁, hl₁, ha₁, hc₁⟩ := h₁
  obtain ⟨hf₂, hl₂, ha₂, hc₂⟩ := h₂
  refine ⟨hf₁.trans hf₂, hl₁.trans hl₂, fun hn ↦ ?_, ?_⟩
  · have hu := ha₁ hn
    subst hu
    exact ha₂ hn
  · exact List.forall₂_zigzag (R₃ := Eq) (fun h₁ h₂ h₃ ↦ h₃ ▸ h₁.trans h₂) hc₁ hc₂
      (List.forall₂_refl' (fun _ ↦ rfl) _)

/-- `lem:checking-whnf-stable`: a term without weak-head step is a weak-head normal form, every
reduct of it being taken componentwise. -/
theorem Whnf.rigid (hW : S.WHShape) {w : Term} (hw : S.Whnf w) : S.Rigid w := by
  have key : ∀ u, S.RedStar w u → S.Whnf u ∧ S.CompRed w u := by
    intro u hu
    induction hu with
    | refl => exact ⟨hw, CompRed.refl _⟩
    | tail _ hs ih =>
      obtain ⟨hu, hc⟩ := ih
      obtain ⟨hv, hc', -⟩ := Whnf.step hW hs hu
      exact ⟨hv, hc.trans hc'⟩
  exact fun u hu ↦ (key u hu).2

/-- `lem:checking-whnf-stable`: a reduct of a term without weak-head step has no weak-head
step. -/
theorem Whnf.redStar (hW : S.WHShape) {w u : Term} (hw : S.Whnf w) (h : S.RedStar w u) :
    S.Whnf u := by
  induction h with
  | refl => exact hw
  | tail _ hs ih => exact (Whnf.step hW hs ih).1

/-! ### Weak-head steps up to the equivalence of levels -/

/-- A term identical, up to the equivalence of levels, to a term with a step at the root has a
step at the root. -/
theorem RootStep.lequiv (hL : S.LevelCompat) {t u t' : Term} (h : S.RootStep t u)
    (ht : LEquiv t t') : ∃ u', S.RootStep t' u' := by
  cases h with
  | beta A b a =>
    cases ht with | app hf _ => cases hf with | lam _ _ => exact ⟨_, .beta _ _ _⟩
  | fstPair a b =>
    cases ht with | fst hp => cases hp with | pair _ _ => exact ⟨_, .fstPair _ _⟩
  | sndPair a b =>
    cases ht with | snd hp => cases hp with | pair _ _ => exact ⟨_, .sndPair _ _⟩
  | annE a A => cases ht with | ann _ _ => exact ⟨_, .annE _ _⟩
  | jRefl a C d b a' =>
    cases ht with
    | jelim _ _ _ _ hp => cases hp with | reflC _ => exact ⟨_, .jRefl _ _ _ _ _⟩
  | projHit l a r =>
    cases ht with
    | proj _ hr => cases hr with | rvalCons _ _ _ => exact ⟨_, .projHit l _ _⟩
  | projMiss hne a r =>
    cases ht with
    | proj _ hr => cases hr with | rvalCons _ _ _ => exact ⟨_, .projMiss hne _ _⟩
  | rule hR =>
    obtain ⟨u', hR', -⟩ := hL hR ht
    exact ⟨u', .rule hR'⟩

/-- A term identical, up to the equivalence of levels, to a term with a weak-head step has a
weak-head step. -/
theorem WhStep.lequiv (hL : S.LevelCompat) {t u t' : Term} (h : S.WhStep t u)
    (ht : LEquiv t t') : ∃ u', S.WhStep t' u' := by
  induction h generalizing t' with
  | root h =>
    obtain ⟨u', h'⟩ := h.lequiv hL ht
    exact ⟨u', .root h'⟩
  | app _ ih =>
    cases ht with
    | app hf _ =>
      obtain ⟨_, h'⟩ := ih hf
      exact ⟨_, .app h'⟩
  | fst _ ih =>
    cases ht with
    | fst hp =>
      obtain ⟨_, h'⟩ := ih hp
      exact ⟨_, .fst h'⟩
  | snd _ ih =>
    cases ht with
    | snd hp =>
      obtain ⟨_, h'⟩ := ih hp
      exact ⟨_, .snd h'⟩
  | proj _ ih =>
    cases ht with
    | proj _ hr =>
      obtain ⟨_, h'⟩ := ih hr
      exact ⟨_, .proj h'⟩
  | jelim _ ih =>
    cases ht with
    | jelim _ _ _ _ hp =>
      obtain ⟨_, h'⟩ := ih hp
      exact ⟨_, .jelim h'⟩
  | major hf har _ ih =>
    cases ht with
    | app hf' hm =>
      subst hf
      obtain ⟨ls', as', rfl, -, has⟩ := LEquiv.mkApp_const_inv hf'
      obtain ⟨_, h'⟩ := ih hm
      exact ⟨_, .major rfl (has.1 ▸ har) h'⟩

/-- A term identical, up to the equivalence of levels, to a term without weak-head step has no
weak-head step. -/
theorem Whnf.lequiv (hL : S.LevelCompat) {w w' : Term} (hw : S.Whnf w) (h : LEquiv w' w) :
    S.Whnf w' := by
  intro u hu
  obtain ⟨u', hu'⟩ := hu.lequiv hL h
  exact hw u' hu'

/-! ### The strategy -/

/-- On a strongly normalizing term weak-head reduction reaches a term without weak-head step. -/
theorem WhStep.exists_whnf {t : Term} (h : S.SN t) :
    ∃ w, ReflTransGen S.WhStep t w ∧ S.Whnf w := by
  induction h with
  | intro t _ ih =>
    by_cases hs : ∃ u, S.WhStep t u
    · obtain ⟨u, hu⟩ := hs
      obtain ⟨w, hw, hnf⟩ := ih u hu.toRed
      exact ⟨w, .head hu hw, hnf⟩
    · exact ⟨t, .refl, fun u hu ↦ hs ⟨u, hu⟩⟩

/-- `lem:checking-wh` (1): the weak-head normal form a term reaches is unique. -/
theorem WhStep.whnf_unique (hW : S.WHShape) {t w w' : Term} (h : ReflTransGen S.WhStep t w)
    (hw : S.Whnf w) (h' : ReflTransGen S.WhStep t w') (hw' : S.Whnf w') : w = w' := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    cases h' using ReflTransGen.head_induction_on with
    | refl => rfl
    | head hs _ => exact absurd hs (hw _)
  | head hs _ ih =>
    cases h' using ReflTransGen.head_induction_on with
    | refl => exact absurd hs (hw' _)
    | head hs' hr' =>
      obtain rfl := WhStep.det hW hs hs'
      exact ih hr'

/-- The weak-head normalization strategy of `def:checking-wh`, for a rule set of the shape it
relies on. -/
def whStrategy (hW : S.WHShape) : WHStrategy S where
  nf t w := ReflTransGen S.WhStep t w ∧ S.Whnf w
  det h h' := WhStep.whnf_unique hW h.1 h.2 h'.1 h'.2
  red h := WhStep.toRedStar h.1
  rigid h := Whnf.rigid hW h.2
  total h := WhStep.exists_whnf h

end RuleSet

end Eigenius
