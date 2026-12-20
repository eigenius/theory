module

public import EigeniusTheory.TypeTheory.EnvAnnotation
public import EigeniusTheory.TypeTheory.KValidity
public import EigeniusTheory.TypeTheory.KSpine
public import EigeniusTheory.TypeTheory.KIota

/-!
# Annotated reduction

Chapter 2, Section 2.9.3 (`lem:mltt-k0-annotated` (3) to (6), for K₀ and K₁).

Annotated reduction `→ₐ` keeps every term that lands in inference position annotated: the
`β`-rule substitutes the annotated argument; the `β`-rule with an annotated head and the
projections of an annotated pair annotate their reducts by the components of the annotation,
read through a reduct of the annotation that is a type, as `Chk-Lam` and `Chk-Pair` read the
expected type; the `J`-rule annotates the minor premise by its type; an annotation on the head
of an application, over a term whose inferred type is below it, moves out of the application
and annotates the argument by the domain of the annotation; and an annotation erases when the
position checks, or when its term infers a type joinable with the annotation. The relation is
indexed by the fragment whose judgments the side conditions use, by the context, and by the
position of the term, inferring or checking: the position fixes which erasures are allowed and
the position of the body of an abstraction. The rules of the environment are a parameter; their
annotated forms, `δ` unfolding to the body annotated by the declared type and `ι` with the
pattern context instantiated by the annotated arguments, are `Env.RulesA`.

Erasure in an inferring position needs a joinable type, not a subsumed one: an annotation
`(Π x:Sort 0. Sort 0 : Sort 5)` in the body of an abstraction cannot erase, since
`λ z:Sort 1. Π x:Sort 0. Sort 0` infers `Π z:Sort 1. Sort 1`, which is not joinable with
`Π z:Sort 1. Sort 5`. In K₁ the annotation on the head of a redex can lie above the type of its
term at a `Π`-type, by a larger codomain, and then moves out of the application
(`RedA.appAnn`); this reaches the abstraction at the head of a `β`-redex and the recursor at the
head of an `ι`-redex (`Inf.lift_beta`, `Inf.push_all`). At a `Σ`-type subsumption is
joinability, so the annotations above a pair erase (`Inf.peel_sigma`).

Subject reduction (clause (3), `Bidir.srMotive`) holds in K₀ and K₁ relative to environment
rules that preserve inference up to definitional equality over a well-formed context; the
`δ`-rule does (`Env.DeltaRA.inf`), and so does the `ι`-rule (`Env.IotaRA.inf`, from the typing
of the template, `IndDecl.iotaRA_inf`). The `J`-rule does, since `refl a` checks only against
an identity whose endpoints are joinable with `a` (`Inf.jRefl_step`). An annotation in checking
position erases because checking is closed under subsumption to a type (`Chk.sub`, by
induction on the subsumption), as the `Π`-case of K₁ compares the domains by joinability
(`SubK.pi_inv_right`). Rules `Sing-I` and `Join-I` in checking keep the term they check, so a
step of the term is a step of their premise, and a singleton formed at it is joinable with the
one formed at its reduct.
Every annotated step erases to at most one step (clause (4), the converse,
`RedA.erase_redStar`), and a step of the erasure of a typable term lifts to annotated steps (the
forward direction, `Bidir.liftMotive`); for an environment annotating a well-formed one, the
`δ`-steps lift by the correspondence of the bodies and the `ι`-steps by moving the annotations
on the partial applications of the recursor out of the redex and erasing those on the major
premise (`Env.AnnotatedBy.iotaRA_lift`, with `Inf.spine_peel`). Two terms are definitionally
equal exactly when their erasures are, the erasures reducing through annotation-free terms
(clause (5), `RuleSet.DefEq.erase_iff`), and two annotated reducts of a term have joinable
erasures (clause (6), confluence up to erasure, `RedAStar.erase_joinable_env`).
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-! ### The relation -/

/-- Annotated reduction (`lem:mltt-k0-annotated`), over the environment `E`, the rules `S`
for the typing side conditions, the fragment `k1` of their judgments, the annotated rules `Ra`
of the environment, the context, and the position of the term: `true` for an inferring
position, `false` for a checking one. -/
inductive RedA (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Ra : Term → Term → Prop) :
    Ctx → Bool → Term → Term → Prop
  /-- `β` with a bare head: `(λ x:A. b) a →ₐ b[(a : A)/x]`. -/
  | beta {Γ : Ctx} {m : Bool} (A b a : Term) :
      RedA E S U k1 Ra Γ m (app (lam A b) a) (b.inst (ann a A))
  /-- `β` with an annotated head, the annotation read through a reduct that is a type, as
  `Chk-Lam` reads the expected type of an abstraction. -/
  | betaAnn {Γ : Ctx} {m : Bool} (A b a V A' B : Term) {ℓ : Level} :
      S.DefEq V (pi A' B) → Inf E S U k1 Γ (pi A' B) (Term.sort ℓ) →
      RedA E S U k1 Ra Γ m (app (ann (lam A b) V) a)
        (ann (b.inst (ann a A)) (B.inst (ann a A)))
  /-- The annotation of a head over a term whose inferred type is below it, pushed out of the
  application, the annotation read through a reduct `Π x:A'. B` that is a type. -/
  | appAnn {Γ : Ctx} {m : Bool} (u V a A' B : Term) {T : Term} {ℓ : Level} :
      Inf E S U k1 Γ u T → SubK E S U k1 Γ T V → S.DefEq V (pi A' B) →
      Inf E S U k1 Γ (pi A' B) (Term.sort ℓ) →
      RedA E S U k1 Ra Γ m (app (ann u V) a) (ann (app u (ann a A')) (B.inst (ann a A')))
  /-- The first projection of an annotated pair, the annotation read through a reduct that is
  a type, as `Chk-Pair` reads the expected type of a pair. -/
  | fstAnn {Γ : Ctx} {m : Bool} (a b V A B : Term) {ℓ : Level} :
      S.DefEq V (sigma A B) → Inf E S U k1 Γ (sigma A B) (Term.sort ℓ) →
      RedA E S U k1 Ra Γ m (fst (ann (pair a b) V)) (ann a A)
  /-- The second projection of an annotated pair. -/
  | sndAnn {Γ : Ctx} {m : Bool} (a b V A B : Term) {ℓ : Level} :
      S.DefEq V (sigma A B) → Inf E S U k1 Γ (sigma A B) (Term.sort ℓ) →
      RedA E S U k1 Ra Γ m (snd (ann (pair a b) V)) (ann b (B.inst (ann a A)))
  /-- `J` at `refl`, the minor premise annotated by its type at the base point. -/
  | jRefl {Γ : Ctx} {m : Bool} (a C d b a' : Term) :
      RedA E S U k1 Ra Γ m (jelim a C d b (refl a')) (ann d (app (app C a) (refl a)))
  /-- Erasure in a checking position. -/
  | annChk {Γ : Ctx} (u V : Term) : RedA E S U k1 Ra Γ false (ann u V) u
  /-- Erasure in an inferring position, when the term infers a type equal to the annotation. -/
  | annInf {Γ : Ctx} {u V T : Term} :
      Inf E S U k1 Γ u T → S.DefEq T V → RedA E S U k1 Ra Γ true (ann u V) u
  /-- An annotated rule of the environment. -/
  | rule {Γ : Ctx} {m : Bool} {t u : Term} : Ra t u → RedA E S U k1 Ra Γ m t u
  | pi₁ {Γ : Ctx} {m : Bool} {A A' B : Term} :
      RedA E S U k1 Ra Γ true A A' → RedA E S U k1 Ra Γ m (pi A B) (pi A' B)
  | pi₂ {Γ : Ctx} {m : Bool} {A B B' : Term} :
      RedA E S U k1 Ra (A :: Γ) true B B' → RedA E S U k1 Ra Γ m (pi A B) (pi A B')
  | lam₁ {Γ : Ctx} {m : Bool} {A A' b : Term} :
      RedA E S U k1 Ra Γ true A A' → RedA E S U k1 Ra Γ m (lam A b) (lam A' b)
  | lam₂ {Γ : Ctx} {m : Bool} {A b b' : Term} :
      RedA E S U k1 Ra (A :: Γ) m b b' → RedA E S U k1 Ra Γ m (lam A b) (lam A b')
  | app₁ {Γ : Ctx} {m : Bool} {f f' a : Term} :
      RedA E S U k1 Ra Γ true f f' → RedA E S U k1 Ra Γ m (app f a) (app f' a)
  | app₂ {Γ : Ctx} {m : Bool} {f a a' : Term} :
      RedA E S U k1 Ra Γ false a a' → RedA E S U k1 Ra Γ m (app f a) (app f a')
  | sigma₁ {Γ : Ctx} {m : Bool} {A A' B : Term} :
      RedA E S U k1 Ra Γ true A A' → RedA E S U k1 Ra Γ m (sigma A B) (sigma A' B)
  | sigma₂ {Γ : Ctx} {m : Bool} {A B B' : Term} :
      RedA E S U k1 Ra (A :: Γ) true B B' → RedA E S U k1 Ra Γ m (sigma A B) (sigma A B')
  | pair₁ {Γ : Ctx} {m : Bool} {a a' b : Term} :
      RedA E S U k1 Ra Γ false a a' → RedA E S U k1 Ra Γ m (pair a b) (pair a' b)
  | pair₂ {Γ : Ctx} {m : Bool} {a b b' : Term} :
      RedA E S U k1 Ra Γ false b b' → RedA E S U k1 Ra Γ m (pair a b) (pair a b')
  | fst₁ {Γ : Ctx} {m : Bool} {p p' : Term} :
      RedA E S U k1 Ra Γ true p p' → RedA E S U k1 Ra Γ m (fst p) (fst p')
  | snd₁ {Γ : Ctx} {m : Bool} {p p' : Term} :
      RedA E S U k1 Ra Γ true p p' → RedA E S U k1 Ra Γ m (snd p) (snd p')
  | ident₁ {Γ : Ctx} {m : Bool} {A A' a b : Term} :
      RedA E S U k1 Ra Γ true A A' → RedA E S U k1 Ra Γ m (ident A a b) (ident A' a b)
  | ident₂ {Γ : Ctx} {m : Bool} {A a a' b : Term} :
      RedA E S U k1 Ra Γ false a a' → RedA E S U k1 Ra Γ m (ident A a b) (ident A a' b)
  | ident₃ {Γ : Ctx} {m : Bool} {A a b b' : Term} :
      RedA E S U k1 Ra Γ false b b' → RedA E S U k1 Ra Γ m (ident A a b) (ident A a b')
  | refl₁ {Γ : Ctx} {m : Bool} {a a' : Term} :
      RedA E S U k1 Ra Γ false a a' → RedA E S U k1 Ra Γ m (refl a) (refl a')
  | jelim₀ {Γ : Ctx} {m : Bool} {a a' C d b p : Term} :
      RedA E S U k1 Ra Γ false a a' → RedA E S U k1 Ra Γ m (jelim a C d b p) (jelim a' C d b p)
  | jelim₁ {Γ : Ctx} {m : Bool} {a C C' d b p : Term} :
      RedA E S U k1 Ra Γ true C C' → RedA E S U k1 Ra Γ m (jelim a C d b p) (jelim a C' d b p)
  | jelim₂ {Γ : Ctx} {m : Bool} {a C d d' b p : Term} :
      RedA E S U k1 Ra Γ false d d' → RedA E S U k1 Ra Γ m (jelim a C d b p) (jelim a C d' b p)
  | jelim₃ {Γ : Ctx} {m : Bool} {a C d b b' p : Term} :
      RedA E S U k1 Ra Γ false b b' → RedA E S U k1 Ra Γ m (jelim a C d b p) (jelim a C d b' p)
  | jelim₄ {Γ : Ctx} {m : Bool} {a C d b p p' : Term} :
      RedA E S U k1 Ra Γ false p p' → RedA E S U k1 Ra Γ m (jelim a C d b p) (jelim a C d b p')
  | ann₁ {Γ : Ctx} {m : Bool} {a a' A : Term} :
      RedA E S U k1 Ra Γ false a a' → RedA E S U k1 Ra Γ m (ann a A) (ann a' A)
  | ann₂ {Γ : Ctx} {m : Bool} {a A A' : Term} :
      RedA E S U k1 Ra Γ true A A' → RedA E S U k1 Ra Γ m (ann a A) (ann a A')

/-- The position matters only for an erasure at the top and for the body of an abstraction: a
step in a checking position on a term of another form is a step in an inferring position. -/
theorem RedA.mode_irrel {Ra : Term → Term → Prop} {Γ : Ctx} {t t' : Term}
    (hann : ∀ u U, t ≠ ann u U) (hlam : ∀ A b, t ≠ lam A b)
    (h : RedA E S U k1 Ra Γ false t t') : RedA E S U k1 Ra Γ true t t' := by
  cases h with
  | beta A b a => exact .beta A b a
  | betaAnn A b a V A' B hV hT => exact .betaAnn A b a V A' B hV hT
  | appAnn u V a A' B hu hsub hV hT => exact .appAnn u V a A' B hu hsub hV hT
  | fstAnn a b V A B hV hT => exact .fstAnn a b V A B hV hT
  | sndAnn a b V A B hV hT => exact .sndAnn a b V A B hV hT
  | jRefl a C d b a' => exact .jRefl a C d b a'
  | annChk _ _ => exact absurd rfl (hann _ _)
  | rule hr => exact .rule hr
  | pi₁ h => exact .pi₁ h
  | pi₂ h => exact .pi₂ h
  | lam₁ h => exact .lam₁ h
  | lam₂ _ => exact absurd rfl (hlam _ _)
  | app₁ h => exact .app₁ h
  | app₂ h => exact .app₂ h
  | sigma₁ h => exact .sigma₁ h
  | sigma₂ h => exact .sigma₂ h
  | pair₁ h => exact .pair₁ h
  | pair₂ h => exact .pair₂ h
  | fst₁ h => exact .fst₁ h
  | snd₁ h => exact .snd₁ h
  | ident₁ h => exact .ident₁ h
  | ident₂ h => exact .ident₂ h
  | ident₃ h => exact .ident₃ h
  | refl₁ h => exact .refl₁ h
  | jelim₀ h => exact .jelim₀ h
  | jelim₁ h => exact .jelim₁ h
  | jelim₂ h => exact .jelim₂ h
  | jelim₃ h => exact .jelim₃ h
  | jelim₄ h => exact .jelim₄ h
  | ann₁ h => exact .ann₁ h
  | ann₂ h => exact .ann₂ h

/-! ### Annotated steps are definitional equalities and erase to steps -/

/-- An annotated step is a definitional equality, when the annotated rules are. -/
theorem RedA.defEq (hS : S.Stable) (hL : S.LevelCompat) {Ra : Term → Term → Prop}
    (hRa : ∀ {t u : Term}, Ra t u → S.DefEq t u) {Γ : Ctx} {m : Bool} {t t' : Term}
    (h : RedA E S U k1 Ra Γ m t t') : S.DefEq t t' := by
  induction h with
  | beta A b a =>
    exact (RuleSet.DefEq.of_red (.beta A b a)).trans hS hL
      (RuleSet.DefEq.inst (RuleSet.DefEq.refl b) (RuleSet.DefEq.of_red (.annE a A)).symm 0)
  | betaAnn A b a V A' B _ _ =>
    refine ((RuleSet.DefEq.app (RuleSet.DefEq.of_red (.annE _ _)) (RuleSet.DefEq.refl a)).trans
      hS hL (RuleSet.DefEq.of_red (.beta A b a))).trans hS hL ?_
    exact (RuleSet.DefEq.inst (RuleSet.DefEq.refl b)
      (RuleSet.DefEq.of_red (.annE a A)).symm 0).trans hS hL (RuleSet.DefEq.of_red (.annE _ _)).symm
  | appAnn u V a A' B _ _ _ _ => exact RuleSet.DefEq.of_erase_eq (by simp only [Term.erase])
  | fstAnn a b V A B _ _ =>
    exact ((RuleSet.DefEq.fst (RuleSet.DefEq.of_red (.annE _ _))).trans hS hL
      (RuleSet.DefEq.of_red (.fstPair a b))).trans hS hL (RuleSet.DefEq.of_red (.annE a A)).symm
  | sndAnn a b V A B _ _ =>
    exact ((RuleSet.DefEq.snd (RuleSet.DefEq.of_red (.annE _ _))).trans hS hL
      (RuleSet.DefEq.of_red (.sndPair a b))).trans hS hL (RuleSet.DefEq.of_red (.annE b _)).symm
  | jRefl a C d b a' =>
    exact (RuleSet.DefEq.of_red (.jRefl a C d b a')).trans hS hL
      (RuleSet.DefEq.of_red (.annE d _)).symm
  | annChk u V => exact RuleSet.DefEq.of_red (.annE u V)
  | annInf _ _ => exact RuleSet.DefEq.of_red (.annE _ _)
  | rule hr => exact hRa hr
  | pi₁ _ ih => exact RuleSet.DefEq.pi ih (RuleSet.DefEq.refl _)
  | pi₂ _ ih => exact RuleSet.DefEq.pi (RuleSet.DefEq.refl _) ih
  | lam₁ _ ih => exact RuleSet.DefEq.lam ih (RuleSet.DefEq.refl _)
  | lam₂ _ ih => exact RuleSet.DefEq.lam (RuleSet.DefEq.refl _) ih
  | app₁ _ ih => exact RuleSet.DefEq.app ih (RuleSet.DefEq.refl _)
  | app₂ _ ih => exact RuleSet.DefEq.app (RuleSet.DefEq.refl _) ih
  | sigma₁ _ ih => exact RuleSet.DefEq.sigma ih (RuleSet.DefEq.refl _)
  | sigma₂ _ ih => exact RuleSet.DefEq.sigma (RuleSet.DefEq.refl _) ih
  | pair₁ _ ih => exact RuleSet.DefEq.pair ih (RuleSet.DefEq.refl _)
  | pair₂ _ ih => exact RuleSet.DefEq.pair (RuleSet.DefEq.refl _) ih
  | fst₁ _ ih => exact RuleSet.DefEq.fst ih
  | snd₁ _ ih => exact RuleSet.DefEq.snd ih
  | ident₁ _ ih => exact RuleSet.DefEq.ident ih (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
  | ident₂ _ ih => exact RuleSet.DefEq.ident (RuleSet.DefEq.refl _) ih (RuleSet.DefEq.refl _)
  | ident₃ _ ih => exact RuleSet.DefEq.ident (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) ih
  | refl₁ _ ih => exact RuleSet.DefEq.reflC ih
  | jelim₀ _ ih =>
    exact RuleSet.DefEq.jelim ih (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
      (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
  | jelim₁ _ ih =>
    exact RuleSet.DefEq.jelim (RuleSet.DefEq.refl _) ih (RuleSet.DefEq.refl _)
      (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
  | jelim₂ _ ih =>
    exact RuleSet.DefEq.jelim (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) ih
      (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
  | jelim₃ _ ih =>
    exact RuleSet.DefEq.jelim (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
      (RuleSet.DefEq.refl _) ih (RuleSet.DefEq.refl _)
  | jelim₄ _ ih =>
    exact RuleSet.DefEq.jelim (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
      (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) ih
  | ann₁ _ ih => exact RuleSet.DefEq.ann ih (RuleSet.DefEq.refl _)
  | ann₂ _ ih => exact RuleSet.DefEq.ann (RuleSet.DefEq.refl _) ih

/-- `lem:mltt-k0-annotated` (4), the converse: an annotated step erases to at most one step,
when the annotated rules erase to steps. -/
theorem RedA.erase_redStar {Ra : Term → Term → Prop}
    (hRa : ∀ {t u : Term}, Ra t u → S.RedStar t.erase u.erase) {Γ : Ctx}
    {m : Bool} {t t' : Term} (h : RedA E S U k1 Ra Γ m t t') : S.RedStar t.erase t'.erase := by
  induction h with
  | beta A b a =>
    simp only [Term.erase, erase_inst]
    exact Relation.ReflTransGen.single (.beta _ _ _)
  | betaAnn A b a V A' B _ _ =>
    simp only [Term.erase, erase_inst]
    exact Relation.ReflTransGen.single (.beta _ _ _)
  | appAnn u V a A' B _ _ _ _ => simp only [Term.erase]; exact Relation.ReflTransGen.refl
  | fstAnn a b V A B _ _ =>
    simp only [Term.erase]
    exact Relation.ReflTransGen.single (.fstPair _ _)
  | sndAnn a b V A B _ _ =>
    simp only [Term.erase]
    exact Relation.ReflTransGen.single (.sndPair _ _)
  | jRefl a C d b a' =>
    simp only [Term.erase]
    exact Relation.ReflTransGen.single (.jRefl _ _ _ _ _)
  | annChk u V => simp only [erase_ann]; exact Relation.ReflTransGen.refl
  | annInf _ _ => simp only [erase_ann]; exact Relation.ReflTransGen.refl
  | rule hr => exact hRa hr
  | pi₁ _ ih => simp only [Term.erase]; exact RuleSet.RedStar.pi ih Relation.ReflTransGen.refl
  | pi₂ _ ih => simp only [Term.erase]; exact RuleSet.RedStar.pi Relation.ReflTransGen.refl ih
  | lam₁ _ ih => simp only [Term.erase]; exact RuleSet.RedStar.lam ih Relation.ReflTransGen.refl
  | lam₂ _ ih => simp only [Term.erase]; exact RuleSet.RedStar.lam Relation.ReflTransGen.refl ih
  | app₁ _ ih => simp only [Term.erase]; exact RuleSet.RedStar.app ih Relation.ReflTransGen.refl
  | app₂ _ ih => simp only [Term.erase]; exact RuleSet.RedStar.app Relation.ReflTransGen.refl ih
  | sigma₁ _ ih =>
    simp only [Term.erase]; exact RuleSet.RedStar.sigma ih Relation.ReflTransGen.refl
  | sigma₂ _ ih =>
    simp only [Term.erase]; exact RuleSet.RedStar.sigma Relation.ReflTransGen.refl ih
  | pair₁ _ ih => simp only [Term.erase]; exact RuleSet.RedStar.pair ih Relation.ReflTransGen.refl
  | pair₂ _ ih => simp only [Term.erase]; exact RuleSet.RedStar.pair Relation.ReflTransGen.refl ih
  | fst₁ _ ih => simp only [Term.erase]; exact RuleSet.RedStar.fst ih
  | snd₁ _ ih => simp only [Term.erase]; exact RuleSet.RedStar.snd ih
  | ident₁ _ ih =>
    simp only [Term.erase]
    exact RuleSet.RedStar.ident ih Relation.ReflTransGen.refl Relation.ReflTransGen.refl
  | ident₂ _ ih =>
    simp only [Term.erase]
    exact RuleSet.RedStar.ident Relation.ReflTransGen.refl ih Relation.ReflTransGen.refl
  | ident₃ _ ih =>
    simp only [Term.erase]
    exact RuleSet.RedStar.ident Relation.ReflTransGen.refl Relation.ReflTransGen.refl ih
  | refl₁ _ ih => simp only [Term.erase]; exact RuleSet.RedStar.refl' ih
  | jelim₀ _ ih =>
    simp only [Term.erase]
    exact RuleSet.RedStar.jelim ih Relation.ReflTransGen.refl Relation.ReflTransGen.refl
      Relation.ReflTransGen.refl Relation.ReflTransGen.refl
  | jelim₁ _ ih =>
    simp only [Term.erase]
    exact RuleSet.RedStar.jelim Relation.ReflTransGen.refl ih Relation.ReflTransGen.refl
      Relation.ReflTransGen.refl Relation.ReflTransGen.refl
  | jelim₂ _ ih =>
    simp only [Term.erase]
    exact RuleSet.RedStar.jelim Relation.ReflTransGen.refl Relation.ReflTransGen.refl ih
      Relation.ReflTransGen.refl Relation.ReflTransGen.refl
  | jelim₃ _ ih =>
    simp only [Term.erase]
    exact RuleSet.RedStar.jelim Relation.ReflTransGen.refl Relation.ReflTransGen.refl
      Relation.ReflTransGen.refl ih Relation.ReflTransGen.refl
  | jelim₄ _ ih =>
    simp only [Term.erase]
    exact RuleSet.RedStar.jelim Relation.ReflTransGen.refl Relation.ReflTransGen.refl
      Relation.ReflTransGen.refl Relation.ReflTransGen.refl ih
  | ann₁ _ ih => simp only [erase_ann]; exact ih
  | ann₂ _ _ => simp only [erase_ann]; exact Relation.ReflTransGen.refl

/-! ### Joinability of erasures (clause (5)) -/

/-- Annotation-free terms. -/
def Term.AnnFree : Term → Prop
  | ann _ _ => False
  | pi A B | lam A B | app A B | sigma A B | pair A B
  | recCons _ A B | rvalCons _ A B => AnnFree A ∧ AnnFree B
  | fst p | snd p | refl p | proj p _ => AnnFree p
  | ident A a b => AnnFree A ∧ AnnFree a ∧ AnnFree b
  | jelim a C d b p => AnnFree a ∧ AnnFree C ∧ AnnFree d ∧ AnnFree b ∧ AnnFree p
  | _ => True

theorem Term.erase_annFree : ∀ t : Term, AnnFree (erase t)
  | bvar _ | sort _ | const _ _ | recEmpty _ | rvalEmpty => trivial
  | ann a _ => erase_annFree a
  | pi A B | lam A B | app A B | sigma A B | pair A B
  | recCons _ A B | rvalCons _ A B =>
    ⟨erase_annFree A, erase_annFree B⟩
  | fst p | snd p | refl p | proj p _ => erase_annFree p
  | ident A a b => ⟨erase_annFree A, erase_annFree a, erase_annFree b⟩
  | jelim a C d b p =>
    ⟨erase_annFree a, erase_annFree C, erase_annFree d, erase_annFree b, erase_annFree p⟩

theorem Term.AnnFree.liftN (n : Nat) : ∀ (t : Term) (k : Nat), AnnFree t → AnnFree (liftN n t k)
  | bvar _, _, _ => trivial
  | sort _, _, _ => trivial
  | const _ _, _, _ => trivial
  | recEmpty _, _, _ => trivial
  | rvalEmpty, _, _ => trivial
  | pi A B, k, h => ⟨AnnFree.liftN n A k h.1, AnnFree.liftN n B (k + 1) h.2⟩
  | lam A b, k, h => ⟨AnnFree.liftN n A k h.1, AnnFree.liftN n b (k + 1) h.2⟩
  | app f a, k, h => ⟨AnnFree.liftN n f k h.1, AnnFree.liftN n a k h.2⟩
  | sigma A B, k, h => ⟨AnnFree.liftN n A k h.1, AnnFree.liftN n B (k + 1) h.2⟩
  | pair a b, k, h => ⟨AnnFree.liftN n a k h.1, AnnFree.liftN n b k h.2⟩
  | fst p, k, h => AnnFree.liftN n p k h
  | snd p, k, h => AnnFree.liftN n p k h
  | refl p, k, h => AnnFree.liftN n p k h
  | ident A x y, k, h =>
    ⟨AnnFree.liftN n A k h.1, AnnFree.liftN n x k h.2.1, AnnFree.liftN n y k h.2.2⟩
  | jelim x C d b p, k, h =>
    ⟨AnnFree.liftN n x k h.1, AnnFree.liftN n C k h.2.1, AnnFree.liftN n d k h.2.2.1,
      AnnFree.liftN n b k h.2.2.2.1, AnnFree.liftN n p k h.2.2.2.2⟩
  | recCons _ A R, k, h => ⟨AnnFree.liftN n A k h.1, AnnFree.liftN n R (k + 1) h.2⟩
  | rvalCons _ a r, k, h => ⟨AnnFree.liftN n a k h.1, AnnFree.liftN n r k h.2⟩
  | proj r _, k, h => AnnFree.liftN n r k h
  | ann _ _, _, h => h.elim

theorem Term.AnnFree.inst (a : Term) (ha : AnnFree a) : ∀ (t : Term) (k : Nat), AnnFree t →
    AnnFree (t.inst a k)
  | bvar i, k, _ => by
    simp only [Term.inst, Term.instVar]
    split_ifs
    · trivial
    · exact AnnFree.liftN _ _ _ ha
    · trivial
  | sort _, _, _ => trivial
  | const _ _, _, _ => trivial
  | recEmpty _, _, _ => trivial
  | rvalEmpty, _, _ => trivial
  | pi A B, k, h => ⟨AnnFree.inst a ha A k h.1, AnnFree.inst a ha B (k + 1) h.2⟩
  | lam A b, k, h => ⟨AnnFree.inst a ha A k h.1, AnnFree.inst a ha b (k + 1) h.2⟩
  | app f x, k, h => ⟨AnnFree.inst a ha f k h.1, AnnFree.inst a ha x k h.2⟩
  | sigma A B, k, h => ⟨AnnFree.inst a ha A k h.1, AnnFree.inst a ha B (k + 1) h.2⟩
  | pair x y, k, h => ⟨AnnFree.inst a ha x k h.1, AnnFree.inst a ha y k h.2⟩
  | fst p, k, h => AnnFree.inst a ha p k h
  | snd p, k, h => AnnFree.inst a ha p k h
  | refl p, k, h => AnnFree.inst a ha p k h
  | ident A x y, k, h =>
    ⟨AnnFree.inst a ha A k h.1, AnnFree.inst a ha x k h.2.1, AnnFree.inst a ha y k h.2.2⟩
  | jelim x C d b p, k, h =>
    ⟨AnnFree.inst a ha x k h.1, AnnFree.inst a ha C k h.2.1, AnnFree.inst a ha d k h.2.2.1,
      AnnFree.inst a ha b k h.2.2.2.1, AnnFree.inst a ha p k h.2.2.2.2⟩
  | recCons _ A R, k, h => ⟨AnnFree.inst a ha A k h.1, AnnFree.inst a ha R (k + 1) h.2⟩
  | rvalCons _ b r, k, h => ⟨AnnFree.inst a ha b k h.1, AnnFree.inst a ha r k h.2⟩
  | proj r _, k, h => AnnFree.inst a ha r k h
  | ann _ _, _, h => h.elim

/-- A step from an annotation-free term, by rules whose reducts are annotation-free on such
terms, is annotation-free; in particular the erasure rule never fires. -/
theorem Term.AnnFree.red (hR : ∀ {t u : Term}, S.R t u → AnnFree t → AnnFree u) {a b : Term}
    (h : S.Red a b) (ha : AnnFree a) : AnnFree b := by
  induction h with
  | beta A b a => exact AnnFree.inst a ha.2 b 0 ha.1.2
  | fstPair a b => exact ha.1
  | sndPair a b => exact ha.2
  | annE a A => exact ha.elim
  | jRefl _ _ _ _ _ => exact ha.2.2.1
  | projHit _ _ _ => exact ha.1
  | projMiss _ _ _ => exact ha.2
  | rule hr => exact hR hr ha
  | pi₁ _ ih => exact ⟨ih ha.1, ha.2⟩
  | pi₂ _ ih => exact ⟨ha.1, ih ha.2⟩
  | lam₁ _ ih => exact ⟨ih ha.1, ha.2⟩
  | lam₂ _ ih => exact ⟨ha.1, ih ha.2⟩
  | app₁ _ ih => exact ⟨ih ha.1, ha.2⟩
  | app₂ _ ih => exact ⟨ha.1, ih ha.2⟩
  | sigma₁ _ ih => exact ⟨ih ha.1, ha.2⟩
  | sigma₂ _ ih => exact ⟨ha.1, ih ha.2⟩
  | pair₁ _ ih => exact ⟨ih ha.1, ha.2⟩
  | pair₂ _ ih => exact ⟨ha.1, ih ha.2⟩
  | fst₁ _ ih => exact ih ha
  | snd₁ _ ih => exact ih ha
  | ident₁ _ ih => exact ⟨ih ha.1, ha.2⟩
  | ident₂ _ ih => exact ⟨ha.1, ih ha.2.1, ha.2.2⟩
  | ident₃ _ ih => exact ⟨ha.1, ha.2.1, ih ha.2.2⟩
  | refl₁ _ ih => exact ih ha
  | jelim₀ _ ih => exact ⟨ih ha.1, ha.2⟩
  | jelim₁ _ ih => exact ⟨ha.1, ih ha.2.1, ha.2.2⟩
  | jelim₂ _ ih => exact ⟨ha.1, ha.2.1, ih ha.2.2.1, ha.2.2.2⟩
  | jelim₃ _ ih => exact ⟨ha.1, ha.2.1, ha.2.2.1, ih ha.2.2.2.1, ha.2.2.2.2⟩
  | jelim₄ _ ih => exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ih ha.2.2.2.2⟩
  | ann₁ _ _ => exact ha.elim
  | ann₂ _ _ => exact ha.elim
  | recCons₁ _ ih => exact ⟨ih ha.1, ha.2⟩
  | recCons₂ _ ih => exact ⟨ha.1, ih ha.2⟩
  | rvalCons₁ _ ih => exact ⟨ih ha.1, ha.2⟩
  | rvalCons₂ _ ih => exact ⟨ha.1, ih ha.2⟩
  | proj₁ _ ih => exact ih ha

/-- Two terms are definitionally equal exactly when their erasures are
(`lem:mltt-k0-annotated` (5)); the erasures are annotation-free, so the erasure rule never
fires on them. -/
theorem RuleSet.DefEq.erase_iff (hS : S.Stable) (hL : S.LevelCompat) {a b : Term} :
    S.DefEq a b ↔ S.DefEq a.erase b.erase :=
  ⟨fun h ↦ ((RuleSet.DefEq.erase a).symm.trans hS hL h).trans hS hL (RuleSet.DefEq.erase b),
    fun h ↦ ((RuleSet.DefEq.erase a).trans hS hL h).trans hS hL (RuleSet.DefEq.erase b).symm⟩

/-! ### Inversion -/

/-- A term annotated twice is joinable with the term annotated once. -/
theorem RuleSet.DefEq.ann_ann (a A A' : Term) :
    S.DefEq (Term.ann (Term.ann a A') A) (Term.ann a A') :=
  RuleSet.DefEq.of_erase_eq rfl

theorem KType.pi_inv {Γ : Ctx} {A B : Term} (h : KType E S U k1 Γ (Term.pi A B)) :
    KType E S U k1 Γ A ∧ KType E S U k1 (A :: Γ) B := by
  obtain ⟨D, -, hD, -, -⟩ := h
  obtain ⟨hA, hB, -⟩ := Inf.pi_inv hD
  exact ⟨hA, hB⟩

/-- Inversion of `⊑_K` at a `Π`-type on the right: the left side is joinable with a `Π`-type, a
type, whose domain is joinable with the domain of the right side and whose codomain is below
its codomain under that domain. -/
theorem SubK.pi_inv_right (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {T P A B : Term}
    (h : SubK E S U k1 Γ T P) (hP : S.DefEq P (pi A B)) (hpi : KType E S U k1 Γ (pi A B)) :
    ∃ A₁ B₁, S.DefEq T (pi A₁ B₁) ∧ KType E S U k1 Γ (pi A₁ B₁) ∧ S.DefEq A₁ A ∧
      SubK E S U k1 (A :: Γ) B₁ B := by
  cases h with
  | subConv hTP =>
    exact ⟨A, B, hTP.trans hS hL hP, hpi, RuleSet.DefEq.refl _, .subConv (RuleSet.DefEq.refl _)⟩
  | subCum _ hP' _ _ _ =>
    exact absurd (hP'.symm.trans hS hL hP) (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | subPi _ hT hP' hP₁ _ hdom hcod =>
    obtain ⟨hA₂, hB₂⟩ := RuleSet.DefEq.pi_inj (hP'.symm.trans hS hL hP)
    exact ⟨_, _, hT, ⟨_, _, hP₁, RuleSet.DefEq.refl _, Inf.pi_sort_wf hP₁⟩,
      hdom.trans hS hL hA₂, SubK.defEq_right hS hL (SubK.ctxConv₀ hS hL hcod hA₂) hB₂⟩
  | subClassEnt _ _ hP' hC =>
    exact absurd (hP'.symm.trans hS hL hP) (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun
      (fun _ h ↦ by cases h; exact hC.arity_entity) nofun)
  | subClassSub _ _ hP' hC =>
    exact absurd (hP'.symm.trans hS hL hP) (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun
      (fun _ h ↦ by cases h; exact hC.arity_right) nofun)
  | subJoinI _ hP' hj _ _ _ _ _ =>
    exact absurd (hP'.symm.trans hS hL hP) (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | subJoinL _ _ _ _ _ _ hP' hc _ _ =>
    exact absurd (hP'.symm.trans hS hL hP)
      (RuleSet.DefEq.mkApp_const_ne_former hc.arity rfl nofun nofun)
  | subSing _ _ _ _ _ _ hP' hc _ =>
    exact absurd (hP'.symm.trans hS hL hP)
      (RuleSet.DefEq.mkApp_const_ne_former hc.arity rfl nofun nofun)

/-- The statement that checking is closed under subsumption to a type, by judgment shape. -/
def KJudgment.ChkSubMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .sub Γ A B => ∀ {a : Term}, Chk E S U k1 Γ a A → KType E S U k1 Γ B → Chk E S U k1 Γ a B
  | _ => True

/-- By induction on the subsumption and cases of the checking: `Chk-Sub` composes the
subsumptions, the `Π`-case passes to the codomain of an abstraction, under the joinable domains,
`Join-I` checks the term against the join through the premise, and `Join-L` and `Sing-Sub` take
the term checked against a join or a singleton to the type of the premise. -/
theorem Bidir.chkSubMotive (hS : S.Stable) (hL : S.LevelCompat) {j : KJudgment}
    (h : Bidir E S U k1 j) : j.ChkSubMotive E S U k1 := by
  induction h with
  | subConv hAB =>
    intro a ha hB
    exact Chk.conv' hS hL ha hAB hB
  | subCum hAm hBn hmn hm hn =>
    intro a ha hB
    obtain ⟨D, m, hD, hDm, hmℓ, hm'⟩ := ha.inf_sort_le hS hL hAm hm
    exact hB.chkSub hD (.subCum hDm hBn (hmℓ.trans hmn) hm' hn)
  | subPi hk hA₁ hB₂ hP₁ hP₂ hdom hcod _ _ ihcod =>
    intro a ha hB
    cases ha with
    | chkSub _ _ _ hinf hsub =>
      exact hB.chkSub hinf (SubK.trans hS hL hsub (.subPi hk hA₁ hB₂ hP₁ hP₂ hdom hcod))
    | chkLam _ _ _ hCpi _ hA hC' hℓ' hAA' hb =>
      obtain ⟨hA'A₁, hBB₁⟩ := RuleSet.DefEq.pi_inj (hCpi.symm.trans hS hL hA₁)
      have hAA₂ := (hAA'.trans hS hL hA'A₁).trans hS hL hdom
      obtain ⟨-, hB₁K, -⟩ := Inf.pi_inv hP₁
      obtain ⟨-, hB₂K, -⟩ := Inf.pi_inv hP₂
      have hb₂ : Chk E S U k1 (_ :: _) _ _ :=
        ihcod (Chk.conv' hS hL (Chk.ctxConv₀ hS hL hb hAA₂) hBB₁
          (hB₁K.ctxConv₀ hS hL hdom)) hB₂K
      obtain ⟨D, ℓ₀, hD, hDℓ, hℓ₀⟩ := hB
      exact .chkLam hD hDℓ hℓ₀ hB₂ hP₂ hA hC' hℓ' hAA₂ (Chk.ctxConv₀ hS hL hb₂ hAA₂.symm)
    | chkPair _ _ _ hCs _ _ _ =>
      exact absurd (hCs.symm.trans hS hL hA₁)
        (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
    | chkRefl _ _ _ hCid _ _ _ _ =>
      exact absurd (hCid.symm.trans hS hL hA₁)
        (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
    | chkSing _ _ _ _ hC hs _ _ _ =>
      exact absurd (hC.symm.trans hS hL hA₁)
        (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
    | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
      exact absurd (hC.symm.trans hS hL hA₁)
        (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | subClassEnt hk hAC hBe hC =>
    intro a ha hB
    cases ha with
    | chkSub _ _ _ hinf hsub =>
      exact hB.chkSub hinf (SubK.trans hS hL hsub (.subClassEnt hk hAC hBe hC))
    | chkLam _ _ _ hCpi _ _ _ _ _ _ =>
      exact absurd (hAC.symm.trans hS hL hCpi)
        (RuleSet.DefEq.const_ne_former hC.arity_class rfl nofun nofun)
    | chkPair _ _ _ hCs _ _ _ =>
      exact absurd (hAC.symm.trans hS hL hCs)
        (RuleSet.DefEq.const_ne_former hC.arity_class rfl nofun nofun)
    | chkRefl _ _ _ hCid _ _ _ _ =>
      exact absurd (hAC.symm.trans hS hL hCid)
        (RuleSet.DefEq.const_ne_former hC.arity_class rfl nofun nofun)
    | chkSing _ _ _ _ hCs hs _ _ _ =>
      exact absurd (hCs.symm.trans hS hL hAC)
        (RuleSet.DefEq.mkApp_two_ne_const hs.arity hC.arity_class)
    | chkJoin _ _ _ _ hCj hj _ _ _ _ _ =>
      exact absurd (hCj.symm.trans hS hL hAC)
        (RuleSet.DefEq.mkApp_two_ne_const hj.arity hC.arity_class)
  | subClassSub hk hAC hBD hC =>
    intro a ha hB
    cases ha with
    | chkSub _ _ _ hinf hsub =>
      exact hB.chkSub hinf (SubK.trans hS hL hsub (.subClassSub hk hAC hBD hC))
    | chkLam _ _ _ hCpi _ _ _ _ _ _ =>
      exact absurd (hAC.symm.trans hS hL hCpi)
        (RuleSet.DefEq.const_ne_former hC.arity_left rfl nofun nofun)
    | chkPair _ _ _ hCs _ _ _ =>
      exact absurd (hAC.symm.trans hS hL hCs)
        (RuleSet.DefEq.const_ne_former hC.arity_left rfl nofun nofun)
    | chkRefl _ _ _ hCid _ _ _ _ =>
      exact absurd (hAC.symm.trans hS hL hCid)
        (RuleSet.DefEq.const_ne_former hC.arity_left rfl nofun nofun)
    | chkSing _ _ _ _ hCs hs _ _ _ =>
      exact absurd (hCs.symm.trans hS hL hAC)
        (RuleSet.DefEq.mkApp_two_ne_const hs.arity hC.arity_left)
    | chkJoin _ _ _ _ hCj hj _ _ _ _ _ =>
      exact absurd (hCj.symm.trans hS hL hAC)
        (RuleSet.DefEq.mkApp_two_ne_const hj.arity hC.arity_left)
  | subJoinI hk hBj hj hl hT₁ hT₂ hT _ _ _ ih =>
    intro a ha hB
    have hTK := Term.of_eq_or (P := fun X ↦ KType E S U k1 _ X) hT
      (Chk.ktype_of_sort (ℓ := .succ _) hS hL hT₁ (RuleSet.DefEq.refl _) hl)
      (Chk.ktype_of_sort (ℓ := .succ _) hS hL hT₂ (RuleSet.DefEq.refl _) hl)
    obtain ⟨D, ℓ₀, hD, hDℓ, hℓ₀⟩ := hB
    exact .chkJoin hk hD hDℓ hℓ₀ hBj hj hl hT₁ hT₂ hT (ih ha hTK)
  | subJoinL hk hAj hj hl hT₁ hT₂ hB hc h₁ h₂ _ _ ih₁ ih₂ =>
    intro a ha hB'
    cases ha with
    | chkSub _ _ _ hinf hsub =>
      exact hB'.chkSub hinf (SubK.trans hS hL hsub (.subJoinL hk hAj hj hl hT₁ hT₂ hB hc h₁ h₂))
    | chkJoin _ _ _ _ hC hj' _ _ _ hT' ha' =>
      obtain ⟨h₁₁, h₂₂⟩ := RuleSet.DefEq.mkJoin_inj hj'.arity hj.arity (hC.symm.trans hS hL hAj)
      rcases hT' with rfl | rfl
      · exact ih₁ (Chk.conv' hS hL ha' h₁₁
          (Chk.ktype_of_sort (ℓ := .succ _) hS hL hT₁ (RuleSet.DefEq.refl _) hl)) hB'
      · exact ih₂ (Chk.conv' hS hL ha' h₂₂
          (Chk.ktype_of_sort (ℓ := .succ _) hS hL hT₂ (RuleSet.DefEq.refl _) hl)) hB'
    | chkSing _ _ _ _ hC hs _ _ _ =>
      exact absurd (hAj.symm.trans hS hL hC)
        (RuleSet.DefEq.mkJoin_ne_mkSing hj hs hj.arity hs.arity)
    | chkLam _ _ _ hCpi _ _ _ _ _ _ =>
      exact absurd (hAj.symm.trans hS hL hCpi)
        (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
    | chkPair _ _ _ hCs _ _ _ =>
      exact absurd (hAj.symm.trans hS hL hCs)
        (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
    | chkRefl _ _ _ hCid _ _ _ _ =>
      exact absurd (hAj.symm.trans hS hL hCid)
        (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | subSing hk hAs hs hl hT hb hB hc hsub _ _ ih =>
    intro a ha hB'
    cases ha with
    | chkSub _ _ _ hinf hsub' =>
      exact hB'.chkSub hinf (SubK.trans hS hL hsub' (.subSing hk hAs hs hl hT hb hB hc hsub))
    | chkSing _ _ _ _ hC hs' _ _ ha' =>
      obtain ⟨hTT, -⟩ := RuleSet.DefEq.mkSing_inj hs'.arity hs.arity (hC.symm.trans hS hL hAs)
      exact ih (Chk.conv' hS hL ha' hTT
        (Chk.ktype_of_sort (ℓ := .succ _) hS hL hT (RuleSet.DefEq.refl _) hl)) hB'
    | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
      exact absurd (hC.symm.trans hS hL hAs)
        (RuleSet.DefEq.mkJoin_ne_mkSing hj hs hj.arity hs.arity)
    | chkLam _ _ _ hCpi _ _ _ _ _ _ =>
      exact absurd (hAs.symm.trans hS hL hCpi)
        (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
    | chkPair _ _ _ hCs _ _ _ =>
      exact absurd (hAs.symm.trans hS hL hCs)
        (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
    | chkRefl _ _ _ hCid _ _ _ _ =>
      exact absurd (hAs.symm.trans hS hL hCid)
        (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | _ => trivial

/-- `lem:mltt-k1-trans`, the second clause: checking is closed under subsumption to a type. -/
theorem Chk.sub (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {a A B : Term}
    (h : Chk E S U k1 Γ a A) (hsub : SubK E S U k1 Γ A B) (hB : KType E S U k1 Γ B) :
    Chk E S U k1 Γ a B :=
  hsub.chkSubMotive hS hL h hB

/-- The application of a term to an argument annotated by the domain of a `Π`-type above the
type the term infers: that type is a `Π`-type with a joinable domain and a codomain below, so
the application checks against the codomain at the annotated argument. -/
theorem Chk.app_push (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {u V a A' B T : Term} {ℓ : Level} (huT : Inf E S U k1 Γ u T) (hsub : SubK E S U k1 Γ T V)
    (hV : S.DefEq V (pi A' B)) (hpi : Inf E S U k1 Γ (pi A' B) (Term.sort ℓ))
    (ha : Chk E S U k1 Γ a A') :
    Chk E S U k1 Γ (app u (ann a A')) (B.inst (ann a A')) := by
  obtain ⟨-, hBK, hpiK⟩ := Inf.pi_inv hpi
  obtain ⟨A₁, B₁, hT, hpi₁, hA₁A', hs₂⟩ := SubK.pi_inv_right hS hL hsub hV hpiK
  obtain ⟨hA₁K, -⟩ := KType.pi_inv hpi₁
  obtain ⟨ℓ₁, hpi₁'⟩ := hpi₁.pi_sort
  have haA' : Inf E S U k1 Γ (ann a A') A' := Chk.inf_ann ha
  have happ : Inf E S U k1 Γ (app u (ann a A')) (B₁.inst (ann (ann a A') A₁)) :=
    .infApp huT hT hpi₁' (hA₁K.chkSub haA' (.subConv hA₁A'.symm))
  have heq : S.DefEq (B₁.inst (ann (ann a A') A₁)) (B₁.inst (ann a A')) :=
    RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.ann_ann a A₁ A') 0
  exact (hBK.subst₀ hE haA').chkSub happ ((hs₂.subst₀ hE haA').defEq_left hS hL heq.symm)

/-! ### Subject reduction (clause (3)) -/

/-- The `J`-rule at `refl` at the top of a term (`lem:mltt-k0-annotated` (3)): the minor premise
checks against the motive at the base point, and the base point, the endpoint, and the argument of
`refl` are joinable, so the reduct infers a type joinable with the original. -/
theorem Inf.jRefl_step (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {a C d b a' T : Term} (h : Inf E S U k1 Γ (jelim a C d b (refl a')) T) :
    ∃ T', Inf E S U k1 Γ (ann d (app (app C a) (refl a))) T' ∧ S.DefEq T' T := by
  cases h with
  | infJ hC hT hM ha hd hb hp =>
    cases hp with
    | chkSub _ _ _ hinf _ => cases hinf
    | chkSing _ _ _ _ hC hs _ _ _ =>
      exact absurd hC.symm (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
    | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
      exact absurd hC.symm (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
    | chkRefl _ _ _ hCid _ _ hxa hay =>
      obtain ⟨-, hax, hby⟩ := RuleSet.DefEq.ident_inj hCid
      have haa' : S.DefEq a a' := hax.trans hS hL hxa
      have hab : S.DefEq a b := (haa'.trans hS hL hay).trans hS hL hby.symm
      exact ⟨_, Chk.inf_ann hd,
        RuleSet.DefEq.app (RuleSet.DefEq.app (RuleSet.DefEq.refl _) hab)
          (RuleSet.DefEq.reflC haa')⟩

/-- The statement of subject reduction, by judgment shape: in an inferring position the reduct
infers a type definitionally equal to the original; a term in a checking position stays
checked against every type above its inferred type. -/
def KJudgment.SRMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool)
    (Ra : Term → Term → Prop) : KJudgment → Prop
  | .inf Γ t T => KWfCtx E S U k1 Γ →
      (∀ t', RedA E S U k1 Ra Γ true t t' →
        ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' T) ∧
      (∀ B₀, KType E S U k1 Γ B₀ → SubK E S U k1 Γ T B₀ →
        ∀ t', RedA E S U k1 Ra Γ false t t' → Chk E S U k1 Γ t' B₀)
  | .chk Γ t T => KWfCtx E S U k1 Γ →
      ∀ t', RedA E S U k1 Ra Γ false t t' → Chk E S U k1 Γ t' T
  | .sub _ _ _ => True

/-- The checking half of the statement follows from the inferring half for a term that is
neither an annotation nor an abstraction. -/
theorem KJudgment.SRMotive.chk_of_inf (hS : S.Stable) (hL : S.LevelCompat)
    {Ra : Term → Term → Prop} {Γ : Ctx} {t T : Term}
    (hann : ∀ u V, t ≠ ann u V) (hlam : ∀ A b, t ≠ lam A b)
    (main : ∀ t', RedA E S U k1 Ra Γ true t t' →
      ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' T) :
    ∀ B₀, KType E S U k1 Γ B₀ → SubK E S U k1 Γ T B₀ →
      ∀ t', RedA E S U k1 Ra Γ false t t' → Chk E S U k1 Γ t' B₀ := by
  intro B₀ hB₀ hsub t' hst
  obtain ⟨T', hT', hTT⟩ := main t' (hst.mode_irrel hann hlam)
  exact hB₀.chkSub hT' (SubK.defEq_left hS hL hsub hTT.symm)

/-- `lem:mltt-k0-annotated` (3): annotated reduction preserves the judgments of K₀, with the
inferred type of the reduct definitionally equal to the original, for the rules of the
environment that preserve inference up to definitional equality, over a well-formed context
and an environment declaring types of K₀. -/
theorem Bidir.srMotive (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Ra : Term → Term → Prop}
    (hRa : ∀ {Γ : Ctx} {t u T : Term}, KWfCtx E S U k1 Γ → Ra t u →
      Inf E S U k1 Γ t T → ∃ T', Inf E S U k1 Γ u T' ∧ S.DefEq T' T)
    (hRaDefEq : ∀ {t u : Term}, Ra t u → S.DefEq t u)
    (hRaShape : ∀ {t u : Term}, Ra t u → IsConstOrApp t)
    {j : KJudgment} (h : Bidir E S U k1 j) : j.SRMotive E S U k1 Ra := by
  have hstep : ∀ {Γ : Ctx} {m : Bool} {t t' : Term}, RedA E S U k1 Ra Γ m t t' →
      S.DefEq t t' := fun hst ↦ hst.defEq hS hL hRaDefEq
  induction h with
  | var hi =>
    rename_i Γ i A
    intro hΓ
    have main : ∀ t', RedA E S U k1 Ra Γ true (bvar i) t' →
        ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' A := by
      intro t' hst
      cases hst with
      | rule hr => exact hRa hΓ hr (.var hi)
    exact ⟨main, KJudgment.SRMotive.chk_of_inf hS hL nofun nofun main⟩
  | sort hℓ =>
    rename_i Γ ℓ
    intro hΓ
    have main : ∀ t', RedA E S U k1 Ra Γ true (Term.sort ℓ) t' →
        ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' (Term.sort (.succ ℓ)) := by
      intro t' hst
      cases hst with
      | rule hr => exact hRa hΓ hr (.sort hℓ)
    exact ⟨main, KJudgment.SRMotive.chk_of_inf hS hL nofun nofun main⟩
  | const hc hlen hls =>
    rename_i Γ c ls n A
    intro hΓ
    have main : ∀ t', RedA E S U k1 Ra Γ true (Term.const c ls) t' →
        ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' (A.instL ls) := by
      intro t' hst
      cases hst with
      | rule hr => exact hRa hΓ hr (.const hc hlen hls)
    exact ⟨main, KJudgment.SRMotive.chk_of_inf hS hL nofun nofun main⟩
  | piF hA hC₁ hℓ₁ hB hC₂ hℓ₂ ihA ihB =>
    rename_i Γ A B C₁ C₂ ℓ₁ ℓ₂
    intro hΓ
    have hΓA : KWfCtx E S U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC₁, hℓ₁⟩
    have main : ∀ t', RedA E S U k1 Ra Γ true (pi A B) t' →
        ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' (Term.sort (.imax ℓ₁ ℓ₂)) := by
      intro t' hst
      cases hst with
      | rule hr => exact hRa hΓ hr (.piF hA hC₁ hℓ₁ hB hC₂ hℓ₂)
      | pi₁ hA' =>
        obtain ⟨C₁', hA'', hC₁'⟩ := (ihA hΓ).1 _ hA'
        obtain ⟨C₂', hB', hC₂'⟩ := Inf.ctxConv₀ hS hL hB (hstep hA')
        exact ⟨_, .piF hA'' (hC₁'.trans hS hL hC₁) hℓ₁ hB' (hC₂'.trans hS hL hC₂) hℓ₂,
          RuleSet.DefEq.refl _⟩
      | pi₂ hB' =>
        obtain ⟨C₂', hB'', hC₂'⟩ := (ihB hΓA).1 _ hB'
        exact ⟨_, .piF hA hC₁ hℓ₁ hB'' (hC₂'.trans hS hL hC₂) hℓ₂, RuleSet.DefEq.refl _⟩
    exact ⟨main, KJudgment.SRMotive.chk_of_inf hS hL nofun nofun main⟩
  | infLam hA hC hℓ hb ihA ihb =>
    rename_i Γ A b B C ℓ
    intro hΓ
    have hAK : KType E S U k1 Γ A := ⟨_, _, hA, hC, hℓ⟩
    have hΓA : KWfCtx E S U k1 (A :: Γ) := .cons hΓ hAK
    have hBK : KType E S U k1 (A :: Γ) B := Inf.valid hE hK hS hL hΓA hb
    have hpiK : KType E S U k1 Γ (pi A B) := hAK.pi hBK
    refine ⟨fun t' hst ↦ ?_, fun B₀ hB₀ hsub t' hst ↦ ?_⟩
    · cases hst with
      | rule hr => exact hRa hΓ hr (.infLam hA hC hℓ hb)
      | lam₁ hA' =>
        obtain ⟨C', hA'', hC'⟩ := (ihA hΓ).1 _ hA'
        have hAA' := hstep hA'
        obtain ⟨B', hb', hBB'⟩ := Inf.ctxConv₀ hS hL hb hAA'
        exact ⟨_, .infLam hA'' (hC'.trans hS hL hC) hℓ hb', RuleSet.DefEq.pi hAA'.symm hBB'⟩
      | lam₂ hb' =>
        obtain ⟨B', hb'', hBB'⟩ := (ihb hΓA).1 _ hb'
        exact ⟨_, .infLam hA hC hℓ hb'', RuleSet.DefEq.pi (RuleSet.DefEq.refl _) hBB'⟩
    · cases hst with
      | rule hr =>
        obtain ⟨T', hT', hTT⟩ := hRa hΓ hr (.infLam hA hC hℓ hb)
        exact hB₀.chkSub hT' (SubK.defEq_left hS hL hsub hTT.symm)
      | lam₁ hA' =>
        obtain ⟨C', hA'', hC'⟩ := (ihA hΓ).1 _ hA'
        have hAA' := hstep hA'
        obtain ⟨B', hb', hBB'⟩ := Inf.ctxConv₀ hS hL hb hAA'
        exact hB₀.chkSub (.infLam hA'' (hC'.trans hS hL hC) hℓ hb')
          (SubK.defEq_left hS hL hsub (RuleSet.DefEq.pi hAA'.symm hBB').symm)
      | lam₂ hb' =>
        have hchk := (ihb hΓA).2 B hBK (.subConv (RuleSet.DefEq.refl _)) _ hb'
        obtain ⟨ℓ', hpi'⟩ := hpiK.pi_sort
        obtain ⟨D, ℓ₀, hD, hDℓ, hℓ₀⟩ := hpiK
        exact Chk.sub hS hL (.chkLam hD hDℓ hℓ₀ (RuleSet.DefEq.refl _) hpi' hA hC hℓ
          (RuleSet.DefEq.refl _) hchk) hsub hB₀
  | infApp hf hCpi hpi ha ihf ihpi iha =>
    rename_i Γ f a C A B ℓ
    intro hΓ
    obtain ⟨hAK, hBK, hpiK⟩ := Inf.pi_inv hpi
    have main : ∀ t', RedA E S U k1 Ra Γ true (app f a) t' →
        ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' (B.inst (ann a A)) := by
      intro t' hst
      cases hst with
      | rule hr => exact hRa hΓ hr (.infApp hf hCpi hpi ha)
      | beta A₁ b _ =>
        obtain ⟨B₀, C₁, ℓ₁, rfl, hA₁, hC₁, hℓ₁, hb⟩ := Inf.lam_inv hf
        obtain ⟨hA₁A, hB₀B⟩ := RuleSet.DefEq.pi_inj hCpi
        have hA₁K : KType E S U k1 Γ A₁ := ⟨_, _, hA₁, hC₁, hℓ₁⟩
        have ha' : Chk E S U k1 Γ a A₁ := Chk.conv' hS hL ha hA₁A.symm hA₁K
        exact ⟨_, Inf.subst₀ hE hb (Chk.inf_ann ha'),
          RuleSet.DefEq.inst hB₀B (RuleSet.DefEq.ann (RuleSet.DefEq.refl _) hA₁A) 0⟩
      | betaAnn A₁ b _ V A' B' hV hP =>
        obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv hf
        obtain ⟨hA'A, hB'B⟩ := RuleSet.DefEq.pi_inj (hV.symm.trans hS hL hCpi)
        obtain ⟨hA'K, hB'K, hP'K⟩ := Inf.pi_inv hP
        obtain ⟨B'', hA₁A', hb'', hB''B', hA₁K⟩ : ∃ B'', S.DefEq A₁ A' ∧
            Chk E S U k1 (A₁ :: Γ) b B'' ∧ S.DefEq B'' B' ∧ KType E S U k1 Γ A₁ := by
          cases hchk with
          | chkLam _ _ _ hCpi' _ hA₁ hC₁ hℓ₁ hAA'' hb₁ =>
            obtain ⟨hA'A'', hB'B''⟩ := RuleSet.DefEq.pi_inj (hV.symm.trans hS hL hCpi')
            exact ⟨_, hAA''.trans hS hL hA'A''.symm, hb₁, hB'B''.symm, ⟨_, _, hA₁, hC₁, hℓ₁⟩⟩
          | chkSing _ _ _ _ hC hs _ _ _ =>
            exact absurd (hC.symm.trans hS hL hV)
              (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
          | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
            exact absurd (hC.symm.trans hS hL hV)
              (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
          | chkSub _ _ _ hinf hsub =>
            obtain ⟨B₀, C₁, ℓ₁, rfl, hA₁, hC₁, hℓ₁, hb₀⟩ := Inf.lam_inv hinf
            have hA₁K : KType E S U k1 Γ A₁ := ⟨_, _, hA₁, hC₁, hℓ₁⟩
            obtain ⟨A₂, B₂, hpi₂, -, hA₂A', hs₂⟩ := SubK.pi_inv_right hS hL hsub hV hP'K
            obtain ⟨hA₁A₂, hB₀B₂⟩ := RuleSet.DefEq.pi_inj hpi₂
            have hA₁A' := hA₁A₂.trans hS hL hA₂A'
            have hB'K₁ : KType E S U k1 (A₁ :: Γ) B' := hB'K.ctxConv₀ hS hL hA₁A'.symm
            exact ⟨B', hA₁A', hB'K₁.chkSub hb₀
              (SubK.defEq_left hS hL (SubK.ctxConv₀ hS hL hs₂ hA₁A'.symm) hB₀B₂.symm),
              RuleSet.DefEq.refl _, hA₁K⟩
        have ha' : Chk E S U k1 Γ a A₁ :=
          Chk.conv' hS hL ha (hA'A.symm.trans hS hL hA₁A'.symm) hA₁K
        have hbs := Chk.subst₀ hE hb'' (Chk.inf_ann ha')
        have hB'K' : KType E S U k1 Γ (B'.inst (ann a A₁)) :=
          (hB'K.ctxConv₀ hS hL hA₁A'.symm).subst₀ hE (Chk.inf_ann ha')
        have hbs' : Chk E S U k1 Γ (b.inst (ann a A₁)) (B'.inst (ann a A₁)) :=
          Chk.conv' hS hL hbs (RuleSet.DefEq.inst hB''B' (RuleSet.DefEq.refl _) 0) hB'K'
        exact ⟨_, Chk.inf_ann hbs', RuleSet.DefEq.inst hB'B
          (RuleSet.DefEq.ann (RuleSet.DefEq.refl _) (hA₁A'.trans hS hL hA'A)) 0⟩
      | appAnn u V _ A' B' hu hsub hV hP =>
        obtain ⟨rfl, -, -⟩ := Inf.ann_inv hf
        obtain ⟨hA'A, hB'B⟩ := RuleSet.DefEq.pi_inj (hV.symm.trans hS hL hCpi)
        obtain ⟨hA'K, -, -⟩ := Inf.pi_inv hP
        have ha' : Chk E S U k1 Γ a A' := Chk.conv' hS hL ha hA'A.symm hA'K
        exact ⟨_, Chk.inf_ann (Chk.app_push hE hS hL hu hsub hV hP ha'),
          RuleSet.DefEq.inst hB'B (RuleSet.DefEq.ann (RuleSet.DefEq.refl _) hA'A) 0⟩
      | app₁ hf' =>
        obtain ⟨C', hf'', hCC'⟩ := (ihf hΓ).1 _ hf'
        exact ⟨_, .infApp hf'' (hCC'.trans hS hL hCpi) hpi ha, RuleSet.DefEq.refl _⟩
      | app₂ ha' =>
        have ha'' := iha hΓ _ ha'
        exact ⟨_, .infApp hf hCpi hpi ha'', RuleSet.DefEq.inst (RuleSet.DefEq.refl _)
          (RuleSet.DefEq.ann (hstep ha').symm (RuleSet.DefEq.refl _)) 0⟩
    exact ⟨main, KJudgment.SRMotive.chk_of_inf hS hL nofun nofun main⟩
  | sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂ ihA ihB =>
    rename_i Γ A B C₁ C₂ ℓ₁ ℓ₂
    intro hΓ
    have hΓA : KWfCtx E S U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC₁, hℓ₁⟩
    have main : ∀ t', RedA E S U k1 Ra Γ true (sigma A B) t' →
        ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' (Term.sort (.max ℓ₁ ℓ₂)) := by
      intro t' hst
      cases hst with
      | rule hr => exact hRa hΓ hr (.sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂)
      | sigma₁ hA' =>
        obtain ⟨C₁', hA'', hC₁'⟩ := (ihA hΓ).1 _ hA'
        obtain ⟨C₂', hB', hC₂'⟩ := Inf.ctxConv₀ hS hL hB (hstep hA')
        exact ⟨_, .sigmaF hA'' (hC₁'.trans hS hL hC₁) hℓ₁ hB' (hC₂'.trans hS hL hC₂) hℓ₂,
          RuleSet.DefEq.refl _⟩
      | sigma₂ hB' =>
        obtain ⟨C₂', hB'', hC₂'⟩ := (ihB hΓA).1 _ hB'
        exact ⟨_, .sigmaF hA hC₁ hℓ₁ hB'' (hC₂'.trans hS hL hC₂) hℓ₂, RuleSet.DefEq.refl _⟩
    exact ⟨main, KJudgment.SRMotive.chk_of_inf hS hL nofun nofun main⟩
  | infFst hp hCs hsig ihp ihsig =>
    rename_i Γ p C A B ℓ
    intro hΓ
    have main : ∀ t', RedA E S U k1 Ra Γ true (fst p) t' →
        ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' A := by
      intro t' hst
      cases hst with
      | rule hr => exact hRa hΓ hr (.infFst hp hCs hsig)
      | fstAnn a b V A' B' hV hSg =>
        obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv hp
        obtain ⟨hA'A, -⟩ := RuleSet.DefEq.sigma_inj (hV.symm.trans hS hL hCs)
        obtain ⟨hA'K, -, -⟩ := Inf.sigma_inv hSg
        have ha : Chk E S U k1 Γ a A' := by
          cases hchk with
          | chkPair _ _ _ hCs' _ ha _ =>
            obtain ⟨hA'A'', -⟩ := RuleSet.DefEq.sigma_inj (hV.symm.trans hS hL hCs')
            exact Chk.conv' hS hL ha hA'A''.symm hA'K
          | chkSing _ _ _ _ hC hs _ _ _ =>
            exact absurd (hC.symm.trans hS hL hV)
              (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
          | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
            exact absurd (hC.symm.trans hS hL hV)
              (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
          | chkSub _ _ _ hinf _ => cases hinf
        exact ⟨_, Chk.inf_ann ha, hA'A⟩
      | fst₁ hp' =>
        obtain ⟨C', hp'', hCC'⟩ := (ihp hΓ).1 _ hp'
        exact ⟨_, .infFst hp'' (hCC'.trans hS hL hCs) hsig, RuleSet.DefEq.refl _⟩
    exact ⟨main, KJudgment.SRMotive.chk_of_inf hS hL nofun nofun main⟩
  | infSnd hp hCs hsig ihp ihsig =>
    rename_i Γ p C A B ℓ
    intro hΓ
    have main : ∀ t', RedA E S U k1 Ra Γ true (snd p) t' →
        ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' (B.inst (fst p)) := by
      intro t' hst
      cases hst with
      | rule hr => exact hRa hΓ hr (.infSnd hp hCs hsig)
      | sndAnn a b V A' B' hV hSg =>
        obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv hp
        obtain ⟨hA'A, hB'B⟩ := RuleSet.DefEq.sigma_inj (hV.symm.trans hS hL hCs)
        obtain ⟨hA'K, hB'K, -⟩ := Inf.sigma_inv hSg
        obtain ⟨ha, hb⟩ : Chk E S U k1 Γ a A' ∧
            Chk E S U k1 Γ b (B'.inst (ann a A')) := by
          cases hchk with
          | chkPair _ _ _ hCs' _ ha hb =>
            obtain ⟨hA'A'', hB'B''⟩ := RuleSet.DefEq.sigma_inj (hV.symm.trans hS hL hCs')
            have ha' : Chk E S U k1 Γ a A' := Chk.conv' hS hL ha hA'A''.symm hA'K
            refine ⟨ha', Chk.conv' hS hL hb (RuleSet.DefEq.inst hB'B''.symm
              (RuleSet.DefEq.ann (RuleSet.DefEq.refl _) hA'A''.symm) 0)
              (hB'K.subst₀ hE (Chk.inf_ann ha'))⟩
          | chkSing _ _ _ _ hC hs _ _ _ =>
            exact absurd (hC.symm.trans hS hL hV)
              (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
          | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
            exact absurd (hC.symm.trans hS hL hV)
              (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
          | chkSub _ _ _ hinf _ => cases hinf
        refine ⟨_, Chk.inf_ann hb, RuleSet.DefEq.inst hB'B ?_ 0⟩
        exact (((RuleSet.DefEq.fst (RuleSet.DefEq.of_red (.annE _ _))).trans hS hL
          (RuleSet.DefEq.of_red (.fstPair a b))).trans hS hL
          (RuleSet.DefEq.of_red (.annE a A')).symm).symm
      | snd₁ hp' =>
        obtain ⟨C', hp'', hCC'⟩ := (ihp hΓ).1 _ hp'
        exact ⟨_, .infSnd hp'' (hCC'.trans hS hL hCs) hsig,
          RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.fst (hstep hp').symm) 0⟩
    exact ⟨main, KJudgment.SRMotive.chk_of_inf hS hL nofun nofun main⟩
  | idF hA hC hℓ ha hb ihA iha ihb =>
    rename_i Γ A a b C ℓ
    intro hΓ
    have main : ∀ t', RedA E S U k1 Ra Γ true (ident A a b) t' →
        ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' (Term.sort .zero) := by
      intro t' hst
      cases hst with
      | rule hr => exact hRa hΓ hr (.idF hA hC hℓ ha hb)
      | ident₁ hA' =>
        obtain ⟨C', hA'', hC'⟩ := (ihA hΓ).1 _ hA'
        have hA'K : KType E S U k1 Γ _ := ⟨_, _, hA'', hC'.trans hS hL hC, hℓ⟩
        exact ⟨_, .idF hA'' (hC'.trans hS hL hC) hℓ (Chk.conv' hS hL ha (hstep hA') hA'K)
          (Chk.conv' hS hL hb (hstep hA') hA'K), RuleSet.DefEq.refl _⟩
      | ident₂ ha' => exact ⟨_, .idF hA hC hℓ (iha hΓ _ ha') hb, RuleSet.DefEq.refl _⟩
      | ident₃ hb' => exact ⟨_, .idF hA hC hℓ ha (ihb hΓ _ hb'), RuleSet.DefEq.refl _⟩
    exact ⟨main, KJudgment.SRMotive.chk_of_inf hS hL nofun nofun main⟩
  | infJ hC hT hM ha hd hb hp ihC ihM iha ihd ihb ihp =>
    rename_i Γ a C d b p T A v ℓ
    intro hΓ
    obtain ⟨hAK, hInner, -⟩ := Inf.pi_inv hM
    obtain ⟨ℓ', hInner'⟩ := KType.pi_sort hInner
    obtain ⟨-, hSort, -⟩ := Inf.pi_inv hInner'
    obtain ⟨D, -, hD, -, -⟩ := hSort
    obtain ⟨hv, -⟩ := Inf.sort_inv hD
    have hrefl : Chk E S U k1 Γ (refl a) (ident A a a) := by
      obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ, hℓ₀⟩ := hAK.ident ha ha
      exact .chkRefl hD₀ hD₀ℓ hℓ₀ (RuleSet.DefEq.refl _) (hAK.ident ha ha).ident_sort ha
        (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
    have main : ∀ t', RedA E S U k1 Ra Γ true (jelim a C d b p) t' →
        ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' (app (app C b) p) := by
      intro t' hst
      cases hst with
      | rule hr => exact hRa hΓ hr (.infJ hC hT hM ha hd hb hp)
      | jRefl _ _ _ _ _ => exact Inf.jRefl_step hS hL (.infJ hC hT hM ha hd hb hp)
      | jelim₀ ha' =>
        rename_i a₂
        have ha₂ := iha hΓ _ ha'
        have haa := hstep ha'
        have hAl : KType E S U k1 (A :: Γ) A.lift := KType.weaken₀ hE hAK _
        have ha₂l : Chk E S U k1 (A :: Γ) a₂.lift A.lift := Bidir.weakenAt hE ha₂ .zero
        have hvar : Chk E S U k1 (A :: Γ) (bvar 0) A.lift := Inf.chk_self (.var .zero) hAl
        have hM₂ : KType E S U k1 Γ
            (Term.pi A (Term.pi (Term.ident A.lift a₂.lift (Term.bvar 0)) (Term.sort v))) :=
          KType.pi hAK (KType.pi (KType.ident hAl ha₂l hvar) (KType.sort hv))
        obtain ⟨ℓ₂, hM₂ℓ⟩ := KType.pi_sort hM₂
        have hT₂ : S.DefEq T
            (Term.pi A (Term.pi (Term.ident A.lift a₂.lift (Term.bvar 0)) (Term.sort v))) :=
          hT.trans hS hL (RuleSet.DefEq.pi (RuleSet.DefEq.refl _)
            (RuleSet.DefEq.pi (RuleSet.DefEq.ident (RuleSet.DefEq.refl _)
              (RuleSet.DefEq.liftN haa 1 0) (RuleSet.DefEq.refl _)) (RuleSet.DefEq.refl _)))
        have hrefl₂ : Chk E S U k1 Γ (refl a₂) (ident A a₂ a₂) := by
          obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ, hℓ₀⟩ := hAK.ident ha₂ ha₂
          exact .chkRefl hD₀ hD₀ℓ hℓ₀ (RuleSet.DefEq.refl _) (hAK.ident ha₂ ha₂).ident_sort ha₂
            (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
        have hdK : KType E S U k1 Γ (app (app C a₂) (refl a₂)) :=
          Inf.jMotive_app hS hL hC hT₂ hM₂ℓ ha₂ hrefl₂
        have hd' := Chk.conv' hS hL hd
          (RuleSet.DefEq.app (RuleSet.DefEq.app (RuleSet.DefEq.refl _) haa)
            (RuleSet.DefEq.reflC haa)) hdK
        have hp' := Chk.conv' hS hL hp
          (RuleSet.DefEq.ident (RuleSet.DefEq.refl _) haa (RuleSet.DefEq.refl _))
          (hAK.ident ha₂ hb)
        exact ⟨_, .infJ hC hT₂ hM₂ℓ ha₂ hd' hb hp', RuleSet.DefEq.refl _⟩
      | jelim₁ hC' =>
        obtain ⟨T', hC'', hTT'⟩ := (ihC hΓ).1 _ hC'
        have hCC' := hstep hC'
        have hdK : KType E S U k1 Γ (app (app _ a) (refl a)) :=
          Inf.jMotive_app hS hL hC'' (hTT'.trans hS hL hT) hM ha hrefl
        have hd' := Chk.conv' hS hL hd
          (RuleSet.DefEq.app (RuleSet.DefEq.app hCC' (RuleSet.DefEq.refl _)) (RuleSet.DefEq.refl _))
          hdK
        exact ⟨_, .infJ hC'' (hTT'.trans hS hL hT) hM ha hd' hb hp,
          RuleSet.DefEq.app (RuleSet.DefEq.app hCC'.symm (RuleSet.DefEq.refl _))
            (RuleSet.DefEq.refl _)⟩
      | jelim₂ hd' => exact ⟨_, .infJ hC hT hM ha (ihd hΓ _ hd') hb hp, RuleSet.DefEq.refl _⟩
      | jelim₃ hb' =>
        have hb'' := ihb hΓ _ hb'
        have hbb' := hstep hb'
        have hp' := Chk.conv' hS hL hp
          (RuleSet.DefEq.ident (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) hbb')
          (hAK.ident ha hb'')
        exact ⟨_, .infJ hC hT hM ha hd hb'' hp',
          RuleSet.DefEq.app (RuleSet.DefEq.app (RuleSet.DefEq.refl _) hbb'.symm)
            (RuleSet.DefEq.refl _)⟩
      | jelim₄ hp' =>
        exact ⟨_, .infJ hC hT hM ha hd hb (ihp hΓ _ hp'),
          RuleSet.DefEq.app (RuleSet.DefEq.refl _) (hstep hp').symm⟩
    exact ⟨main, KJudgment.SRMotive.chk_of_inf hS hL nofun nofun main⟩
  | infAnn hA hC hℓ ha ihA iha =>
    rename_i Γ a A C ℓ
    intro hΓ
    refine ⟨fun t' hst ↦ ?_, fun B₀ hB₀ hsub t' hst ↦ ?_⟩
    · cases hst with
      | rule hr => exact hRa hΓ hr (.infAnn hA hC hℓ ha)
      | annInf hu hTU => exact ⟨_, hu, hTU⟩
      | ann₁ ha' => exact ⟨_, .infAnn hA hC hℓ (iha hΓ _ ha'), RuleSet.DefEq.refl _⟩
      | ann₂ hA' =>
        obtain ⟨C', hA'', hC'⟩ := (ihA hΓ).1 _ hA'
        have hA'K : KType E S U k1 Γ _ := ⟨_, _, hA'', hC'.trans hS hL hC, hℓ⟩
        exact ⟨_, .infAnn hA'' (hC'.trans hS hL hC) hℓ (Chk.conv' hS hL ha (hstep hA') hA'K),
          (hstep hA').symm⟩
    · cases hst with
      | rule hr =>
        obtain ⟨T', hT', hTT⟩ := hRa hΓ hr (.infAnn hA hC hℓ ha)
        exact hB₀.chkSub hT' (SubK.defEq_left hS hL hsub hTT.symm)
      | annChk _ _ => exact Chk.sub hS hL ha hsub hB₀
      | ann₁ ha' => exact hB₀.chkSub (.infAnn hA hC hℓ (iha hΓ _ ha')) hsub
      | ann₂ hA' =>
        obtain ⟨C', hA'', hC'⟩ := (ihA hΓ).1 _ hA'
        have hA'K : KType E S U k1 Γ _ := ⟨_, _, hA'', hC'.trans hS hL hC, hℓ⟩
        exact hB₀.chkSub
          (.infAnn hA'' (hC'.trans hS hL hC) hℓ (Chk.conv' hS hL ha (hstep hA') hA'K))
          (SubK.defEq_left hS hL hsub (hstep hA'))
  | chkLam hCD hDℓ hℓ₀ hCpi hpi hA hC' hℓ' hAA' hb ihCD ihpi ihA ihb =>
    rename_i Γ A b C D A' B C' ℓ₀ ℓ ℓ'
    intro hΓ t' hst
    have hAK : KType E S U k1 Γ A := ⟨_, _, hA, hC', hℓ'⟩
    have hΓA : KWfCtx E S U k1 (A :: Γ) := .cons hΓ hAK
    cases hst with
    | rule hr => exact (hRaShape hr).elim
    | lam₁ hA₁ =>
      obtain ⟨C'', hA₁', hC''⟩ := (ihA hΓ).1 _ hA₁
      have hAA₁ := hstep hA₁
      exact .chkLam hCD hDℓ hℓ₀ hCpi hpi hA₁' (hC''.trans hS hL hC') hℓ'
        (hAA₁.symm.trans hS hL hAA') (Chk.ctxConv₀ hS hL hb hAA₁)
    | lam₂ hb' => exact .chkLam hCD hDℓ hℓ₀ hCpi hpi hA hC' hℓ' hAA' (ihb hΓA _ hb')
  | chkPair hCD hDℓ hℓ₀ hCs hsig ha hb ihCD ihsig iha ihb =>
    rename_i Γ a b C D A B ℓ₀ ℓ
    intro hΓ t' hst
    obtain ⟨hAK, hBK, -⟩ := Inf.sigma_inv hsig
    cases hst with
    | rule hr => exact (hRaShape hr).elim
    | pair₁ ha' =>
      have ha'' := iha hΓ _ ha'
      have hb' := Chk.conv' hS hL hb (RuleSet.DefEq.inst (RuleSet.DefEq.refl _)
        (RuleSet.DefEq.ann (hstep ha') (RuleSet.DefEq.refl _)) 0)
        (hBK.subst₀ hE (Chk.inf_ann ha''))
      exact .chkPair hCD hDℓ hℓ₀ hCs hsig ha'' hb'
    | pair₂ hb' => exact .chkPair hCD hDℓ hℓ₀ hCs hsig ha (ihb hΓ _ hb')
  | chkRefl hCD hDℓ hℓ₀ hCid hid ha hxa hay ihCD ihid iha =>
    intro hΓ t' hst
    cases hst with
    | rule hr => exact (hRaShape hr).elim
    | refl₁ ha' =>
      have haa' := hstep ha'
      exact .chkRefl hCD hDℓ hℓ₀ hCid hid (iha hΓ _ ha') (hxa.trans hS hL haa')
        (haa'.symm.trans hS hL hay)
  | chkSub hBD hDℓ hℓ₀ hinf hsub ihBD ihinf ihsub =>
    intro hΓ t' hst
    exact (ihinf hΓ).2 _ ⟨_, _, hBD, hDℓ, hℓ₀⟩ hsub _ hst
  | chkSing hk hCD hDℓ hℓ₀ hC hs hl hT _ _ _ iha =>
    intro hΓ t' hst
    exact .chkSing hk hCD hDℓ hℓ₀
      (hC.trans hS hL (RuleSet.DefEq.app (RuleSet.DefEq.refl _) (hstep hst))) hs hl hT
      (iha hΓ _ hst)
  | chkJoin hk hCD hDℓ hℓ₀ hC hj hl hT₁ hT₂ hT _ _ _ _ iha =>
    intro hΓ t' hst
    exact .chkJoin hk hCD hDℓ hℓ₀ hC hj hl hT₁ hT₂ hT (iha hΓ _ hst)
  | subConv _ => trivial
  | subCum _ _ _ _ _ => trivial
  | subPi => trivial
  | subClassEnt => trivial
  | subClassSub => trivial
  | subJoinI => trivial
  | subJoinL => trivial
  | subSing => trivial

/-- Subject reduction in an inferring position (`lem:mltt-k0-annotated` (3)). -/
theorem Inf.redA (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Ra : Term → Term → Prop}
    (hRa : ∀ {Γ : Ctx} {t u T : Term}, KWfCtx E S U k1 Γ → Ra t u →
      Inf E S U k1 Γ t T → ∃ T', Inf E S U k1 Γ u T' ∧ S.DefEq T' T)
    (hRaDefEq : ∀ {t u : Term}, Ra t u → S.DefEq t u)
    (hRaShape : ∀ {t u : Term}, Ra t u → IsConstOrApp t)
    {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {t T t' : Term} (h : Inf E S U k1 Γ t T)
    (hst : RedA E S U k1 Ra Γ true t t') :
    ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' T :=
  (Bidir.srMotive hE hK hS hL hRa hRaDefEq hRaShape h hΓ).1 t' hst

/-- Subject reduction in a checking position (`lem:mltt-k0-annotated` (3)). -/
theorem Chk.redA (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Ra : Term → Term → Prop}
    (hRa : ∀ {Γ : Ctx} {t u T : Term}, KWfCtx E S U k1 Γ → Ra t u →
      Inf E S U k1 Γ t T → ∃ T', Inf E S U k1 Γ u T' ∧ S.DefEq T' T)
    (hRaDefEq : ∀ {t u : Term}, Ra t u → S.DefEq t u)
    (hRaShape : ∀ {t u : Term}, Ra t u → IsConstOrApp t)
    {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {t T t' : Term} (h : Chk E S U k1 Γ t T)
    (hst : RedA E S U k1 Ra Γ false t t') : Chk E S U k1 Γ t' T :=
  Bidir.srMotive hE hK hS hL hRa hRaDefEq hRaShape h hΓ t' hst

/-! ### Lifting erased steps (clause (4), the forward direction) -/

/-- Many-step annotated reduction. -/
abbrev RedAStar (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Ra : Term → Term → Prop)
    (Γ : Ctx) (m : Bool) : Term → Term → Prop :=
  Relation.ReflTransGen (RedA E S U k1 Ra Γ m)

/-- Many-step subject reduction in an inferring position. -/
theorem RedAStar.inf (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Ra : Term → Term → Prop}
    (hRa : ∀ {Γ : Ctx} {t u T : Term}, KWfCtx E S U k1 Γ → Ra t u →
      Inf E S U k1 Γ t T → ∃ T', Inf E S U k1 Γ u T' ∧ S.DefEq T' T)
    (hRaDefEq : ∀ {t u : Term}, Ra t u → S.DefEq t u)
    (hRaShape : ∀ {t u : Term}, Ra t u → IsConstOrApp t)
    {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {t T t' : Term} (h : Inf E S U k1 Γ t T)
    (hst : RedAStar E S U k1 Ra Γ true t t') :
    ∃ T', Inf E S U k1 Γ t' T' ∧ S.DefEq T' T := by
  induction hst with
  | refl => exact ⟨T, h, RuleSet.DefEq.refl _⟩
  | tail _ hst' ih =>
    obtain ⟨T₁, h₁, hT₁⟩ := ih
    obtain ⟨T₂, h₂, hT₂⟩ := Inf.redA hE hK hS hL hRa hRaDefEq hRaShape hΓ h₁ hst'
    exact ⟨T₂, h₂, hT₂.trans hS hL hT₁⟩

/-- Many steps under a congruence. -/
theorem RedAStar.lift {Ra : Term → Term → Prop} {Γ₁ Γ₂ : Ctx} {m₁ m₂ : Bool}
    (F : Term → Term)
    (hF : ∀ {x y : Term}, RedA E S U k1 Ra Γ₁ m₁ x y → RedA E S U k1 Ra Γ₂ m₂ (F x) (F y))
    {x y : Term} (h : RedAStar E S U k1 Ra Γ₁ m₁ x y) : RedAStar E S U k1 Ra Γ₂ m₂ (F x) (F y) :=
  Relation.ReflTransGen.lift F (fun _ _ h ↦ hF h) _ _ h

/-- A step in any position is a step in a checking position: erasure at the top is by
`annChk`, and the body of an abstraction follows the position. -/
theorem RedA.to_chk {Ra : Term → Term → Prop} {Γ : Ctx} {m : Bool} {t t' : Term}
    (h : RedA E S U k1 Ra Γ m t t') : RedA E S U k1 Ra Γ false t t' := by
  induction h with
  | beta A b a => exact .beta A b a
  | betaAnn A b a V A' B hV hT => exact .betaAnn A b a V A' B hV hT
  | appAnn u V a A' B hu hsub hV hT => exact .appAnn u V a A' B hu hsub hV hT
  | fstAnn a b V A B hV hT => exact .fstAnn a b V A B hV hT
  | sndAnn a b V A B hV hT => exact .sndAnn a b V A B hV hT
  | jRefl a C d b a' => exact .jRefl a C d b a'
  | annChk u V => exact .annChk u V
  | annInf _ _ => exact .annChk _ _
  | rule hr => exact .rule hr
  | pi₁ h => exact .pi₁ h
  | pi₂ h => exact .pi₂ h
  | lam₁ h => exact .lam₁ h
  | lam₂ _ ih => exact .lam₂ ih
  | app₁ h => exact .app₁ h
  | app₂ h => exact .app₂ h
  | sigma₁ h => exact .sigma₁ h
  | sigma₂ h => exact .sigma₂ h
  | pair₁ h => exact .pair₁ h
  | pair₂ h => exact .pair₂ h
  | fst₁ h => exact .fst₁ h
  | snd₁ h => exact .snd₁ h
  | ident₁ h => exact .ident₁ h
  | ident₂ h => exact .ident₂ h
  | ident₃ h => exact .ident₃ h
  | refl₁ h => exact .refl₁ h
  | jelim₀ h => exact .jelim₀ h
  | jelim₁ h => exact .jelim₁ h
  | jelim₂ h => exact .jelim₂ h
  | jelim₃ h => exact .jelim₃ h
  | jelim₄ h => exact .jelim₄ h
  | ann₁ h => exact .ann₁ h
  | ann₂ h => exact .ann₂ h

theorem RedAStar.to_chk {Ra : Term → Term → Prop} {Γ : Ctx} {m : Bool} {t t' : Term}
    (h : RedAStar E S U k1 Ra Γ m t t') : RedAStar E S U k1 Ra Γ false t t' :=
  Relation.ReflTransGen.mono (fun (a b : Term) (h : RedA E S U k1 Ra Γ m a b) ↦ h.to_chk) _ _ h

/-- In a checking position, the annotations at the top of a term erase. -/
theorem RedAStar.annChk_stripAnn {Ra : Term → Term → Prop} {Γ : Ctx} :
    ∀ t : Term, RedAStar E S U k1 Ra Γ false t t.stripAnn
  | ann u V => Relation.ReflTransGen.head (.annChk u V) (annChk_stripAnn u)
  | bvar _ | sort _ | const _ _ | pi _ _ | lam _ _ | app _ _ | sigma _ _ | pair _ _ | fst _
  | snd _ | ident _ _ _ | Term.refl _ | jelim _ _ _ _ _ | recEmpty _ | recCons _ _ _ | rvalEmpty
  | rvalCons _ _ _ | proj _ _ => Relation.ReflTransGen.refl

theorem Term.stripAnn_eq_self : ∀ {t : Term}, (∀ a A, t ≠ ann a A) → t.stripAnn = t
  | ann a A, h => absurd rfl (h a A)
  | bvar _, _ | sort _, _ | const _ _, _ | pi _ _, _ | lam _ _, _ | app _ _, _ | sigma _ _, _
  | pair _ _, _ | fst _, _ | snd _, _ | ident _ _ _, _ | Term.refl _, _ | jelim _ _ _ _ _, _
  | recEmpty _, _ | recCons _ _ _, _ | rvalEmpty, _ | rvalCons _ _ _, _ | proj _ _, _ => rfl

theorem Term.stripAnn_eq_lam_of_erase : ∀ {t X y : Term}, t.erase = lam X y →
    ∃ A b, t.stripAnn = lam A b ∧ A.erase = X ∧ b.erase = y
  | .ann a _, X, y, h => stripAnn_eq_lam_of_erase (t := a) h
  | .lam A b, _, _, h => ⟨A, b, rfl, (Term.lam.inj h).1, (Term.lam.inj h).2⟩
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .pi _ _, _, _, h
  | .app _ _, _, _, h | .sigma _ _, _, _, h | .pair _ _, _, _, h | .fst _, _, _, h
  | .snd _, _, _, h | .ident _ _ _, _, _, h | .refl _, _, _, h | .jelim _ _ _ _ _, _, _, h
  | .recEmpty _, _, _, h | .recCons _ _ _, _, _, h | .rvalEmpty, _, _, h
  | .rvalCons _ _ _, _, _, h | .proj _ _, _, _, h =>
    by cases h

theorem Term.stripAnn_eq_pair_of_erase : ∀ {t x y : Term}, t.erase = pair x y →
    ∃ a b, t.stripAnn = pair a b ∧ a.erase = x ∧ b.erase = y
  | .ann a _, x, y, h => stripAnn_eq_pair_of_erase (t := a) h
  | .pair a b, _, _, h => ⟨a, b, rfl, (Term.pair.inj h).1, (Term.pair.inj h).2⟩
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .pi _ _, _, _, h
  | .lam _ _, _, _, h | .app _ _, _, _, h | .sigma _ _, _, _, h | .fst _, _, _, h
  | .snd _, _, _, h | .ident _ _ _, _, _, h | .refl _, _, _, h | .jelim _ _ _ _ _, _, _, h
  | .recEmpty _, _, _, h | .recCons _ _ _, _, _, h | .rvalEmpty, _, _, h
  | .rvalCons _ _ _, _, _, h | .proj _ _, _, _, h =>
    by cases h

theorem Term.stripAnn_eq_refl_of_erase : ∀ {t x : Term}, t.erase = refl x →
    ∃ a, t.stripAnn = refl a ∧ a.erase = x
  | .ann a _, x, h => stripAnn_eq_refl_of_erase (t := a) h
  | .refl a, _, h => ⟨a, rfl, Term.refl.inj h⟩
  | .bvar _, _, h | .sort _, _, h | .const _ _, _, h | .pi _ _, _, h | .lam _ _, _, h
  | .app _ _, _, h | .sigma _ _, _, h | .pair _ _, _, h | .fst _, _, h | .snd _, _, h
  | .ident _ _ _, _, h | .jelim _ _ _ _ _, _, h | .recEmpty _, _, h | .recCons _ _ _, _, h
  | .rvalEmpty, _, h | .rvalCons _ _ _, _, h | .proj _ _, _, h => by cases h

/-- A term checked against a type that is neither a singleton nor a join infers a type below the
expected one, or is an abstraction, a pair, or a reflexivity proof. -/
theorem Chk.inf_or_not_ann {Γ : Ctx} {u V : Term} (h : Chk E S U k1 Γ u V)
    (hVs : ∀ {s : Name} {l : Level} {T b : Term}, E.KGSing S s → ¬ S.DefEq V (mkSing s l T b))
    (hVj : ∀ {j : Name} {l : Level} {T₁ T₂ : Term}, E.KGJoin S j →
      ¬ S.DefEq V (mkJoin j l T₁ T₂)) :
    (∃ T₀, Inf E S U k1 Γ u T₀ ∧ SubK E S U k1 Γ T₀ V) ∨ (∀ a A, u ≠ ann a A) := by
  cases h with
  | chkSub _ _ _ hinf hsub => exact Or.inl ⟨_, hinf, hsub⟩
  | chkLam => exact Or.inr nofun
  | chkPair => exact Or.inr nofun
  | chkRefl => exact Or.inr nofun
  | chkSing _ _ _ _ hC hs _ _ _ => exact (hVs hs hC).elim
  | chkJoin _ _ _ _ hC hj _ _ _ _ _ => exact (hVj hj hC).elim

/-- A term that is not an annotation and whose erasure is a spine headed by a constant is a
constant or an application. -/
theorem Term.isConstOrApp_of_erase_mkApp {t : Term} {c : Name} {ls : List Level}
    {bs : List Term} (hne : ∀ a A, t ≠ ann a A) (he : t.erase = mkApp (Term.const c ls) bs) :
    IsConstOrApp t := by
  have := mkApp_const_isConstOrApp c ls bs
  rw [← he] at this
  cases t with
  | ann a A => exact absurd rfl (hne a A)
  | const _ _ => trivial
  | app _ _ => trivial
  | bvar _ | sort _ | pi _ _ | lam _ _ | sigma _ _ | pair _ _ | fst _ | snd _ | ident _ _ _
  | refl _ | jelim _ _ _ _ _ | recEmpty _ | recCons _ _ _ | rvalEmpty | rvalCons _ _ _
  | proj _ _ => simp [Term.erase, IsConstOrApp] at this

theorem Term.stripAnn_not_ann : ∀ (t a A : Term), t.stripAnn ≠ ann a A
  | ann b _, a, A => stripAnn_not_ann b a A
  | bvar _, _, _ | sort _, _, _ | const _ _, _, _ | pi _ _, _, _ | lam _ _, _, _ | app _ _, _, _
  | sigma _ _, _, _ | pair _ _, _, _ | fst _, _, _ | snd _, _, _ | ident _ _ _, _, _
  | Term.refl _, _, _ | jelim _ _ _ _ _, _, _ | recEmpty _, _, _ | recCons _ _ _, _, _
  | rvalEmpty, _, _ | rvalCons _ _ _, _, _ | proj _ _, _, _ => nofun

/-- A checked constant or application infers a type. -/
theorem Chk.inf_of_isConstOrApp {Γ : Ctx} {u V : Term} (h : Chk E S U k1 Γ u V)
    (hu : IsConstOrApp u) : ∃ T₀, Inf E S U k1 Γ u T₀ :=
  h.inf_of_not_intro (by rintro _ _ rfl; simp [IsConstOrApp] at hu)
    (by rintro _ _ rfl; simp [IsConstOrApp] at hu) (by rintro _ rfl; simp [IsConstOrApp] at hu)

/-- Under the annotations at the top of a checked term, a constant or an application infers. -/
theorem Chk.stripAnn_inf {Γ : Ctx} : ∀ {u V : Term}, Chk E S U k1 Γ u V →
    IsConstOrApp u.stripAnn → ∃ T₀, Inf E S U k1 Γ u.stripAnn T₀
  | ann w V', V, h, hw => by
    rw [stripAnn_ann] at hw ⊢
    obtain ⟨D, hinf⟩ := h.inf_of_not_intro nofun nofun nofun
    obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv hinf
    exact Chk.stripAnn_inf hchk hw
  | bvar _, _, h, hw | sort _, _, h, hw | const _ _, _, h, hw | pi _ _, _, h, hw
  | lam _ _, _, h, hw | app _ _, _, h, hw | sigma _ _, _, h, hw | pair _ _, _, h, hw
  | fst _, _, h, hw | snd _, _, h, hw | ident _ _ _, _, h, hw | Term.refl _, _, h, hw
  | jelim _ _ _ _ _, _, h, hw | recEmpty _, _, h, hw | recCons _ _ _, _, h, hw
  | rvalEmpty, _, h, hw | rvalCons _ _ _, _, h, hw | proj _ _, _, h, hw =>
    h.inf_of_isConstOrApp hw

/-- Steps of the term under the annotations at the top of a term, in every position, lift to
steps of the term in an inferring position. -/
theorem RedAStar.stripAnn_lift {Ra : Term → Term → Prop} {Γ : Ctx} :
    ∀ {t s : Term}, (∀ m, RedAStar E S U k1 Ra Γ m t.stripAnn s) →
    ∃ t', RedAStar E S U k1 Ra Γ true t t' ∧ t'.erase = s.erase
  | ann u V, s, h => by
    obtain ⟨u', hu', hue⟩ := RedAStar.stripAnn_lift (t := u) h
    exact ⟨ann u' V, RedAStar.lift (fun x ↦ ann x V) (fun h ↦ .ann₁ h) hu'.to_chk,
      by rw [erase_ann, hue]⟩
  | bvar _, s, h | sort _, s, h | const _ _, s, h | pi _ _, s, h | lam _ _, s, h
  | app _ _, s, h | sigma _ _, s, h | pair _ _, s, h | fst _, s, h | snd _, s, h
  | ident _ _ _, s, h | Term.refl _, s, h | jelim _ _ _ _ _, s, h | recEmpty _, s, h
  | recCons _ _ _, s, h | rvalEmpty, s, h | rvalCons _ _ _, s, h | proj _ _, s, h =>
    ⟨s, h true, rfl⟩

/-- The `β`-step at an application whose head is an abstraction under annotations lifts: the
annotations are pushed out of the application down to the last, which `β` with an annotated
head consumes. -/
theorem Inf.lift_beta (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Ra : Term → Term → Prop} {Γ : Ctx} {A₁ b₁ f : Term} (hstrip : f.stripAnn = lam A₁ b₁) :
    ∀ {a T : Term}, Inf E S U k1 Γ (app f a) T →
      ∃ t', RedAStar E S U k1 Ra Γ true (app f a) t' ∧ t'.erase = b₁.erase.inst a.erase := by
  induction f with
  | lam A b =>
    intro a T _
    obtain ⟨rfl, rfl⟩ := Term.lam.inj hstrip
    exact ⟨_, .single (.beta _ _ a), by simp [Term.erase, erase_inst]⟩
  | ann u V ihu _ =>
    intro a T h
    rw [stripAnn_ann] at hstrip
    obtain ⟨C, A, B, ℓ, hf, hCpi, hpi, ha, rfl⟩ := Inf.app_inv h
    obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv hf
    by_cases hlam : ∃ A b, u = lam A b
    · obtain ⟨A₀, b₀, rfl⟩ := hlam
      obtain ⟨rfl, rfl⟩ := Term.lam.inj hstrip
      exact ⟨_, .single (.betaAnn _ _ a _ A B hCpi hpi), by simp [Term.erase, erase_inst]⟩
    · obtain ⟨u', V', rfl⟩ : ∃ u' V', u = ann u' V' := by
        cases u with
        | ann u' V' => exact ⟨u', V', rfl⟩
        | lam A b => exact absurd ⟨A, b, rfl⟩ hlam
        | _ => simp [Term.stripAnn] at hstrip
      cases hchk with
      | chkSub _ _ _ hu hsub =>
        obtain ⟨T₁, happ⟩ :=
          (Chk.app_push hE hS hL hu hsub hCpi hpi ha).inf_of_isConstOrApp trivial
        obtain ⟨t'', ht'', hte⟩ := ihu hstrip happ
        exact ⟨ann t'' (B.inst (ann a A)),
          Relation.ReflTransGen.head (.appAnn _ _ a A B hu hsub hCpi hpi)
            (RedAStar.lift (fun x ↦ ann x (B.inst (ann a A))) (fun h ↦ .ann₁ h.to_chk) ht''),
          by rw [erase_ann, hte, erase_ann]⟩
      | chkSing _ _ _ _ hC hs _ _ _ =>
        exact absurd (hC.symm.trans hS hL hCpi)
          (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
      | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
        exact absurd (hC.symm.trans hS hL hCpi)
          (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | _ => intro a T _; simp [Term.stripAnn] at hstrip

/-- In an inferring position, the annotations at the top of a term whose type is joinable with a
`Σ`-type erase down to the last, which stays when the term under it only checks: subsumption
at a `Σ`-type is joinability. -/
theorem Inf.peel_sigma (hS : S.Stable) (hL : S.LevelCompat) {Ra : Term → Term → Prop}
    {Γ : Ctx} : ∀ {t T A B : Term}, Inf E S U k1 Γ t T → S.DefEq T (sigma A B) →
    ∃ t', RedAStar E S U k1 Ra Γ true t t' ∧
      ((t' = t.stripAnn ∧ ∃ T', Inf E S U k1 Γ t' T') ∨
       (∃ V, t' = ann t.stripAnn V ∧ Chk E S U k1 Γ t.stripAnn V ∧ S.DefEq V T))
  | ann u V, T, A, B, h, hT => by
    obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv h
    have hVs : ∀ {s₀ : Name} {l₀ : Level} {X b : Term}, E.KGSing S s₀ →
        ¬ S.DefEq T (mkSing s₀ l₀ X b) := fun hs h' ↦
      RuleSet.DefEq.mkSing_ne_former (T := Term.sigma A B) (hd := .sigma) hs.arity rfl nofun nofun
        (h'.symm.trans hS hL hT)
    have hVj : ∀ {j₀ : Name} {l₀ : Level} {X Y : Term}, E.KGJoin S j₀ →
        ¬ S.DefEq T (mkJoin j₀ l₀ X Y) := fun hj h' ↦
      RuleSet.DefEq.mkJoin_ne_former (T := Term.sigma A B) (hd := .sigma) hj.arity rfl nofun nofun
        (h'.symm.trans hS hL hT)
    rcases hchk.inf_or_not_ann hVs hVj with ⟨T₀, hinf, hsub⟩ | hne
    · have hconv : S.DefEq T₀ T :=
        hsub.rigid_right hS hL (hd := .sigma) rfl nofun nofun nofun nofun hT
      obtain ⟨t', hst, hcase⟩ := Inf.peel_sigma hS hL (Ra := Ra) hinf (hconv.trans hS hL hT)
      refine ⟨t', Relation.ReflTransGen.head (.annInf hinf hconv) hst, ?_⟩
      rw [stripAnn_ann]
      rcases hcase with ⟨rfl, T', hT'⟩ | ⟨V', rfl, hc, hVV⟩
      · exact Or.inl ⟨rfl, T', hT'⟩
      · exact Or.inr ⟨V', rfl, hc, hVV.trans hS hL hconv⟩
    · rw [stripAnn_ann, stripAnn_eq_self hne]
      exact ⟨_, Relation.ReflTransGen.refl, Or.inr ⟨_, rfl, hchk, RuleSet.DefEq.refl _⟩⟩
  | bvar _, _, _, _, h, _ | sort _, _, _, _, h, _ | const _ _, _, _, _, h, _
  | pi _ _, _, _, _, h, _ | lam _ _, _, _, _, h, _ | app _ _, _, _, _, h, _
  | sigma _ _, _, _, _, h, _ | pair _ _, _, _, _, h, _ | fst _, _, _, _, h, _
  | snd _, _, _, _, h, _ | ident _ _ _, _, _, _, h, _ | Term.refl _, _, _, _, h, _
  | jelim _ _ _ _ _, _, _, _, h, _ => ⟨_, Relation.ReflTransGen.refl, Or.inl ⟨rfl, _, h⟩⟩

/-- A pair checked against a type joinable with a `Σ`-type checks against a `Σ`-type that is a
reduct of it. -/
theorem Chk.pair_sigma_reduct (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {a b V A₀ B₀ : Term}
    (h : Chk E S U k1 Γ (pair a b) V) (hV : S.DefEq V (Term.sigma A₀ B₀)) :
    ∃ A B ℓ, S.DefEq V (Term.sigma A B) ∧ Inf E S U k1 Γ (Term.sigma A B) (Term.sort ℓ) := by
  cases h with
  | chkPair _ _ _ hCs hsig _ _ => exact ⟨_, _, _, hCs, hsig⟩
  | chkSub _ _ _ hinf _ => cases hinf
  | chkSing _ _ _ _ hC hs _ _ _ =>
    exact absurd (hC.symm.trans hS hL hV) (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
    exact absurd (hC.symm.trans hS hL hV) (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)

/-- A rule redex is a constant or an application. -/
theorem RuleSet.R.not_shape {Sₑ : RuleSet} {t s : Term} (hr : Sₑ.R t s)
    (ht : ¬ IsConstOrApp t) : False := by
  obtain ⟨c, ls, args, heq, -⟩ := Sₑ.shape hr
  exact mkApp_const_ne ht heq.symm

/-- The statement of the lifting of erased steps, by judgment shape: a step of the erasure
by the rules `Sₑ` lifts to annotated steps from the term, in its position, to a term of the
step's erasure. -/
def KJudgment.LiftMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool)
    (Ra : Term → Term → Prop) (Sₑ : RuleSet) : KJudgment → Prop
  | .inf Γ t _ => KWfCtx E S U k1 Γ → ∀ s, Sₑ.Red t.erase s →
      ∃ t', RedAStar E S U k1 Ra Γ true t t' ∧ t'.erase = s.erase
  | .chk Γ t _ => KWfCtx E S U k1 Γ → ∀ s, Sₑ.Red t.erase s →
      ∃ t', RedAStar E S U k1 Ra Γ false t t' ∧ t'.erase = s.erase
  | .sub _ _ _ => True

/-- `lem:mltt-k0-annotated` (4), the forward direction: a step of the erasure of a typable
term lifts to annotated steps, for an environment whose `δ`-rules lift and whose `ι`-rules
lift on typable redexes. The abstraction at the head of a `β`-redex is reached by pushing the
annotations out of the application (`Inf.lift_beta`), the pair under a projection through its
annotations (`Inf.peel_sigma`); the major premise of `J` checks, so its annotations erase
outright. -/
theorem Bidir.liftMotive (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Ra : Term → Term → Prop} {Sₑ : RuleSet}
    (hδ : ∀ {c : Name} {ls : List Level} {s : Term}, Sₑ.R (Term.const c ls) s →
      ∃ u, Ra (Term.const c ls) u ∧ u.erase = s.erase)
    (hι : ∀ {Γ : Ctx} {f a T s : Term}, KWfCtx E S U k1 Γ →
      Inf E S U k1 Γ (app f a) T → Sₑ.R (app f.erase a.erase) s →
      ∃ t', RedAStar E S U k1 Ra Γ true (app f a) t' ∧ t'.erase = s.erase)
    {j : KJudgment} (h : Bidir E S U k1 j) : j.LiftMotive E S U k1 Ra Sₑ := by
  induction h with
  | var hi =>
    rename_i Γ i A
    intro hΓ s hred
    change Sₑ.Red (bvar i) s at hred
    cases hred with
    | rule hr => exact (hr.not_shape fun h ↦ h).elim
  | sort hℓ =>
    rename_i Γ ℓ
    intro hΓ s hred
    change Sₑ.Red (Term.sort ℓ) s at hred
    cases hred with
    | rule hr => exact (hr.not_shape fun h ↦ h).elim
  | const hc hlen hls =>
    rename_i Γ c ls n A
    intro hΓ s hred
    change Sₑ.Red (Term.const c ls) s at hred
    cases hred with
    | rule hr =>
      obtain ⟨u, hu, hue⟩ := hδ hr
      exact ⟨u, Relation.ReflTransGen.single (.rule hu), hue⟩
  | piF hA hC₁ hℓ₁ hB hC₂ hℓ₂ ihA ihB =>
    rename_i Γ A B C₁ C₂ ℓ₁ ℓ₂
    intro hΓ s hred
    have hΓA : KWfCtx E S U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC₁, hℓ₁⟩
    simp only [Term.erase] at hred
    cases hred with
    | rule hr => exact (hr.not_shape fun h ↦ h).elim
    | pi₁ h =>
      obtain ⟨A', hA', hAe⟩ := ihA hΓ _ h
      exact ⟨pi A' B, RedAStar.lift (fun x ↦ pi x B) (fun h ↦ .pi₁ h) hA',
        by simp [Term.erase, hAe, erase_erase]⟩
    | pi₂ h =>
      obtain ⟨B', hB', hBe⟩ := ihB hΓA _ h
      exact ⟨pi A B', RedAStar.lift (fun x ↦ pi A x) (fun h ↦ .pi₂ h) hB',
        by simp [Term.erase, hBe, erase_erase]⟩
  | infLam hA hC hℓ hb ihA ihb =>
    rename_i Γ A b B C ℓ
    intro hΓ s hred
    have hΓA : KWfCtx E S U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC, hℓ⟩
    simp only [Term.erase] at hred
    cases hred with
    | rule hr => exact (hr.not_shape fun h ↦ h).elim
    | lam₁ h =>
      obtain ⟨A', hA', hAe⟩ := ihA hΓ _ h
      exact ⟨lam A' b, RedAStar.lift (fun x ↦ lam x b) (fun h ↦ .lam₁ h) hA',
        by simp [Term.erase, hAe, erase_erase]⟩
    | lam₂ h =>
      obtain ⟨b', hb', hbe⟩ := ihb hΓA _ h
      exact ⟨lam A b', RedAStar.lift (fun x ↦ lam A x) (fun h ↦ .lam₂ h) hb',
        by simp [Term.erase, hbe, erase_erase]⟩
  | infApp hf hCpi hpi ha ihf ihpi iha =>
    rename_i Γ f a C A B ℓ
    intro hΓ s hred
    simp only [Term.erase] at hred
    generalize hfe : f.erase = fe at hred
    generalize hae : a.erase = ae at hred
    cases hred with
    | rule hr =>
      subst hfe hae
      exact hι hΓ (.infApp hf hCpi hpi ha) hr
    | beta A₀ b₀ _ =>
      subst hae
      obtain ⟨A₁, b₁, hstrip, -, hb₁e⟩ := stripAnn_eq_lam_of_erase hfe
      subst hb₁e
      obtain ⟨t', ht', hte⟩ :=
        Inf.lift_beta (Ra := Ra) hE hS hL hstrip (.infApp hf hCpi hpi ha)
      exact ⟨t', ht', by rw [hte, erase_inst, erase_erase, erase_erase]⟩
    | app₁ h =>
      subst hfe hae
      obtain ⟨f', hf', hfe'⟩ := ihf hΓ _ h
      exact ⟨app f' a, RedAStar.lift (fun x ↦ app x a) (fun h ↦ .app₁ h) hf',
        by simp [Term.erase, hfe', erase_erase]⟩
    | app₂ h =>
      subst hfe hae
      obtain ⟨a', ha', hae'⟩ := iha hΓ _ h
      exact ⟨app f a', RedAStar.lift (fun x ↦ app f x) (fun h ↦ .app₂ h) ha',
        by simp [Term.erase, hae', erase_erase]⟩
  | sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂ ihA ihB =>
    rename_i Γ A B C₁ C₂ ℓ₁ ℓ₂
    intro hΓ s hred
    have hΓA : KWfCtx E S U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC₁, hℓ₁⟩
    simp only [Term.erase] at hred
    cases hred with
    | rule hr => exact (hr.not_shape fun h ↦ h).elim
    | sigma₁ h =>
      obtain ⟨A', hA', hAe⟩ := ihA hΓ _ h
      exact ⟨sigma A' B, RedAStar.lift (fun x ↦ sigma x B) (fun h ↦ .sigma₁ h) hA',
        by simp [Term.erase, hAe, erase_erase]⟩
    | sigma₂ h =>
      obtain ⟨B', hB', hBe⟩ := ihB hΓA _ h
      exact ⟨sigma A B', RedAStar.lift (fun x ↦ sigma A x) (fun h ↦ .sigma₂ h) hB',
        by simp [Term.erase, hBe, erase_erase]⟩
  | infFst hp hCs hsig ihp ihsig =>
    rename_i Γ p C A B ℓ
    intro hΓ s hred
    simp only [Term.erase] at hred
    generalize hpe : p.erase = pe at hred
    cases hred with
    | rule hr => exact (hr.not_shape fun h ↦ h).elim
    | fstPair a₀ b₀ =>
      obtain ⟨a₁, b₁, hstrip, ha₁e, hb₁e⟩ := stripAnn_eq_pair_of_erase hpe
      subst ha₁e hb₁e
      obtain ⟨p', hp', hcase⟩ := Inf.peel_sigma hS hL (Ra := Ra) hp hCs
      rw [hstrip] at hcase
      rcases hcase with ⟨rfl, T', hinf⟩ | ⟨V, rfl, hchk, hVC⟩
      · cases hinf
      · obtain ⟨A', B', ℓ', hV, hsig'⟩ :=
          Chk.pair_sigma_reduct hS hL hchk (hVC.trans hS hL hCs)
        exact ⟨ann a₁ A',
          (RedAStar.lift (fun x ↦ fst x) (fun h ↦ .fst₁ h) hp').tail
            (.fstAnn a₁ b₁ V A' B' hV hsig'),
          by simp [Term.erase, erase_erase]⟩
    | fst₁ h =>
      subst hpe
      obtain ⟨p', hp', hpe'⟩ := ihp hΓ _ h
      exact ⟨fst p', RedAStar.lift (fun x ↦ fst x) (fun h ↦ .fst₁ h) hp',
        by simp [Term.erase, hpe']⟩
  | infSnd hp hCs hsig ihp ihsig =>
    rename_i Γ p C A B ℓ
    intro hΓ s hred
    simp only [Term.erase] at hred
    generalize hpe : p.erase = pe at hred
    cases hred with
    | rule hr => exact (hr.not_shape fun h ↦ h).elim
    | sndPair a₀ b₀ =>
      obtain ⟨a₁, b₁, hstrip, ha₁e, hb₁e⟩ := stripAnn_eq_pair_of_erase hpe
      subst ha₁e hb₁e
      obtain ⟨p', hp', hcase⟩ := Inf.peel_sigma hS hL (Ra := Ra) hp hCs
      rw [hstrip] at hcase
      rcases hcase with ⟨rfl, T', hinf⟩ | ⟨V, rfl, hchk, hVC⟩
      · cases hinf
      · obtain ⟨A', B', ℓ', hV, hsig'⟩ :=
          Chk.pair_sigma_reduct hS hL hchk (hVC.trans hS hL hCs)
        exact ⟨ann b₁ (B'.inst (ann a₁ A')),
          (RedAStar.lift (fun x ↦ snd x) (fun h ↦ .snd₁ h) hp').tail
            (.sndAnn a₁ b₁ V A' B' hV hsig'),
          by simp [Term.erase, erase_erase]⟩
    | snd₁ h =>
      subst hpe
      obtain ⟨p', hp', hpe'⟩ := ihp hΓ _ h
      exact ⟨snd p', RedAStar.lift (fun x ↦ snd x) (fun h ↦ .snd₁ h) hp',
        by simp [Term.erase, hpe']⟩
  | idF hA hC hℓ ha hb ihA iha ihb =>
    rename_i Γ A a b C ℓ
    intro hΓ s hred
    simp only [Term.erase] at hred
    cases hred with
    | rule hr => exact (hr.not_shape fun h ↦ h).elim
    | ident₁ h =>
      obtain ⟨A', hA', hAe⟩ := ihA hΓ _ h
      exact ⟨ident A' a b, RedAStar.lift (fun x ↦ ident x a b) (fun h ↦ .ident₁ h) hA',
        by simp [Term.erase, hAe, erase_erase]⟩
    | ident₂ h =>
      obtain ⟨a', ha', hae⟩ := iha hΓ _ h
      exact ⟨ident A a' b, RedAStar.lift (fun x ↦ ident A x b) (fun h ↦ .ident₂ h) ha',
        by simp [Term.erase, hae, erase_erase]⟩
    | ident₃ h =>
      obtain ⟨b', hb', hbe⟩ := ihb hΓ _ h
      exact ⟨ident A a b', RedAStar.lift (fun x ↦ ident A a x) (fun h ↦ .ident₃ h) hb',
        by simp [Term.erase, hbe, erase_erase]⟩
  | infJ hC hT hM ha hd hb hp ihC ihM iha ihd ihb ihp =>
    rename_i Γ a C d b p T A v ℓ
    intro hΓ s hred
    simp only [Term.erase] at hred
    generalize hpe : p.erase = pe at hred
    cases hred with
    | rule hr => exact (hr.not_shape fun h ↦ h).elim
    | jRefl _ _ _ _ a₀ =>
      obtain ⟨a₁, hstrip, -⟩ := stripAnn_eq_refl_of_erase hpe
      refine ⟨ann d (app (app C a) (refl a)), ?_, by simp [Term.erase, erase_erase]⟩
      refine (RedAStar.lift (fun x ↦ jelim a C d b x) (fun h ↦ .jelim₄ h)
        (RedAStar.annChk_stripAnn p)).trans ?_
      rw [hstrip]
      exact Relation.ReflTransGen.single (.jRefl a C d b a₁)
    | jelim₀ h =>
      subst hpe
      obtain ⟨a', ha', hae⟩ := iha hΓ _ h
      exact ⟨jelim a' C d b p, RedAStar.lift (fun x ↦ jelim x C d b p) (fun h ↦ .jelim₀ h) ha',
        by simp [Term.erase, hae, erase_erase]⟩
    | jelim₁ h =>
      subst hpe
      obtain ⟨C', hC', hCe⟩ := ihC hΓ _ h
      exact ⟨jelim a C' d b p, RedAStar.lift (fun x ↦ jelim a x d b p) (fun h ↦ .jelim₁ h) hC',
        by simp [Term.erase, hCe, erase_erase]⟩
    | jelim₂ h =>
      subst hpe
      obtain ⟨d', hd', hde⟩ := ihd hΓ _ h
      exact ⟨jelim a C d' b p, RedAStar.lift (fun x ↦ jelim a C x b p) (fun h ↦ .jelim₂ h) hd',
        by simp [Term.erase, hde, erase_erase]⟩
    | jelim₃ h =>
      subst hpe
      obtain ⟨b', hb', hbe⟩ := ihb hΓ _ h
      exact ⟨jelim a C d b' p, RedAStar.lift (fun x ↦ jelim a C d x p) (fun h ↦ .jelim₃ h) hb',
        by simp [Term.erase, hbe, erase_erase]⟩
    | jelim₄ h =>
      subst hpe
      obtain ⟨p', hp', hpe'⟩ := ihp hΓ _ h
      exact ⟨jelim a C d b p', RedAStar.lift (fun x ↦ jelim a C d b x) (fun h ↦ .jelim₄ h) hp',
        by simp [Term.erase, hpe', erase_erase]⟩
  | infAnn hA hC hℓ ha ihA iha =>
    rename_i Γ a A C ℓ
    intro hΓ s hred
    rw [erase_ann] at hred
    obtain ⟨a', ha', hae⟩ := iha hΓ _ hred
    exact ⟨ann a' A, RedAStar.lift (fun x ↦ ann x A) (fun h ↦ .ann₁ h) ha',
      by rw [erase_ann]; exact hae⟩
  | chkLam hCD hDℓ hℓ₀ hCpi hpi hA hC' hℓ' hAA' hb ihCD ihpi ihA ihb =>
    rename_i Γ A b C D A' B C' ℓ₀ ℓ ℓ'
    intro hΓ s hred
    have hΓA : KWfCtx E S U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC', hℓ'⟩
    simp only [Term.erase] at hred
    cases hred with
    | rule hr => exact (hr.not_shape fun h ↦ h).elim
    | lam₁ h =>
      obtain ⟨A₁, hA₁, hAe⟩ := ihA hΓ _ h
      exact ⟨lam A₁ b, RedAStar.lift (fun x ↦ lam x b) (fun h ↦ .lam₁ h) hA₁,
        by simp [Term.erase, hAe, erase_erase]⟩
    | lam₂ h =>
      obtain ⟨b', hb', hbe⟩ := ihb hΓA _ h
      exact ⟨lam A b', RedAStar.lift (fun x ↦ lam A x) (fun h ↦ .lam₂ h) hb',
        by simp [Term.erase, hbe, erase_erase]⟩
  | chkPair hCD hDℓ hℓ₀ hCs hsig ha hb ihCD ihsig iha ihb =>
    rename_i Γ a b C D A B ℓ₀ ℓ
    intro hΓ s hred
    simp only [Term.erase] at hred
    cases hred with
    | rule hr => exact (hr.not_shape fun h ↦ h).elim
    | pair₁ h =>
      obtain ⟨a', ha', hae⟩ := iha hΓ _ h
      exact ⟨pair a' b, RedAStar.lift (fun x ↦ pair x b) (fun h ↦ .pair₁ h) ha',
        by simp [Term.erase, hae, erase_erase]⟩
    | pair₂ h =>
      obtain ⟨b', hb', hbe⟩ := ihb hΓ _ h
      exact ⟨pair a b', RedAStar.lift (fun x ↦ pair a x) (fun h ↦ .pair₂ h) hb',
        by simp [Term.erase, hbe, erase_erase]⟩
  | chkRefl hCD hDℓ hℓ₀ hCid hid ha hxa hay ihCD ihid iha =>
    intro hΓ s hred
    simp only [Term.erase] at hred
    cases hred with
    | rule hr => exact (hr.not_shape fun h ↦ h).elim
    | refl₁ h =>
      obtain ⟨a', ha', hae⟩ := iha hΓ _ h
      exact ⟨refl a', RedAStar.lift (fun x ↦ refl x) (fun h ↦ .refl₁ h) ha',
        by simp [Term.erase, hae]⟩
  | chkSub hBD hDℓ hℓ₀ hinf hsub ihBD ihinf ihsub =>
    intro hΓ s hred
    obtain ⟨t', ht', hte⟩ := ihinf hΓ _ hred
    exact ⟨t', ht'.to_chk, hte⟩
  | chkSing _ _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | chkJoin _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | subConv _ => trivial
  | subCum _ _ _ _ _ => trivial
  | subPi => trivial
  | subClassEnt => trivial
  | subClassSub => trivial
  | subJoinI => trivial
  | subJoinL => trivial
  | subSing => trivial

/-- Lifting of an erased step in an inferring position (`lem:mltt-k0-annotated` (4)). -/
theorem Inf.lift (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Ra : Term → Term → Prop} {Sₑ : RuleSet}
    (hδ : ∀ {c : Name} {ls : List Level} {s : Term}, Sₑ.R (Term.const c ls) s →
      ∃ u, Ra (Term.const c ls) u ∧ u.erase = s.erase)
    (hι : ∀ {Γ : Ctx} {f a T s : Term}, KWfCtx E S U k1 Γ →
      Inf E S U k1 Γ (app f a) T → Sₑ.R (app f.erase a.erase) s →
      ∃ t', RedAStar E S U k1 Ra Γ true (app f a) t' ∧ t'.erase = s.erase)
    {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {t T s : Term} (h : Inf E S U k1 Γ t T)
    (hred : Sₑ.Red t.erase s) :
    ∃ t', RedAStar E S U k1 Ra Γ true t t' ∧ t'.erase = s.erase :=
  Bidir.liftMotive hE hS hL hδ hι h hΓ s hred

/-- Lifting of an erased step in a checking position (`lem:mltt-k0-annotated` (4)). -/
theorem Chk.lift (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Ra : Term → Term → Prop} {Sₑ : RuleSet}
    (hδ : ∀ {c : Name} {ls : List Level} {s : Term}, Sₑ.R (Term.const c ls) s →
      ∃ u, Ra (Term.const c ls) u ∧ u.erase = s.erase)
    (hι : ∀ {Γ : Ctx} {f a T s : Term}, KWfCtx E S U k1 Γ →
      Inf E S U k1 Γ (app f a) T → Sₑ.R (app f.erase a.erase) s →
      ∃ t', RedAStar E S U k1 Ra Γ true (app f a) t' ∧ t'.erase = s.erase)
    {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {t T s : Term} (h : Chk E S U k1 Γ t T)
    (hred : Sₑ.Red t.erase s) :
    ∃ t', RedAStar E S U k1 Ra Γ false t t' ∧ t'.erase = s.erase :=
  Bidir.liftMotive hE hS hL hδ hι h hΓ s hred

/-! ### The annotated rules of an environment -/

theorem Term.instRev_ann (a A : Term) : ∀ as : List Term,
    instRev (ann a A) as = ann (instRev a as) (instRev A as)
  | [] => rfl
  | e :: as => by simp only [instRev_cons]; exact instRev_ann _ _ as

theorem Term.mkApp_app_ne_const (c : Name) (ls : List Level) :
    ∀ (as : List Term) (f a : Term), mkApp (app f a) as ≠ const c ls
  | [], _, _, h => Term.noConfusion h
  | _ :: as, f, a, h => mkApp_app_ne_const c ls as (app f a) _ h

theorem Env.body?_of_find? {E : Env} {c : Name} {n : Nat} {A body : Term}
    (h : E.find? c = some (.defn c n A body true)) : E.body? c = some body := by
  simp [Env.body?, h, Decl.bodyOf?]

theorem Env.type?_of_find? {E : Env} {c : Name} {n : Nat} {A body : Term}
    (h : E.find? c = some (.defn c n A body true)) : E.type? c = some (n, A) := by
  simp [Env.type?, h, Decl.typeOf?]

/-- The annotated `δ`-rule (`lem:mltt-k0-annotated`): a transparent definition unfolds to its
body annotated by its declared type, at the levels of the constant. -/
def Env.DeltaRA (E : Env) (t u : Term) : Prop :=
  ∃ c ls n A body, E.find? c = some (.defn c n A body true) ∧ body.Closed ∧
    t = const c ls ∧ u = ann (body.instL ls) (A.instL ls)

/-- The annotated `ι`-rule of a declaration: Rule `ι` with the pattern context, at the levels
of the redex, instantiated by the annotated arguments (`Term.annotateArgs`), so that the
minor premise and the fields, forced ones by their index arguments, enter the reduct annotated
by their types. -/
def IndDecl.iotaRA (d : IndDecl) (t u : Term) : Prop :=
  ∃ (ls : List Level) (k₀ : Nat) (hk : k₀ < d.ctors.length) (ps : List Term) (C : Term)
    (ms is : List Term) (ls' : List Level) (ps' as : List Term),
    ls.length = d.recLevels ∧ ps.length = d.params.length ∧ ms.length = d.ctors.length ∧
    is.length = d.indices.length ∧ ps'.length = d.params.length ∧
    as.length = (d.ctors[k₀]'hk).args.length ∧
    t = mkApp (const d.recName ls)
      (IndDecl.redexArgs ps C ms is (mkApp (const (d.ctors[k₀]'hk).name ls') (ps' ++ as))) ∧
    u = ((d.template (d.ctors[k₀]'hk) k₀).instL ls).instRev
      (annotateArgs (Ctx.instL ls (d.patTele (d.ctors[k₀]'hk)))
        (ps ++ C :: ms ++ d.forceFields (d.ctors[k₀]'hk) is as))

/-- An annotated `ι`-step erases to an `ι`-step. -/
theorem IndDecl.iotaRA_iotaR {d : IndDecl} {t u : Term} (h : d.iotaRA t u) :
    ∃ u₀, d.iotaR t u₀ ∧ u₀.erase = u.erase := by
  obtain ⟨ls, k₀, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, hps', has, rfl, rfl⟩ := h
  refine ⟨_, ⟨ls, k₀, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, hps', has, rfl, rfl⟩,
    ?_⟩
  simp only [erase_instRev, map_erase_annotateArgs]

/-- The annotated `ι`-rules of an environment. -/
def Env.IotaRA (E : Env) (t u : Term) : Prop :=
  ∃ d : IndDecl, E.InForce d ∧ d.Closed ∧ d.NamesDistinct ∧ d.iotaRA t u

/-- The annotated rules of an environment, `δ` and `ι`. -/
def Env.RulesA (E : Env) (t u : Term) : Prop :=
  E.DeltaRA t u ∨ E.IotaRA t u

theorem Env.IotaRA.iotaR {E : Env} {t u : Term} (h : E.IotaRA t u) :
    ∃ u₀, E.IotaR t u₀ ∧ u₀.erase = u.erase := by
  obtain ⟨d, hin, hcl, hdist, hι⟩ := h
  obtain ⟨u₀, hι₀, he⟩ := IndDecl.iotaRA_iotaR hι
  exact ⟨u₀, ⟨d, hin, hcl, hdist, hι₀⟩, he⟩

/-- An annotated rule is a definitional equality of the environment. -/
theorem Env.RulesA.defEq {E : Env} {t u : Term} (h : E.RulesA t u) : E.rules.DefEq t u := by
  rcases h with ⟨c, ls, n, A, body, hf, hcl, rfl, rfl⟩ | h
  · exact (RuleSet.DefEq.of_red (.rule (Env.rules_delta (Env.body?_of_find? hf) hcl ls))).trans
      (Env.rules_stable E) (Env.rules_levelCompat E) (RuleSet.DefEq.of_red (.annE _ _)).symm
  · obtain ⟨u₀, hι₀, he⟩ := h.iotaR
    exact (RuleSet.DefEq.of_red (.rule (Or.inr hι₀))).trans (Env.rules_stable E)
      (Env.rules_levelCompat E) (RuleSet.DefEq.of_erase_eq he)

/-- A redex of an annotated rule is a constant or an application. -/
theorem Env.RulesA.shape {E : Env} {t u : Term} (h : E.RulesA t u) : IsConstOrApp t := by
  rcases h with ⟨c, ls, n, A, body, -, -, rfl, -⟩ | ⟨d, -, -, -, hι⟩
  · trivial
  · obtain ⟨ls, k₀, hk, ps, C, ms, is, ls', ps', as, -, -, -, -, -, -, rfl, -⟩ := hι
    exact mkApp_const_isConstOrApp _ _ _

/-- An annotated rule erases to a rule of the environment followed by erasures. -/
theorem Env.RulesA.erase_redStar {E : Env} {t u : Term} (h : E.RulesA t u) :
    E.rules.RedStar t.erase u.erase := by
  rcases h with ⟨c, ls, n, A, body, hf, hcl, rfl, rfl⟩ | ⟨d, hin, hcl, hdist, hι⟩
  · refine Relation.ReflTransGen.head
      (.rule (Env.rules_delta (Env.body?_of_find? hf) hcl ls)) ?_
    rw [erase_ann]
    exact RuleSet.RedStar.erase _
  · obtain ⟨ls, k₀, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, hps', has, rfl, rfl⟩ :=
      hι
    have hι' : d.iotaR (mkApp (const d.recName ls) (IndDecl.redexArgs ps C ms is
        (mkApp (const (d.ctors[k₀]'hk).name ls') (ps' ++ as)))).erase
        (((d.template (d.ctors[k₀]'hk) k₀).instL ls).instRev
          (ps.map erase ++ C.erase :: ms.map erase ++
            d.forceFields (d.ctors[k₀]'hk) (is.map erase) (as.map erase))) := by
      refine ⟨ls, k₀, hk, ps.map erase, C.erase, ms.map erase, is.map erase, ls', ps'.map erase,
        as.map erase, hls, by simp [hps], by simp [hms], by simp [his], by simp [hps'],
        by simp [has], ?_, rfl⟩
      simp [erase_mkApp, IndDecl.redexArgs, Term.erase, List.map_append]
    refine Relation.ReflTransGen.head (.rule (Or.inr ⟨d, hin, hcl, hdist, hι'⟩)) ?_
    have hcomp : erase ∘ erase = erase := funext erase_erase
    have heq : (((d.template (d.ctors[k₀]'hk) k₀).instL ls).instRev
        (annotateArgs (Ctx.instL ls (d.patTele (d.ctors[k₀]'hk)))
          (ps ++ C :: ms ++ d.forceFields (d.ctors[k₀]'hk) is as))).erase =
        (((d.template (d.ctors[k₀]'hk) k₀).instL ls).instRev
          (ps.map erase ++ C.erase :: ms.map erase ++
            d.forceFields (d.ctors[k₀]'hk) (is.map erase) (as.map erase))).erase := by
      simp only [erase_instRev, map_erase_annotateArgs, List.map_append, List.map_cons,
        List.map_map, hcomp, erase_erase, IndDecl.forceFields_map]
    rw [heq]
    exact RuleSet.RedStar.erase _

/-- An environment whose transparent definitions check their bodies against their declared
types in K₀ or K₁, in the empty context with the declaration's level parameters in scope. -/
def Env.KTypedBodies (E : Env) (S : RuleSet) (k1 : Bool) : Prop :=
  ∀ c n A body, E.find? c = some (.defn c n A body true) → Chk E S n k1 [] body A

/-- The annotated `δ`-rule preserves inference: the annotated body infers the declared type
(`lem:mltt-k0-annotated` (3), the `δ`-case). -/
theorem Env.DeltaRA.inf (hE : E.ClosedTypes) (hB : E.KTypedBodies S k1) {Γ : Ctx}
    {t u T : Term}
    (h : E.DeltaRA t u) (ht : Inf E S U k1 Γ t T) :
    ∃ T', Inf E S U k1 Γ u T' ∧ S.DefEq T' T := by
  obtain ⟨c, ls, n, A, body, hf, hcl, rfl, rfl⟩ := h
  obtain ⟨n', A', hc, -, hls, rfl⟩ := Inf.const_inv ht
  have hc' : E.type? c = some (n, A) := Env.type?_of_find? hf
  rw [hc'] at hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
  have h₁ := Bidir.instL hls (hB c n A body hf)
  dsimp only [KJudgment.instL] at h₁
  simp only [Ctx.instL_nil] at h₁
  have h₂ := Chk.weakenMany hE Γ h₁
  rw [List.append_nil, (hE _ _ _ hc').instL.liftN_eq (Nat.zero_le _),
    hcl.instL.liftN_eq (Nat.zero_le _)] at h₂
  exact ⟨_, Chk.inf_ann h₂, RuleSet.DefEq.refl _⟩

/-- The annotated `δ`-rule of an environment lifts the `δ`-rule of an environment it
annotates: the bodies have one erasure. -/
theorem Env.AnnotatedBy.deltaRA_lift {E' E : Env} (h : E'.AnnotatedBy E) {c : Name}
    {ls : List Level} {s : Term} (hr : E.rules.R (const c ls) s) :
    ∃ u, E'.RulesA (const c ls) u ∧ u.erase = s.erase := by
  rcases hr with ⟨c', ls', body, hb, -, heq, rfl⟩ | ⟨d, -, -, -, hι⟩
  · obtain ⟨rfl, rfl⟩ := Term.const.inj heq
    obtain ⟨body', hb', he⟩ := Option.map_erase_eq_some (h.ann.body?_erase c).symm hb
    obtain ⟨n, A', hf⟩ := Env.find?_of_body? hb'
    refine ⟨_, Or.inl ⟨c, ls, n, A', body', hf, h.wf.closedBodies c body' hb', rfl, rfl⟩, ?_⟩
    simp [erase_instL, he]
  · obtain ⟨ls₀, args, heq, hlen⟩ := d.iotaR_shape hι
    cases args with
    | nil => simp [IndDecl.recArity] at hlen
    | cons a as => exact absurd heq.symm (mkApp_app_ne_const _ _ _ _ _)

/-! ### The clauses for an environment -/

/-- The inductive declarations in force are well formed as the kernel checks them, beyond the
typing of their declared types (`Env.KTyped`): the levels of the family's, the recursor's, and
the constructors' types are among their parameters, and the indices of each recursive field
are as many as the family's (`def:mltt-admissible`). -/
def Env.KIndWf (E : Env) : Prop :=
  ∀ d : IndDecl, E.InForce d → d.Closed → d.NamesDistinct →
    d.familyType.LevelWF d.nlevels ∧ d.recType.LevelWF d.recLevels ∧
    (∀ c ∈ d.ctors, (d.ctorType c).LevelWF d.nlevels) ∧
    ∀ c ∈ d.ctors, ∀ (i : Nat) (hi : i < c.args.length) {Θ idx : List Term},
      c.args[i] = .recur Θ idx → idx.length = d.indices.length

/-- The annotated `ι`-rule preserves inference up to definitional equality
(`lem:mltt-k0-annotated` (3), the `ι`-case, `IndDecl.iotaRA_inf`). -/
theorem Env.IotaRA.inf {E : Env} (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1)
    (hI : E.KIndWf) {Γ : Ctx} (hΓ : KWfCtx E E.rules U k1 Γ) {t u T : Term}
    (h : E.IotaRA t u) (ht : Inf E E.rules U k1 Γ t T) :
    ∃ T', Inf E E.rules U k1 Γ u T' ∧ E.rules.DefEq T' T := by
  obtain ⟨d, hin, hcl, hdist, hι⟩ := h
  obtain ⟨ls, k, hk, ps, C, ms, is, ls', ps', as, -, hps, hms, his, hps', has, rfl, rfl⟩ := hι
  obtain ⟨hFlw, hRlw, hclw, hidx⟩ := hI d hin hcl hdist
  exact d.iotaRA_inf hE (Env.rules_stable E) (Env.rules_levelCompat E) hin hdist hcl
    (Env.arity_name hin hdist) (hK _ _ _ (Env.type?_rec_of_inForce hin hdist)) hRlw hFlw
    (fun c hc ↦ hK _ _ _ (Env.type?_ctor_of_inForce hin hdist hc)) hclw hidx hΓ hk hps hms his
    hps' has ht

/-- The annotated rules of an environment whose declarations are typed as the kernel checks
them preserve inference up to definitional equality. -/
theorem Env.RulesA.inf {E : Env} (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1)
    (hB : E.KTypedBodies E.rules k1) (hI : E.KIndWf) {Γ : Ctx}
    (hΓ : KWfCtx E E.rules U k1 Γ) {t u T : Term} (hr : E.RulesA t u)
    (ht : Inf E E.rules U k1 Γ t T) :
    ∃ T', Inf E E.rules U k1 Γ u T' ∧ E.rules.DefEq T' T :=
  Or.elim hr (fun hδ ↦ hδ.inf hE hB ht) (fun hι ↦ hι.inf hE hK hI hΓ ht)

/-- Clause (3) for the annotated rules of an environment whose declarations are typed as the
kernel checks them. -/
theorem Inf.redA_env {E : Env} (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1)
    (hB : E.KTypedBodies E.rules k1) (hI : E.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E E.rules U k1 Γ) {t T t' : Term}
    (h : Inf E E.rules U k1 Γ t T) (hst : RedA E E.rules U k1 E.RulesA Γ true t t') :
    ∃ T', Inf E E.rules U k1 Γ t' T' ∧ E.rules.DefEq T' T :=
  Inf.redA hE hK (Env.rules_stable E) (Env.rules_levelCompat E)
    (fun hΓ' hr ht ↦ hr.inf hE hK hB hI hΓ' ht) (fun hr ↦ Env.RulesA.defEq hr)
    (fun hr ↦ Env.RulesA.shape hr) hΓ h hst

theorem Chk.redA_env {E : Env} (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1)
    (hB : E.KTypedBodies E.rules k1) (hI : E.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E E.rules U k1 Γ) {t T t' : Term}
    (h : Chk E E.rules U k1 Γ t T) (hst : RedA E E.rules U k1 E.RulesA Γ false t t') :
    Chk E E.rules U k1 Γ t' T :=
  Chk.redA hE hK (Env.rules_stable E) (Env.rules_levelCompat E)
    (fun hΓ' hr ht ↦ hr.inf hE hK hB hI hΓ' ht) (fun hr ↦ Env.RulesA.defEq hr)
    (fun hr ↦ Env.RulesA.shape hr) hΓ h hst

theorem RedAStar.inf_env {E : Env} (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1)
    (hB : E.KTypedBodies E.rules k1) (hI : E.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E E.rules U k1 Γ) {t T t' : Term}
    (h : Inf E E.rules U k1 Γ t T) (hst : RedAStar E E.rules U k1 E.RulesA Γ true t t') :
    ∃ T', Inf E E.rules U k1 Γ t' T' ∧ E.rules.DefEq T' T :=
  RedAStar.inf hE hK (Env.rules_stable E) (Env.rules_levelCompat E)
    (fun hΓ' hr ht ↦ hr.inf hE hK hB hI hΓ' ht) (fun hr ↦ Env.RulesA.defEq hr)
    (fun hr ↦ Env.RulesA.shape hr) hΓ h hst

/-- Clause (4), the converse, for the annotated rules of an environment. -/
theorem RedA.erase_redStar_env {E : Env} {Γ : Ctx} {m : Bool} {t t' : Term}
    (h : RedA E E.rules U k1 E.RulesA Γ m t t') : E.rules.RedStar t.erase t'.erase :=
  h.erase_redStar fun hr ↦ hr.erase_redStar

/-- An annotated step is a definitional equality of the environment. -/
theorem RedA.defEq_env {E : Env} {Γ : Ctx} {m : Bool} {t t' : Term}
    (h : RedA E E.rules U k1 E.RulesA Γ m t t') : E.rules.DefEq t t' :=
  h.defEq (Env.rules_stable E) (Env.rules_levelCompat E) fun hr ↦ hr.defEq

/-- Many annotated steps erase to a reduction of the erasures. -/
theorem RedAStar.erase_redStar_env {E : Env} {Γ : Ctx} {m : Bool} {t t' : Term}
    (h : RedAStar E E.rules U k1 E.RulesA Γ m t t') : E.rules.RedStar t.erase t'.erase := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.trans hst.erase_redStar_env

/-- `lem:mltt-k0-annotated` (6): annotated reduction is confluent up to erasure. Two
annotated reducts of a term have erasures that are reducts of its erasure (clause (4), the
converse), so they have a common reduct (`Env.rules_confluent`). -/
theorem RedAStar.erase_joinable_env {E : Env} {Γ : Ctx} {m₁ m₂ : Bool}
    {t t₁ t₂ : Term} (h₁ : RedAStar E E.rules U k1 E.RulesA Γ m₁ t t₁)
    (h₂ : RedAStar E E.rules U k1 E.RulesA Γ m₂ t t₂) :
    ∃ v, E.rules.RedStar t₁.erase v ∧ E.rules.RedStar t₂.erase v :=
  Env.rules_confluent E h₁.erase_redStar_env h₂.erase_redStar_env

/-! ### Lifting the `ι`-steps -/

/-- The annotations on the head of an application whose head under them is a constant or an
application are pushed out: the application reduces to annotations over the application of the
bare head to the argument under annotations. -/
theorem Inf.push_all (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Ra : Term → Term → Prop} {Γ : Ctx} {f : Term} (hf : IsConstOrApp f.stripAnn) :
    ∀ {x T : Term}, Inf E S U k1 Γ (app f x) T →
    ∃ t x', RedAStar E S U k1 Ra Γ true (app f x) t ∧ t.stripAnn = app f.stripAnn x' ∧
      x'.stripAnn = x.stripAnn := by
  induction f with
  | ann w V ihw _ =>
    intro x T h
    rw [stripAnn_ann] at hf
    obtain ⟨C, A, B, ℓ, hfa, hCpi, hpi, hx, rfl⟩ := Inf.app_inv h
    obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv hfa
    cases hchk with
    | chkSing _ _ _ _ hC hs _ _ _ =>
      exact absurd (hC.symm.trans hS hL hCpi)
        (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
    | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
      exact absurd (hC.symm.trans hS hL hCpi)
        (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
    | chkSub _ _ _ hw hsub =>
      obtain ⟨T₁, happ⟩ :=
        (Chk.app_push hE hS hL hw hsub hCpi hpi hx).inf_of_isConstOrApp trivial
      obtain ⟨t₀, x₀, ht₀, ht₀s, hx₀s⟩ := ihw hf happ
      exact ⟨ann t₀ (B.inst (ann x A)), x₀,
        Relation.ReflTransGen.head (.appAnn _ _ x A B hw hsub hCpi hpi)
          (RedAStar.lift (fun y ↦ ann y (B.inst (ann x A))) (fun h ↦ .ann₁ h.to_chk) ht₀),
        by rw [stripAnn_ann, ht₀s, stripAnn_ann], by rw [hx₀s, stripAnn_ann]⟩
    | chkLam => simp [IsConstOrApp, Term.stripAnn] at hf
    | chkPair => simp [IsConstOrApp, Term.stripAnn] at hf
    | chkRefl => simp [IsConstOrApp, Term.stripAnn] at hf
  | bvar _ | sort _ | const _ _ | pi _ _ | lam _ _ | app _ _ | sigma _ _ | pair _ _ | fst _
  | snd _ | ident _ _ _ | refl _ | jelim _ _ _ _ _ | recEmpty _ | recCons _ _ _ | rvalEmpty
  | rvalCons _ _ _ | proj _ _ =>
    intro x T _
    exact ⟨_, x, Relation.ReflTransGen.refl, rfl, rfl⟩

/-- The annotations on the partial applications of a constant are pushed out of the spine: a
term in an inferring position whose erasure is a spine headed by a constant reduces to a term
whose annotations at the top are over a spine headed by the constant, of the same erasure. -/
theorem Inf.spine_peel (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {Ra : Term → Term → Prop}
    (hRa : ∀ {Γ : Ctx} {t u T : Term}, KWfCtx E S U k1 Γ → Ra t u →
      Inf E S U k1 Γ t T → ∃ T', Inf E S U k1 Γ u T' ∧ S.DefEq T' T)
    (hRaDefEq : ∀ {t u : Term}, Ra t u → S.DefEq t u)
    (hRaShape : ∀ {t u : Term}, Ra t u → IsConstOrApp t)
    {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {c : Name} {ls : List Level} :
    ∀ {u : Term} {bs : List Term} {T : Term}, Inf E S U k1 Γ u T →
    u.erase = mkApp (Term.const c ls) bs →
    ∃ u' bs', RedAStar E S U k1 Ra Γ true u u' ∧ u'.stripAnn = mkApp (Term.const c ls) bs' ∧
      bs'.map erase = bs
  | ann w V, bs, T, h, he => by
    obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv h
    rw [erase_ann] at he
    obtain ⟨T₀, hinf⟩ : ∃ T₀, Inf E S U k1 Γ w T₀ := by
      have hsh := mkApp_const_isConstOrApp c ls bs
      rw [← he] at hsh
      exact hchk.inf_of_not_intro (by rintro _ _ rfl; simp [Term.erase, IsConstOrApp] at hsh)
        (by rintro _ _ rfl; simp [Term.erase, IsConstOrApp] at hsh)
        (by rintro _ rfl; simp [Term.erase, IsConstOrApp] at hsh)
    obtain ⟨w', bs', hst, hstrip, hmap⟩ :=
      Inf.spine_peel hE hK hS hL hRa hRaDefEq hRaShape hΓ hinf he
    exact ⟨ann w' T, bs', RedAStar.lift (fun x ↦ ann x T) (fun h ↦ .ann₁ h) hst.to_chk,
      by rw [stripAnn_ann, hstrip], hmap⟩
  | app u₁ u₂, bs, T, h, he => by
    simp only [Term.erase] at he
    obtain ⟨bs₀, rfl, hf⟩ := mkApp_const_eq_app he.symm
    obtain ⟨C, A, B, ℓ, hf₁, hCpi, hpi, ha, rfl⟩ := Inf.app_inv h
    obtain ⟨u₁', bs₀', hst, hstrip, hmap⟩ :=
      Inf.spine_peel hE hK hS hL hRa hRaDefEq hRaShape hΓ hf₁ hf
    have hst₁ : RedAStar E S U k1 Ra Γ true (app u₁ u₂) (app u₁' u₂) :=
      RedAStar.lift (fun x ↦ app x u₂) (fun h ↦ .app₁ h) hst
    obtain ⟨T₁, hT₁, -⟩ := RedAStar.inf hE hK hS hL hRa hRaDefEq hRaShape hΓ h hst₁
    obtain ⟨t, x', hpush, htstrip, hx'⟩ := Inf.push_all hE hS hL (Ra := Ra)
      (by rw [hstrip]; exact mkApp_const_isConstOrApp _ _ _) hT₁
    refine ⟨t, bs₀' ++ [x'], hst₁.trans hpush, by rw [htstrip, hstrip, mkApp_concat], ?_⟩
    rw [List.map_append, hmap, List.map_singleton, ← erase_stripAnn x', hx', erase_stripAnn]
  | const c' ls', bs, T, h, he => by
    simp only [Term.erase] at he
    obtain ⟨rfl, rfl, rfl⟩ : c' = c ∧ ls' = ls ∧ bs = [] := by
      induction bs using List.reverseRecOn with
      | nil =>
        simp only [mkApp] at he
        obtain ⟨rfl, rfl⟩ := Term.const.inj he
        exact ⟨rfl, rfl, rfl⟩
      | append_singleton bs b _ => rw [mkApp_concat] at he; cases he
    exact ⟨_, [], Relation.ReflTransGen.refl, rfl, rfl⟩
  | bvar _, bs, _, _, he | sort _, bs, _, _, he | pi _ _, bs, _, _, he
  | lam _ _, bs, _, _, he | sigma _ _, bs, _, _, he | pair _ _, bs, _, _, he
  | fst _, bs, _, _, he | snd _, bs, _, _, he | ident _ _ _, bs, _, _, he
  | Term.refl _, bs, _, _, he | jelim _ _ _ _ _, bs, _, _, he => by
    have := mkApp_const_isConstOrApp c ls bs
    rw [← he] at this
    simp [Term.erase, IsConstOrApp] at this

/-- The `ι`-rule of an environment lifts to the annotated `ι`-rule of an environment annotating
it, on a typable redex: the annotations on the partial applications of the recursor are pushed
out of the spine (`Inf.spine_peel`) and then out of the application to the major premise
(`Inf.push_all`); under them, the annotations at the top of the major premise erase in its
checking position, those on the partial applications of the constructor are pushed out of its
spine and erase, and the redex of the annotated declaration rewrites to its template
instantiated by the annotated arguments, whose erasure is the reduct of the erasure. -/
theorem Env.AnnotatedBy.iotaRA_lift {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {f a T s : Term}
    (hfa : Inf E' E'.rules U k1 Γ (app f a) T)
    (hr : E.rules.R (app f.erase a.erase) s) :
    ∃ t', RedAStar E' E'.rules U k1 E'.RulesA Γ true (app f a) t' ∧ t'.erase = s.erase := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hRa : ∀ {Γ : Ctx} {t u T : Term}, KWfCtx E' E'.rules U k1 Γ → E'.RulesA t u →
      Inf E' E'.rules U k1 Γ t T → ∃ T', Inf E' E'.rules U k1 Γ u T' ∧
        E'.rules.DefEq T' T :=
    fun hΓ' hr ht ↦ hr.inf hE hK hB hI hΓ' ht
  have hRaDefEq : ∀ {t u : Term}, E'.RulesA t u → E'.rules.DefEq t u := fun hr ↦ hr.defEq
  have hRaShape : ∀ {t u : Term}, E'.RulesA t u → IsConstOrApp t := fun hr ↦ hr.shape
  rcases hr with ⟨c, ls, body, -, -, heq, -⟩ | ⟨d, hin, -, hdist, hι⟩
  · cases heq
  obtain ⟨ls, k, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, hps', has, heq, rfl⟩ := hι
  rw [IndDecl.redexArgs, mkApp_concat] at heq
  obtain ⟨hfe, hae⟩ := Term.app.inj heq
  -- the annotated declaration
  obtain ⟨d', hd, hin'⟩ := h₀.ann.inForce_corr' hW.freshNames hin
  have hdist' : d'.NamesDistinct := by
    unfold IndDecl.NamesDistinct; rw [hd.names_eq]; exact hdist
  have hcl' : d'.Closed := h₀.wf.closed_of_mem (List.mem_of_find?_eq_some hin'.1)
  have hk' : k < d'.ctors.length := hd.ctors_length ▸ hk
  have hc := hd.ctor_annotates k hk'
  obtain ⟨Cf, A, B, ℓ, hf, hCpi, hpi, ha, rfl⟩ := Inf.app_inv hfa
  -- the recursor spine, its annotations pushed out of the spine and of the application
  have hfe' : f.erase = mkApp (const d'.recName ls) (ps ++ C :: ms ++ is) := by
    rw [hd.recName]; exact hfe
  obtain ⟨f', bs, hfst, hf'strip, hbs⟩ :=
    Inf.spine_peel hE hK hS' hL' hRa hRaDefEq hRaShape hΓ hf hfe'
  have hfst' : RedAStar E' E'.rules U k1 E'.RulesA Γ true (app f a) (app f' a) :=
    RedAStar.lift (fun x ↦ app x a) (fun h ↦ .app₁ h) hfst
  obtain ⟨T₁, hT₁, -⟩ := RedAStar.inf hE hK hS' hL' hRa hRaDefEq hRaShape hΓ hfa hfst'
  obtain ⟨t₁, x', hpush, ht₁strip, hx'strip⟩ := Inf.push_all hE hS' hL'
    (Ra := E'.RulesA) (by rw [hf'strip]; exact mkApp_const_isConstOrApp _ _ _) hT₁
  -- the constructor spine, under the annotations of the major premise
  have hae' : a.stripAnn.erase = mkApp (const (d'.ctors[k]).name ls') (ps' ++ as) := by
    rw [erase_stripAnn, hc.name]; exact hae
  have haw : IsConstOrApp a.stripAnn := isConstOrApp_of_erase_mkApp (stripAnn_not_ann a) hae'
  obtain ⟨T₀, hT₀⟩ := Chk.stripAnn_inf ha haw
  obtain ⟨w', bs₂, hast, hw'strip, hbs₂⟩ :=
    Inf.spine_peel hE hK hS' hL' hRa hRaDefEq hRaShape hΓ hT₀ hae'
  -- the arguments, split by their erasures
  obtain ⟨l₁, is₁, rfl, hl₁, his₁⟩ := List.map_eq_append_iff.mp hbs
  obtain ⟨ps₁, l₂, rfl, hps₁, hl₂⟩ := List.map_eq_append_iff.mp hl₁
  obtain ⟨C₁, ms₁, rfl, hC₁, hms₁⟩ := List.map_eq_cons_iff.mp hl₂
  obtain ⟨ps₁', as₁, rfl, hps₁', has₁⟩ := List.map_eq_append_iff.mp hbs₂
  have hlen₁ : ps₁.length = d'.params.length := by
    rw [← List.length_map (f := erase), hps₁, hps, hd.params_length]
  have hlen₂ : ms₁.length = d'.ctors.length := by
    rw [← List.length_map (f := erase), hms₁, hms, hd.ctors_length]
  have hlen₃ : is₁.length = d'.indices.length := by
    rw [← List.length_map (f := erase), his₁, his, hd.indices_length]
  have hlen₄ : ps₁'.length = d'.params.length := by
    rw [← List.length_map (f := erase), hps₁', hps', hd.params_length]
  have hlen₅ : as₁.length = (d'.ctors[k]).args.length := by
    rw [← List.length_map (f := erase), has₁, has, hc.args_length]
  -- the annotated redex and its reduct
  have hιA : d'.iotaRA (mkApp (const d'.recName ls) (IndDecl.redexArgs ps₁ C₁ ms₁ is₁
      (mkApp (const (d'.ctors[k]).name ls') (ps₁' ++ as₁))))
      (((d'.template (d'.ctors[k]) k).instL ls).instRev
        (annotateArgs (Ctx.instL ls (d'.patTele (d'.ctors[k])))
          (ps₁ ++ C₁ :: ms₁ ++ d'.forceFields (d'.ctors[k]) is₁ as₁))) :=
    ⟨ls, k, hk', ps₁, C₁, ms₁, is₁, ls', ps₁', as₁, hd.recLevels_eq ▸ hls, hlen₁, hlen₂, hlen₃,
      hlen₄, hlen₅, rfl, rfl⟩
  -- the redex, under the annotations pushed out, in every position
  have hcore : ∀ m, RedAStar E' E'.rules U k1 E'.RulesA Γ m t₁.stripAnn
      (((d'.template (d'.ctors[k]) k).instL ls).instRev
        (annotateArgs (Ctx.instL ls (d'.patTele (d'.ctors[k])))
          (ps₁ ++ C₁ :: ms₁ ++ d'.forceFields (d'.ctors[k]) is₁ as₁))) := by
    intro m
    rw [ht₁strip, hf'strip]
    refine (RedAStar.lift (fun y ↦ app _ y) (fun h ↦ .app₂ h)
      (RedAStar.annChk_stripAnn x')).trans ?_
    rw [hx'strip]
    refine (RedAStar.lift (fun y ↦ app _ y) (fun h ↦ .app₂ h) hast.to_chk).trans ?_
    refine (RedAStar.lift (fun y ↦ app _ y) (fun h ↦ .app₂ h)
      (RedAStar.annChk_stripAnn w')).trans ?_
    rw [hw'strip, ← mkApp_concat, ← IndDecl.redexArgs]
    exact Relation.ReflTransGen.single (.rule (Or.inr ⟨d', hin', hcl', hdist', hιA⟩))
  obtain ⟨t', ht', hte⟩ := RedAStar.stripAnn_lift hcore
  refine ⟨t', (hfst'.trans hpush).trans ht', ?_⟩
  rw [hte]
  subst hps₁ hC₁ hms₁ has₁ his₁
  have hcomp : erase ∘ erase = erase := funext erase_erase
  simp only [erase_instRev, map_erase_annotateArgs, erase_instL, hd.template_erase hc,
    List.map_append, List.map_cons, List.map_map, hcomp, erase_erase, IndDecl.forceFields_map,
    hd.forceFields_eq hc]

/-- Clause (4), the forward direction, for an environment annotating a well-formed one: its
`δ`-steps lift by `Env.AnnotatedBy.deltaRA_lift` and its `ι`-steps by
`Env.AnnotatedBy.iotaRA_lift`. -/
theorem Inf.lift_env {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {t T s : Term}
    (h : Inf E' E'.rules U k1 Γ t T) (hred : E.rules.Red t.erase s) :
    ∃ t', RedAStar E' E'.rules U k1 E'.RulesA Γ true t t' ∧ t'.erase = s.erase :=
  Inf.lift h₀.wf.closedTypes (Env.rules_stable E') (Env.rules_levelCompat E')
    (fun hr ↦ h₀.deltaRA_lift hr) (fun hΓ' hfa hr ↦ h₀.iotaRA_lift hW hK hB hI hΓ' hfa hr)
    hΓ h hred

theorem Chk.lift_env {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {t T s : Term}
    (h : Chk E' E'.rules U k1 Γ t T) (hred : E.rules.Red t.erase s) :
    ∃ t', RedAStar E' E'.rules U k1 E'.RulesA Γ false t t' ∧ t'.erase = s.erase :=
  Chk.lift h₀.wf.closedTypes (Env.rules_stable E') (Env.rules_levelCompat E')
    (fun hr ↦ h₀.deltaRA_lift hr) (fun hΓ' hfa hr ↦ h₀.iotaRA_lift hW hK hB hI hΓ' hfa hr)
    hΓ h hred

end Eigenius
