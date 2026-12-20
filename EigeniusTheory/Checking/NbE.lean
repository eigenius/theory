module

public import EigeniusTheory.Checking.Subst
public import EigeniusTheory.Checking.EnvShape

/-!
# Normalization by evaluation

Chapter 6, Section 6.4 (`def:checking-values`, `def:checking-nbe`, `thm:checking-nbe`).

Values (`Val`) are universes, formers whose bodies are closures, pairs, identity types,
reflexivity proofs, variables, constants, and eliminations of values; a closure is a term with an
environment that assigns a value to every variable (`Nat → Val`), and variables are de Bruijn
indices, so that the readback goes under a binder by the variable `0` and the lifted environment
(`Val.lift`). A value stands for a term (`Val.quote`): a closure for its body under the
substitution of the terms its environment stands for.

Evaluation, elimination, and readback are one inductive relation (`NbE`) on the three judgment
forms (`NJ`), read as a recursive procedure whose computations are the finite derivations. The
`δ`-rule and the rules of `ι` are those of a rule set: a constant evaluates through its reduct when
a rule fires on it, and an elimination by an argument through the reduct of the application that
the value and the argument stand for, evaluated in the identity environment. In every other case
an elimination is a value (`NonRedex`).

Soundness (`NbE.sound`, `Nbe.redStar`): each computation goes from the term it stands for to the
term of its result by reduction. The values that evaluation produces in good environments are good
(`Val.Good`: no elimination in them is a redex and no constant has a rule of its own), and a good
value reads back as a normal term (`NbE.good`); over rules of the shape of weak-head reduction
(`WHShape`), a rule fires on the readback of an elimination only if it fires on the term the
elimination stands for, and on a lifted term only if on the term (`RuleSet.R_of_R_lift`). So
`nbe(t)` is a normal form of `t` (`Nbe.sound`, `thm:checking-nbe` (1)).

Termination (`NbE.total`, `Nbe.total`, (2)): the terms that the calls of a computation stand for
are reducts or components of its own, or its own for the elimination that an evaluation calls, so
a computation exists on every term accessible in the order "a reduct or a component", which every
strongly normalizing term is (`SN.acc_desc`). The relation is deterministic (`NbE.det`,
`Nbe.det`), and over a confluent rule set two terms are definitionally equal if and only if their
normal forms are equal up to equivalent levels (`Nbe.complete`, (3); `Nbe.decides`,
`Env.nbe_decides` for the rules of an environment).
-/

@[expose] public section

namespace Eigenius

open Term Relation

/-- The values of `def:checking-values`. A closure is a body with an environment that assigns a
value to every variable; variables are de Bruijn indices. -/
inductive Val where
  | sort (ℓ : Level)
  | pi (A : Val) (B : Term) (ρ : Nat → Val)
  | sigma (A : Val) (B : Term) (ρ : Nat → Val)
  | lam (A : Val) (b : Term) (ρ : Nat → Val)
  | pair (a b : Val)
  | ident (A a b : Val)
  | refl (a : Val)
  | var (i : Nat)
  | const (c : Name) (ls : List Level)
  | app (v w : Val)
  | fst (v : Val)
  | snd (v : Val)
  | jelim (a C d b v : Val)
  | recEmpty (w : Level)
  | recCons (l : Name) (A : Val) (R : Term) (ρ : Nat → Val)
  | rvalEmpty
  | rvalCons (l : Name) (a r : Val)
  | proj (v : Val) (l : Name)

/-- The eliminations of values: application to a value, the projections, `J`, and record
projection. -/
inductive Elim where
  | app (w : Val)
  | fst
  | snd
  | jelim (a C d b : Val)
  | proj (l : Name)

namespace Val

/-- The elimination of a value as a value, `v · ε`. -/
def elim : Val → Elim → Val
  | v, .app w => .app v w
  | v, .fst => .fst v
  | v, .snd => .snd v
  | v, .jelim a C d b => .jelim a C d b v
  | v, .proj l => .proj v l

/-- The environment `ρ` extended by `w` at the variable `0`. -/
def cons (w : Val) (ρ : Nat → Val) : Nat → Val
  | 0 => w
  | i + 1 => ρ i

/-- The value under one more binder: its variables are lifted, in the environments of its
closures as well. -/
def lift : Val → Val
  | sort ℓ => sort ℓ
  | pi A B ρ => pi A.lift B fun i ↦ (ρ i).lift
  | sigma A B ρ => sigma A.lift B fun i ↦ (ρ i).lift
  | lam A b ρ => lam A.lift b fun i ↦ (ρ i).lift
  | pair a b => pair a.lift b.lift
  | ident A a b => ident A.lift a.lift b.lift
  | refl a => refl a.lift
  | var i => var (i + 1)
  | const c ls => const c ls
  | app v w => app v.lift w.lift
  | fst v => fst v.lift
  | snd v => snd v.lift
  | jelim a C d b v => jelim a.lift C.lift d.lift b.lift v.lift
  | recEmpty w => recEmpty w
  | recCons l A R ρ => recCons l A.lift R fun i ↦ (ρ i).lift
  | rvalEmpty => rvalEmpty
  | rvalCons l a r => rvalCons l a.lift r.lift
  | proj v l => proj v.lift l

/-- The term a value stands for (`⟦v⟧` in the proof of `thm:checking-nbe`): a closure is its body
under the substitution of the terms of its environment. -/
def quote : Val → Term
  | sort ℓ => .sort ℓ
  | pi A B ρ => .pi A.quote (B.subst (up fun i ↦ (ρ i).quote))
  | sigma A B ρ => .sigma A.quote (B.subst (up fun i ↦ (ρ i).quote))
  | lam A b ρ => .lam A.quote (b.subst (up fun i ↦ (ρ i).quote))
  | pair a b => .pair a.quote b.quote
  | ident A a b => .ident A.quote a.quote b.quote
  | refl a => .refl a.quote
  | var i => .bvar i
  | const c ls => .const c ls
  | app v w => .app v.quote w.quote
  | fst v => .fst v.quote
  | snd v => .snd v.quote
  | jelim a C d b v => .jelim a.quote C.quote d.quote b.quote v.quote
  | recEmpty w => .recEmpty w
  | recCons l A R ρ => .recCons l A.quote (R.subst (up fun i ↦ (ρ i).quote))
  | rvalEmpty => .rvalEmpty
  | rvalCons l a r => .rvalCons l a.quote r.quote
  | proj v l => .proj v.quote l

/-- A constant applied to values. -/
def mkApp (h : Val) : List Val → Val
  | [] => h
  | w :: ws => mkApp (.app h w) ws

theorem quote_lift : ∀ v : Val, v.lift.quote = v.quote.lift
  | sort _ | const _ _ | recEmpty _ | rvalEmpty => rfl
  | var i => by simp [lift, quote, liftN, liftVar, Nat.add_comm]
  | pi A B ρ => by
    simp only [lift, quote, quote_lift A, fun i ↦ quote_lift (ρ i)]
    exact congrArg _ (liftN_subst_up _ B).symm
  | sigma A B ρ => by
    simp only [lift, quote, quote_lift A, fun i ↦ quote_lift (ρ i)]
    exact congrArg _ (liftN_subst_up _ B).symm
  | lam A b ρ => by
    simp only [lift, quote, quote_lift A, fun i ↦ quote_lift (ρ i)]
    exact congrArg _ (liftN_subst_up _ b).symm
  | pair a b => by simp only [lift, quote, quote_lift a, quote_lift b]; rfl
  | ident A a b => by simp only [lift, quote, quote_lift A, quote_lift a, quote_lift b]; rfl
  | refl a => by simp only [lift, quote, quote_lift a]; rfl
  | app v w => by simp only [lift, quote, quote_lift v, quote_lift w]; rfl
  | fst v => by simp only [lift, quote, quote_lift v]; rfl
  | snd v => by simp only [lift, quote, quote_lift v]; rfl
  | jelim a C d b v => by
    simp only [lift, quote, quote_lift a, quote_lift C, quote_lift d, quote_lift b,
      quote_lift v]; rfl
  | recCons _ A R ρ => by
    simp only [lift, quote, quote_lift A, fun i ↦ quote_lift (ρ i)]
    exact congrArg _ (liftN_subst_up _ R).symm
  | rvalCons _ a r => by simp only [lift, quote, quote_lift a, quote_lift r]; rfl
  | proj v _ => by simp only [lift, quote, quote_lift v]; rfl

theorem quote_mkApp (h : Val) : ∀ ws : List Val,
    (mkApp h ws).quote = Term.mkApp h.quote (ws.map quote)
  | [] => rfl
  | w :: ws => quote_mkApp (.app h w) ws

/-- The identity environment stands for the identity substitution. -/
theorem quote_var : (fun i ↦ (var i).quote) = bvar := rfl

/-- The environment of the readback under a binder stands for the substitution pushed under it. -/
theorem quote_cons_lift (ρ : Nat → Val) :
    (fun i ↦ (cons (var 0) (fun j ↦ (ρ j).lift) i).quote) = up fun i ↦ (ρ i).quote := by
  rw [← subst_scons_up]
  funext i
  cases i with
  | zero => rfl
  | succ i => exact quote_lift (ρ i)

theorem quote_cons (w : Val) (ρ : Nat → Val) :
    (fun i ↦ (cons w ρ i).quote) = scons w.quote fun i ↦ (ρ i).quote := by
  funext i; cases i <;> rfl

end Val

/-- The judgment forms of normalization by evaluation: evaluation of a term in an environment,
elimination of a value, and readback of a value. -/
inductive NJ where
  | ev (ρ : Nat → Val) (t : Term) (v : Val)
  | el (v : Val) (e : Elim) (v' : Val)
  | rb (v : Val) (s : Term)

/-- No equation of the elimination applies other than the last: the value is not an abstraction
applied to an argument, a pair projected, or `refl` eliminated by `J`, and no rule fires on the
application the value and the argument stand for. -/
def NonRedex (S : RuleSet) (v : Val) : Elim → Prop
  | .app w => (∀ A b ρ, v ≠ .lam A b ρ) ∧ ∀ u, ¬ S.R (.app v.quote w.quote) u
  | .fst => ∀ a b, v ≠ .pair a b
  | .snd => ∀ a b, v ≠ .pair a b
  | .jelim _ _ _ _ => ∀ a, v ≠ .refl a
  | .proj _ => ∀ k a r, v ≠ .rvalCons k a r

/-- Evaluation, elimination, and readback (`def:checking-nbe`), over the rules of `S`. -/
inductive NbE (S : RuleSet) : NJ → Prop
  | var {ρ : Nat → Val} {i : Nat} : NbE S (.ev ρ (bvar i) (ρ i))
  | sort {ρ : Nat → Val} {ℓ : Level} : NbE S (.ev ρ (sort ℓ) (.sort ℓ))
  /-- A constant with a rule (`δ`) evaluates through its reduct. -/
  | delta {ρ : Nat → Val} {c : Name} {ls : List Level} {u : Term} {v : Val} :
      S.R (const c ls) u → NbE S (.ev .var u v) → NbE S (.ev ρ (const c ls) v)
  | const {ρ : Nat → Val} {c : Name} {ls : List Level} :
      (∀ u, ¬ S.R (const c ls) u) → NbE S (.ev ρ (const c ls) (.const c ls))
  | pi {ρ : Nat → Val} {A B : Term} {vA : Val} :
      NbE S (.ev ρ A vA) → NbE S (.ev ρ (pi A B) (.pi vA B ρ))
  | sigma {ρ : Nat → Val} {A B : Term} {vA : Val} :
      NbE S (.ev ρ A vA) → NbE S (.ev ρ (sigma A B) (.sigma vA B ρ))
  | lam {ρ : Nat → Val} {A b : Term} {vA : Val} :
      NbE S (.ev ρ A vA) → NbE S (.ev ρ (lam A b) (.lam vA b ρ))
  | pair {ρ : Nat → Val} {a b : Term} {va vb : Val} :
      NbE S (.ev ρ a va) → NbE S (.ev ρ b vb) → NbE S (.ev ρ (pair a b) (.pair va vb))
  | ident {ρ : Nat → Val} {A a b : Term} {vA va vb : Val} :
      NbE S (.ev ρ A vA) → NbE S (.ev ρ a va) → NbE S (.ev ρ b vb) →
      NbE S (.ev ρ (ident A a b) (.ident vA va vb))
  | refl {ρ : Nat → Val} {a : Term} {va : Val} :
      NbE S (.ev ρ a va) → NbE S (.ev ρ (.refl a) (.refl va))
  | app {ρ : Nat → Val} {f a : Term} {vf va v : Val} :
      NbE S (.ev ρ f vf) → NbE S (.ev ρ a va) → NbE S (.el vf (.app va) v) →
      NbE S (.ev ρ (app f a) v)
  | fst {ρ : Nat → Val} {p : Term} {vp v : Val} :
      NbE S (.ev ρ p vp) → NbE S (.el vp .fst v) → NbE S (.ev ρ (fst p) v)
  | snd {ρ : Nat → Val} {p : Term} {vp v : Val} :
      NbE S (.ev ρ p vp) → NbE S (.el vp .snd v) → NbE S (.ev ρ (snd p) v)
  | jelim {ρ : Nat → Val} {a C d b p : Term} {va vC vd vb vp v : Val} :
      NbE S (.ev ρ a va) → NbE S (.ev ρ C vC) → NbE S (.ev ρ d vd) → NbE S (.ev ρ b vb) →
      NbE S (.ev ρ p vp) → NbE S (.el vp (.jelim va vC vd vb) v) →
      NbE S (.ev ρ (jelim a C d b p) v)
  /-- An annotation erases. -/
  | ann {ρ : Nat → Val} {a A : Term} {v : Val} :
      NbE S (.ev ρ a v) → NbE S (.ev ρ (ann a A) v)
  | recEmpty {ρ : Nat → Val} {w : Level} : NbE S (.ev ρ (recEmpty w) (.recEmpty w))
  | recCons {ρ : Nat → Val} {l : Name} {A R : Term} {vA : Val} :
      NbE S (.ev ρ A vA) → NbE S (.ev ρ (recCons l A R) (.recCons l vA R ρ))
  | rvalEmpty {ρ : Nat → Val} : NbE S (.ev ρ rvalEmpty .rvalEmpty)
  | rvalCons {ρ : Nat → Val} {l : Name} {a r : Term} {va vr : Val} :
      NbE S (.ev ρ a va) → NbE S (.ev ρ r vr) →
      NbE S (.ev ρ (rvalCons l a r) (.rvalCons l va vr))
  | proj {ρ : Nat → Val} {r : Term} {l : Name} {vr v : Val} :
      NbE S (.ev ρ r vr) → NbE S (.el vr (.proj l) v) → NbE S (.ev ρ (proj r l) v)
  | beta {A : Val} {b : Term} {ρ : Nat → Val} {w v : Val} :
      NbE S (.ev (Val.cons w ρ) b v) → NbE S (.el (.lam A b ρ) (.app w) v)
  | fstPair {a b : Val} : NbE S (.el (.pair a b) .fst a)
  | sndPair {a b : Val} : NbE S (.el (.pair a b) .snd b)
  | jRefl {a C d b a' : Val} : NbE S (.el (.refl a') (.jelim a C d b) d)
  | projHit {l : Name} {a r : Val} : NbE S (.el (.rvalCons l a r) (.proj l) a)
  | projMiss {k l : Name} {a r v : Val} :
      k ≠ l → NbE S (.el r (.proj l) v) → NbE S (.el (.rvalCons k a r) (.proj l) v)
  /-- A rule (`ι`) fires on the application: the value is its reduct, evaluated. -/
  | iota {v w : Val} {u : Term} {v' : Val} :
      S.R (.app v.quote w.quote) u → NbE S (.ev .var u v') → NbE S (.el v (.app w) v')
  | neutral {v : Val} {e : Elim} : NonRedex S v e → NbE S (.el v e (v.elim e))
  | rbSort {ℓ : Level} : NbE S (.rb (.sort ℓ) (sort ℓ))
  | rbPi {A : Val} {B : Term} {ρ : Nat → Val} {sA : Term} {vB : Val} {sB : Term} :
      NbE S (.rb A sA) → NbE S (.ev (Val.cons (.var 0) fun i ↦ (ρ i).lift) B vB) →
      NbE S (.rb vB sB) → NbE S (.rb (.pi A B ρ) (pi sA sB))
  | rbSigma {A : Val} {B : Term} {ρ : Nat → Val} {sA : Term} {vB : Val} {sB : Term} :
      NbE S (.rb A sA) → NbE S (.ev (Val.cons (.var 0) fun i ↦ (ρ i).lift) B vB) →
      NbE S (.rb vB sB) → NbE S (.rb (.sigma A B ρ) (sigma sA sB))
  | rbLam {A : Val} {b : Term} {ρ : Nat → Val} {sA : Term} {vb : Val} {sb : Term} :
      NbE S (.rb A sA) → NbE S (.ev (Val.cons (.var 0) fun i ↦ (ρ i).lift) b vb) →
      NbE S (.rb vb sb) → NbE S (.rb (.lam A b ρ) (lam sA sb))
  | rbPair {a b : Val} {sa sb : Term} :
      NbE S (.rb a sa) → NbE S (.rb b sb) → NbE S (.rb (.pair a b) (pair sa sb))
  | rbIdent {A a b : Val} {sA sa sb : Term} :
      NbE S (.rb A sA) → NbE S (.rb a sa) → NbE S (.rb b sb) →
      NbE S (.rb (.ident A a b) (ident sA sa sb))
  | rbRefl {a : Val} {sa : Term} : NbE S (.rb a sa) → NbE S (.rb (.refl a) (.refl sa))
  | rbVar {i : Nat} : NbE S (.rb (.var i) (bvar i))
  | rbConst {c : Name} {ls : List Level} : NbE S (.rb (.const c ls) (const c ls))
  | rbApp {v w : Val} {sv sw : Term} :
      NbE S (.rb v sv) → NbE S (.rb w sw) → NbE S (.rb (.app v w) (app sv sw))
  | rbFst {v : Val} {s : Term} : NbE S (.rb v s) → NbE S (.rb (.fst v) (fst s))
  | rbSnd {v : Val} {s : Term} : NbE S (.rb v s) → NbE S (.rb (.snd v) (snd s))
  | rbJelim {a C d b v : Val} {sa sC sd sb s : Term} :
      NbE S (.rb a sa) → NbE S (.rb C sC) → NbE S (.rb d sd) → NbE S (.rb b sb) →
      NbE S (.rb v s) → NbE S (.rb (.jelim a C d b v) (jelim sa sC sd sb s))
  | rbRecEmpty {w : Level} : NbE S (.rb (.recEmpty w) (recEmpty w))
  | rbRecCons {l : Name} {A : Val} {R : Term} {ρ : Nat → Val} {sA : Term} {vR : Val} {sR : Term} :
      NbE S (.rb A sA) → NbE S (.ev (Val.cons (.var 0) fun i ↦ (ρ i).lift) R vR) →
      NbE S (.rb vR sR) → NbE S (.rb (.recCons l A R ρ) (recCons l sA sR))
  | rbRvalEmpty : NbE S (.rb .rvalEmpty rvalEmpty)
  | rbRvalCons {l : Name} {a r : Val} {sa sr : Term} :
      NbE S (.rb a sa) → NbE S (.rb r sr) → NbE S (.rb (.rvalCons l a r) (rvalCons l sa sr))
  | rbProj {v : Val} {l : Name} {s : Term} :
      NbE S (.rb v s) → NbE S (.rb (.proj v l) (proj s l))

/-- `nbe(t) = s` (`def:checking-nbe`): `t` evaluates in the identity environment to a value that
reads back as `s`. -/
def Nbe (S : RuleSet) (t s : Term) : Prop :=
  ∃ v, NbE S (.ev .var t v) ∧ NbE S (.rb v s)

/-- The statement of soundness by judgment form: the term a computation stands for reduces to the
term of its result. -/
def NJ.Sound (S : RuleSet) : NJ → Prop
  | .ev ρ t v => S.RedStar (t.subst fun i ↦ (ρ i).quote) v.quote
  | .el v e v' => S.RedStar (v.elim e).quote v'.quote
  | .rb v s => S.RedStar v.quote s

variable {S : RuleSet}

theorem NbE.sound {j : NJ} (h : NbE S j) : j.Sound S := by
  induction h with
  | var | sort | const | neutral => exact .refl
  | delta hR _ ih =>
    simp only [NJ.Sound, Val.quote_var, subst_bvar] at ih ⊢
    exact ReflTransGen.head (.rule hR) ih
  | pi _ ih => exact RuleSet.RedStar.pi ih .refl
  | sigma _ ih => exact RuleSet.RedStar.sigma ih .refl
  | lam _ ih => exact RuleSet.RedStar.lam ih .refl
  | pair _ _ iha ihb => exact RuleSet.RedStar.pair iha ihb
  | ident _ _ _ ihA iha ihb => exact RuleSet.RedStar.ident ihA iha ihb
  | refl _ ih => exact RuleSet.RedStar.refl' ih
  | app _ _ _ ihf iha ih => exact (RuleSet.RedStar.app ihf iha).trans ih
  | fst _ _ ihp ih => exact (RuleSet.RedStar.fst ihp).trans ih
  | snd _ _ ihp ih => exact (RuleSet.RedStar.snd ihp).trans ih
  | jelim _ _ _ _ _ _ iha ihC ihd ihb ihp ih =>
    exact (RuleSet.RedStar.jelim iha ihC ihd ihb ihp).trans ih
  | ann _ ih => exact ReflTransGen.head (.annE _ _) ih
  | recEmpty => exact .refl
  | recCons _ ih => exact RuleSet.RedStar.recCons ih .refl
  | rvalEmpty => exact .refl
  | rvalCons _ _ iha ihr => exact RuleSet.RedStar.rvalCons iha ihr
  | proj _ _ ihr ih => exact (RuleSet.RedStar.proj ihr).trans ih
  | @beta A b ρ w v _ ih =>
    simp only [NJ.Sound, Val.quote_cons] at ih
    refine ReflTransGen.head (.beta _ _ _) ?_
    rwa [subst_up_inst]
  | fstPair => exact .single (.fstPair _ _)
  | sndPair => exact .single (.sndPair _ _)
  | jRefl => exact .single (.jRefl _ _ _ _ _)
  | projHit => exact .single (.projHit _ _ _)
  | projMiss hne _ ih => exact ReflTransGen.head (.projMiss hne _ _) ih
  | iota hR _ ih =>
    simp only [NJ.Sound, Val.quote_var, subst_bvar] at ih ⊢
    exact ReflTransGen.head (.rule hR) ih
  | rbSort | rbVar | rbConst | rbRecEmpty | rbRvalEmpty => exact .refl
  | @rbPi A B ρ sA vB sB _ _ _ ihA ihB ih =>
    simp only [NJ.Sound, Val.quote_cons_lift] at ihB
    exact RuleSet.RedStar.pi ihA (ihB.trans ih)
  | @rbSigma A B ρ sA vB sB _ _ _ ihA ihB ih =>
    simp only [NJ.Sound, Val.quote_cons_lift] at ihB
    exact RuleSet.RedStar.sigma ihA (ihB.trans ih)
  | @rbLam A b ρ sA vb sb _ _ _ ihA ihb ih =>
    simp only [NJ.Sound, Val.quote_cons_lift] at ihb
    exact RuleSet.RedStar.lam ihA (ihb.trans ih)
  | rbPair _ _ iha ihb => exact RuleSet.RedStar.pair iha ihb
  | rbIdent _ _ _ ihA iha ihb => exact RuleSet.RedStar.ident ihA iha ihb
  | rbRefl _ ih => exact RuleSet.RedStar.refl' ih
  | rbApp _ _ ihv ihw => exact RuleSet.RedStar.app ihv ihw
  | rbFst _ ih => exact RuleSet.RedStar.fst ih
  | rbSnd _ ih => exact RuleSet.RedStar.snd ih
  | rbJelim _ _ _ _ _ iha ihC ihd ihb ihv => exact RuleSet.RedStar.jelim iha ihC ihd ihb ihv
  | @rbRecCons l A R ρ sA vR sR _ _ _ ihA ihR ih =>
    simp only [NJ.Sound, Val.quote_cons_lift] at ihR
    exact RuleSet.RedStar.recCons ihA (ihR.trans ih)
  | rbRvalCons _ _ iha ihr => exact RuleSet.RedStar.rvalCons iha ihr
  | rbProj _ ih => exact RuleSet.RedStar.proj ih

/-- `thm:checking-nbe` (1), reduction: `t` reduces to `nbe(t)`. -/
theorem Nbe.redStar {t s : Term} (h : Nbe S t s) : S.RedStar t s := by
  obtain ⟨v, hv, hs⟩ := h
  have h₁ := hv.sound
  simp only [NJ.Sound, Val.quote_var, subst_bvar] at h₁
  exact h₁.trans hs.sound

/-! ### Normal forms -/

namespace RuleSet

/-- A normal term: no step of reduction applies to it. -/
def Normal (S : RuleSet) (t : Term) : Prop :=
  ∀ u, ¬ S.Red t u

/-- A redex of a rule is a constant or an application. -/
theorem R_form {t u : Term} (h : S.R t u) :
    (∃ c ls, t = const c ls) ∨ ∃ f a, t = app f a := by
  obtain ⟨c, ls, args, rfl, -⟩ := S.shape h
  induction args using List.reverseRecOn with
  | nil => exact .inl ⟨c, ls, rfl⟩
  | append_singleton as a _ => rw [mkApp_concat]; exact .inr ⟨_, _, rfl⟩

theorem Normal.redStar_eq {t u : Term} (ht : S.Normal t) (h : S.RedStar t u) : u = t := by
  rcases h.cases_head with rfl | ⟨_, h₁, -⟩
  · rfl
  · exact (ht _ h₁).elim

theorem Normal.lequiv (hL : S.LevelCompat) {t t' : Term} (ht : S.Normal t)
    (h : LEquiv t t') : S.Normal t' := by
  intro u hu
  obtain ⟨b, hb, -⟩ := Red.lequiv hL hu h.symm
  exact ht _ hb

end RuleSet

theorem Term.liftN_eq_mkApp_const {n k : Nat} {c : Name} {ls : List Level} :
    ∀ {args : List Term} {t : Term}, t.liftN n k = mkApp (const c ls) args →
      ∃ args₀, t = mkApp (const c ls) args₀ ∧ args₀.length = args.length := by
  intro args
  induction args using List.reverseRecOn with
  | nil =>
    intro t h
    cases t <;> simp only [liftN, mkApp_nil, reduceCtorEq] at h
    cases h
    exact ⟨[], rfl, rfl⟩
  | append_singleton as a ih =>
    intro t h
    rw [mkApp_concat] at h
    cases t <;> simp only [liftN, reduceCtorEq, app.injEq] at h
    obtain ⟨as₀, rfl, hlen⟩ := ih h.1
    exact ⟨as₀ ++ [_], (mkApp_concat _ _ _).symm, by simp [hlen]⟩

namespace RuleSet

/-- Over rules of the shape of weak-head reduction, a rule fires on a term when it fires on the
term lifted: firing depends on the constant, the number of arguments, and the constructor of the
last argument. -/
theorem R_of_R_lift (hW : S.WHShape) {t u : Term} (h : S.R t.lift u) : ∃ u', S.R t u' := by
  obtain ⟨c, ls, args, ht, -⟩ := S.shape h
  obtain ⟨args₀, rfl, hlen⟩ := Term.liftN_eq_mkApp_const ht
  induction args₀ using List.reverseRecOn with
  | nil => exact ⟨u, by simpa [Term.liftN] using h⟩
  | append_singleton as₀ a₀ _ =>
    rw [mkApp_concat] at h ⊢
    rw [show (app (mkApp (const c ls) as₀) a₀).lift =
      app (mkApp (const c ls) (as₀.map lift)) a₀.lift by
        simp [lift, Term.liftN, mkApp_liftN]] at h
    obtain ⟨k, ls', bs, hb, -⟩ := hW.last h
    rw [hb] at h
    obtain ⟨bs₀, rfl, hblen⟩ := Term.liftN_eq_mkApp_const hb
    exact hW.stable (as' := as₀) (bs' := bs₀) h (by simp) hblen

end RuleSet

/-! ### Normality of the readback -/

/-- The values that evaluation produces: no elimination in them is a redex, and no constant in
them has a rule of its own. -/
inductive Val.Good (S : RuleSet) : Val → Prop
  | sort (ℓ : Level) : Val.Good S (.sort ℓ)
  | pi {A : Val} {B : Term} {ρ : Nat → Val} :
      Val.Good S A → (∀ i, Val.Good S (ρ i)) → Val.Good S (.pi A B ρ)
  | sigma {A : Val} {B : Term} {ρ : Nat → Val} :
      Val.Good S A → (∀ i, Val.Good S (ρ i)) → Val.Good S (.sigma A B ρ)
  | lam {A : Val} {b : Term} {ρ : Nat → Val} :
      Val.Good S A → (∀ i, Val.Good S (ρ i)) → Val.Good S (.lam A b ρ)
  | pair {a b : Val} : Val.Good S a → Val.Good S b → Val.Good S (.pair a b)
  | ident {A a b : Val} :
      Val.Good S A → Val.Good S a → Val.Good S b → Val.Good S (.ident A a b)
  | refl {a : Val} : Val.Good S a → Val.Good S (.refl a)
  | var (i : Nat) : Val.Good S (.var i)
  | const {c : Name} {ls : List Level} :
      (∀ u, ¬ S.R (Term.const c ls) u) → Val.Good S (.const c ls)
  | app {v w : Val} : Val.Good S v → Val.Good S w → NonRedex S v (.app w) → Val.Good S (.app v w)
  | fst {v : Val} : Val.Good S v → NonRedex S v .fst → Val.Good S (.fst v)
  | snd {v : Val} : Val.Good S v → NonRedex S v .snd → Val.Good S (.snd v)
  | jelim {a C d b v : Val} : Val.Good S a → Val.Good S C → Val.Good S d → Val.Good S b →
      Val.Good S v → NonRedex S v (.jelim a C d b) → Val.Good S (.jelim a C d b v)
  | recEmpty (w : Level) : Val.Good S (.recEmpty w)
  | recCons {l : Name} {A : Val} {R : Term} {ρ : Nat → Val} :
      Val.Good S A → (∀ i, Val.Good S (ρ i)) → Val.Good S (.recCons l A R ρ)
  | rvalEmpty : Val.Good S .rvalEmpty
  | rvalCons {l : Name} {a r : Val} : Val.Good S a → Val.Good S r → Val.Good S (.rvalCons l a r)
  | proj {v : Val} {l : Name} : Val.Good S v → NonRedex S v (.proj l) → Val.Good S (.proj v l)

/-- The values of an elimination are good. -/
def Elim.Good (S : RuleSet) : Elim → Prop
  | .app w => w.Good S
  | .fst | .snd | .proj _ => True
  | .jelim a C d b => a.Good S ∧ C.Good S ∧ d.Good S ∧ b.Good S

theorem Val.Good.elim {v : Val} {e : Elim} (hv : v.Good S) (he : e.Good S)
    (hn : NonRedex S v e) : (v.elim e).Good S := by
  cases e with
  | app w => exact .app hv he hn
  | fst => exact .fst hv hn
  | snd => exact .snd hv hn
  | jelim a C d b => exact .jelim he.1 he.2.1 he.2.2.1 he.2.2.2 hv hn
  | proj l => exact .proj hv hn

theorem Val.Good.cons {w : Val} {ρ : Nat → Val} (hw : w.Good S) (hρ : ∀ i, (ρ i).Good S) :
    ∀ i, (Val.cons w ρ i).Good S
  | 0 => hw
  | i + 1 => hρ i

theorem Val.lift_ne_lam {v : Val} (h : ∀ A b ρ, v ≠ .lam A b ρ) :
    ∀ A b ρ, v.lift ≠ .lam A b ρ := by
  intro A b ρ h'
  cases v <;> simp only [Val.lift, reduceCtorEq, Val.lam.injEq] at h'
  exact h _ _ _ rfl

theorem Val.lift_ne_pair {v : Val} (h : ∀ a b, v ≠ .pair a b) : ∀ a b, v.lift ≠ .pair a b := by
  intro a b h'
  cases v <;> simp only [Val.lift, reduceCtorEq, Val.pair.injEq] at h'
  exact h _ _ rfl

theorem Val.lift_ne_refl {v : Val} (h : ∀ a, v ≠ .refl a) : ∀ a, v.lift ≠ .refl a := by
  intro a h'
  cases v <;> simp only [Val.lift, reduceCtorEq, Val.refl.injEq] at h'
  exact h _ rfl

theorem Val.lift_ne_rvalCons {v : Val} (h : ∀ k a r, v ≠ .rvalCons k a r) :
    ∀ k a r, v.lift ≠ .rvalCons k a r := by
  intro k a r h'
  cases v <;> simp only [Val.lift, reduceCtorEq, Val.rvalCons.injEq] at h'
  exact h _ _ _ rfl

theorem Val.Good.lift (hW : S.WHShape) {v : Val} (h : v.Good S) : v.lift.Good S := by
  induction h with
  | sort ℓ => exact .sort ℓ
  | pi _ _ ihA ihρ => exact .pi ihA ihρ
  | sigma _ _ ihA ihρ => exact .sigma ihA ihρ
  | lam _ _ ihA ihρ => exact .lam ihA ihρ
  | pair _ _ iha ihb => exact .pair iha ihb
  | ident _ _ _ ihA iha ihb => exact .ident ihA iha ihb
  | refl _ ih => exact .refl ih
  | var i => exact .var _
  | const h => exact .const h
  | @app v w _ _ hn ihv ihw =>
    refine .app ihv ihw ⟨Val.lift_ne_lam hn.1, fun u hu ↦ ?_⟩
    rw [Val.quote_lift, Val.quote_lift] at hu
    obtain ⟨u', hu'⟩ := RuleSet.R_of_R_lift hW (t := .app v.quote w.quote) hu
    exact hn.2 u' hu'
  | fst _ hn ih => exact .fst ih (Val.lift_ne_pair hn)
  | snd _ hn ih => exact .snd ih (Val.lift_ne_pair hn)
  | jelim _ _ _ _ _ hn iha ihC ihd ihb ihv => exact .jelim iha ihC ihd ihb ihv (Val.lift_ne_refl hn)
  | recEmpty w => exact .recEmpty w
  | recCons _ _ ihA ihρ => exact .recCons ihA ihρ
  | rvalEmpty => exact .rvalEmpty
  | rvalCons _ _ iha ihr => exact .rvalCons iha ihr
  | proj _ hn ih => exact .proj ih (Val.lift_ne_rvalCons hn)

theorem Val.mkApp_concat (h : Val) (ws : List Val) (w : Val) :
    Val.mkApp h (ws ++ [w]) = .app (Val.mkApp h ws) w := by
  induction ws generalizing h with
  | nil => rfl
  | cons w' ws ih => exact ih _

/-- A readback that is a constant applied to arguments comes from such a value. -/
theorem NbE.rb_mkApp_const {c : Name} {ls : List Level} :
    ∀ {as : List Term} {v : Val} {s : Term}, NbE S (.rb v s) → s = mkApp (Term.const c ls) as →
      ∃ ws, v = Val.mkApp (.const c ls) ws ∧ ws.length = as.length := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro v s h hs
    subst hs
    cases h
    exact ⟨[], rfl, rfl⟩
  | append_singleton as a ih =>
    intro v s h hs
    rw [mkApp_concat] at hs
    subst hs
    cases h with
    | rbApp hv _ =>
      obtain ⟨ws, rfl, hlen⟩ := ih hv rfl
      exact ⟨ws ++ [_], (Val.mkApp_concat _ _ _).symm, by simp [hlen]⟩

/-- The statement of the invariant by judgment form: evaluation in a good environment and the
elimination of good values give good values, and a good value reads back as a normal term. -/
def NJ.Good (S : RuleSet) : NJ → Prop
  | .ev ρ _ v => (∀ i, (ρ i).Good S) → v.Good S
  | .el v e v' => v.Good S → e.Good S → v'.Good S
  | .rb v s => v.Good S → S.Normal s

theorem NbE.good (hW : S.WHShape) {j : NJ} (h : NbE S j) : j.Good S := by
  induction h with
  | var => intro hρ; exact hρ _
  | sort => intro _; exact .sort _
  | delta _ _ ih => intro _; exact ih fun i ↦ .var i
  | const h => intro _; exact .const h
  | pi _ ih => intro hρ; exact .pi (ih hρ) hρ
  | sigma _ ih => intro hρ; exact .sigma (ih hρ) hρ
  | lam _ ih => intro hρ; exact .lam (ih hρ) hρ
  | pair _ _ iha ihb => intro hρ; exact .pair (iha hρ) (ihb hρ)
  | ident _ _ _ ihA iha ihb => intro hρ; exact .ident (ihA hρ) (iha hρ) (ihb hρ)
  | refl _ ih => intro hρ; exact .refl (ih hρ)
  | app _ _ _ ihf iha ih => intro hρ; exact ih (ihf hρ) (iha hρ)
  | fst _ _ ihp ih => intro hρ; exact ih (ihp hρ) trivial
  | snd _ _ ihp ih => intro hρ; exact ih (ihp hρ) trivial
  | jelim _ _ _ _ _ _ iha ihC ihd ihb ihp ih =>
    intro hρ; exact ih (ihp hρ) ⟨iha hρ, ihC hρ, ihd hρ, ihb hρ⟩
  | ann _ ih => exact ih
  | recEmpty => intro _; exact .recEmpty _
  | recCons _ ih => intro hρ; exact .recCons (ih hρ) hρ
  | rvalEmpty => intro _; exact .rvalEmpty
  | rvalCons _ _ iha ihr => intro hρ; exact .rvalCons (iha hρ) (ihr hρ)
  | proj _ _ ihr ih => intro hρ; exact ih (ihr hρ) trivial
  | beta _ ih =>
    intro hv hw
    cases hv with
    | lam _ hρ => exact ih (Val.Good.cons hw hρ)
  | fstPair => intro hv _; cases hv with | pair ha _ => exact ha
  | sndPair => intro hv _; cases hv with | pair _ hb => exact hb
  | jRefl => intro _ he; exact he.2.2.1
  | projHit => intro hv _; cases hv with | rvalCons ha _ => exact ha
  | projMiss _ _ ih => intro hv _; cases hv with | rvalCons _ hr => exact ih hr trivial
  | iota _ _ ih => intro _ _; exact ih fun i ↦ .var i
  | neutral hn => intro hv he; exact hv.elim he hn
  | rbSort =>
    intro _ u hu
    cases hu with
    | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | rbPi _ _ _ ihA ihB ih =>
    intro hv u hu
    cases hv with
    | pi hA hρ =>
      cases hu with
      | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | pi₁ h => exact ihA hA _ h
      | pi₂ h => exact ih (ihB (Val.Good.cons (.var 0) fun i ↦ (hρ i).lift hW)) _ h
  | rbSigma _ _ _ ihA ihB ih =>
    intro hv u hu
    cases hv with
    | sigma hA hρ =>
      cases hu with
      | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | sigma₁ h => exact ihA hA _ h
      | sigma₂ h => exact ih (ihB (Val.Good.cons (.var 0) fun i ↦ (hρ i).lift hW)) _ h
  | rbLam _ _ _ ihA ihb ih =>
    intro hv u hu
    cases hv with
    | lam hA hρ =>
      cases hu with
      | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | lam₁ h => exact ihA hA _ h
      | lam₂ h => exact ih (ihb (Val.Good.cons (.var 0) fun i ↦ (hρ i).lift hW)) _ h
  | rbPair _ _ iha ihb =>
    intro hv u hu
    cases hv with
    | pair ha hb =>
      cases hu with
      | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | pair₁ h => exact iha ha _ h
      | pair₂ h => exact ihb hb _ h
  | rbIdent _ _ _ ihA iha ihb =>
    intro hv u hu
    cases hv with
    | ident hA ha hb =>
      cases hu with
      | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | ident₁ h => exact ihA hA _ h
      | ident₂ h => exact iha ha _ h
      | ident₃ h => exact ihb hb _ h
  | rbRefl _ ih =>
    intro hv u hu
    cases hv with
    | refl ha =>
      cases hu with
      | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | refl₁ h => exact ih ha _ h
  | rbVar =>
    intro _ u hu
    cases hu with
    | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | rbConst =>
    intro hv u hu
    cases hv with
    | const h => cases hu with | rule hR => exact h _ hR
  | @rbApp v w sv sw hv' hw' ihv ihw =>
    intro hv u hu
    cases hv with
    | app hvg hwg hn =>
      cases hu with
      | beta A b a =>
        cases hv' with
        | rbLam => exact hn.1 _ _ _ rfl
      | rule hR =>
        obtain ⟨c, ls, args, hargs, -⟩ := S.shape hR
        obtain ⟨as, -, hsv⟩ := mkApp_const_eq_app hargs.symm
        subst hsv
        obtain ⟨k, ls', bs, hsw, -⟩ := hW.last hR
        subst hsw
        obtain ⟨ws, rfl, hws⟩ := NbE.rb_mkApp_const hv' rfl
        obtain ⟨xs, rfl, hxs⟩ := NbE.rb_mkApp_const hw' rfl
        obtain ⟨u', hu'⟩ := hW.stable hR (as' := ws.map Val.quote) (bs' := xs.map Val.quote)
          (by simp [hws]) (by simp [hxs])
        refine hn.2 u' ?_
        rw [Val.quote_mkApp, Val.quote_mkApp]
        exact hu'
      | app₁ h => exact ihv hvg _ h
      | app₂ h => exact ihw hwg _ h
  | rbFst hv' ih =>
    intro hv u hu
    cases hv with
    | fst hvg hn =>
      cases hu with
      | fstPair => cases hv' with | rbPair => exact hn _ _ rfl
      | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | fst₁ h => exact ih hvg _ h
  | rbSnd hv' ih =>
    intro hv u hu
    cases hv with
    | snd hvg hn =>
      cases hu with
      | sndPair => cases hv' with | rbPair => exact hn _ _ rfl
      | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | snd₁ h => exact ih hvg _ h
  | rbJelim _ _ _ _ hv' iha ihC ihd ihb ihv =>
    intro hv u hu
    cases hv with
    | jelim ha hC hd hb hvg hn =>
      cases hu with
      | jRefl => cases hv' with | rbRefl => exact hn _ rfl
      | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | jelim₀ h => exact iha ha _ h
      | jelim₁ h => exact ihC hC _ h
      | jelim₂ h => exact ihd hd _ h
      | jelim₃ h => exact ihb hb _ h
      | jelim₄ h => exact ihv hvg _ h
  | rbRecEmpty =>
    intro _ u hu
    cases hu with
    | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | rbRecCons _ _ _ ihA ihR ih =>
    intro hv u hu
    cases hv with
    | recCons hA hρ =>
      cases hu with
      | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | recCons₁ h => exact ihA hA _ h
      | recCons₂ h => exact ih (ihR (Val.Good.cons (.var 0) fun i ↦ (hρ i).lift hW)) _ h
  | rbRvalEmpty =>
    intro _ u hu
    cases hu with
    | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | rbRvalCons _ _ iha ihr =>
    intro hv u hu
    cases hv with
    | rvalCons ha hr =>
      cases hu with
      | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | rvalCons₁ h => exact iha ha _ h
      | rvalCons₂ h => exact ihr hr _ h
  | rbProj hv' ih =>
    intro hv u hu
    cases hv with
    | proj hvg hn =>
      cases hu with
      | projHit => cases hv' with | rbRvalCons => exact hn _ _ _ rfl
      | projMiss => cases hv' with | rbRvalCons => exact hn _ _ _ rfl
      | rule hR => rcases RuleSet.R_form hR with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | proj₁ h => exact ih hvg _ h

/-- `thm:checking-nbe` (1): over rules of the shape of weak-head reduction, `nbe(t)` is a normal
form of `t`. -/
theorem Nbe.sound (hW : S.WHShape) {t s : Term} (h : Nbe S t s) :
    S.RedStar t s ∧ S.Normal s := by
  refine ⟨h.redStar, ?_⟩
  obtain ⟨v, hv, hs⟩ := h
  exact hs.good hW (hv.good hW fun i ↦ .var i)

/-! ### Termination -/

theorem RuleSet.desc_of_redStar {s s' : Term} (h : S.RedStar s s') :
    s' = s ∨ TransGen S.Desc s' s := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hstep ih =>
    rcases ih with rfl | ih
    · exact .inr (.single (Or.inl hstep))
    · exact .inr (.head (Or.inl hstep) ih)

theorem RuleSet.desc_of_mem {s s' : Term} (h : s' ∈ s.comps) : TransGen S.Desc s' s :=
  .single (Or.inr h)

/-- Termination, by judgment form: a computation whose term is accessible in the order "a reduct
or a component" exists. The calls of a computation stand for terms below its own, except that
evaluation calls elimination on the term itself, which comes first. -/
theorem NbE.total : ∀ s : Term, Acc (TransGen S.Desc) s →
    (∀ v e, (v.elim e).quote = s → ∃ v', NbE S (.el v e v')) ∧
    (∀ ρ t, (t.subst fun i ↦ (ρ i).quote) = s → ∃ v, NbE S (.ev ρ t v)) ∧
    (∀ v : Val, v.quote = s → ∃ s', NbE S (.rb v s')) := by
  intro s hs
  induction hs with
  | intro s _ ih =>
    have mem : ∀ {x : Term}, x ∈ s.comps → TransGen S.Desc x s := RuleSet.desc_of_mem
    have hel : ∀ v e, (v.elim e).quote = s → ∃ v', NbE S (.el v e v') := by
      intro v e he
      cases e with
      | app w =>
        by_cases hl : ∃ A b ρ, v = .lam A b ρ
        · obtain ⟨A, b, ρ, rfl⟩ := hl
          have hlt : TransGen S.Desc (b.subst fun i ↦ (Val.cons w ρ i).quote) s := by
            rw [Val.quote_cons, ← subst_up_inst, ← he]
            exact .single (Or.inl (.beta _ _ _))
          obtain ⟨v', hv'⟩ := (ih _ hlt).2.1 (Val.cons w ρ) b rfl
          exact ⟨v', .beta hv'⟩
        · by_cases hR : ∃ u, S.R (.app v.quote w.quote) u
          · obtain ⟨u, hu⟩ := hR
            have hlt : TransGen S.Desc u s := he ▸ .single (Or.inl (.rule hu))
            obtain ⟨v', hv'⟩ := (ih _ hlt).2.1 .var u (by rw [Val.quote_var, subst_bvar])
            exact ⟨v', .iota hu hv'⟩
          · exact ⟨_, .neutral ⟨fun A b ρ h ↦ hl ⟨A, b, ρ, h⟩, fun u hu ↦ hR ⟨u, hu⟩⟩⟩
      | fst =>
        by_cases hp : ∃ a b, v = .pair a b
        · obtain ⟨a, b, rfl⟩ := hp; exact ⟨_, .fstPair⟩
        · exact ⟨_, .neutral fun a b h ↦ hp ⟨a, b, h⟩⟩
      | snd =>
        by_cases hp : ∃ a b, v = .pair a b
        · obtain ⟨a, b, rfl⟩ := hp; exact ⟨_, .sndPair⟩
        · exact ⟨_, .neutral fun a b h ↦ hp ⟨a, b, h⟩⟩
      | jelim a C d b =>
        by_cases hr : ∃ a', v = .refl a'
        · obtain ⟨a', rfl⟩ := hr; exact ⟨_, .jRefl⟩
        · exact ⟨_, .neutral fun a' h ↦ hr ⟨a', h⟩⟩
      | proj l =>
        by_cases hr : ∃ k a r, v = .rvalCons k a r
        · obtain ⟨k, a, r, rfl⟩ := hr
          if hkl : k = l then
            subst hkl
            exact ⟨_, .projHit⟩
          else
            have hlt : TransGen S.Desc (r.elim (.proj l)).quote s := by
              rw [← he]
              exact .single (Or.inl (.projMiss hkl _ _))
            obtain ⟨v', hv'⟩ := (ih _ hlt).1 r (.proj l) rfl
            exact ⟨v', .projMiss hkl hv'⟩
        · exact ⟨_, .neutral fun k a r h ↦ hr ⟨k, a, r, h⟩⟩
    have hev : ∀ ρ t, (t.subst fun i ↦ (ρ i).quote) = s → ∃ v, NbE S (.ev ρ t v) := by
      intro ρ t ht
      subst ht
      have ev : ∀ {x : Term}, x ∈ (t.subst fun i ↦ (ρ i).quote).comps →
          ∀ t', (t'.subst fun i ↦ (ρ i).quote) = x → ∃ v, NbE S (.ev ρ t' v) :=
        fun hx t' ht' ↦ (ih _ (mem hx)).2.1 ρ t' ht'
      cases t with
      | bvar i => exact ⟨_, .var⟩
      | sort ℓ => exact ⟨_, .sort⟩
      | const c ls =>
        by_cases hR : ∃ u, S.R (Term.const c ls) u
        · obtain ⟨u, hu⟩ := hR
          obtain ⟨v, hv⟩ := (ih u (.single (Or.inl (.rule hu)))).2.1 .var u
            (by rw [Val.quote_var, subst_bvar])
          exact ⟨v, .delta hu hv⟩
        · exact ⟨_, .const fun u hu ↦ hR ⟨u, hu⟩⟩
      | pi A B =>
        obtain ⟨_, hA⟩ := ev (by simp [Term.comps, Term.subst]) A rfl
        exact ⟨_, .pi hA⟩
      | sigma A B =>
        obtain ⟨_, hA⟩ := ev (by simp [Term.comps, Term.subst]) A rfl
        exact ⟨_, .sigma hA⟩
      | lam A b =>
        obtain ⟨_, hA⟩ := ev (by simp [Term.comps, Term.subst]) A rfl
        exact ⟨_, .lam hA⟩
      | pair a b =>
        obtain ⟨_, ha⟩ := ev (by simp [Term.comps, Term.subst]) a rfl
        obtain ⟨_, hb⟩ := ev (by simp [Term.comps, Term.subst]) b rfl
        exact ⟨_, .pair ha hb⟩
      | ident A a b =>
        obtain ⟨_, hA⟩ := ev (by simp [Term.comps, Term.subst]) A rfl
        obtain ⟨_, ha⟩ := ev (by simp [Term.comps, Term.subst]) a rfl
        obtain ⟨_, hb⟩ := ev (by simp [Term.comps, Term.subst]) b rfl
        exact ⟨_, .ident hA ha hb⟩
      | refl a =>
        obtain ⟨_, ha⟩ := ev (by simp [Term.comps, Term.subst]) a rfl
        exact ⟨_, .refl ha⟩
      | ann a A =>
        obtain ⟨_, ha⟩ := ev (by simp [Term.comps, Term.subst]) a rfl
        exact ⟨_, .ann ha⟩
      | app f a =>
        obtain ⟨vf, hf⟩ := ev (by simp [Term.comps, Term.subst]) f rfl
        obtain ⟨va, ha⟩ := ev (by simp [Term.comps, Term.subst]) a rfl
        rcases RuleSet.desc_of_redStar (RuleSet.RedStar.app hf.sound ha.sound) with he | hlt
        · obtain ⟨v, hv⟩ := hel vf (.app va) he
          exact ⟨v, .app hf ha hv⟩
        · obtain ⟨v, hv⟩ := (ih _ hlt).1 vf (.app va) rfl
          exact ⟨v, .app hf ha hv⟩
      | fst p =>
        obtain ⟨vp, hp⟩ := ev (by simp [Term.comps, Term.subst]) p rfl
        rcases RuleSet.desc_of_redStar (RuleSet.RedStar.fst hp.sound) with he | hlt
        · obtain ⟨v, hv⟩ := hel vp .fst he
          exact ⟨v, .fst hp hv⟩
        · obtain ⟨v, hv⟩ := (ih _ hlt).1 vp .fst rfl
          exact ⟨v, .fst hp hv⟩
      | snd p =>
        obtain ⟨vp, hp⟩ := ev (by simp [Term.comps, Term.subst]) p rfl
        rcases RuleSet.desc_of_redStar (RuleSet.RedStar.snd hp.sound) with he | hlt
        · obtain ⟨v, hv⟩ := hel vp .snd he
          exact ⟨v, .snd hp hv⟩
        · obtain ⟨v, hv⟩ := (ih _ hlt).1 vp .snd rfl
          exact ⟨v, .snd hp hv⟩
      | jelim a C d b p =>
        obtain ⟨va, ha⟩ := ev (by simp [Term.comps, Term.subst]) a rfl
        obtain ⟨vC, hC⟩ := ev (by simp [Term.comps, Term.subst]) C rfl
        obtain ⟨vd, hd⟩ := ev (by simp [Term.comps, Term.subst]) d rfl
        obtain ⟨vb, hb⟩ := ev (by simp [Term.comps, Term.subst]) b rfl
        obtain ⟨vp, hp⟩ := ev (by simp [Term.comps, Term.subst]) p rfl
        rcases RuleSet.desc_of_redStar (RuleSet.RedStar.jelim ha.sound hC.sound hd.sound
            hb.sound hp.sound) with he | hlt
        · obtain ⟨v, hv⟩ := hel vp (.jelim va vC vd vb) he
          exact ⟨v, .jelim ha hC hd hb hp hv⟩
        · obtain ⟨v, hv⟩ := (ih _ hlt).1 vp (.jelim va vC vd vb) rfl
          exact ⟨v, .jelim ha hC hd hb hp hv⟩
      | recEmpty w => exact ⟨_, .recEmpty⟩
      | recCons l A R =>
        obtain ⟨_, hA⟩ := ev (by simp [Term.comps, Term.subst]) A rfl
        exact ⟨_, .recCons hA⟩
      | rvalEmpty => exact ⟨_, .rvalEmpty⟩
      | rvalCons l a r =>
        obtain ⟨_, ha⟩ := ev (by simp [Term.comps, Term.subst]) a rfl
        obtain ⟨_, hr⟩ := ev (by simp [Term.comps, Term.subst]) r rfl
        exact ⟨_, .rvalCons ha hr⟩
      | proj r l =>
        obtain ⟨vr, hr⟩ := ev (by simp [Term.comps, Term.subst]) r rfl
        rcases RuleSet.desc_of_redStar (RuleSet.RedStar.proj hr.sound) with he | hlt
        · obtain ⟨v, hv⟩ := hel vr (.proj l) he
          exact ⟨v, .proj hr hv⟩
        · obtain ⟨v, hv⟩ := (ih _ hlt).1 vr (.proj l) rfl
          exact ⟨v, .proj hr hv⟩
    have hrb : ∀ v : Val, v.quote = s → ∃ s', NbE S (.rb v s') := by
      intro v hv
      subst hv
      have rb : ∀ {x : Val}, x.quote ∈ v.quote.comps → ∃ s', NbE S (.rb x s') :=
        fun hx ↦ (ih _ (mem hx)).2.2 _ rfl
      -- the body of a closure: evaluated under the binder, then read back
      have body : ∀ {B : Term} {ρ : Nat → Val}, (B.subst (up fun i ↦ (ρ i).quote)) ∈ v.quote.comps →
          ∃ vB sB, NbE S (.ev (Val.cons (.var 0) fun i ↦ (ρ i).lift) B vB) ∧ NbE S (.rb vB sB) := by
        intro B ρ hB
        obtain ⟨vB, hvB⟩ := (ih _ (mem hB)).2.1 _ B (by rw [Val.quote_cons_lift])
        have hc : S.RedStar (B.subst (up fun i ↦ (ρ i).quote)) vB.quote := by
          have := hvB.sound
          simp only [NJ.Sound, Val.quote_cons_lift] at this
          exact this
        have hlt : TransGen S.Desc vB.quote v.quote := by
          rcases RuleSet.desc_of_redStar hc with h | h
          · rw [h]; exact mem hB
          · exact h.trans (mem hB)
        obtain ⟨sB, hsB⟩ := (ih _ hlt).2.2 vB rfl
        exact ⟨vB, sB, hvB, hsB⟩
      cases v with
      | sort ℓ => exact ⟨_, .rbSort⟩
      | var i => exact ⟨_, .rbVar⟩
      | const c ls => exact ⟨_, .rbConst⟩
      | pi A B ρ =>
        obtain ⟨_, hA⟩ := rb (x := A) (by simp [Term.comps, Val.quote])
        obtain ⟨_, _, hB, hsB⟩ := body (B := B) (ρ := ρ) (by simp [Term.comps, Val.quote])
        exact ⟨_, .rbPi hA hB hsB⟩
      | sigma A B ρ =>
        obtain ⟨_, hA⟩ := rb (x := A) (by simp [Term.comps, Val.quote])
        obtain ⟨_, _, hB, hsB⟩ := body (B := B) (ρ := ρ) (by simp [Term.comps, Val.quote])
        exact ⟨_, .rbSigma hA hB hsB⟩
      | lam A b ρ =>
        obtain ⟨_, hA⟩ := rb (x := A) (by simp [Term.comps, Val.quote])
        obtain ⟨_, _, hb, hsb⟩ := body (B := b) (ρ := ρ) (by simp [Term.comps, Val.quote])
        exact ⟨_, .rbLam hA hb hsb⟩
      | pair a b =>
        obtain ⟨_, ha⟩ := rb (x := a) (by simp [Term.comps, Val.quote])
        obtain ⟨_, hb⟩ := rb (x := b) (by simp [Term.comps, Val.quote])
        exact ⟨_, .rbPair ha hb⟩
      | ident A a b =>
        obtain ⟨_, hA⟩ := rb (x := A) (by simp [Term.comps, Val.quote])
        obtain ⟨_, ha⟩ := rb (x := a) (by simp [Term.comps, Val.quote])
        obtain ⟨_, hb⟩ := rb (x := b) (by simp [Term.comps, Val.quote])
        exact ⟨_, .rbIdent hA ha hb⟩
      | refl a =>
        obtain ⟨_, ha⟩ := rb (x := a) (by simp [Term.comps, Val.quote])
        exact ⟨_, .rbRefl ha⟩
      | app v w =>
        obtain ⟨_, hv⟩ := rb (x := v) (by simp [Term.comps, Val.quote])
        obtain ⟨_, hw⟩ := rb (x := w) (by simp [Term.comps, Val.quote])
        exact ⟨_, .rbApp hv hw⟩
      | fst v =>
        obtain ⟨_, hv⟩ := rb (x := v) (by simp [Term.comps, Val.quote])
        exact ⟨_, .rbFst hv⟩
      | snd v =>
        obtain ⟨_, hv⟩ := rb (x := v) (by simp [Term.comps, Val.quote])
        exact ⟨_, .rbSnd hv⟩
      | jelim a C d b v =>
        obtain ⟨_, ha⟩ := rb (x := a) (by simp [Term.comps, Val.quote])
        obtain ⟨_, hC⟩ := rb (x := C) (by simp [Term.comps, Val.quote])
        obtain ⟨_, hd⟩ := rb (x := d) (by simp [Term.comps, Val.quote])
        obtain ⟨_, hb⟩ := rb (x := b) (by simp [Term.comps, Val.quote])
        obtain ⟨_, hv⟩ := rb (x := v) (by simp [Term.comps, Val.quote])
        exact ⟨_, .rbJelim ha hC hd hb hv⟩
      | recEmpty w => exact ⟨_, .rbRecEmpty⟩
      | recCons l A R ρ =>
        obtain ⟨_, hA⟩ := rb (x := A) (by simp [Term.comps, Val.quote])
        obtain ⟨_, _, hR, hsR⟩ := body (B := R) (ρ := ρ) (by simp [Term.comps, Val.quote])
        exact ⟨_, .rbRecCons hA hR hsR⟩
      | rvalEmpty => exact ⟨_, .rbRvalEmpty⟩
      | rvalCons l a r =>
        obtain ⟨_, ha⟩ := rb (x := a) (by simp [Term.comps, Val.quote])
        obtain ⟨_, hr⟩ := rb (x := r) (by simp [Term.comps, Val.quote])
        exact ⟨_, .rbRvalCons ha hr⟩
      | proj v l =>
        obtain ⟨_, hv⟩ := rb (x := v) (by simp [Term.comps, Val.quote])
        exact ⟨_, .rbProj hv⟩
    exact ⟨hel, hev, hrb⟩

/-- `thm:checking-nbe` (2): on a strongly normalizing term, `nbe` is defined. -/
theorem Nbe.total {t : Term} (h : S.SN t) : ∃ s, Nbe S t s := by
  obtain ⟨v, hv⟩ := (NbE.total t h.acc_desc.transGen).2.1 .var t
    (by rw [Val.quote_var, subst_bvar])
  have hred : S.RedStar t v.quote := by
    have := hv.sound
    simp only [NJ.Sound, Val.quote_var, subst_bvar] at this
    exact this
  obtain ⟨s, hs⟩ := (NbE.total _ (h.redStar hred).acc_desc.transGen).2.2 v rfl
  exact ⟨s, v, hv, hs⟩

/-! ### Determinacy and completeness -/

theorem RuleSet.not_R_app_lam {A b a u : Term} : ¬ S.R (app (lam A b) a) u := by
  intro h
  obtain ⟨c, ls, args, hargs, -⟩ := S.shape h
  obtain ⟨as, -, hf⟩ := mkApp_const_eq_app hargs.symm
  exact mkApp_const_ne_lam hf.symm

/-- The statement of determinacy by judgment form. -/
def NJ.Det (S : RuleSet) : NJ → Prop
  | .ev ρ t v => ∀ {v'}, NbE S (.ev ρ t v') → v = v'
  | .el v e v' => ∀ {v''}, NbE S (.el v e v'') → v' = v''
  | .rb v s => ∀ {s'}, NbE S (.rb v s') → s = s'

/-- Evaluation, elimination, and readback are partial functions. -/
theorem NbE.det {j : NJ} (h : NbE S j) : j.Det S := by
  induction h with
  | var => intro _ h'; cases h'; rfl
  | sort => intro _ h'; cases h'; rfl
  | delta hR _ ih =>
    intro _ h'
    cases h' with
    | delta hR' h'' => cases S.det hR hR'; exact ih h''
    | const hno => exact (hno _ hR).elim
  | const hno =>
    intro _ h'
    cases h' with
    | delta hR' _ => exact (hno _ hR').elim
    | const _ => rfl
  | pi _ ih => intro _ h'; cases h' with | pi hA => cases ih hA; rfl
  | sigma _ ih => intro _ h'; cases h' with | sigma hA => cases ih hA; rfl
  | lam _ ih => intro _ h'; cases h' with | lam hA => cases ih hA; rfl
  | pair _ _ iha ihb => intro _ h'; cases h' with | pair ha hb => cases iha ha; cases ihb hb; rfl
  | ident _ _ _ ihA iha ihb =>
    intro _ h'; cases h' with | ident hA ha hb => cases ihA hA; cases iha ha; cases ihb hb; rfl
  | refl _ ih => intro _ h'; cases h' with | refl ha => cases ih ha; rfl
  | app _ _ _ ihf iha ih =>
    intro _ h'; cases h' with | app hf ha he => cases ihf hf; cases iha ha; exact ih he
  | fst _ _ ihp ih => intro _ h'; cases h' with | fst hp he => cases ihp hp; exact ih he
  | snd _ _ ihp ih => intro _ h'; cases h' with | snd hp he => cases ihp hp; exact ih he
  | jelim _ _ _ _ _ _ iha ihC ihd ihb ihp ih =>
    intro _ h'
    cases h' with
    | jelim ha hC hd hb hp he =>
      cases iha ha; cases ihC hC; cases ihd hd; cases ihb hb; cases ihp hp; exact ih he
  | ann _ ih => intro _ h'; cases h' with | ann ha => exact ih ha
  | recEmpty => intro _ h'; cases h'; rfl
  | recCons _ ih => intro _ h'; cases h' with | recCons hA => cases ih hA; rfl
  | rvalEmpty => intro _ h'; cases h'; rfl
  | rvalCons _ _ iha ihr =>
    intro _ h'; cases h' with | rvalCons ha hr => cases iha ha; cases ihr hr; rfl
  | proj _ _ ihr ih => intro _ h'; cases h' with | proj hr he => cases ihr hr; exact ih he
  | beta _ ih =>
    intro _ h'
    cases h' with
    | beta hb => exact ih hb
    | iota hR _ => exact (RuleSet.not_R_app_lam hR).elim
    | neutral hn => exact (hn.1 _ _ _ rfl).elim
  | fstPair => intro _ h'; cases h' with | fstPair => rfl | neutral hn => exact (hn _ _ rfl).elim
  | sndPair => intro _ h'; cases h' with | sndPair => rfl | neutral hn => exact (hn _ _ rfl).elim
  | jRefl => intro _ h'; cases h' with | jRefl => rfl | neutral hn => exact (hn _ rfl).elim
  | projHit =>
    intro _ h'
    cases h' with
    | projHit => rfl
    | projMiss hne _ => exact absurd rfl hne
    | neutral hn => exact (hn _ _ _ rfl).elim
  | projMiss hne _ ih =>
    intro _ h'
    cases h' with
    | projHit => exact absurd rfl hne
    | projMiss _ he => exact ih he
    | neutral hn => exact (hn _ _ _ rfl).elim
  | iota hR _ ih =>
    intro _ h'
    cases h' with
    | beta _ => exact (RuleSet.not_R_app_lam hR).elim
    | iota hR' h'' => cases S.det hR hR'; exact ih h''
    | neutral hn => exact (hn.2 _ hR).elim
  | neutral hn =>
    intro _ h'
    cases h' with
    | beta _ => exact (hn.1 _ _ _ rfl).elim
    | fstPair => exact (hn _ _ rfl).elim
    | sndPair => exact (hn _ _ rfl).elim
    | jRefl => exact (hn _ rfl).elim
    | projHit => exact (hn _ _ _ rfl).elim
    | projMiss => exact (hn _ _ _ rfl).elim
    | iota hR _ => exact (hn.2 _ hR).elim
    | neutral _ => rfl
  | rbSort => intro _ h'; cases h'; rfl
  | rbPi _ _ _ ihA ihB ih =>
    intro _ h'; cases h' with | rbPi hA hB hs => cases ihA hA; cases ihB hB; cases ih hs; rfl
  | rbSigma _ _ _ ihA ihB ih =>
    intro _ h'; cases h' with | rbSigma hA hB hs => cases ihA hA; cases ihB hB; cases ih hs; rfl
  | rbLam _ _ _ ihA ihb ih =>
    intro _ h'; cases h' with | rbLam hA hb hs => cases ihA hA; cases ihb hb; cases ih hs; rfl
  | rbPair _ _ iha ihb =>
    intro _ h'; cases h' with | rbPair ha hb => cases iha ha; cases ihb hb; rfl
  | rbIdent _ _ _ ihA iha ihb =>
    intro _ h'; cases h' with | rbIdent hA ha hb => cases ihA hA; cases iha ha; cases ihb hb; rfl
  | rbRefl _ ih => intro _ h'; cases h' with | rbRefl ha => cases ih ha; rfl
  | rbVar => intro _ h'; cases h'; rfl
  | rbConst => intro _ h'; cases h'; rfl
  | rbApp _ _ ihv ihw => intro _ h'; cases h' with | rbApp hv hw => cases ihv hv; cases ihw hw; rfl
  | rbFst _ ih => intro _ h'; cases h' with | rbFst hv => cases ih hv; rfl
  | rbSnd _ ih => intro _ h'; cases h' with | rbSnd hv => cases ih hv; rfl
  | rbJelim _ _ _ _ _ iha ihC ihd ihb ihv =>
    intro _ h'
    cases h' with
    | rbJelim ha hC hd hb hv =>
      cases iha ha; cases ihC hC; cases ihd hd; cases ihb hb; cases ihv hv; rfl
  | rbRecEmpty => intro _ h'; cases h'; rfl
  | rbRecCons _ _ _ ihA ihR ih =>
    intro _ h'; cases h' with | rbRecCons hA hR hs => cases ihA hA; cases ihR hR; cases ih hs; rfl
  | rbRvalEmpty => intro _ h'; cases h'; rfl
  | rbRvalCons _ _ iha ihr =>
    intro _ h'; cases h' with | rbRvalCons ha hr => cases iha ha; cases ihr hr; rfl
  | rbProj _ ih => intro _ h'; cases h' with | rbProj hv => cases ih hv; rfl

theorem Nbe.det {t s s' : Term} (h : Nbe S t s) (h' : Nbe S t s') : s = s' := by
  obtain ⟨v, hv, hs⟩ := h
  obtain ⟨v', hv', hs'⟩ := h'
  cases hv.det hv'
  exact hs.det hs'

/-- `thm:checking-nbe` (3): over a confluent rule set of the shape of weak-head reduction, two
terms with normal forms by evaluation are definitionally equal if and only if their normal forms
are equal up to equivalent levels. -/
theorem Nbe.complete (hS : S.Stable) (hL : S.LevelCompat) (hW : S.WHShape) {a b sa sb : Term}
    (ha : Nbe S a sa) (hb : Nbe S b sb) : S.DefEq a b ↔ LEquiv sa sb := by
  obtain ⟨hasa, hna⟩ := ha.sound hW
  obtain ⟨hbsb, hnb⟩ := hb.sound hW
  refine ⟨fun ⟨a', b', haa', hbb', hab⟩ ↦ ?_, fun h ↦ ⟨sa, sb, hasa, hbsb, h⟩⟩
  obtain ⟨d, hsad, ha'd⟩ := RuleSet.confluent hS hasa haa'
  obtain rfl := hna.redStar_eq hsad
  obtain ⟨e, hb'e, hsbe⟩ := RuleSet.confluent hS hbb' hbsb
  obtain rfl := hnb.redStar_eq hsbe
  obtain ⟨x, hb'x, hsax⟩ := RuleSet.RedStar.lequiv hL ha'd hab
  obtain ⟨y, hxy, hsby⟩ := RuleSet.confluent hS hb'x hb'e
  obtain rfl := hnb.redStar_eq hsby
  obtain rfl := (hna.lequiv hL hsax).redStar_eq hxy
  exact hsax

/-- `thm:checking-nbe`, (2) and (3) together: on strongly normalizing terms, normalization by
evaluation is defined and decides definitional equality. -/
theorem Nbe.decides (hS : S.Stable) (hL : S.LevelCompat) (hW : S.WHShape) {a b : Term}
    (ha : S.SN a) (hb : S.SN b) :
    ∃ sa sb, Nbe S a sa ∧ Nbe S b sb ∧ (S.DefEq a b ↔ LEquiv sa sb) := by
  obtain ⟨sa, hsa⟩ := Nbe.total ha
  obtain ⟨sb, hsb⟩ := Nbe.total hb
  exact ⟨sa, sb, hsa, hsb, Nbe.complete hS hL hW hsa hsb⟩

/-- `thm:checking-nbe` over the rules of an environment. -/
theorem Env.nbe_decides (E : Env) {a b : Term} (ha : E.rules.SN a) (hb : E.rules.SN b) :
    ∃ sa sb, Nbe E.rules a sa ∧ Nbe E.rules b sb ∧ (E.rules.DefEq a b ↔ LEquiv sa sb) :=
  Nbe.decides (Env.rules_stable E) (Env.rules_levelCompat E) (Env.rules_whShape E) ha hb

end Eigenius
