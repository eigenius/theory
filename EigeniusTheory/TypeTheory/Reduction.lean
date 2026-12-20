module

public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Induction
public import EigeniusTheory.TypeTheory.Term

/-!
# Reduction

Chapter 2, Sections 2.1, 2.2, 2.5, and 2.7 (`def:mltt-defeq`, Rules `Π-β`, `Σ-β`, `Ann-→`,
`Id-ι`, `δ`, and `ι`).

One-step reduction is the compatible closure of the computation rules. The rules that the
global environment supplies, `δ`-unfolding of transparent definitions and `ι`-reduction of
recursors, enter through a `RuleSet`: a relation on terms whose redexes are applications of a
constant to a fixed number of arguments, which is deterministic and closed under lifting and
substitution. Both conditions hold of `δ` and of the `ι`-rule of `def:mltt-recursor`, and they are
what the confluence argument of `lem:mltt-confluence` uses: the rules are left-linear and do not
overlap with `β`, the projections, annotation erasure, or `Id-ι`, whose redexes are headed by an
abstraction, a pair, an annotation, or `J`.

Parallel reduction `Par` reduces any set of redexes at once; its rule step reduces the arguments
of a constant application and fires the rule on the result. It lies between one-step and
many-step reduction and is closed under lifting and substitution, which is what the diamond
property in `EigeniusTheory.TypeTheory.Confluence` needs.
-/

@[expose] public section

namespace Eigenius

namespace Term

/-- The application `f a₁ ⋯ aₙ`, left-nested. -/
def mkApp (f : Term) : List Term → Term
  | [] => f
  | a :: as => mkApp (app f a) as

@[simp] theorem mkApp_nil (f : Term) : mkApp f [] = f := rfl

@[simp] theorem mkApp_cons (f a : Term) (as : List Term) : mkApp f (a :: as) = mkApp (app f a) as :=
  rfl

theorem mkApp_append (f : Term) (as bs : List Term) :
    mkApp f (as ++ bs) = mkApp (mkApp f as) bs := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem mkApp_concat (f : Term) (as : List Term) (a : Term) :
    mkApp f (as ++ [a]) = app (mkApp f as) a := by
  rw [mkApp_append]; rfl

/-- The head and the arguments of an application spine. -/
def headArgs : Term → Term × List Term
  | app f a => let ⟨h, as⟩ := headArgs f; (h, as ++ [a])
  | t => (t, [])

theorem headArgs_app (f a : Term) : headArgs (app f a) = ((headArgs f).1, (headArgs f).2 ++ [a]) :=
  rfl

theorem headArgs_mkApp_const (c : Name) (ls : List Level) (args : List Term) :
    headArgs (mkApp (Term.const c ls) args) = (const c ls, args) := by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton as a ih => rw [mkApp_concat, headArgs_app, ih]

/-- A constant application is determined by its constant, its levels, and its arguments. -/
theorem mkApp_const_inj {c c' : Name} {ls ls' : List Level} {args args' : List Term}
    (h : mkApp (Term.const c ls) args = mkApp (const c' ls') args') :
    c = c' ∧ ls = ls' ∧ args = args' := by
  have := congrArg headArgs h
  rw [headArgs_mkApp_const, headArgs_mkApp_const] at this
  simp only [Prod.mk.injEq, const.injEq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem mkApp_const_eq_app {c : Name} {ls : List Level} {args : List Term} {f a : Term}
    (h : mkApp (Term.const c ls) args = app f a) :
    ∃ as, args = as ++ [a] ∧ f = mkApp (Term.const c ls) as := by
  induction args using List.reverseRecOn with
  | nil => cases h
  | append_singleton as a' _ =>
    rw [mkApp_concat] at h
    cases h
    exact ⟨as, rfl, rfl⟩

theorem mkApp_const_ne_lam {c : Name} {ls : List Level} {args : List Term} {A b : Term} :
    mkApp (Term.const c ls) args ≠ lam A b := by
  induction args using List.reverseRecOn with
  | nil => simp
  | append_singleton as a _ => rw [mkApp_concat]; simp

theorem mkApp_liftN (f : Term) (args : List Term) (n k : Nat) :
    (mkApp f args).liftN n k = mkApp (f.liftN n k) (args.map fun a ↦ a.liftN n k) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => simp [ih, liftN]

theorem mkApp_inst (f : Term) (args : List Term) (e : Term) (k : Nat) :
    (mkApp f args).inst e k = mkApp (f.inst e k) (args.map fun a ↦ a.inst e k) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => simp [ih, inst]

theorem mkApp_instL (f : Term) (args : List Term) (ls : List Level) :
    (mkApp f args).instL ls = mkApp (f.instL ls) (args.map fun a ↦ a.instL ls) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => simp [ih, instL]

end Term

open Term

/-- The computation rules a global environment supplies, `δ` and `ι` (`def:mltt-environment`,
`def:mltt-recursor`), as a relation on terms. A redex is a constant applied to as many arguments
as the constant's arity, the reduct of a redex is unique, and the rules are closed under lifting,
substitution, and level substitution, as every rule of `def:mltt-defeq` is. -/
structure RuleSet where
  /-- The rule relation: `R t u` when `t` reduces to `u` by a rule. -/
  R : Term → Term → Prop
  /-- The number of arguments a redex headed by the constant carries. -/
  arity : Name → Option Nat
  /-- Redexes are constant applications of the constant's arity. -/
  shape : ∀ {t u}, R t u →
    ∃ c ls args, t = mkApp (Term.const c ls) args ∧ arity c = some args.length
  /-- Each redex has one reduct. -/
  det : ∀ {t u u'}, R t u → R t u' → u = u'
  /-- Closure under lifting. -/
  liftN : ∀ {t u} (n k : Nat), R t u → R (t.liftN n k) (u.liftN n k)
  /-- Closure under substitution. -/
  inst : ∀ {t u} (e : Term) (k : Nat), R t u → R (t.inst e k) (u.inst e k)
  /-- Closure under level substitution. -/
  instL : ∀ {t u} (ls : List Level), R t u → R (t.instL ls) (u.instL ls)

namespace RuleSet

variable (S : RuleSet)

/-- One-step reduction `→` (`def:mltt-defeq`): the compatible closure of `β`, the projections,
annotation erasure, `Id-ι`, and the rules of `S`. -/
inductive Red : Term → Term → Prop
  /-- `Π-β`: `(λ x:A. b) a → b[a/x]`. -/
  | beta (A b a : Term) : Red (app (lam A b) a) (b.inst a)
  /-- `Σ-β`, first projection. -/
  | fstPair (a b : Term) : Red (fst (pair a b)) a
  /-- `Σ-β`, second projection. -/
  | sndPair (a b : Term) : Red (snd (pair a b)) b
  /-- `Ann-→`: an annotation erases. -/
  | annE (a A : Term) : Red (ann a A) a
  /-- `Id-ι`: `J a C d b (refl a') → d`, the base point, the endpoint, and the argument of
  `refl` matched independently. -/
  | jRefl (a C d b a' : Term) : Red (jelim a C d b (refl a')) d
  /-- `Rec-β` (hit): `⟨ℓ = a, r⟩.ℓ → a`. -/
  | projHit (l : Name) (a r : Term) : Red (proj (rvalCons l a r) l) a
  /-- `Rec-β` (miss): `⟨k = a, r⟩.ℓ → r.ℓ` when `k ≠ ℓ`. -/
  | projMiss {k l : Name} (hne : k ≠ l) (a r : Term) : Red (proj (rvalCons k a r) l) (proj r l)
  /-- A rule of the environment. -/
  | rule {t u : Term} : S.R t u → Red t u
  | pi₁ {A A' B} : Red A A' → Red (pi A B) (pi A' B)
  | pi₂ {A B B'} : Red B B' → Red (pi A B) (pi A B')
  | lam₁ {A A' b} : Red A A' → Red (lam A b) (lam A' b)
  | lam₂ {A b b'} : Red b b' → Red (lam A b) (lam A b')
  | app₁ {f f' a} : Red f f' → Red (app f a) (app f' a)
  | app₂ {f a a'} : Red a a' → Red (app f a) (app f a')
  | sigma₁ {A A' B} : Red A A' → Red (sigma A B) (sigma A' B)
  | sigma₂ {A B B'} : Red B B' → Red (sigma A B) (sigma A B')
  | pair₁ {a a' b} : Red a a' → Red (pair a b) (pair a' b)
  | pair₂ {a b b'} : Red b b' → Red (pair a b) (pair a b')
  | fst₁ {p p'} : Red p p' → Red (fst p) (fst p')
  | snd₁ {p p'} : Red p p' → Red (snd p) (snd p')
  | ident₁ {A A' a b} : Red A A' → Red (ident A a b) (ident A' a b)
  | ident₂ {A a a' b} : Red a a' → Red (ident A a b) (ident A a' b)
  | ident₃ {A a b b'} : Red b b' → Red (ident A a b) (ident A a b')
  | refl₁ {a a'} : Red a a' → Red (refl a) (refl a')
  | jelim₀ {a a' C d b p} : Red a a' → Red (jelim a C d b p) (jelim a' C d b p)
  | jelim₁ {a C C' d b p} : Red C C' → Red (jelim a C d b p) (jelim a C' d b p)
  | jelim₂ {a C d d' b p} : Red d d' → Red (jelim a C d b p) (jelim a C d' b p)
  | jelim₃ {a C d b b' p} : Red b b' → Red (jelim a C d b p) (jelim a C d b' p)
  | jelim₄ {a C d b p p'} : Red p p' → Red (jelim a C d b p) (jelim a C d b p')
  | ann₁ {a a' A} : Red a a' → Red (ann a A) (ann a' A)
  | ann₂ {a A A'} : Red A A' → Red (ann a A) (ann a A')
  | recCons₁ {l A A' R} : Red A A' → Red (recCons l A R) (recCons l A' R)
  | recCons₂ {l A R R'} : Red R R' → Red (recCons l A R) (recCons l A R')
  | rvalCons₁ {l a a' r} : Red a a' → Red (rvalCons l a r) (rvalCons l a' r)
  | rvalCons₂ {l a r r'} : Red r r' → Red (rvalCons l a r) (rvalCons l a r')
  | proj₁ {r r' l} : Red r r' → Red (proj r l) (proj r' l)

/-- Many-step reduction `→*`. -/
abbrev RedStar : Term → Term → Prop :=
  Relation.ReflTransGen S.Red

/-- Parallel reduction: any set of redexes of a term is reduced at once. The rule step reduces the
arguments of a constant application in parallel and fires a rule of `S` on the result. -/
inductive Par : Term → Term → Prop
  | bvar (i : Nat) : Par (bvar i) (bvar i)
  | sort (ℓ : Level) : Par (sort ℓ) (sort ℓ)
  | const (c : Name) (ls : List Level) : Par (const c ls) (const c ls)
  | pi {A A' B B'} : Par A A' → Par B B' → Par (pi A B) (pi A' B')
  | lam {A A' b b'} : Par A A' → Par b b' → Par (lam A b) (lam A' b')
  | app {f f' a a'} : Par f f' → Par a a' → Par (app f a) (app f' a')
  | sigma {A A' B B'} : Par A A' → Par B B' → Par (sigma A B) (sigma A' B')
  | pair {a a' b b'} : Par a a' → Par b b' → Par (pair a b) (pair a' b')
  | fst {p p'} : Par p p' → Par (fst p) (fst p')
  | snd {p p'} : Par p p' → Par (snd p) (snd p')
  | ident {A A' a a' b b'} : Par A A' → Par a a' → Par b b' → Par (ident A a b) (ident A' a' b')
  | reflC {a a'} : Par a a' → Par (Term.refl a) (Term.refl a')
  | jelim {a a' C C' d d' b b' p p'} : Par a a' → Par C C' → Par d d' → Par b b' → Par p p' →
      Par (jelim a C d b p) (jelim a' C' d' b' p')
  | ann {a a' A A'} : Par a a' → Par A A' → Par (ann a A) (ann a' A')
  | recEmpty (w : Level) : Par (recEmpty w) (recEmpty w)
  | recCons {l A A' R R'} : Par A A' → Par R R' → Par (recCons l A R) (recCons l A' R')
  | rvalEmpty : Par rvalEmpty rvalEmpty
  | rvalCons {l a a' r r'} : Par a a' → Par r r' → Par (rvalCons l a r) (rvalCons l a' r')
  | proj {r r' l} : Par r r' → Par (proj r l) (proj r' l)
  /-- `β`, with the body and the argument reduced in parallel. -/
  | beta {A b b' a a'} : Par b b' → Par a a' → Par (app (lam A b) a) (b'.inst a')
  | fstPair {a a' b} : Par a a' → Par (fst (pair a b)) a'
  | sndPair {a b b'} : Par b b' → Par (snd (pair a b)) b'
  | annE {a a' A} : Par a a' → Par (ann a A) a'
  | jRefl {a C d d' b a'} : Par d d' → Par (jelim a C d b (refl a')) d'
  | projHit {l a a' r} : Par a a' → Par (proj (rvalCons l a r) l) a'
  | projMiss {k l a r r'} (hne : k ≠ l) : Par r r' → Par (proj (rvalCons k a r) l) (proj r' l)
  /-- A rule of `S` fired after the arguments reduce in parallel. -/
  | rule {c : Name} {ls : List Level} {args args' : List Term} {u' : Term}
      (hlen : args.length = args'.length)
      (hargs : ∀ i (hi : i < args.length), Par args[i] (args'[i]'(hlen ▸ hi)))
      (hR : S.R (mkApp (Term.const c ls) args') u') :
      Par (mkApp (Term.const c ls) args) u'

/-! ### Basic properties of parallel reduction -/

variable {S}

theorem Par.refl : ∀ t : Term, S.Par t t
  | .bvar i => .bvar i
  | .sort ℓ => .sort ℓ
  | .const c ls => .const c ls
  | .pi A B => .pi (Par.refl A) (Par.refl B)
  | .lam A b => .lam (Par.refl A) (Par.refl b)
  | .app f a => .app (Par.refl f) (Par.refl a)
  | .sigma A B => .sigma (Par.refl A) (Par.refl B)
  | .pair a b => .pair (Par.refl a) (Par.refl b)
  | .fst p => .fst (Par.refl p)
  | .snd p => .snd (Par.refl p)
  | .ident A a b => .ident (Par.refl A) (Par.refl a) (Par.refl b)
  | .refl a => .reflC (Par.refl a)
  | .jelim a C d b p =>
    .jelim (Par.refl a) (Par.refl C) (Par.refl d) (Par.refl b) (Par.refl p)
  | .ann a A => .ann (Par.refl a) (Par.refl A)
  | .recEmpty w => .recEmpty w
  | .recCons _ A R => .recCons (Par.refl A) (Par.refl R)
  | .rvalEmpty => .rvalEmpty
  | .rvalCons _ a r => .rvalCons (Par.refl a) (Par.refl r)
  | .proj r _ => .proj (Par.refl r)

/-- Parallel reduction of a constant application's arguments, as a list predicate. -/
def ParArgs (S : RuleSet) (args args' : List Term) : Prop :=
  ∃ hlen : args.length = args'.length,
    ∀ i (hi : i < args.length), S.Par args[i] (args'[i]'(hlen ▸ hi))

theorem ParArgs.refl (args : List Term) : S.ParArgs args args :=
  ⟨rfl, fun _ _ ↦ Par.refl _⟩

theorem ParArgs.map {args args' : List Term} (h : S.ParArgs args args') (F : Term → Term)
    (hF : ∀ {a a'}, S.Par a a' → S.Par (F a) (F a')) : S.ParArgs (args.map F) (args'.map F) := by
  obtain ⟨hlen, h⟩ := h
  refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
  simp only [List.getElem_map]
  exact hF (h i (by simpa using hi))

/-- The rule step of `Par`, with the arguments given as a `ParArgs`. -/
theorem Par.rule' {c : Name} {ls : List Level} {args args' : List Term} {u' : Term}
    (h : S.ParArgs args args') (hR : S.R (mkApp (Term.const c ls) args') u') :
    S.Par (mkApp (Term.const c ls) args) u' := by
  obtain ⟨hlen, h⟩ := h
  exact Par.rule hlen h hR

/-- Parallel reduction is closed under lifting. -/
theorem Par.liftN {t t' : Term} (h : S.Par t t') (n k : Nat) :
    S.Par (t.liftN n k) (t'.liftN n k) := by
  induction h generalizing k with
  | bvar i => exact Par.refl _
  | sort ℓ => exact .sort ℓ
  | const c ls => exact .const c ls
  | pi _ _ ih₁ ih₂ => exact .pi (ih₁ k) (ih₂ (k + 1))
  | lam _ _ ih₁ ih₂ => exact .lam (ih₁ k) (ih₂ (k + 1))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ k) (ih₂ k)
  | sigma _ _ ih₁ ih₂ => exact .sigma (ih₁ k) (ih₂ (k + 1))
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ k) (ih₂ k)
  | fst _ ih => exact .fst (ih k)
  | snd _ ih => exact .snd (ih k)
  | ident _ _ _ ih₁ ih₂ ih₃ => exact .ident (ih₁ k) (ih₂ k) (ih₃ k)
  | reflC _ ih => exact .reflC (ih k)
  | jelim _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ ih₄ => exact .jelim (ih₀ k) (ih₁ k) (ih₂ k) (ih₃ k) (ih₄ k)
  | ann _ _ ih₁ ih₂ => exact .ann (ih₁ k) (ih₂ k)
  | recEmpty w => exact .recEmpty w
  | recCons _ _ ih₁ ih₂ => exact .recCons (ih₁ k) (ih₂ (k + 1))
  | rvalEmpty => exact .rvalEmpty
  | rvalCons _ _ ih₁ ih₂ => exact .rvalCons (ih₁ k) (ih₂ k)
  | proj _ ih => exact .proj (ih k)
  | beta _ _ ih₁ ih₂ =>
    simp only [Term.liftN]
    rw [liftN_inst_hi]
    exact .beta (ih₁ (k + 1)) (ih₂ k)
  | fstPair _ ih => exact .fstPair (ih k)
  | sndPair _ ih => exact .sndPair (ih k)
  | annE _ ih => exact .annE (ih k)
  | jRefl _ ih => exact .jRefl (ih k)
  | projHit _ ih => exact .projHit (ih k)
  | projMiss hne _ ih => exact .projMiss hne (ih k)
  | rule hlen _ hR ih =>
    rename_i c ls args args' u' hargs
    rw [mkApp_liftN]
    refine Par.rule (args' := args'.map fun a ↦ a.liftN n k) (by simp [hlen]) ?_ ?_
    · intro i hi
      simp only [List.getElem_map]
      exact ih i (by simpa using hi) k
    · have := S.liftN n k hR
      rwa [mkApp_liftN] at this

/-- Parallel reduction is closed under substitution: the substitution lemma for `Par`. -/
theorem Par.inst {t t' a a' : Term} (h : S.Par t t') (ha : S.Par a a') (k : Nat) :
    S.Par (t.inst a k) (t'.inst a' k) := by
  induction h generalizing k with
  | bvar i =>
    simp only [Term.inst, instVar]
    split_ifs
    · exact Par.refl _
    · exact ha.liftN k 0
    · exact Par.refl _
  | sort ℓ => exact .sort ℓ
  | const c ls => exact .const c ls
  | pi _ _ ih₁ ih₂ => exact .pi (ih₁ k) (ih₂ (k + 1))
  | lam _ _ ih₁ ih₂ => exact .lam (ih₁ k) (ih₂ (k + 1))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ k) (ih₂ k)
  | sigma _ _ ih₁ ih₂ => exact .sigma (ih₁ k) (ih₂ (k + 1))
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ k) (ih₂ k)
  | fst _ ih => exact .fst (ih k)
  | snd _ ih => exact .snd (ih k)
  | ident _ _ _ ih₁ ih₂ ih₃ => exact .ident (ih₁ k) (ih₂ k) (ih₃ k)
  | reflC _ ih => exact .reflC (ih k)
  | jelim _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ ih₄ => exact .jelim (ih₀ k) (ih₁ k) (ih₂ k) (ih₃ k) (ih₄ k)
  | ann _ _ ih₁ ih₂ => exact .ann (ih₁ k) (ih₂ k)
  | recEmpty w => exact .recEmpty w
  | recCons _ _ ih₁ ih₂ => exact .recCons (ih₁ k) (ih₂ (k + 1))
  | rvalEmpty => exact .rvalEmpty
  | rvalCons _ _ ih₁ ih₂ => exact .rvalCons (ih₁ k) (ih₂ k)
  | proj _ ih => exact .proj (ih k)
  | beta _ _ ih₁ ih₂ =>
    simp only [Term.inst]
    rw [inst0_inst_hi]
    exact .beta (ih₁ (k + 1)) (ih₂ k)
  | fstPair _ ih => exact .fstPair (ih k)
  | sndPair _ ih => exact .sndPair (ih k)
  | annE _ ih => exact .annE (ih k)
  | jRefl _ ih => exact .jRefl (ih k)
  | projHit _ ih => exact .projHit (ih k)
  | projMiss hne _ ih => exact .projMiss hne (ih k)
  | rule hlen _ hR ih =>
    rename_i c ls args args' u' hargs
    rw [mkApp_inst]
    refine Par.rule (args' := args'.map fun b ↦ b.inst a' k) (by simp [hlen]) ?_ ?_
    · intro i hi
      simp only [List.getElem_map]
      exact ih i (by simpa using hi) k
    · have := S.inst a' k hR
      rwa [mkApp_inst] at this

/-! ### One-step reduction lies between parallel and many-step reduction -/

theorem Red.toPar {t u : Term} (h : S.Red t u) : S.Par t u := by
  induction h with
  | beta A b a => exact .beta (Par.refl b) (Par.refl a)
  | fstPair a b => exact .fstPair (Par.refl a)
  | sndPair a b => exact .sndPair (Par.refl b)
  | annE a A => exact .annE (Par.refl a)
  | jRefl _ C d b _ => exact .jRefl (Par.refl d)
  | projHit _ a _ => exact .projHit (Par.refl a)
  | projMiss hne _ r => exact .projMiss hne (Par.refl r)
  | rule hR =>
    obtain ⟨c, ls, args, rfl, -⟩ := S.shape hR
    exact Par.rule' (ParArgs.refl args) hR
  | pi₁ _ ih => exact .pi ih (Par.refl _)
  | pi₂ _ ih => exact .pi (Par.refl _) ih
  | lam₁ _ ih => exact .lam ih (Par.refl _)
  | lam₂ _ ih => exact .lam (Par.refl _) ih
  | app₁ _ ih => exact .app ih (Par.refl _)
  | app₂ _ ih => exact .app (Par.refl _) ih
  | sigma₁ _ ih => exact .sigma ih (Par.refl _)
  | sigma₂ _ ih => exact .sigma (Par.refl _) ih
  | pair₁ _ ih => exact .pair ih (Par.refl _)
  | pair₂ _ ih => exact .pair (Par.refl _) ih
  | fst₁ _ ih => exact .fst ih
  | snd₁ _ ih => exact .snd ih
  | ident₁ _ ih => exact .ident ih (Par.refl _) (Par.refl _)
  | ident₂ _ ih => exact .ident (Par.refl _) ih (Par.refl _)
  | ident₃ _ ih => exact .ident (Par.refl _) (Par.refl _) ih
  | refl₁ _ ih => exact .reflC ih
  | jelim₀ _ ih => exact .jelim ih (Par.refl _) (Par.refl _) (Par.refl _) (Par.refl _)
  | jelim₁ _ ih => exact .jelim (Par.refl _) ih (Par.refl _) (Par.refl _) (Par.refl _)
  | jelim₂ _ ih => exact .jelim (Par.refl _) (Par.refl _) ih (Par.refl _) (Par.refl _)
  | jelim₃ _ ih => exact .jelim (Par.refl _) (Par.refl _) (Par.refl _) ih (Par.refl _)
  | jelim₄ _ ih => exact .jelim (Par.refl _) (Par.refl _) (Par.refl _) (Par.refl _) ih
  | ann₁ _ ih => exact .ann ih (Par.refl _)
  | ann₂ _ ih => exact .ann (Par.refl _) ih
  | recCons₁ _ ih => exact .recCons ih (Par.refl _)
  | recCons₂ _ ih => exact .recCons (Par.refl _) ih
  | rvalCons₁ _ ih => exact .rvalCons ih (Par.refl _)
  | rvalCons₂ _ ih => exact .rvalCons (Par.refl _) ih
  | proj₁ _ ih => exact .proj ih

section RedStar

open Relation

/-- A unary congruence for many-step reduction. -/
theorem RedStar.lift₁ (F : Term → Term) (hF : ∀ {x y}, S.Red x y → S.Red (F x) (F y))
    {x y : Term} (h : S.RedStar x y) : S.RedStar (F x) (F y) :=
  ReflTransGen.lift F (fun _ _ hxy ↦ hF hxy) x y h

theorem RedStar.pi {A A' B B'} (h₁ : S.RedStar A A') (h₂ : S.RedStar B B') :
    S.RedStar (Term.pi A B) (Term.pi A' B') :=
  (RedStar.lift₁ (fun A ↦ Term.pi A B) Red.pi₁ h₁).trans (RedStar.lift₁ (Term.pi A') Red.pi₂ h₂)

theorem RedStar.lam {A A' b b'} (h₁ : S.RedStar A A') (h₂ : S.RedStar b b') :
    S.RedStar (Term.lam A b) (Term.lam A' b') :=
  (RedStar.lift₁ (fun A ↦ Term.lam A b) Red.lam₁ h₁).trans
    (RedStar.lift₁ (Term.lam A') Red.lam₂ h₂)

theorem RedStar.app {f f' a a'} (h₁ : S.RedStar f f') (h₂ : S.RedStar a a') :
    S.RedStar (Term.app f a) (Term.app f' a') :=
  (RedStar.lift₁ (fun f ↦ Term.app f a) Red.app₁ h₁).trans
    (RedStar.lift₁ (Term.app f') Red.app₂ h₂)

theorem RedStar.sigma {A A' B B'} (h₁ : S.RedStar A A') (h₂ : S.RedStar B B') :
    S.RedStar (Term.sigma A B) (Term.sigma A' B') :=
  (RedStar.lift₁ (fun A ↦ Term.sigma A B) Red.sigma₁ h₁).trans
    (RedStar.lift₁ (Term.sigma A') Red.sigma₂ h₂)

theorem RedStar.pair {a a' b b'} (h₁ : S.RedStar a a') (h₂ : S.RedStar b b') :
    S.RedStar (Term.pair a b) (Term.pair a' b') :=
  (RedStar.lift₁ (fun a ↦ Term.pair a b) Red.pair₁ h₁).trans
    (RedStar.lift₁ (Term.pair a') Red.pair₂ h₂)

theorem RedStar.fst {p p'} (h : S.RedStar p p') : S.RedStar (Term.fst p) (Term.fst p') :=
  RedStar.lift₁ Term.fst Red.fst₁ h

theorem RedStar.snd {p p'} (h : S.RedStar p p') : S.RedStar (Term.snd p) (Term.snd p') :=
  RedStar.lift₁ Term.snd Red.snd₁ h

theorem RedStar.ident {A A' a a' b b'} (h₁ : S.RedStar A A') (h₂ : S.RedStar a a')
    (h₃ : S.RedStar b b') : S.RedStar (Term.ident A a b) (Term.ident A' a' b') :=
  ((RedStar.lift₁ (fun A ↦ Term.ident A a b) Red.ident₁ h₁).trans
    (RedStar.lift₁ (fun a ↦ Term.ident A' a b) Red.ident₂ h₂)).trans
    (RedStar.lift₁ (Term.ident A' a') Red.ident₃ h₃)

theorem RedStar.refl' {a a'} (h : S.RedStar a a') : S.RedStar (Term.refl a) (Term.refl a') :=
  RedStar.lift₁ Term.refl Red.refl₁ h

theorem RedStar.jelim {a a' C C' d d' b b' p p'} (h₀ : S.RedStar a a') (h₁ : S.RedStar C C')
    (h₂ : S.RedStar d d') (h₃ : S.RedStar b b') (h₄ : S.RedStar p p') :
    S.RedStar (Term.jelim a C d b p) (Term.jelim a' C' d' b' p') :=
  ((((RedStar.lift₁ (fun a ↦ Term.jelim a C d b p) Red.jelim₀ h₀).trans
    (RedStar.lift₁ (fun C ↦ Term.jelim a' C d b p) Red.jelim₁ h₁)).trans
    (RedStar.lift₁ (fun d ↦ Term.jelim a' C' d b p) Red.jelim₂ h₂)).trans
    (RedStar.lift₁ (fun b ↦ Term.jelim a' C' d' b p) Red.jelim₃ h₃)).trans
    (RedStar.lift₁ (Term.jelim a' C' d' b') Red.jelim₄ h₄)

theorem RedStar.ann {a a' A A'} (h₁ : S.RedStar a a') (h₂ : S.RedStar A A') :
    S.RedStar (Term.ann a A) (Term.ann a' A') :=
  (RedStar.lift₁ (fun a ↦ Term.ann a A) Red.ann₁ h₁).trans
    (RedStar.lift₁ (Term.ann a') Red.ann₂ h₂)

theorem RedStar.recCons {l A A' R R'} (h₁ : S.RedStar A A') (h₂ : S.RedStar R R') :
    S.RedStar (Term.recCons l A R) (Term.recCons l A' R') :=
  (RedStar.lift₁ (fun A ↦ Term.recCons l A R) Red.recCons₁ h₁).trans
    (RedStar.lift₁ (Term.recCons l A') Red.recCons₂ h₂)

theorem RedStar.rvalCons {l a a' r r'} (h₁ : S.RedStar a a') (h₂ : S.RedStar r r') :
    S.RedStar (Term.rvalCons l a r) (Term.rvalCons l a' r') :=
  (RedStar.lift₁ (fun a ↦ Term.rvalCons l a r) Red.rvalCons₁ h₁).trans
    (RedStar.lift₁ (Term.rvalCons l a') Red.rvalCons₂ h₂)

theorem RedStar.proj {r r' l} (h : S.RedStar r r') : S.RedStar (Term.proj r l) (Term.proj r' l) :=
  RedStar.lift₁ (fun r ↦ Term.proj r l) Red.proj₁ h

/-- Many-step reduction of the head of an application spine. -/
theorem RedStar.mkAppHead {f f' : Term} (h : S.RedStar f f') (args : List Term) :
    S.RedStar (Term.mkApp f args) (Term.mkApp f' args) := by
  induction args generalizing f f' with
  | nil => exact h
  | cons a as ih => exact ih (RedStar.app h ReflTransGen.refl)

/-- Many-step reduction of the arguments of an application spine. -/
theorem RedStar.mkApp {f : Term} : ∀ {args args' : List Term} (hlen : args.length = args'.length),
    (∀ i (hi : i < args.length), S.RedStar args[i] (args'[i]'(hlen ▸ hi))) →
    S.RedStar (Term.mkApp f args) (Term.mkApp f args')
  | [], [], _, _ => ReflTransGen.refl
  | a :: as, a' :: as', hlen, h => by
    simp only [Term.mkApp_cons]
    have h0 : S.RedStar a a' := h 0 (by simp)
    have hlen' : as.length = as'.length := by simpa using hlen
    have hrest : ∀ i (hi : i < as.length), S.RedStar as[i] (as'[i]'(hlen' ▸ hi)) :=
      fun i hi ↦ h (i + 1) (by simpa using Nat.succ_lt_succ hi)
    exact (RedStar.mkAppHead (RedStar.app ReflTransGen.refl h0) as).trans
      (RedStar.mkApp hlen' hrest)

/-- Parallel reduction is contained in many-step reduction. -/
theorem Par.toRedStar {t u : Term} (h : S.Par t u) : S.RedStar t u := by
  induction h with
  | bvar i => exact ReflTransGen.refl
  | sort ℓ => exact ReflTransGen.refl
  | const c ls => exact ReflTransGen.refl
  | pi _ _ ih₁ ih₂ => exact RedStar.pi ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact RedStar.lam ih₁ ih₂
  | app _ _ ih₁ ih₂ => exact RedStar.app ih₁ ih₂
  | sigma _ _ ih₁ ih₂ => exact RedStar.sigma ih₁ ih₂
  | pair _ _ ih₁ ih₂ => exact RedStar.pair ih₁ ih₂
  | fst _ ih => exact RedStar.fst ih
  | snd _ ih => exact RedStar.snd ih
  | ident _ _ _ ih₁ ih₂ ih₃ => exact RedStar.ident ih₁ ih₂ ih₃
  | reflC _ ih => exact RedStar.refl' ih
  | jelim _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ ih₄ => exact RedStar.jelim ih₀ ih₁ ih₂ ih₃ ih₄
  | ann _ _ ih₁ ih₂ => exact RedStar.ann ih₁ ih₂
  | recEmpty _ => exact ReflTransGen.refl
  | recCons _ _ ih₁ ih₂ => exact RedStar.recCons ih₁ ih₂
  | rvalEmpty => exact ReflTransGen.refl
  | rvalCons _ _ ih₁ ih₂ => exact RedStar.rvalCons ih₁ ih₂
  | proj _ ih => exact RedStar.proj ih
  | beta _ _ ih₁ ih₂ =>
    exact (RedStar.app (RedStar.lam ReflTransGen.refl ih₁) ih₂).tail (Red.beta _ _ _)
  | fstPair _ ih => exact (RedStar.fst (RedStar.pair ih ReflTransGen.refl)).tail (Red.fstPair _ _)
  | sndPair _ ih => exact (RedStar.snd (RedStar.pair ReflTransGen.refl ih)).tail (Red.sndPair _ _)
  | annE _ ih => exact (RedStar.ann ih ReflTransGen.refl).tail (Red.annE _ _)
  | jRefl _ ih =>
    exact (RedStar.jelim ReflTransGen.refl ReflTransGen.refl ih ReflTransGen.refl
      ReflTransGen.refl).tail (Red.jRefl _ _ _ _ _)
  | projHit _ ih =>
    exact (RedStar.proj (RedStar.rvalCons ih ReflTransGen.refl)).tail (Red.projHit _ _ _)
  | projMiss hne _ ih =>
    exact (RedStar.proj (RedStar.rvalCons ReflTransGen.refl ih)).tail (Red.projMiss hne _ _)
  | rule hlen _ hR ih => exact (RedStar.mkApp hlen ih).tail (Red.rule hR)

end RedStar

end RuleSet

end Eigenius
