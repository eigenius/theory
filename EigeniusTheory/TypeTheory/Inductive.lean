module

public import EigeniusTheory.TypeTheory.InstRev
public import EigeniusTheory.TypeTheory.Erasure

/-!
# Inductive declarations

Chapter 2, Section 2.6 (`def:mltt-inductive`, `def:mltt-positivity`, `def:mltt-recursor`).

An inductive declaration is data: the family's name, its parameter and index telescopes and
result level, and its constructors, each with an argument telescope whose entries are marked as
non-recursive or recursive, the recursive ones given by their own telescope and the indices of
the occurrence of the family, and with the result indices. Telescopes are contexts, innermost
entry first, each entry typed under the entries after it in the list. The declaration
determines the types of the family, of the constructors, and of the recursor
(`def:mltt-recursor`), and for each constructor the right-hand side of its `ι`-rule as a
template over the parameters, the motive, the minor premises, and the fields, which the rule
instantiates by simultaneous substitution (`instRev`). A declaration records whether its
recursor eliminates into every universe; if so, the level parameters of the recursor are those
of the declaration followed by the elimination level `v`, which the chapter writes first, and
otherwise `v` is `0` (the elimination restriction of `def:mltt-recursor`, whose side condition
admissibility states). Strict positivity (`def:mltt-positivity`) is a predicate on the data;
the typing conditions of admissibility (`def:mltt-admissible`) are stated with the
environment.
-/

@[expose] public section

namespace Eigenius

open Term

namespace Term

/-- `Π` over a telescope, innermost entry first. -/
def pis : List Term → Term → Term
  | [], T => T
  | A :: Γ, T => pis Γ (pi A T)

/-- `λ` over a telescope, innermost entry first. -/
def lams : List Term → Term → Term
  | [], t => t
  | A :: Γ, t => lams Γ (lam A t)

/-- The variables of a telescope of length `n` seen from under `k` further binders, in
application order: `bvar (k + n - 1), …, bvar k`. -/
def varsFrom (k n : Nat) : List Term :=
  (List.range n).reverse.map fun i ↦ bvar (i + k)

/-- Lift a telescope, innermost entry first, by `n` at depth `k` of its base context: every
entry is lifted below the entries before it. -/
def liftTele (n k : Nat) : List Term → List Term
  | [] => []
  | B :: Γ => B.liftN n (k + Γ.length) :: liftTele n k Γ

/-- A telescope is closed at `k` when each entry is closed under the entries before it and
`k` further variables. -/
def TeleClosed : List Term → Nat → Prop
  | [], _ => True
  | B :: Γ, k => ClosedN B (Γ.length + k) ∧ TeleClosed Γ k

/-- The constant `c` occurs in the term. -/
def Mentions (c : Name) : Term → Prop
  | bvar _ | sort _ | recEmpty _ | rvalEmpty => False
  | const c' _ => c' = c
  | pi A B | lam A B | app A B | sigma A B | pair A B | ann A B
  | recCons _ A B | rvalCons _ A B => Mentions c A ∨ Mentions c B
  | fst p | snd p | refl p | proj p _ => Mentions c p
  | ident A a b => Mentions c A ∨ Mentions c a ∨ Mentions c b
  | jelim a C d b p =>
    Mentions c a ∨ Mentions c C ∨ Mentions c d ∨ Mentions c b ∨ Mentions c p

/-- The variable `i` occurs free in the term. -/
def Occurs (i : Nat) : Term → Prop
  | bvar j => j = i
  | sort _ | const _ _ | recEmpty _ | rvalEmpty => False
  | pi A B | lam A B | sigma A B | recCons _ A B => Occurs i A ∨ Occurs (i + 1) B
  | app A B | pair A B | ann A B | rvalCons _ A B => Occurs i A ∨ Occurs i B
  | fst p | snd p | refl p | proj p _ => Occurs i p
  | ident A a b => Occurs i A ∨ Occurs i a ∨ Occurs i b
  | jelim a C d b p => Occurs i a ∨ Occurs i C ∨ Occurs i d ∨ Occurs i b ∨ Occurs i p

/-- The variable `i` of the base context does not occur, on the erasure, in any entry of a
telescope over it, innermost entry first: the entry before `Γ` sees it at `i + Γ.length`. -/
def TeleFree (i : Nat) : List Term → Prop
  | [] => True
  | B :: Γ => ¬ Occurs (i + Γ.length) B.erase ∧ TeleFree i Γ

@[simp] theorem pis_nil (T : Term) : pis [] T = T := rfl
@[simp] theorem pis_cons (A : Term) (Γ : List Term) (T : Term) :
    pis (A :: Γ) T = pis Γ (pi A T) := rfl
@[simp] theorem lams_nil (t : Term) : lams [] t = t := rfl
@[simp] theorem lams_cons (A : Term) (Γ : List Term) (t : Term) :
    lams (A :: Γ) t = lams Γ (lam A t) := rfl
@[simp] theorem varsFrom_length (k n : Nat) : (varsFrom k n).length = n := by simp [varsFrom]
@[simp] theorem liftTele_nil (n k : Nat) : liftTele n k [] = [] := rfl
@[simp] theorem liftTele_cons (n k : Nat) (B : Term) (Γ : List Term) :
    liftTele n k (B :: Γ) = B.liftN n (k + Γ.length) :: liftTele n k Γ := rfl
@[simp] theorem liftTele_length (n k : Nat) : ∀ Γ : List Term, (liftTele n k Γ).length = Γ.length
  | [] => rfl
  | _ :: Γ => by simp [liftTele_length n k Γ]

end Term

/-- An argument of a constructor (`def:mltt-positivity`): non-recursive, with its type, or
recursive, `Π Θ. D p̄ s̄`, given by the telescope `Θ` and the indices `s̄`, both over the
earlier arguments and the parameters. -/
inductive CtorArg where
  | plain (B : Term)
  | recur (tele : List Term) (idx : List Term)

/-- A constructor: its name, its argument telescope, innermost first, and its result indices,
in application order, over the arguments and the parameters. -/
structure Ctor where
  name : Name
  args : List CtorArg
  indices : List Term

/-- An inductive declaration (`def:mltt-inductive`): the family `D`, its recursor, the number
of level parameters, the parameter telescope, the index telescope over the parameters, the
result level, whether the recursor eliminates into every universe (`def:mltt-recursor`), and
the constructors. -/
structure IndDecl where
  name : Name
  recName : Name
  nlevels : Nat
  params : List Term
  indices : List Term
  level : Level
  largeElim : Bool
  ctors : List Ctor

namespace IndDecl

variable (d : IndDecl)

/-- The family at its own level parameters. -/
def self : Term :=
  const d.name (Level.params d.nlevels)

/-- The type of a constructor argument under `nearlier` earlier arguments: a recursive argument
`Π Θ. D p̄ s̄` applies the family to the parameters, seen from under the telescope and the
earlier arguments, and to its indices. -/
def argType (nearlier : Nat) : CtorArg → Term
  | .plain B => B
  | .recur Θ idx =>
      pis Θ (mkApp d.self (varsFrom (Θ.length + nearlier) d.params.length ++ idx))

/-- The types of the arguments of a constructor, innermost first. -/
def argTypes : List CtorArg → List Term
  | [] => []
  | a :: rest => d.argType rest.length a :: argTypes rest

@[simp] theorem argTypes_length : ∀ as : List CtorArg, (d.argTypes as).length = as.length
  | [] => rfl
  | _ :: rest => by simp [argTypes, argTypes_length rest]

/-- The type of the family, `Π Δ_P. Π Δ_I. Sort ℓ`. -/
def familyType : Term :=
  pis d.params (pis d.indices (sort d.level))

/-- The type of a constructor, `Π Δ_P. Π Δ_k. D p̄ t̄_k`. -/
def ctorType (c : Ctor) : Term :=
  pis d.params (pis (d.argTypes c.args)
    (mkApp d.self (varsFrom c.args.length d.params.length ++ c.indices)))

/-- The number of level parameters of the recursor: those of the declaration and, when the
recursor eliminates into every universe, the elimination level. -/
def recLevels : Nat :=
  d.nlevels + if d.largeElim then 1 else 0

/-- The elimination level `v` (`def:mltt-recursor`): the last level parameter of the recursor
when it eliminates into every universe, and `0` otherwise. -/
def elimLevel : Level :=
  if d.largeElim then Level.param d.nlevels else Level.zero

/-- The type of the motive, `Π Δ_I. D p̄ ī → Sort v`, over the parameters. -/
def motiveType : Term :=
  pis d.indices (pi (mkApp d.self (varsFrom d.indices.length d.params.length ++
    varsFrom 0 d.indices.length)) (sort d.elimLevel))

/-- The induction hypotheses of the recursive arguments among `as`, which are the arguments
after `nearlier` earlier ones, outermost first, with `q` hypotheses already formed, innermost
first. The hypothesis for a recursive argument `y : Π Θ. D p̄ s̄` is `Π Θ. C s̄ (y θ̄)`, over
the hypotheses before it, all arguments, the `nC` entries below the arguments (the motive and
the earlier minor premises), and the parameters. -/
def ihTypesFrom (nC : Nat) : List CtorArg → Nat → Nat → List Term
  | [], _, _ => []
  | .plain _ :: rest, nearlier, q => ihTypesFrom nC rest (nearlier + 1) q
  | .recur Θ idx :: rest, nearlier, q =>
      let r := Θ.length
      let ih := pis (liftTele (q + rest.length + 1) 0 (liftTele nC nearlier Θ))
        (mkApp (bvar (r + q + rest.length + 1 + nearlier + nC - 1))
          (idx.map (fun s ↦ (s.liftN nC (r + nearlier)).liftN (q + rest.length + 1) r) ++
            [mkApp (bvar (r + q + rest.length)) (varsFrom 0 r)]))
      ihTypesFrom nC rest (nearlier + 1) (q + 1) ++ [ih]

/-- The minor premise of a constructor with `k₀` minor premises before it
(`def:mltt-recursor`): `Π Δ_k. Π (h_j)_{j ∈ R_k}. C t̄_k (c_k p̄ ȳ)`, over the earlier minor
premises, the motive, and the parameters. -/
def minorType (c : Ctor) (k₀ : Nat) : Term :=
  let nC := k₀ + 1
  let m := c.args.length
  let ihs := IndDecl.ihTypesFrom nC c.args.reverse 0 0
  let Q := ihs.length
  pis (liftTele nC 0 (d.argTypes c.args)) (pis ihs
    (mkApp (bvar (Q + m + k₀))
      (c.indices.map (fun t ↦ (t.liftN nC m).liftN Q 0) ++
        [mkApp (const c.name (Level.params d.nlevels))
          (varsFrom (Q + m + nC) d.params.length ++ varsFrom Q m)])))

/-- The minor premises of the constructors `cs`, with `k₀` before them, innermost first. -/
def minorsFrom : List Ctor → Nat → List Term
  | [], _ => []
  | c :: cs, k₀ => minorsFrom cs (k₀ + 1) ++ [d.minorType c k₀]

/-- The type of the recursor (`def:mltt-recursor`):
`Π Δ_P. Π (C : Π Δ_I. D p̄ ī → Sort v). Π m̄. Π Δ_I. Π (x : D p̄ ī). C ī x`. -/
def recType : Term :=
  let n := d.ctors.length
  let nI := d.indices.length
  pis d.params (pi d.motiveType (pis (d.minorsFrom d.ctors 0)
    (pis (liftTele (n + 1) 0 d.indices)
      (pi (mkApp d.self (varsFrom (nI + n + 1) d.params.length ++ varsFrom 0 nI))
        (mkApp (bvar (1 + nI + n)) (varsFrom 1 nI ++ [bvar 0]))))))

/-- The number of arguments of a redex of the recursor: the parameters, the motive, the minor
premises, the indices, and the major premise. -/
def recArity : Nat :=
  d.params.length + 1 + d.ctors.length + d.indices.length + 1

/-- The induction hypotheses of the `ι`-rule's right-hand side for the recursive arguments
among `as`, after `nearlier` earlier ones, in application order, over the pattern context of
the fields (`m` of them), the minor premises (`n`), the motive, and the parameters: for a
recursive field `y : Π Θ. D p̄ s̄`, the term `λ Θ. rec p̄ C m̄ s̄ (y θ̄)`, with the recursor at
the level parameters of the declaration and the elimination level. -/
def ihTermsFrom (m : Nat) : List CtorArg → Nat → List Term
  | [], _ => []
  | .plain _ :: rest, nearlier => ihTermsFrom m rest (nearlier + 1)
  | .recur Θ idx :: rest, nearlier =>
      let n := d.ctors.length
      let r := Θ.length
      let t := lams (liftTele (rest.length + 1) 0 (liftTele (n + 1) nearlier Θ))
        (mkApp (const d.recName (Level.params d.recLevels))
          (varsFrom (r + m + n + 1) d.params.length ++ [bvar (r + m + n)] ++
            varsFrom (r + m) n ++
            idx.map (fun s ↦ (s.liftN (n + 1) (r + nearlier)).liftN (rest.length + 1) r) ++
            [mkApp (bvar (r + rest.length)) (varsFrom 0 r)]))
      t :: ihTermsFrom m rest (nearlier + 1)

/-- The right-hand side of the `ι`-rule of the constructor `c`, the `k₀`-th, as a template
over the pattern context of its fields, the minor premises, the motive, and the parameters
(`def:mltt-recursor`, Rule `ι`): the minor premise applied to the fields and to the induction
hypotheses. -/
def template (c : Ctor) (k₀ : Nat) : Term :=
  let m := c.args.length
  mkApp (bvar (m + (d.ctors.length - 1 - k₀)))
    (varsFrom 0 m ++ d.ihTermsFrom m c.args.reverse 0)

/-- The length of the pattern context of a template. -/
def patternLength (c : Ctor) : Nat :=
  d.params.length + 1 + d.ctors.length + c.args.length

/-! ### Positivity and closedness -/

/-- Strict positivity of the family in a constructor argument (`def:mltt-positivity`): the
family does not occur in a non-recursive argument, nor in the telescope or the indices of a
recursive one. Occurrences are counted on the erasure: an annotation counts as the term it
annotates. -/
def _root_.Eigenius.CtorArg.Positive (D : Name) : CtorArg → Prop
  | .plain B => ¬ Mentions D B.erase
  | .recur Θ idx => (∀ T ∈ Θ, ¬ Mentions D T.erase) ∧ ∀ s ∈ idx, ¬ Mentions D s.erase

/-- Strict positivity of a declaration: in every constructor, every argument is positive and
the family does not occur in the result indices, on the erasures. -/
def Positive : Prop :=
  ∀ c ∈ d.ctors, (∀ a ∈ c.args, a.Positive d.name) ∧
    ∀ t ∈ c.indices, ¬ Mentions d.name t.erase

/-- The argument is recursive. -/
def _root_.Eigenius.CtorArg.IsRecur : CtorArg → Prop
  | .plain _ => False
  | .recur _ _ => True

/-- A constructor argument does not depend on the variable `i` of its context, on the erasure:
a non-recursive one through its type, a recursive one through its telescope. The indices of a
recursive argument may depend on it. -/
def _root_.Eigenius.CtorArg.FreeOf (i : Nat) : CtorArg → Prop
  | .plain B => ¬ Occurs i B.erase
  | .recur Θ _ => TeleFree i Θ

/-- No argument among `as`, innermost first, depends on a recursive argument before it: the
argument before `rest` sees the `j`-th argument of `rest` as the variable `j`. -/
def argsNondep : List CtorArg → Prop
  | [] => True
  | a :: rest => (∀ (j : Nat) (hj : j < rest.length), rest[j].IsRecur → a.FreeOf j) ∧
      argsNondep rest

/-- The recursive arguments are non-dependent (`def:mltt-admissible`): in every constructor, no
argument type and no telescope of a recursive argument depends on a recursive argument before
it, on the erasure. -/
def Nondep : Prop :=
  ∀ c ∈ d.ctors, argsNondep c.args

/-- The names a declaration binds: the family, the constructors, and the recursor. -/
def names : List Name :=
  d.name :: d.recName :: d.ctors.map Ctor.name

/-- The bound names are pairwise distinct. -/
def NamesDistinct : Prop :=
  d.names.Nodup

/-- Closedness of a constructor argument under `nearlier` earlier arguments and `p`
parameters. -/
def _root_.Eigenius.CtorArg.ClosedAt (p nearlier : Nat) : CtorArg → Prop
  | .plain B => ClosedN B (nearlier + p)
  | .recur Θ idx => TeleClosed Θ (nearlier + p) ∧ ∀ s ∈ idx, ClosedN s (Θ.length + nearlier + p)

/-- Closedness of the arguments of a constructor, innermost first. -/
def argsClosed (p : Nat) : List CtorArg → Prop
  | [] => True
  | a :: rest => a.ClosedAt p rest.length ∧ argsClosed p rest

/-- A closed declaration: every telescope and index is closed in its context. -/
def Closed : Prop :=
  TeleClosed d.params 0 ∧ TeleClosed d.indices d.params.length ∧
  ∀ c ∈ d.ctors, argsClosed d.params.length c.args ∧
    ∀ t ∈ c.indices, ClosedN t (c.args.length + d.params.length)

end IndDecl

end Eigenius
