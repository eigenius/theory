module

/-!
# Justification terms

Chapter 3, Section 3.4 (`def:jl-jterm`). `JTerm` is the first-order inductive type of
justification terms over a type `Name` of resource names and a type `Code` of codes: leaves for
declared, observed, and verified resources; application; sum; and instantiation at a code.

The terms are Curry-style: a term carries no proposition. The propositions a term justifies are
decided by the evidence function of Section 3.5, in `EigeniusTheory.Justification.Evidence`.
-/

@[expose] public section

namespace Eigenius

/-- The kind of a leaf: declared, observed, or verified (`def:jl-jterm`). -/
inductive LeafKind : Type
  | decl
  | obs
  | ver
  deriving DecidableEq, Repr

/-- A leaf, `kind(λ)` with its resource `res(λ)` (`def:jl-jterm`). -/
abbrev Leaf (Name : Type) : Type :=
  LeafKind × Name

namespace Leaf

variable {Name : Type}

/-- `kind(λ)`. -/
abbrev kind (l : Leaf Name) : LeafKind :=
  l.1

/-- `res(λ)`. -/
abbrev res (l : Leaf Name) : Name :=
  l.2

end Leaf

/-- Justification terms over resource names `Name` and codes `Code` (`def:jl-jterm`). -/
inductive JTerm (Name Code : Type) : Type
  /-- The agent responsible for `r` asserted the proposition of `r`. -/
  | decl (r : Name)
  /-- A recording `r` occurred, with the proposition that describes it. -/
  | obs (r : Name)
  /-- A checked proof of the proposition of `r` exists. -/
  | ver (r : Name)
  /-- Application: `s` justifies an implication and `t` its antecedent. -/
  | app (s t : JTerm Name Code)
  /-- Sum, with arbitrary summands. -/
  | sum (s t : JTerm Name Code)
  /-- Instantiation of a universal proposition at the instance coded by `a`. -/
  | inst (j : JTerm Name Code) (a : Code)
  deriving DecidableEq, Repr

namespace JTerm

variable {Name Code : Type}

/-- The leaf term of a leaf. -/
def ofLeaf : Leaf Name → JTerm Name Code
  | (.decl, r) => decl r
  | (.obs, r) => obs r
  | (.ver, r) => ver r

/-- The kind and resource of a leaf, or `none` for a compound term. -/
def leaf? : JTerm Name Code → Option (Leaf Name)
  | decl r => some (.decl, r)
  | obs r => some (.obs, r)
  | ver r => some (.ver, r)
  | app _ _ | sum _ _ | inst _ _ => none

@[simp]
theorem leaf?_ofLeaf (l : Leaf Name) : (ofLeaf l : JTerm Name Code).leaf? = some l := by
  rcases l with ⟨k, r⟩
  cases k <;> rfl

/-- A term is a leaf when it is `decl`, `obs`, or `ver`. -/
def IsLeaf (j : JTerm Name Code) : Prop :=
  j.leaf?.isSome

/-- The leaves occurring in a term, in left-to-right order, with multiplicity. -/
def leaves : JTerm Name Code → List (Leaf Name)
  | decl r => [(.decl, r)]
  | obs r => [(.obs, r)]
  | ver r => [(.ver, r)]
  | app s t => s.leaves ++ t.leaves
  | sum s t => s.leaves ++ t.leaves
  | inst j _ => j.leaves

/-- The resources occurring in a term. -/
def resources (j : JTerm Name Code) : List Name :=
  j.leaves.map Leaf.res

@[simp] theorem leaves_decl (r : Name) : (decl r : JTerm Name Code).leaves = [(.decl, r)] := rfl

@[simp] theorem leaves_obs (r : Name) : (obs r : JTerm Name Code).leaves = [(.obs, r)] := rfl

@[simp] theorem leaves_ver (r : Name) : (ver r : JTerm Name Code).leaves = [(.ver, r)] := rfl

@[simp] theorem leaves_app (s t : JTerm Name Code) : (app s t).leaves = s.leaves ++ t.leaves := rfl

@[simp] theorem leaves_sum (s t : JTerm Name Code) : (sum s t).leaves = s.leaves ++ t.leaves := rfl

@[simp] theorem leaves_inst (j : JTerm Name Code) (a : Code) : (inst j a).leaves = j.leaves := rfl

@[simp]
theorem leaves_ofLeaf (l : Leaf Name) : (ofLeaf l : JTerm Name Code).leaves = [l] := by
  rcases l with ⟨k, r⟩
  cases k <;> rfl

/-- Every term has at least one leaf. -/
theorem leaves_ne_nil (j : JTerm Name Code) : j.leaves ≠ [] := by
  induction j with
  | decl r => simp
  | obs r => simp
  | ver r => simp
  | app s t ihs iht => simp [ihs]
  | sum s t ihs iht => simp [ihs]
  | inst j a ih => simpa using ih

end JTerm

end Eigenius
