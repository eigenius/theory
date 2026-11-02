module

public import Mathlib.Data.Finset.Basic
public import EigeniusTheory.Justification.Terms

/-!
# The kernel interface of Chapter 3

Chapter 3, Sections 3.4 and 3.5 (`def:jl-leaf-cs`, the conventions opening `sec:jl-evidence`).

The evidence function of Chapter 3 inspects closed propositions of the kernel type theory up to
definitional equality, reads implications and universal propositions off weak-head normal forms, and
type-checks instance terms. This is an interface: `PropositionSystem` records the data the chapter
uses and the two closure properties of provability that the factivity theorem needs, and the kernel
of Chapter 2 is an instance (`kernelPS` in `KernelInstance`). Propositions are a type whose equality
is definitional equality, which is the chapter's convention that propositions are taken up to `≡`;
the rule Conv of `def:jl-rules` is therefore absorbed.
-/

@[expose] public section

namespace Eigenius

/-- The kernel data on which Chapter 3 depends: closed propositions up to definitional equality,
the weak-head destructors for implications and universal propositions, typing of instance
terms, and provability with its closure under application and instantiation. -/
structure PropositionSystem where
  /-- Closed propositions up to definitional equality. -/
  Prp : Type
  [decEq : DecidableEq Prp]
  /-- Closed terms of the kernel; `JTerm.inst` carries their codes. -/
  Term : Type
  /-- Types of the kernel. -/
  Ty : Type
  /-- `impl? P = some (A, B)` iff the weak-head normal form of `P` is the implication
  `A ⇒ B`. -/
  impl? : Prp → Option (Prp × Prp)
  /-- `pi? P = some (T, B)` iff the weak-head normal form of `P` is `Π x:T. B x`, where `B a`
  is the instance `B[a/x]`. -/
  pi? : Prp → Option (Ty × (Term → Prp))
  /-- `Σ ⊢ a : T`. -/
  HasType : Term → Ty → Prop
  [decHasType : ∀ a T, Decidable (HasType a T)]
  /-- `P` has a kernel proof. -/
  Provable : Prp → Prop
  /-- Proofs of `A ⇒ B` and of `A` give a proof of `B`. -/
  provable_app : ∀ {P A B : Prp}, impl? P = some (A, B) → Provable P → Provable A → Provable B
  /-- A proof of `Π x:T. B` and an instance `a : T` give a proof of `B[a/x]`. -/
  provable_inst : ∀ {P : Prp} {T : Ty} {B : Term → Prp} {a : Term},
    pi? P = some (T, B) → Provable P → HasType a T → Provable (B a)

attribute [instance] PropositionSystem.decEq PropositionSystem.decHasType

/-- A constant specification over the kernel `K` (`def:jl-leaf-cs`): the admitted leaves and
their propositions. (CS1) is the type of `cs`, (CS2) is `res_unique`, and (CS3) is
`ver_provable`. -/
structure ConstantSpec (K : PropositionSystem) (Name : Type) where
  /-- The proposition of an admitted leaf. -/
  cs : Leaf Name → Option K.Prp
  /-- Each resource carries one proposition. -/
  res_unique : ∀ (k k' : LeafKind) (r : Name) (P P' : K.Prp),
    cs (k, r) = some P → cs (k', r) = some P' → P = P'
  /-- A verified leaf has a checked proof. -/
  ver_provable : ∀ (r : Name) (P : K.Prp), cs (.ver, r) = some P → K.Provable P

namespace ConstantSpec

variable {K : PropositionSystem} {Name : Type} (C : ConstantSpec K Name)

/-- A leaf is admitted when the specification assigns it a proposition. -/
def Admitted (l : Leaf Name) : Prop :=
  (C.cs l).isSome

theorem admitted_of_eq_some {l : Leaf Name} {P : K.Prp} (h : C.cs l = some P) : C.Admitted l := by
  simp [Admitted, h]

end ConstantSpec

end Eigenius
