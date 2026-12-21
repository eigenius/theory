module

public import EigeniusTheory.TypeTheory.SConsistency
public import EigeniusTheory.TypeTheory.Inconsistency

/-!
# The environment of `Unit`, `Bool`, and `Nat`

Chapter 2, Section 2.6 (`def:mltt-inductive`, `def:mltt-admissible`, `def:mltt-recursor`) and
Section 2.9.3 (`thm:mltt-declarative-consistency`).

The data families `Unit` with the constructor `unit`, `Bool` with `tt` and `ff`, and `Nat` with
`zero` and `succ (n : Nat)`, a recursive argument, each in `Set` and eliminating into every
universe, declared one after the other. `Bool` is the declaration of `prop:mltt-pi-large-elim`
(`Inconsistency.lean`), whose environment the well-formedness judgment rejects: there the
large elimination of the proposition `Two`, beside the axiom of proof irrelevance, inhabits
`False`. The environment here is well formed (`dataEnv_wf`), with the declarative derivations of
`def:mltt-admissible` written out, and checked by the kernel over its prefixes
(`dataEnv_kchecked`), with the derivations in K₁. So,
relative to a chain of Grothendieck universes, no closed term of the declarative system has the
type `Π P:Prop. P` in it (`HasType.consistency_data`): the consistency theorems cover data
families with several constructors and with recursive arguments, declared over earlier inductive
declarations.
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-- `Unit : Set` with the constructor `unit`. -/
def unitDecl : IndDecl where
  name := "Unit"
  recName := "recUnit"
  nlevels := 0
  params := []
  indices := []
  level := .succ .zero
  largeElim := true
  ctors := [{ name := "unit", args := [], indices := [] }]

/-- `Nat : Set` with the constructors `zero` and `succ (n : Nat)`, a recursive argument. -/
def natDecl : IndDecl where
  name := "Nat"
  recName := "recNat"
  nlevels := 0
  params := []
  indices := []
  level := .succ .zero
  largeElim := true
  ctors := [{ name := "zero", args := [], indices := [] },
    { name := "succ", args := [.recur [] []], indices := [] }]

/-- The environment that declares `Unit`, `Bool`, and `Nat`, in this order. -/
def dataEnv : Env := [.ind unitDecl, .ind boolDecl, .ind natDecl]

namespace DataDecls

/-! ### Constructors without arguments -/

section NoArgs

variable {E : Env} {d : IndDecl}

/-- A constructor without arguments and indices of a declaration without parameters and
indices is typed over the family. -/
theorem ctorTyped_nil (hp : d.params = []) (hi : d.indices = []) {c : Ctor} (ha : c.args = [])
    (hc : c.indices = []) : d.CtorTyped E c := by
  obtain ⟨n, as, idx⟩ := c
  subst ha hc
  refine ⟨?_, ⟨by simp, fun i hi ↦ by simp at hi⟩, by simp [hi], trivial⟩
  rw [hp]
  exact .empty

/-- The kernel's typing of a constructor without arguments and indices of a declaration without
parameters and indices. -/
theorem kctorTyped_nil (hp : d.params = []) (hi : d.indices = []) {c : Ctor} (ha : c.args = [])
    (hc : c.indices = []) : d.KCtorTyped E c := by
  obtain ⟨n, as, idx⟩ := c
  subst ha hc
  refine ⟨?_, ⟨by simp, fun i hi ↦ by simp at hi⟩, by simp [hi], trivial⟩
  rw [hp]
  exact .nil

end NoArgs

/-! ### `succ` -/

/-- The family type of `Nat`. -/
theorem natDecl_familyType : natDecl.familyType = sort (.succ .zero) := rfl

/-- The argument of `succ` has the type `Nat`. -/
theorem natDecl_argTypes_succ : natDecl.argTypes [.recur [] []] = [const "Nat" []] := rfl

theorem withFamily_type? {E : Env} (hE : E.find? "Nat" = none) :
    (natDecl.withFamily E).type? "Nat" = some (0, natDecl.familyType) := by
  simp [IndDecl.withFamily, Env.type?, Env.find?_append_singleton, hE, Decl.names,
    Decl.typeOf?, natDecl]

/-- `Nat` is a type over the family, in the declarative system. -/
theorem nat_typed {E : Env} (hD : E.type? "Nat" = some (0, natDecl.familyType)) :
    HasType E E.rules 0 [] (const "Nat" []) (sort (.succ .zero)) :=
  .const .empty hD rfl (by simp)

/-- `Nat` is a type over the family, in K₁. -/
theorem kinf_nat {E : Env} {Γ : Ctx} (hD : E.type? "Nat" = some (0, natDecl.familyType)) :
    Inf E E.rules 0 true Γ (const "Nat" []) (sort (.succ .zero)) :=
  .const hD rfl (by simp)

theorem succ_ctorTyped {E : Env} (hD : (natDecl.withFamily E).type? "Nat" =
    some (0, natDecl.familyType)) :
    natDecl.CtorTyped (natDecl.withFamily E) ⟨"succ", [.recur [] []], []⟩ :=
  ⟨.ext (nat_typed hD), ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl,
    ⟨⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩, trivial⟩⟩

theorem succ_kctorTyped {E : Env} (hD : (natDecl.withFamily E).type? "Nat" =
    some (0, natDecl.familyType)) :
    natDecl.KCtorTyped (natDecl.withFamily E) ⟨"succ", [.recur [] []], []⟩ :=
  ⟨.cons .nil ⟨_, _, kinf_nat hD, .sort (RuleSet.DefEq.refl _) (by decide)⟩,
    ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl, ⟨⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩, trivial⟩⟩

end DataDecls

open DataDecls

/-! ### Admissibility and the kernel's checks -/

/-- `Unit` is admissible in every environment. -/
theorem unitDecl_admissible (E : Env) : unitDecl.Admissible E where
  positive := by simp [IndDecl.Positive, unitDecl]
  nondep := by simp [IndDecl.Nondep, unitDecl, IndDecl.argsNondep]
  family := ⟨_, .sort .empty (by decide)⟩
  ctors c hc := by
    simp only [unitDecl, List.mem_singleton] at hc
    subst hc
    exact ctorTyped_nil rfl rfl rfl rfl
  universes c hc := by
    simp only [unitDecl, List.mem_singleton] at hc
    subst hc
    trivial
  elim _ := Or.inl (le_refl _)

/-- The kernel checks `Unit` over every environment. -/
theorem unitDecl_kchecked (E : Env) : unitDecl.KChecked E where
  family := ⟨_, _, .sort (by decide), .sort (RuleSet.DefEq.refl _) (by decide)⟩
  ctors c hc := by
    simp only [unitDecl, List.mem_singleton] at hc
    subst hc
    exact kctorTyped_nil rfl rfl rfl rfl
  universes c hc := by
    simp only [unitDecl, List.mem_singleton] at hc
    subst hc
    trivial
  elim _ := Or.inl (le_refl _)

/-- `Bool` is admissible in every environment. -/
theorem boolDecl_admissible (E : Env) : boolDecl.Admissible E where
  positive := by simp [IndDecl.Positive, boolDecl]
  nondep := by simp [IndDecl.Nondep, boolDecl, IndDecl.argsNondep]
  family := ⟨_, .sort .empty (by decide)⟩
  ctors c hc := by
    simp only [boolDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ctorTyped_nil rfl rfl rfl rfl
  universes c hc := by
    simp only [boolDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> trivial
  elim _ := Or.inl (le_refl _)

/-- The kernel checks `Bool` over every environment. -/
theorem boolDecl_kchecked (E : Env) : boolDecl.KChecked E where
  family := ⟨_, _, .sort (by decide), .sort (RuleSet.DefEq.refl _) (by decide)⟩
  ctors c hc := by
    simp only [boolDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact kctorTyped_nil rfl rfl rfl rfl
  universes c hc := by
    simp only [boolDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> trivial
  elim _ := Or.inl (le_refl _)

/-- `Nat` is admissible in every environment that does not declare it: the argument of `succ`
is the family itself, a recursive argument at the result level. -/
theorem natDecl_admissible {E : Env} (hE : E.find? "Nat" = none) : natDecl.Admissible E where
  positive := by simp [IndDecl.Positive, natDecl, CtorArg.Positive]
  nondep := by simp [IndDecl.Nondep, natDecl, IndDecl.argsNondep]
  family := ⟨_, .sort .empty (by decide)⟩
  ctors c hc := by
    simp only [natDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ctorTyped_nil rfl rfl rfl rfl
    · exact succ_ctorTyped (withFamily_type? hE)
  universes c hc := by
    simp only [natDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · trivial
    · exact ⟨⟨_, nat_typed (withFamily_type? hE), Or.inl (le_refl _)⟩, trivial⟩
  elim _ := Or.inl (le_refl _)

/-- The kernel checks `Nat` over every environment that does not declare it. -/
theorem natDecl_kchecked {E : Env} (hE : E.find? "Nat" = none) : natDecl.KChecked E where
  family := ⟨_, _, .sort (by decide), .sort (RuleSet.DefEq.refl _) (by decide)⟩
  ctors c hc := by
    simp only [natDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact kctorTyped_nil rfl rfl rfl rfl
    · exact succ_kctorTyped (withFamily_type? hE)
  universes c hc := by
    simp only [natDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · trivial
    · exact ⟨⟨_, _, kinf_nat (withFamily_type? hE), .sort (RuleSet.DefEq.refl _) trivial,
        Or.inl (le_refl _)⟩, trivial⟩
  elim _ := Or.inl (le_refl _)

/-! ### The environment -/

/-- The environment of `Unit`, `Bool`, and `Nat` is well formed. -/
theorem dataEnv_wf : dataEnv.WF := by
  have h₁ : Env.WF ([] ++ [Decl.ind unitDecl]) :=
    .ind .empty (fun c _ ↦ by simp [Env.find?])
      (by simp [IndDecl.NamesDistinct, IndDecl.names, unitDecl]) (unitDecl_admissible [])
  have h₂ : Env.WF ([Decl.ind unitDecl] ++ [Decl.ind boolDecl]) :=
    .ind h₁ (fun c hc ↦ by
      simp only [boolDecl, IndDecl.names, List.map, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> rfl)
      (by simp [IndDecl.NamesDistinct, IndDecl.names, boolDecl]) (boolDecl_admissible _)
  exact .ind h₂ (fun c hc ↦ by
      simp only [natDecl, IndDecl.names, List.map, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> rfl)
    (by simp [IndDecl.NamesDistinct, IndDecl.names, natDecl]) (natDecl_admissible rfl)

/-- The environment of `Unit`, `Bool`, and `Nat` is checked by the kernel, each declaration over
the ones before it. -/
theorem dataEnv_kchecked : dataEnv.KChecked :=
  .ind (E := [.ind unitDecl, .ind boolDecl])
    (.ind (E := [.ind unitDecl]) (.ind (E := []) .empty (unitDecl_kchecked []))
      (boolDecl_kchecked _))
    (natDecl_kchecked rfl)

/-- Theorem `thm:mltt-declarative-consistency` for the environment of `Unit`, `Bool`, and
`Nat`, relative to a chain of Grothendieck universes: no closed term of the declarative system
has the type `Π P:Prop. P`. -/
theorem HasType.consistency_data
    (hV : ∃ V : Nat → ZFSet.{u}, (∀ n, IsGrothendieck (V n)) ∧ ∀ n, V n ∈ V (n + 1))
    (U : Nat) (a : Term) :
    ¬ HasType dataEnv dataEnv.rules U [] a (.pi (.sort .zero) (.bvar 0)) :=
  HasType.consistency_of_checked hV dataEnv_wf dataEnv_kchecked
    (fun c n A h ↦ by simp [dataEnv] at h) U a

end Eigenius
