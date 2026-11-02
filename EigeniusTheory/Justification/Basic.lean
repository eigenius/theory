module

public import Mathlib.Data.Set.Basic
public import Mathlib.Order.SetNotation

/-!
# The basic systems

Chapter 3, Section 3.2 (`def:jl-language`, `def:jl-axioms`, `def:jl-hierarchy`, `def:jl-cs`,
`def:jl-evidence-function`, `def:jl-mkrtychev`, `def:jl-fitting`, `thm:jl-minimal-evidence`,
`thm:jl-minimal-characterizes`).

The propositional justification logics `J`, `J4`, `JT`, and `LP` over a constant specification:
their language, Hilbert systems, evidence functions, and Mkrtychev and Fitting models. A
tautology is a formula true under every valuation of the letters and of the justification
assertions read as atoms. Soundness for Mkrtychev models is proved; completeness
(`thm:jl-completeness-cited`) is cited, and `thm:jl-minimal-characterizes` is proved relative to
it: the least evidence function respecting the constant specification decides `L_CS ⊢ t : F`
for `L` among `J` and `J4`.
-/

@[expose] public section

namespace Eigenius

/-! ### Language -/

/-- The justification terms of the basic systems (`def:jl-language`): constants, variables,
application `s · t`, sum `s + t`, and the checker `!t`. -/
inductive BTerm (Const Var : Type) : Type
  /-- A justification constant. -/
  | const (c : Const)
  /-- A justification variable. -/
  | var (x : Var)
  /-- Application `s · t`. -/
  | app (s t : BTerm Const Var)
  /-- Sum `s + t`. -/
  | sum (s t : BTerm Const Var)
  /-- The checker `!t`, of `J4` and `LP`. -/
  | chk (t : BTerm Const Var)

/-- The formulas of the basic systems (`def:jl-language`): letters, `⊥`, implication, and the
justification assertion `t : F`. -/
inductive BFormula (Const Var Letter : Type) : Type
  /-- A propositional letter. -/
  | letter (p : Letter)
  /-- Falsity. -/
  | bot
  /-- Implication `F ⇒ G`. -/
  | impl (F G : BFormula Const Var Letter)
  /-- The justification assertion `t : F`. -/
  | just (t : BTerm Const Var) (F : BFormula Const Var Letter)

variable {Const Var Letter : Type}

namespace BTerm

/-- The constants occurring in a term. -/
def consts : BTerm Const Var → List Const
  | const c => [c]
  | var _ => []
  | app s t => s.consts ++ t.consts
  | sum s t => s.consts ++ t.consts
  | chk t => t.consts

end BTerm

namespace BFormula

/-- The constants occurring in a formula. -/
def consts : BFormula Const Var Letter → List Const
  | letter _ => []
  | bot => []
  | impl F G => F.consts ++ G.consts
  | just t F => t.consts ++ F.consts

/-- Truth under a valuation `V` of the letters and an assignment `E` of formula sets to terms,
with `t : F` true iff `F ∈ E(t)`: the truth clauses of a Mkrtychev model (`def:jl-mkrtychev`). -/
def Sat (V : Letter → Prop) (E : BTerm Const Var → Set (BFormula Const Var Letter)) :
    BFormula Const Var Letter → Prop
  | letter p => V p
  | bot => False
  | impl F G => Sat V E F → Sat V E G
  | just t F => F ∈ E t

/-- A classical propositional tautology (`A0` of `def:jl-axioms`): true under every valuation of
the letters and of the justification assertions read as atoms. -/
def IsTaut (F : BFormula Const Var Letter) : Prop :=
  ∀ (V : Letter → Prop) (E : BTerm Const Var → Set (BFormula Const Var Letter)), Sat V E F

end BFormula

/-! ### The hierarchy -/

/-- A basic system (`def:jl-hierarchy`): whether positive introspection (`J4`, `LP`) and
factivity (`JT`, `LP`) are axioms. -/
structure BasicSystem where
  /-- Positive introspection `t : F ⇒ !t : (t : F)`. -/
  chk : Bool
  /-- Factivity `t : F ⇒ F`. -/
  factive : Bool

namespace BasicSystem

/-- `J`: Application and Sum. -/
def J : BasicSystem := ⟨false, false⟩

/-- `J4`: `J` with positive introspection. -/
def J4 : BasicSystem := ⟨true, false⟩

/-- `JT`: `J` with factivity. -/
def JT : BasicSystem := ⟨false, true⟩

/-- `LP`: `J4` with factivity. -/
def LP : BasicSystem := ⟨true, true⟩

end BasicSystem

/-- The axiom schemata of a basic system (`def:jl-axioms`). -/
inductive IsAxiom (L : BasicSystem) : BFormula Const Var Letter → Prop
  /-- `A0`: all instances of classical propositional tautologies. -/
  | taut {F : BFormula Const Var Letter} : F.IsTaut → IsAxiom L F
  /-- Application: `s : (F ⇒ G) ⇒ (t : F ⇒ s · t : G)`. -/
  | app (s t : BTerm Const Var) (F G : BFormula Const Var Letter) :
      IsAxiom L (.impl (.just s (.impl F G)) (.impl (.just t F) (.just (.app s t) G)))
  /-- Sum, left: `s : F ⇒ (s + t) : F`. -/
  | sumL (s t : BTerm Const Var) (F : BFormula Const Var Letter) :
      IsAxiom L (.impl (.just s F) (.just (.sum s t) F))
  /-- Sum, right: `t : F ⇒ (s + t) : F`. -/
  | sumR (s t : BTerm Const Var) (F : BFormula Const Var Letter) :
      IsAxiom L (.impl (.just t F) (.just (.sum s t) F))
  /-- Positive introspection, in `J4` and `LP`: `t : F ⇒ !t : (t : F)`. -/
  | chk (t : BTerm Const Var) (F : BFormula Const Var Letter) :
      L.chk = true → IsAxiom L (.impl (.just t F) (.just (.chk t) (.just t F)))
  /-- Factivity, in `JT` and `LP`: `t : F ⇒ F`. -/
  | factive (t : BTerm Const Var) (F : BFormula Const Var Letter) :
      L.factive = true → IsAxiom L (.impl (.just t F) F)

/-- A constant specification for `L` (`def:jl-cs`): a set of formulas `cₙ : ⋯ : c₁ : A` with `A`
an axiom, closed under suffixes. -/
structure ConstantSpecification (L : BasicSystem) (Const Var Letter : Type) where
  /-- The formulas of the specification. -/
  cs : Set (BFormula Const Var Letter)
  /-- Each member is `c : G` with `G` an axiom or itself a member. -/
  mem_just : ∀ F ∈ cs, ∃ (c : Const) (G : BFormula Const Var Letter),
    F = .just (.const c) G ∧ (IsAxiom L G ∨ G ∈ cs)

namespace ConstantSpecification

variable {L : BasicSystem} (CS : ConstantSpecification L Const Var Letter)

/-- Axiomatically appropriate (`def:jl-cs`): every axiom and every member is justified by some
constant. -/
def Appropriate : Prop :=
  (∀ A : BFormula Const Var Letter, IsAxiom L A → ∃ c : Const, .just (.const c) A ∈ CS.cs) ∧
    ∀ F ∈ CS.cs, ∃ c : Const, .just (.const c) F ∈ CS.cs

/-- Total (`def:jl-cs`): `c : A` for every constant `c` and every axiom `A`. -/
def Total : Prop :=
  ∀ (c : Const) (A : BFormula Const Var Letter), IsAxiom L A → .just (.const c) A ∈ CS.cs

/-- A member `c : A` is self-referential when `c` occurs in `A` (`def:jl-cs`). -/
def SelfReferential (F : BFormula Const Var Letter) : Prop :=
  F ∈ CS.cs ∧ ∃ (c : Const) (A : BFormula Const Var Letter), F = .just (.const c) A ∧ c ∈ A.consts

end ConstantSpecification

/-- Derivability in `L_CS` (`def:jl-axioms`, `def:jl-hierarchy`): the axioms, modus ponens, and
axiom necessitation for the members of the constant specification. `J₀` is the instance with the
empty specification. -/
inductive BDerivable (L : BasicSystem) (CS : ConstantSpecification L Const Var Letter) :
    BFormula Const Var Letter → Prop
  /-- An axiom. -/
  | ax {F : BFormula Const Var Letter} : IsAxiom L F → BDerivable L CS F
  /-- Modus ponens. -/
  | mp {F G : BFormula Const Var Letter} :
      BDerivable L CS (.impl F G) → BDerivable L CS F → BDerivable L CS G
  /-- Axiom necessitation: `c : A` for `c : A ∈ CS`. -/
  | nec {F : BFormula Const Var Letter} : F ∈ CS.cs → BDerivable L CS F

/-! ### Semantics -/

/-- An evidence function for `L` (`def:jl-evidence-function`): closed under (E1) application,
(E2) sum, and, for `J4` and `LP`, (E3) the checker. -/
structure EvidenceFunction (L : BasicSystem) (Const Var Letter : Type) where
  /-- The formulas justified by a term. -/
  E : BTerm Const Var → Set (BFormula Const Var Letter)
  /-- (E1): `F ⇒ G ∈ E(s)` and `F ∈ E(t)` give `G ∈ E(s · t)`. -/
  app : ∀ (s t : BTerm Const Var) (F G : BFormula Const Var Letter),
    .impl F G ∈ E s → F ∈ E t → G ∈ E (.app s t)
  /-- (E2): `E(s) ∪ E(t) ⊆ E(s + t)`. -/
  sum : ∀ s t : BTerm Const Var, E s ∪ E t ⊆ E (.sum s t)
  /-- (E3), for `J4` and `LP`: `F ∈ E(t)` gives `t : F ∈ E(!t)`. -/
  chk : L.chk = true → ∀ (t : BTerm Const Var) (F : BFormula Const Var Letter),
    F ∈ E t → .just t F ∈ E (.chk t)

namespace EvidenceFunction

variable {L : BasicSystem}

/-- The evidence function respects `CS` when `c : A ∈ CS` implies `A ∈ E(c)`
(`def:jl-evidence-function`). -/
def Respects (Ev : EvidenceFunction L Const Var Letter)
    (CS : ConstantSpecification L Const Var Letter) : Prop :=
  ∀ (c : Const) (A : BFormula Const Var Letter), .just (.const c) A ∈ CS.cs → A ∈ Ev.E (.const c)

end EvidenceFunction

/-- A Mkrtychev model for `L_CS` (`def:jl-mkrtychev`): a valuation of the letters and an evidence
function respecting `CS`, factive for `JT` and `LP`. Truth is `BFormula.Sat`. -/
structure MkrtychevModel (L : BasicSystem) (CS : ConstantSpecification L Const Var Letter) where
  /-- The valuation of the letters. -/
  V : Letter → Prop
  /-- The evidence function. -/
  Ev : EvidenceFunction L Const Var Letter
  /-- The evidence function respects `CS`. -/
  respects : Ev.Respects CS
  /-- Factivity, for `JT` and `LP`: `F ∈ E(t)` implies that `F` is true. -/
  factive : L.factive = true → ∀ (t : BTerm Const Var) (F : BFormula Const Var Letter),
    F ∈ Ev.E t → BFormula.Sat V Ev.E F

namespace MkrtychevModel

variable {L : BasicSystem} {CS : ConstantSpecification L Const Var Letter}

/-- `M ⊨ F`. -/
def Sat (M : MkrtychevModel L CS) (F : BFormula Const Var Letter) : Prop :=
  BFormula.Sat M.V M.Ev.E F

/-- Every axiom holds in every Mkrtychev model. -/
theorem sat_of_isAxiom (M : MkrtychevModel L CS) {F : BFormula Const Var Letter}
    (h : IsAxiom L F) : M.Sat F := by
  cases h with
  | taut ht => exact ht M.V M.Ev.E
  | app s t F G => exact fun hs ht ↦ M.Ev.app s t F G hs ht
  | sumL s t F => exact fun hs ↦ M.Ev.sum s t (Or.inl hs)
  | sumR s t F => exact fun ht ↦ M.Ev.sum s t (Or.inr ht)
  | chk t F hL => exact fun ht ↦ M.Ev.chk hL t F ht
  | factive t F hL => exact fun ht ↦ M.factive hL t F ht

/-- Soundness for Mkrtychev models (the easy half of `thm:jl-completeness-cited`): everything
derivable in `L_CS` holds in every Mkrtychev model for `L_CS`. -/
theorem sat_of_derivable (M : MkrtychevModel L CS) {F : BFormula Const Var Letter}
    (h : BDerivable L CS F) : M.Sat F := by
  induction h with
  | ax hA => exact M.sat_of_isAxiom hA
  | mp _ _ ihFG ihF => exact ihFG ihF
  | nec hF =>
    obtain ⟨c, G, rfl, -⟩ := CS.mem_just _ hF
    exact M.respects c G hF

end MkrtychevModel

/-- A Fitting model (`def:jl-fitting`): a Kripke frame, a valuation, and an evidence function
indexed by worlds, with the closure conditions at each world and, where the system has positive
introspection, monotone along the accessibility relation. -/
structure FittingModel (L : BasicSystem) (CS : ConstantSpecification L Const Var Letter) where
  /-- The worlds. -/
  W : Type
  /-- Accessibility. -/
  R : W → W → Prop
  /-- The valuation of the letters at each world. -/
  V : W → Letter → Prop
  /-- The evidence function at each world. -/
  Ev : W → EvidenceFunction L Const Var Letter
  /-- Each evidence function respects `CS`. -/
  respects : ∀ w, (Ev w).Respects CS
  /-- Monotonicity along `R`, where the system has positive introspection. -/
  mono : L.chk = true → ∀ w v, R w v → ∀ t, (Ev w).E t ⊆ (Ev v).E t

namespace FittingModel

variable {L : BasicSystem} {CS : ConstantSpecification L Const Var Letter}

/-- `w ⊨ F` (`def:jl-fitting`): `t : F` holds at `w` iff `F ∈ E(t, w)` and `F` holds at every
accessible world. -/
def Sat (M : FittingModel L CS) (w : M.W) : BFormula Const Var Letter → Prop
  | .letter p => M.V w p
  | .bot => False
  | .impl F G => M.Sat w F → M.Sat w G
  | .just t F => F ∈ (M.Ev w).E t ∧ ∀ v, M.R w v → M.Sat v F

end FittingModel

/-! ### The minimal evidence function -/

namespace EvidenceFunction

variable {L : BasicSystem} (CS : ConstantSpecification L Const Var Letter)

/-- The least evidence function respecting `CS` (Lemma `thm:jl-minimal-evidence`): the pointwise
intersection of all evidence functions respecting `CS`. -/
def minimal : EvidenceFunction L Const Var Letter where
  E t := {F | ∀ Ev : EvidenceFunction L Const Var Letter, Ev.Respects CS → F ∈ Ev.E t}
  app s t F G hFG hF Ev hEv := Ev.app s t F G (hFG Ev hEv) (hF Ev hEv)
  sum s t _ hF Ev hEv := Ev.sum s t (hF.imp (· Ev hEv) (· Ev hEv))
  chk hL t F hF Ev hEv := Ev.chk hL t F (hF Ev hEv)

/-- Lemma `thm:jl-minimal-evidence`: the minimal evidence function respects `CS`. -/
theorem minimal_respects : (minimal CS).Respects CS :=
  fun c A hA _ hEv ↦ hEv c A hA

/-- Lemma `thm:jl-minimal-evidence`: the minimal evidence function is below every evidence
function respecting `CS`, pointwise. -/
theorem minimal_le {Ev : EvidenceFunction L Const Var Letter} (hEv : Ev.Respects CS)
    (t : BTerm Const Var) : (minimal CS).E t ⊆ Ev.E t :=
  fun _ hF ↦ hF Ev hEv

end EvidenceFunction

/-- The Mkrtychev model `(V, Evid_CS)` over the minimal evidence function, for a system without
factivity. -/
def MkrtychevModel.ofMinimal {L : BasicSystem} (hL : L.factive = false)
    (CS : ConstantSpecification L Const Var Letter) (V : Letter → Prop) : MkrtychevModel L CS where
  V := V
  Ev := EvidenceFunction.minimal CS
  respects := EvidenceFunction.minimal_respects CS
  factive h := absurd (hL.symm.trans h) Bool.false_ne_true

/-- Proposition `thm:jl-minimal-characterizes`: for `L` among `J` and `J4`, and a constant
specification for which `L_CS` is complete for Mkrtychev models, `L_CS ⊢ t : F` iff
`F ∈ Evid_CS(t)`. -/
theorem derivable_just_iff_mem_minimal {L : BasicSystem}
    (hL : L.factive = false) (CS : ConstantSpecification L Const Var Letter)
    (complete : ∀ F : BFormula Const Var Letter,
      (∀ M : MkrtychevModel L CS, M.Sat F) → BDerivable L CS F)
    (t : BTerm Const Var) (F : BFormula Const Var Letter) :
    BDerivable L CS (.just t F) ↔ F ∈ (EvidenceFunction.minimal CS).E t := by
  constructor
  · intro h
    exact (MkrtychevModel.ofMinimal hL CS fun _ ↦ True).sat_of_derivable h
  · intro h
    exact complete _ fun M ↦ EvidenceFunction.minimal_le CS M.respects t h

end Eigenius
