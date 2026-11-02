module

public import EigeniusTheory.Justification.Support
public import EigeniusTheory.Institutions.KernelModels

/-!
# The kernel interface from the kernel of Chapter 2

Chapter 3, Sections 3.4 and 3.5 (`def:jl-leaf-cs`, the conventions that open `sec:jl-evidence`),
with the kernel of Chapter 2.

The interface `PropositionSystem` has an instance from every well-formed environment of
Chapter 2 (`kernelPS`). Its propositions are the closed propositions of the environment up to
definitional equality, a quotient by `≡`, which is an equivalence by confluence. An implication
`A ⇒ B` and a universal proposition `Π x:T. B` are read off a representative of the class, with
closed `A`, `B`, and `T`; by the injectivity of `Π` under `≡` the representative is unique up to
`≡`. Typing is that of closed terms, and a class is provable when a representative has a closed
proof, which Rule `Conv` makes independent of the representative. Decidability is classical, the
decision of `≡` that the chapter's decision procedure assumes. Provability is closed under
application and instantiation by Rules `Conv` and `Π-E` (`kProvable_app`, `kProvable_inst`), so
the chapter's theorems hold of the kernel. With the consistency of Chapter 2, the falsity
`Π P:Prop. P` is not provable in an environment without axioms that the kernel checks, relative
to a chain of Grothendieck universes (`kernelPS_not_provable_false`), and by
`thm:jl-verified-factive` no verified justification justifies it (`kernelPS_not_fv_false`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term Classical

variable {E : KSign}

/-- Definitional equality of the closed propositions, an equivalence by confluence. -/
instance KSen.setoid (E : KSign) : Setoid (KSen E) where
  r φ ψ := E.1.rules.DefEq φ.1 ψ.1
  iseqv := ⟨fun _ ↦ .refl _, fun h ↦ h.symm,
    fun h₁ h₂ ↦ h₁.trans (Env.rules_stable E.1) (Env.rules_levelCompat E.1) h₂⟩

/-- The propositions of the kernel up to definitional equality. -/
def KPrp (E : KSign) : Type :=
  Quotient (KSen.setoid E)

/-- A universal proposition `Π x:T. B`: a closed type `T` and a proposition `B` over it. -/
def KUniv (E : KSign) : Type :=
  {p : Term × Term // (∃ ℓ, E.HasType [] p.1 (sort ℓ)) ∧ E.HasType [p.1] p.2 (sort .zero)}

/-- The proposition `Π x:T. B`. -/
def KUniv.prop (p : KUniv E) : KSen E :=
  ⟨pi p.1.1 p.1.2, HasType.piProp p.2.1.choose_spec p.2.2⟩

/-- The instance `B[a/x]` at a term of type `T`, a closed proposition. -/
def KUniv.inst (p : KUniv E) {a : Term} (ha : E.HasType [] a p.1.1) : KSen E :=
  ⟨p.1.2.inst a, HasType.subst₀ E.2.closedTypes p.2.2 ha⟩

/-- Reading an implication `A ⇒ B` off a class. -/
noncomputable def kImpl? (E : KSign) (q : KPrp E) : Option (KPrp E × KPrp E) :=
  if h : ∃ A B : KSen E, q = ⟦KSen.pis [A] B⟧ then
    some (⟦h.choose⟧, ⟦h.choose_spec.choose⟧)
  else none

/-- Reading a universal proposition `Π x:T. B` off a class: the type and the instances, at the
falsity where the argument is not of the type. -/
noncomputable def kPi? (E : KSign) (q : KPrp E) : Option (Term × (Term → KPrp E)) :=
  if h : ∃ p : KUniv E, q = ⟦p.prop⟧ then
    some (h.choose.1.1, fun a ↦
      if ha : E.HasType [] a h.choose.1.1 then ⟦h.choose.inst ha⟧ else ⟦KSen.false E⟧)
  else none

/-- A class is provable when a representative has a closed proof. -/
def KProvable (E : KSign) (q : KPrp E) : Prop :=
  ∃ φ : KSen E, ⟦φ⟧ = q ∧ ∃ t, E.HasType [] t φ.1

/-- A proof of a representative proves every member of the class, by Rule `Conv`. -/
theorem KSen.hasType_of_eq {φ ψ : KSen E} (h : (⟦φ⟧ : KPrp E) = ⟦ψ⟧) {t : Term}
    (ht : E.HasType [] t φ.1) : E.HasType [] t ψ.1 :=
  .conv ht (Quotient.exact h) ψ.2

/-- Provability is closed under application. -/
theorem kProvable_app {q qA qB : KPrp E} (h : kImpl? E q = some (qA, qB)) (hq : KProvable E q)
    (hA : KProvable E qA) : KProvable E qB := by
  unfold kImpl? at h
  split_ifs at h with hex
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨φ, hφ, t, ht⟩ := hq
  obtain ⟨ψ, hψ, u, hu⟩ := hA
  have hq' := hex.choose_spec.choose_spec
  have ht' := KSen.hasType_of_eq (hφ.trans hq') ht
  have hu' := KSen.hasType_of_eq hψ hu
  refine ⟨_, rfl, app t u, ?_⟩
  have h' := Derivable.piE ht' hu'
  rwa [(KSen.closed hex.choose_spec.choose).instN_eq (Nat.zero_le _)] at h'

/-- Provability is closed under instantiation. -/
theorem kProvable_inst {q : KPrp E} {T : Term} {B : Term → KPrp E} {a : Term}
    (h : kPi? E q = some (T, B)) (hq : KProvable E q) (ha : E.HasType [] a T) :
    KProvable E (B a) := by
  unfold kPi? at h
  split_ifs at h with hex
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨φ, hφ, t, ht⟩ := hq
  have ht' := KSen.hasType_of_eq (hφ.trans hex.choose_spec) ht
  refine ⟨hex.choose.inst ha, by simp [ha], app t a, Derivable.piE ht' ha⟩

/-- The kernel interface from a well-formed environment of Chapter 2. -/
noncomputable def kernelPS (E : KSign) : PropositionSystem where
  Prp := KPrp E
  decEq := Classical.decEq _
  Term := Term
  Ty := Term
  impl? := kImpl? E
  pi? := kPi? E
  HasType a T := E.HasType [] a T
  decHasType _ _ := Classical.dec _
  Provable := KProvable E
  provable_app := kProvable_app
  provable_inst := kProvable_inst

/-- With the consistency of Chapter 2, the falsity `Π P:Prop. P` is not provable in the kernel
instance of an environment without axioms that the kernel checks, relative to a chain of
Grothendieck universes. -/
theorem kernelPS_not_provable_false
    (hV : ∃ V : Nat → ZFSet.{u}, (∀ n, IsGrothendieck (V n)) ∧ ∀ n, V n ∈ V (n + 1))
    (hKC : E.1.KChecked) (hnoax : ∀ c n A, Decl.ax c n A ∉ E.1) :
    ¬ (kernelPS E).Provable ⟦KSen.false E⟧ := by
  rintro ⟨φ, hφ, t, ht⟩
  exact HasType.consistency_of_checked hV E.2 hKC hnoax 0 t (KSen.hasType_of_eq hφ ht)

/-- Theorem `thm:jl-verified-factive` with the consistency of Chapter 2: in the kernel instance
of an environment without axioms that the kernel checks, no verified justification justifies the
falsity, relative to a chain of Grothendieck universes. -/
theorem kernelPS_not_fv_false
    (hV : ∃ V : Nat → ZFSet.{u}, (∀ n, IsGrothendieck (V n)) ∧ ∀ n, V n ∈ V (n + 1))
    (hKC : E.1.KChecked) (hnoax : ∀ c n A, Decl.ax c n A ∉ E.1) {Name : Type} [DecidableEq Name]
    (C : ConstantSpec (kernelPS E) Name) (j : JTerm Name Term) :
    ¬ C.fv j ⟦KSen.false E⟧ := fun h ↦
  kernelPS_not_provable_false hV hKC hnoax (C.provable_of_fv h)

end Eigenius
