module

public import EigeniusTheory.TypeTheory.STele
public import EigeniusTheory.TypeTheory.SFix

/-!
# The semantics of an inductive declaration in the set-theoretic model

Chapter 2, Section 2.6 (`def:mltt-inductive`, `def:mltt-positivity`) and Section 2.9.3 (the
inductive families of the stratified model).

At a valuation of its level parameters and at values of its parameters, an inductive declaration
denotes a family of sets indexed by the values of its indices: the least fixed point of the
operator of its constructors (`SSet.indFam`). A constructor applies to values of its arguments:
a non-recursive argument ranges over the interpretation of its type, and a recursive argument
`Π Θ. D p̄ s̄` over the curried codes, on the values of `Θ`, of functions into the fibers of the
family at the values of `s̄`; for a family of propositions, a recursive argument is `∅` and
requires `∅` in those fibers (`RecVals`, `ArgVals`). The application denotes `∅` for a family of
propositions and otherwise the code of the constructor's number and its argument values
(`ctorCode`). Positivity keeps the telescopes and the indices free of the family, so the
operator is read off the interpretation of the declaration's terms and is monotone in the
family (`indOp`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

namespace SSet

/-! ### Codes -/

/-- The code of a natural number. -/
def natCode : Nat → ZFSet.{u}
  | 0 => ∅
  | n + 1 => {natCode n}

/-- The code of a list of values, innermost first. -/
def listCode : List ZFSet.{u} → ZFSet.{u}
  | [] => ∅
  | v :: vs => ZFSet.pair v (listCode vs)

/-- The code of a constructor application: the constructor's number and the values of its
arguments. -/
def ctorCode (k : Nat) (vs : List ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair (natCode k) (listCode vs)

theorem natCode_injective : Function.Injective natCode.{u} := by
  intro m n h
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      exact absurd (h ▸ ZFSet.mem_singleton.2 rfl : natCode n ∈ natCode.{u} 0)
        (ZFSet.notMem_empty _)
  | succ m ih =>
    cases n with
    | zero =>
      exact absurd (h.symm ▸ ZFSet.mem_singleton.2 rfl : natCode m ∈ natCode.{u} 0)
        (ZFSet.notMem_empty _)
    | succ n =>
      have : natCode.{u} m = natCode n := ZFSet.singleton_injective h
      rw [ih this]

theorem pair_ne_empty (a b : ZFSet.{u}) : ZFSet.pair a b ≠ ∅ := by
  intro h
  have : ({a} : ZFSet.{u}) ∈ ZFSet.pair a b := by
    unfold ZFSet.pair
    exact ZFSet.mem_pair.2 (Or.inl rfl)
  rw [h] at this
  exact ZFSet.notMem_empty _ this

theorem listCode_injective : Function.Injective listCode.{u} := by
  intro vs ws h
  induction vs generalizing ws with
  | nil =>
    cases ws with
    | nil => rfl
    | cons w ws => exact absurd h.symm (pair_ne_empty _ _)
  | cons v vs ih =>
    cases ws with
    | nil => exact absurd h (pair_ne_empty _ _)
    | cons w ws =>
      change ZFSet.pair v (listCode vs) = ZFSet.pair w (listCode ws) at h
      obtain ⟨rfl, h'⟩ := ZFSet.pair_inj.1 h
      rw [ih h']

theorem ctorCode_inj {k k' : Nat} {vs vs' : List ZFSet.{u}} :
    ctorCode k vs = ctorCode k' vs' ↔ k = k' ∧ vs = vs' := by
  unfold ctorCode
  rw [ZFSet.pair_inj, natCode_injective.eq_iff, listCode_injective.eq_iff]

/-! ### The operator of a declaration -/

variable (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n)) (hVV : ∀ n, V n ∈ V (n + 1))

local notation "𝕄" => model V hV hVV

section Decl

variable (E : Env) (d : IndDecl) (cv : Name → (Nat → Nat) → ZFSet.{u}) (lv : Nat → Nat)

/-- The values of a constructor's arguments, innermost first, with those of the recursive
arguments replaced by `∅`. By non-dependence, the types of the arguments and the telescopes of the
recursive ones read only the others. -/
def projRec : List CtorArg → List ZFSet.{u} → List ZFSet.{u}
  | .plain _ :: as, v :: vs => v :: projRec as vs
  | .recur _ _ :: as, _ :: vs => ∅ :: projRec as vs
  | _, vs => vs

open Classical in
/-- The values of a recursive argument `Π Θ. D p̄ s̄` in context `Γ`, for a family `X` over the
values of the indices: the telescope `Θ` is read at `ρ₀`, the indices at `ρ` extended by the
values of `Θ`. For a family of propositions the value is `∅`, when every instance of the
recursive argument has `∅`; otherwise it is the curried code, on the values of `Θ`, of a function
into the fibers of `X` at the values of the indices. -/
def RecVals (X : List ZFSet.{u} → Set ZFSet.{u}) (Γ : Ctx) (ρ₀ ρ : Nat → ZFSet.{u})
    (Θ idx : List Term) (v : ZFSet.{u}) : Prop :=
  if d.level.eval lv = 0 then
    v = ∅ ∧ ∀ θs, (𝕄).TeleVals E E.rules d.nlevels true cv lv Γ ρ₀ Θ θs →
      ∃ is, (𝕄).interpList E E.rules d.nlevels true cv lv (Θ ++ Γ)
        (SModel.pushAll (M := 𝕄) ρ θs) idx = some is ∧ ∅ ∈ X is
  else
    ∃ g : List ZFSet.{u} → ZFSet.{u}, v = (𝕄).lamTele E E.rules d.nlevels true cv lv Γ ρ₀ Θ g ∧
      ∀ θs, (𝕄).TeleVals E E.rules d.nlevels true cv lv Γ ρ₀ Θ θs →
        ∃ is, (𝕄).interpList E E.rules d.nlevels true cv lv (Θ ++ Γ)
          (SModel.pushAll (M := 𝕄) ρ θs) idx = some is ∧ g θs ∈ X is

/-- The values of the arguments of a constructor, innermost first, at the values `ρP` of the
parameters: a non-recursive argument in the interpretation of its type, a recursive one among
`RecVals`, the types and the telescopes read at the values with the recursive ones replaced by
`∅`. -/
def ArgVals (X : List ZFSet.{u} → Set ZFSet.{u}) (ρP : Nat → ZFSet.{u}) :
    List CtorArg → List ZFSet.{u} → Prop
  | [], [] => True
  | .plain B :: rest, v :: vs => ArgVals X ρP rest vs ∧
      ∃ W, (𝕄).interp E E.rules d.nlevels true cv lv (d.argTypes rest ++ d.params) B
        (SModel.pushAll (M := 𝕄) ρP (projRec rest vs)) = some W ∧ v ∈ W
  | .recur Θ idx :: rest, v :: vs => ArgVals X ρP rest vs ∧
      RecVals V hV hVV E d cv lv X (d.argTypes rest ++ d.params)
        (SModel.pushAll (M := 𝕄) ρP (projRec rest vs)) (SModel.pushAll (M := 𝕄) ρP vs) Θ idx v
  | _, _ => False

open Classical in
/-- The operator of the constructors at the values `ρP` of the parameters: at the values `is`
of the indices, the applications of the constructors whose result indices have those values. -/
def indOp (ρP : Nat → ZFSet.{u}) (X : List ZFSet.{u} → Set ZFSet.{u}) (is : List ZFSet.{u}) :
    Set ZFSet.{u} :=
  {x | ∃ (k : Nat) (hk : k < d.ctors.length) (vs : List ZFSet.{u}),
    ArgVals V hV hVV E d cv lv X ρP (d.ctors[k]).args vs ∧
    (𝕄).interpList E E.rules d.nlevels true cv lv (d.argTypes (d.ctors[k]).args ++ d.params)
      (SModel.pushAll (M := 𝕄) ρP vs) (d.ctors[k]).indices = some is ∧
    x = if d.level.eval lv = 0 then ∅ else ctorCode k vs}

variable {V hV hVV E d cv lv}

theorem RecVals.mono {X Y : List ZFSet.{u} → Set ZFSet.{u}} (hXY : X ≤ Y) {Γ : Ctx}
    {ρ₀ ρ : Nat → ZFSet.{u}} {Θ idx : List Term} {v : ZFSet.{u}}
    (h : RecVals V hV hVV E d cv lv X Γ ρ₀ ρ Θ idx v) :
    RecVals V hV hVV E d cv lv Y Γ ρ₀ ρ Θ idx v := by
  unfold RecVals at h ⊢
  split_ifs at h ⊢
  · exact ⟨h.1, fun θs hθ ↦ (h.2 θs hθ).imp fun is h ↦ ⟨h.1, hXY is h.2⟩⟩
  · obtain ⟨g, rfl, hg⟩ := h
    exact ⟨g, rfl, fun θs hθ ↦ (hg θs hθ).imp fun is h ↦ ⟨h.1, hXY is h.2⟩⟩

theorem ArgVals.mono {X Y : List ZFSet.{u} → Set ZFSet.{u}} (hXY : X ≤ Y) {ρP : Nat → ZFSet.{u}} :
    ∀ {as : List CtorArg} {vs : List ZFSet.{u}}, ArgVals V hV hVV E d cv lv X ρP as vs →
      ArgVals V hV hVV E d cv lv Y ρP as vs
  | [], [], _ => trivial
  | .plain _ :: _, _ :: _, h => ⟨ArgVals.mono hXY h.1, h.2⟩
  | .recur _ _ :: _, _ :: _, h => ⟨ArgVals.mono hXY h.1, RecVals.mono hXY h.2⟩

theorem indOp_mono (ρP : Nat → ZFSet.{u}) :
    Monotone (indOp V hV hVV E d cv lv ρP) := by
  intro X Y hXY is x hx
  obtain ⟨k, hk, vs, hvs, his, hx⟩ := hx
  exact ⟨k, hk, vs, ArgVals.mono hXY hvs, his, hx⟩

variable (V hV hVV E d cv lv)

/-- The operator of the constructors as a monotone map. -/
def indOpHom (ρP : Nat → ZFSet.{u}) :
    (List ZFSet.{u} → Set ZFSet.{u}) →o (List ZFSet.{u} → Set ZFSet.{u}) :=
  ⟨indOp V hV hVV E d cv lv ρP, indOp_mono ρP⟩

/-- The family a declaration denotes at the values `ρP` of its parameters: the least fixed
point of the operator of its constructors. -/
noncomputable def indFam (ρP : Nat → ZFSet.{u}) : List ZFSet.{u} → Set ZFSet.{u} :=
  OrderHom.lfp (indOpHom V hV hVV E d cv lv ρP)

theorem indFam_fix (ρP : Nat → ZFSet.{u}) :
    indOp V hV hVV E d cv lv ρP (indFam V hV hVV E d cv lv ρP) = indFam V hV hVV E d cv lv ρP :=
  OrderHom.map_lfp (indOpHom V hV hVV E d cv lv ρP)

end Decl

end SSet

end Eigenius
