module

public import EigeniusTheory.TypeTheory.SIndSize

/-!
# The interpretation of an inductive declaration's types

Chapter 2, Section 2.9.3 (the inductive families of the stratified model).

At a valuation of its level parameters, a declaration's family denotes the curried code, on the
values of its parameters and indices, of its fibers (`famCode`); applied to values of the
parameters and indices it returns the fiber there (`appList_famCode`). The values of the types of
the declaration's constants, read against this code, are those of the semantics of `SInd`: the
value lists of a constructor's telescope are the argument values of the operator, and conversely
(`argVals_of_teleVals`, `teleVals_of_argVals`). The family's code lies in its type where the
fibers lie in the universe of its level (`famCode_mem`, from `famSet_mem_prop` and
`famSet_mem_data`), and each constructor's value lies in the constructor's type (`ctorVal_mem`).
The universe constraint as the kernel checks it (`KArgsUniverseOk`) places the argument types,
each formed at a universe or at the universe `Class` of a class system (`Env.TypeSort`), in the
universe below the result level, read in the model in which the family denotes the unit family
(`unitCode`, `argsIn_of_unit`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

theorem IndDecl.familyType_instL (d : IndDecl) (ls : List Level) :
    d.familyType.instL ls =
      pis ((d.indices ++ d.params).map (Term.instL ls)) (sort (d.level.inst ls)) := by
  rw [IndDecl.familyType, ← pis_append, instL_pis]
  rfl

theorem natImax_ne_zero {a b : Nat} (hb : b ≠ 0) : Level.natImax a b ≠ 0 := by
  unfold Level.natImax
  rw [ite_eq_right hb]
  exact Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hb) (Nat.le_max_right _ _))

theorem le_natImax_left {a b : Nat} (hb : b ≠ 0) : a ≤ Level.natImax a b := by
  unfold Level.natImax
  rw [ite_eq_right hb]
  exact Nat.le_max_left _ _

theorem le_natImax_right (a b : Nat) : b ≤ Level.natImax a b := by
  unfold Level.natImax
  split_ifs with hb
  · exact Nat.le_of_eq hb
  · exact Nat.le_max_right _ _

section Syntax

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool} (hE : E.ClosedTypes) (hK : E.KTyped S k1)
  (hS : S.Stable) (hL : S.LevelCompat)
include hE hK hS hL

/-- The family applied to as many arguments as its parameters and indices is a proposition
exactly when its result level vanishes. -/
theorem KIsProp.famApp_iff {d : IndDecl} (hD : E.type? d.name = some (d.nlevels, d.familyType))
    {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {ls : List Level} {args : List Term} {T : Term}
    (h : Inf E S U k1 Γ (mkApp (const d.name ls) args) T)
    (hlen : args.length = d.indices.length + d.params.length) (lv : Nat → Nat) :
    KIsProp E S U k1 lv Γ (mkApp (const d.name ls) args) ↔
      d.level.eval (ModelStructure.levelsVal lv ls) = 0 := by
  obtain ⟨-, hT⟩ := Inf.const_spine_inv hS hL hD (d.familyType_instL ls) h
    (by simp [hlen])
  have hlen' : ((d.indices ++ d.params).map (Term.instL ls)).length - args.length = 0 := by
    simp [hlen]
  rw [hlen', List.take_zero, pis_nil, instRev_sort] at hT
  rw [KIsProp.iff_inf hE hK hS hL hΓ h hT, Level.eval_inst]
  rfl

/-- The family's constant is not a proof. -/
theorem KIsProof.not_famConst (hJ : SortJoin E S U k1) {d : IndDecl}
    (hD : E.type? d.name = some (d.nlevels, d.familyType)) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ)
    {ls : List Level} (hls : ls.length = d.nlevels) (hlw : ∀ l ∈ ls, l.WF U) (lv : Nat → Nat) :
    ¬ KIsProof E S U k1 lv Γ (const d.name ls) := by
  have hc : Inf E S U k1 Γ (const d.name ls) (d.familyType.instL ls) := .const hD hls hlw
  have hcK := Inf.valid hE hK hS hL hΓ hc
  rw [KIsProof.iff_isProp hE hK hS hL hJ hΓ (Inf.chk_self hc hcK)]
  rw [d.familyType_instL ls] at hcK ⊢
  exact KIsProp.not_pis_sort hE hK hS hL hΓ hcK

omit hE hK hS hL in
/-- The universe of a `Π`-type: the inferred type of `Π A. B` is `Sort (imax ℓ₁ ℓ₂)` for the
levels at which `A` and `B` are formed. -/
theorem Inf.pi_sort_inv {Γ : Ctx} {A B T : Term} (h : Inf E S U k1 Γ (pi A B) T) :
    ∃ C₁ ℓ₁ C₂ ℓ₂, Inf E S U k1 Γ A C₁ ∧ E.TypeSort S U k1 C₁ ℓ₁ ∧
      Inf E S U k1 (A :: Γ) B C₂ ∧ E.TypeSort S U k1 C₂ ℓ₂ ∧ T = sort (.imax ℓ₁ ℓ₂) := by
  cases h with
  | piF hA hC₁ hB hC₂ => exact ⟨_, _, _, _, hA, hC₁, hB, hC₂, rfl⟩

omit hE hK in
/-- A sort of a type that is joinable with a universe is that universe: `Class` is not joinable
with a universe. -/
theorem _root_.Eigenius.Env.TypeSort.defEq_of_sort {D : Term} {ℓ ℓ' : Level}
    (h : E.TypeSort S U k1 D ℓ) (hD : S.DefEq D (sort ℓ')) : S.DefEq D (sort ℓ) := by
  rcases h with ⟨h, -⟩ | ⟨-, rfl, cls, hc, h⟩
  · exact h
  · exact absurd (RuleSet.DefEq.head_eq (hD.symm.trans hS hL h) rfl rfl nofun
      (fun _ e ↦ by cases e; exact hc.arity)) nofun

omit hE hK in
/-- A `Π`-type over a telescope whose codomain is formed at a nonzero level is formed at a
nonzero level. -/
theorem Inf.pis_sort_ne_zero {lv : Nat → Nat} : ∀ {Θ : List Term} {Γ : Ctx} {T D : Term}
    {ℓ : Level}, Inf E S U k1 Γ (pis Θ T) D → E.TypeSort S U k1 D ℓ →
    (∀ D' ℓ', Inf E S U k1 (Θ ++ Γ) T D' → E.TypeSort S U k1 D' ℓ' → ℓ'.eval lv ≠ 0) →
    ℓ.eval lv ≠ 0
  | [], _, _, _, _, h, hD, hT => hT _ _ h hD
  | A :: Θ, Γ, T, D, ℓ, h, hD, hT => by
    rw [pis_cons] at h
    refine Inf.pis_sort_ne_zero h hD fun D' ℓ' h' hD' ↦ ?_
    obtain ⟨C₁, ℓ₁, C₂, ℓ₂, -, -, hB, hC₂, rfl⟩ := Inf.pi_sort_inv h'
    have he := Level.equiv_def.mp
      (RuleSet.DefEq.sort_inj (hD'.defEq_of_sort hS hL (RuleSet.DefEq.refl _))) lv
    rw [← he]
    exact natImax_ne_zero (hT C₂ ℓ₂ hB hC₂)

variable (E S U k1) in
/-- The entries of a telescope over `Γ` are formed, at the level valuation `lv`, at levels of
value at most `n`: at universes, or in K₁ at `Class`, of level `1`. -/
def TeleSortsLe (lv : Nat → Nat) (n : Nat) (Γ : Ctx) : List Term → Prop
  | [] => True
  | A :: Θ => TeleSortsLe lv n Γ Θ ∧
      ∀ D ℓ, Inf E S U k1 (Θ ++ Γ) A D → E.TypeSort S U k1 D ℓ → ℓ.eval lv ≤ n

omit hE hK hS hL in
/-- The bound on the levels of the entries of a telescope is monotone. -/
theorem TeleSortsLe.mono {lv : Nat → Nat} {m n : Nat} (hmn : m ≤ n) {Γ : Ctx} :
    ∀ {Θ : List Term}, TeleSortsLe E S U k1 lv m Γ Θ → TeleSortsLe E S U k1 lv n Γ Θ
  | [], _ => trivial
  | _ :: _, h => ⟨TeleSortsLe.mono hmn h.1, fun D ℓ hA hD ↦ Nat.le_trans (h.2 D ℓ hA hD) hmn⟩

omit hE hK hS hL in
/-- The bound on the levels of the entries of a telescope extends to an entry outside it. -/
theorem TeleSortsLe.append_singleton {lv : Nat → Nat} {n : Nat} {Γ : Ctx} {B : Term} :
    ∀ {Θ : List Term}, TeleSortsLe E S U k1 lv n (B :: Γ) Θ →
      (∀ D ℓ, Inf E S U k1 Γ B D → E.TypeSort S U k1 D ℓ → ℓ.eval lv ≤ n) →
      TeleSortsLe E S U k1 lv n Γ (Θ ++ [B])
  | [], _, hB => ⟨trivial, hB⟩
  | A :: Θ, h, hB => by
    refine ⟨TeleSortsLe.append_singleton h.1 hB, fun D ℓ hA hD ↦ h.2 D ℓ ?_ hD⟩
    simpa [List.append_assoc] using hA

omit hE hK in
/-- The entries of a telescope whose `Π`-type over a codomain formed at a nonzero level is
formed at the level `ℓ` are formed at levels at most `ℓ`. -/
theorem Inf.pis_sortsLe {lv : Nat → Nat} (Θ : List Term) : ∀ {Γ : Ctx} {T D : Term}
    {ℓ : Level}, Inf E S U k1 Γ (pis Θ T) D → E.TypeSort S U k1 D ℓ →
    (∀ D' ℓ', Inf E S U k1 (Θ ++ Γ) T D' → E.TypeSort S U k1 D' ℓ' → ℓ'.eval lv ≠ 0) →
    TeleSortsLe E S U k1 lv (ℓ.eval lv) Γ Θ := by
  induction Θ using List.reverseRecOn with
  | nil => intros; trivial
  | append_singleton Θ B ih =>
    intro Γ T D ℓ h hD hT
    rw [pis_append, pis_cons, pis_nil] at h
    obtain ⟨C₁, ℓ₁, C₂, ℓ₂, hB, hC₁, hrest, hC₂, rfl⟩ := Inf.pi_sort_inv h
    have he := Level.equiv_def.mp
      (RuleSet.DefEq.sort_inj (hD.defEq_of_sort hS hL (RuleSet.DefEq.refl _))) lv
    have hT' : ∀ D' ℓ', Inf E S U k1 (Θ ++ B :: Γ) T D' → E.TypeSort S U k1 D' ℓ' →
        ℓ'.eval lv ≠ 0 := fun D' ℓ' h' hD' ↦ hT D' ℓ' (by simpa using h') hD'
    have h₂ := Inf.pis_sort_ne_zero hS hL hrest hC₂ hT'
    have hle : ℓ₁.eval lv ≤ ℓ.eval lv ∧ ℓ₂.eval lv ≤ ℓ.eval lv := by
      rw [← he]
      exact ⟨le_natImax_left h₂, le_natImax_right _ _⟩
    refine TeleSortsLe.append_singleton ((ih hrest hC₂ hT').mono hle.2) fun D' ℓ' hB' hD' ↦ ?_
    have := Level.equiv_def.mp (Inf.typeSort_unique hS hL hB' hD' hB hC₁) lv
    rw [this]
    exact hle.1

omit hE hK in
/-- The level of an application of the family to as many arguments as its parameters and
indices: the family's result level, at the levels of the constant. -/
theorem Inf.famApp_sort {d : IndDecl} (hD : E.type? d.name = some (d.nlevels, d.familyType))
    {Γ : Ctx} {ls : List Level} {args : List Term} {T : Term}
    (h : Inf E S U k1 Γ (mkApp (const d.name ls) args) T)
    (hlen : args.length = d.indices.length + d.params.length) {D' : Term} {ℓ' : Level}
    (h' : Inf E S U k1 Γ (mkApp (const d.name ls) args) D') (hD' : E.TypeSort S U k1 D' ℓ') :
    ℓ' ≈ d.level.inst ls := by
  obtain ⟨-, hT⟩ := Inf.const_spine_inv hS hL hD (d.familyType_instL ls) h
    (by simp [hlen])
  have hlen' : ((d.indices ++ d.params).map (Term.instL ls)).length - args.length = 0 := by
    simp [hlen]
  rw [hlen', List.take_zero, pis_nil, instRev_sort] at hT
  exact Inf.level_unique hS hL h'
    (hD'.defEq_of_sort hS hL ((Inf.unique hS hL h' h).trans hS hL hT)) h hT

end Syntax

/-- The universe constraint on the arguments of a constructor as the kernel checks it
(`def:mltt-admissible` (4)), innermost first: each argument type is formed at a level, of a
universe or of `Class`, at most the result level, or the family is a proposition. -/
def IndDecl.KArgsUniverseOk (d : IndDecl) (E : Env) : List CtorArg → Prop
  | [] => True
  | a :: rest => (∃ D ℓ, Inf E E.rules d.nlevels true (d.argTypes rest ++ d.params)
      (d.argType rest.length a) D ∧ E.TypeSort E.rules d.nlevels true D ℓ ∧
      (ℓ ≤ d.level ∨ d.level ≈ Level.zero)) ∧ d.KArgsUniverseOk E rest

namespace SModel

variable {M : SModel.{u}}

theorem appVals_append (f : M.Val) (ys : List M.Val) : ∀ xs : List M.Val,
    appVals M f (xs ++ ys) = (appVals M f ys).bind fun g ↦ appVals M g xs
  | [] => by simp [appVals]
  | x :: xs => by
    simp only [List.cons_append, appVals, appVals_append f ys xs, Option.bind_assoc]

/-- A code applied to a list of values in order is the code applied to the reversed list
outermost first. -/
theorem appList_eq_appVals (f : M.Val) : ∀ vs : List M.Val,
    appList M f vs = appVals M f vs.reverse
  | [] => rfl
  | v :: vs => by
    rw [List.reverse_cons, appVals_append]
    simp only [appList, appVals, Option.bind_some, appList_eq_appVals _ vs]

end SModel

namespace SSet

open Classical in
/-- A class of sets as a set, when it is one, and `∅` otherwise. -/
noncomputable def toZF (s : Set ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ Z : ZFSet.{u}, (Z : Set ZFSet.{u}) = s then h.choose else ∅

theorem toZF_eq {s : Set ZFSet.{u}} (h : ∃ Z : ZFSet.{u}, (Z : Set ZFSet.{u}) = s) :
    (toZF s : Set ZFSet.{u}) = s := by
  rw [toZF, dite_eq_left h]
  exact h.choose_spec

theorem toZF_eq_of {s : Set ZFSet.{u}} {Z : ZFSet.{u}} (h : (Z : Set ZFSet.{u}) = s) :
    toZF s = Z :=
  ZFSet.ext fun x ↦ by
    have := congrArg (x ∈ ·) ((toZF_eq ⟨Z, h⟩).trans h.symm)
    simpa using this

theorem mem_of_mem_toZF {s : Set ZFSet.{u}} {x : ZFSet.{u}} (h : x ∈ toZF s) : x ∈ s := by
  by_cases hs : ∃ Z : ZFSet.{u}, (Z : Set ZFSet.{u}) = s
  · rw [← toZF_eq hs]
    exact h
  · rw [toZF, dite_eq_right hs] at h
    exact absurd h (ZFSet.notMem_empty x)

/-- The environment of the closed telescope of the parameters. -/
def ρ₀ : Nat → ZFSet.{u} := fun _ ↦ ∅

variable (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n)) (hVV : ∀ n, V n ∈ V (n + 1))

local notation "𝕄" => model V hV hVV

section Fam

variable (E : Env) (d : IndDecl) (cv : Name → (Nat → Nat) → ZFSet.{u}) (lv : Nat → Nat)

/-- The fiber of the family at values of the parameters, innermost first, and of the indices,
in order. -/
noncomputable def famSet (ps is : List ZFSet.{u}) : ZFSet.{u} :=
  toZF (indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps) is)

/-- The code of the family: the curried code of its fibers on the values of the parameters and
the indices. -/
noncomputable def famCode : ZFSet.{u} :=
  (𝕄).lamTele E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params) fun vs ↦
    famSet V hV hVV E d cv lv (vs.drop d.indices.length) (vs.take d.indices.length).reverse

omit cv in
/-- The value of the `k`-th constructor `c`, under a valuation `cv'` of the constants: `∅` for a
family of propositions, and otherwise the curried code, on the values of its arguments and of the
parameters, of the code of its number and its arguments. -/
noncomputable def ctorVal (cv' : Name → (Nat → Nat) → ZFSet.{u}) (k : Nat) (c : Ctor) :
    ZFSet.{u} :=
  if d.level.eval lv = 0 then ∅ else
    (𝕄).lamTele E E.rules d.nlevels true cv' lv [] ρ₀ (d.argTypes c.args ++ d.params)
      fun vs ↦ ctorCode k (vs.take c.args.length)

/-- The code of the family of singletons `{∅}` on the family's telescope: the family's value in
the auxiliary model that bounds the constructors' arguments. -/
noncomputable def unitCode : ZFSet.{u} :=
  (𝕄).lamTele E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params) fun _ ↦ {∅}

variable {V hV hVV E d cv lv}

/-- The code of the family, applied to values of the parameters and the indices, returns the
fiber there. -/
theorem appList_famCode {ps is : List ZFSet.{u}} (his : is.length = d.indices.length)
    (h : (𝕄).TeleVals E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params)
      (is.reverse ++ ps)) :
    (𝕄).appList (famCode V hV hVV E d cv lv) (ps.reverse ++ is) =
      some (famSet V hV hVV E d cv lv ps is) := by
  rw [SModel.appList_eq_appVals, List.reverse_append, List.reverse_reverse, famCode,
    SModel.appVals_lamTele _ h]
  have hlen : is.reverse.length = d.indices.length := by rw [List.length_reverse, his]
  rw [List.drop_left' hlen, List.take_left' hlen, List.reverse_reverse]

/-- An application of the family, in any context, denotes the fiber at the values of its
arguments, when the family's constant denotes its code and is not a proof there. -/
theorem interp_famApp {E' : Env} {S' : RuleSet} {U' : Nat} {cv' : Name → (Nat → Nat) → ZFSet.{u}}
    {lv' : Nat → Nat} {Γ : Ctx} {ρ : Nat → ZFSet.{u}} {ls : List Level} {args : List Term}
    {ps is : List ZFSet.{u}}
    (hspine : ∀ i, 1 ≤ i → i ≤ args.length →
      ¬ KIsProof E' S' U' true lv' Γ (mkApp (const d.name ls) (args.take i)))
    (hhead : ¬ KIsProof E' S' U' true lv' Γ (const d.name ls))
    (hD : cv' d.name (ModelStructure.levelsVal lv' ls) = famCode V hV hVV E d cv lv)
    (hargs : (𝕄).interpList E' S' U' true cv' lv' Γ ρ args = some (ps.reverse ++ is))
    (his : is.length = d.indices.length)
    (htele : (𝕄).TeleVals E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params)
      (is.reverse ++ ps)) :
    (𝕄).interp E' S' U' true cv' lv' Γ (mkApp (const d.name ls) args) ρ =
      some (famSet V hV hVV E d cv lv ps is) := by
  rw [SModel.interp_mkApp hspine]
  have hc : (𝕄).interp E' S' U' true cv' lv' Γ (const d.name ls) ρ =
      some (famCode V hV hVV E d cv lv) := by
    simp only [SModel.interp, SModel.ifProof_neg hhead, hD]
  rw [hc, Option.bind_some, hargs, Option.bind_some]
  exact appList_famCode his htele

/-- A defined application of the family, whose constant denotes its code and whose partial
applications are not proofs, has as arguments values of the parameters and the indices in the
family's telescope, and denotes the fiber there. -/
theorem interp_famApp_inv {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → ZFSet.{u}} {lv' : Nat → Nat} {Γ : Ctx} {ρ : Nat → ZFSet.{u}}
    {ls : List Level} {args : List Term} {W : ZFSet.{u}}
    (hspine : ∀ i, 1 ≤ i → i ≤ args.length →
      ¬ KIsProof E' S' U' true lv' Γ (mkApp (const d.name ls) (args.take i)))
    (hhead : ¬ KIsProof E' S' U' true lv' Γ (const d.name ls))
    (hD : cv' d.name (ModelStructure.levelsVal lv' ls) = famCode V hV hVV E d cv lv)
    (hdef : (𝕄).TeleDefined E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params))
    (hlen : args.length = d.indices.length + d.params.length)
    (h : (𝕄).interp E' S' U' true cv' lv' Γ (mkApp (const d.name ls) args) ρ = some W) :
    ∃ ps is, (𝕄).interpList E' S' U' true cv' lv' Γ ρ args = some (ps.reverse ++ is) ∧
      is.length = d.indices.length ∧
      (𝕄).TeleVals E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params)
        (is.reverse ++ ps) ∧
      W = famSet V hV hVV E d cv lv ps is := by
  rw [SModel.interp_mkApp hspine] at h
  have hc : (𝕄).interp E' S' U' true cv' lv' Γ (const d.name ls) ρ =
      some (famCode V hV hVV E d cv lv) := by
    simp only [SModel.interp, SModel.ifProof_neg hhead, hD]
  rw [hc, Option.bind_some] at h
  obtain ⟨vals, hvals, happ⟩ := Option.bind_eq_some_iff.1 h
  rw [SModel.appList_eq_appVals, famCode] at happ
  have hvlen : vals.reverse.length = (d.indices ++ d.params).length := by
    rw [List.length_reverse, SModel.interpList_length hvals, hlen, List.length_append]
  obtain ⟨htv, rfl⟩ := SModel.appVals_lamTele_inv _ hdef hvlen happ
  have hnI : d.indices.length ≤ vals.reverse.length := by
    rw [hvlen, List.length_append]
    omega
  refine ⟨vals.reverse.drop d.indices.length, (vals.reverse.take d.indices.length).reverse,
    ?_, ?_, ?_, rfl⟩
  · rw [hvals, ← List.reverse_append, List.take_append_drop, List.reverse_reverse]
  · rw [List.length_reverse, List.length_take_of_le hnI]
  · rw [List.reverse_reverse, List.take_append_drop]
    exact htv

/-- The values of the arguments before a position, projected, agree with the values themselves
off the recursive positions. -/
theorem pushAll_projRec (ρ : Nat → ZFSet.{u}) : ∀ {as : List CtorArg} {vs : List ZFSet.{u}}
    {j : Nat}, vs.length = as.length → (∀ h : j < as.length, ¬ as[j].IsRecur) →
    SModel.pushAll (M := 𝕄) ρ vs j = SModel.pushAll (M := 𝕄) ρ (projRec as vs) j
  | [], [], _, _, _ => rfl
  | .plain _ :: _, _ :: _, 0, _, _ => rfl
  | .recur _ _ :: _, _ :: _, 0, _, h => absurd trivial (h (by simp))
  | .plain _ :: as, _ :: vs, j + 1, hlen, h => by
    simp only [projRec]
    exact pushAll_projRec ρ (as := as) (vs := vs) (by simpa using hlen)
      fun hj hrec ↦ h (by simp; omega) hrec
  | .recur _ _ :: as, _ :: vs, j + 1, hlen, h => by
    simp only [projRec]
    exact pushAll_projRec ρ (as := as) (vs := vs) (by simpa using hlen)
      fun hj hrec ↦ h (by simp; omega) hrec
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen

/-- Non-dependence: the type of a non-recursive argument reads the values of the arguments
before it as their projection does. -/
theorem interp_plain_projRec (hS : E.rules.Stable) (hL : E.rules.LevelCompat)
    {cv' : Name → (Nat → Nat) → ZFSet.{u}} {U' : Nat} {Γ : Ctx} {B : Term} {rest : List CtorArg}
    (hnd : ∀ (j : Nat) (hj : j < rest.length), rest[j].IsRecur → (CtorArg.plain B).FreeOf j)
    {ρP : Nat → ZFSet.{u}} {vs : List ZFSet.{u}} (hlen : vs.length = rest.length) :
    (𝕄).interp E E.rules U' true cv' lv Γ B (SModel.pushAll (M := 𝕄) ρP vs) =
      (𝕄).interp E E.rules U' true cv' lv Γ B (SModel.pushAll (M := 𝕄) ρP (projRec rest vs)) := by
  refine SModel.interp_occurs_erase_congr hS hL B Γ fun i hi ↦ pushAll_projRec ρP hlen
    fun hj hrec ↦ ?_
  exact hnd i hj hrec hi

/-- Non-dependence: the telescope of a recursive argument reads the values of the arguments
before it as their projection does. -/
theorem teleAgree_projRec (hS : E.rules.Stable) (hL : E.rules.LevelCompat)
    {cv' : Name → (Nat → Nat) → ZFSet.{u}} {U' : Nat} {Γ : Ctx} {rest : List CtorArg}
    {ρP : Nat → ZFSet.{u}} {vs : List ZFSet.{u}} (hlen : vs.length = rest.length) :
    ∀ {Θ : List Term}, (∀ (j : Nat) (hj : j < rest.length), rest[j].IsRecur → TeleFree j Θ) →
      SModel.TeleAgree (𝕄) E E.rules U' true cv' lv Γ (SModel.pushAll (M := 𝕄) ρP vs)
        (SModel.pushAll (M := 𝕄) ρP (projRec rest vs)) Θ
  | [], _ => trivial
  | A :: Θ, hnd => by
    refine ⟨teleAgree_projRec hS hL hlen fun j hj hrec ↦ (hnd j hj hrec).2, fun θs hθs ↦ ?_⟩
    refine SModel.interp_occurs_erase_congr hS hL A _ fun i hi ↦ ?_
    by_cases hlt : i < θs.length
    · rw [SModel.pushAll_lt _ hlt, SModel.pushAll_lt _ hlt]
    · rw [SModel.pushAll_ge _ (Nat.le_of_not_lt hlt), SModel.pushAll_ge _ (Nat.le_of_not_lt hlt)]
      refine pushAll_projRec ρP hlen fun hj hrec ↦ ?_
      have hfree := (hnd (i - θs.length) hj hrec).1
      rw [← hθs, Nat.sub_add_cancel (Nat.le_of_not_lt hlt)] at hfree
      exact hfree hi

end Fam

/-! ### Constructor telescopes read against the family's code -/

section Link

variable {V hV hVV}
variable {E : Env} {d : IndDecl} {cv : Name → (Nat → Nat) → ZFSet.{u}} {lv : Nat → Nat}

/-- In a model of the environment in which the family denotes its code, a typed application of
the family to the variables of the parameters and to indices denotes, at an environment of its
context, the fiber at the values of the parameters and of the indices, which lie in the family's
telescope. -/
theorem interp_famApp_vars (hW : E.WF) (hK : E.KTyped E.rules true)
    (hKB : E.KTypedBodies E.rules true) (hI : E.KIndWf) (EM : SEnvModel E d.nlevels true (𝕄))
    (hDv : EM.cv d.name lv = famCode V hV hVV E d cv lv)
    (hDty : E.type? d.name = some (d.nlevels, d.familyType))
    (hlv : ModelStructure.levelsVal lv (Level.params d.nlevels) = lv)
    (hdefI : (𝕄).TeleDefined E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params))
    {Γ : Ctx} (hΓ : KWfCtx E E.rules d.nlevels true Γ) {k : Nat} {idx : List Term}
    (hidxlen : idx.length = d.indices.length) {T : Term}
    (hinf : Inf E E.rules d.nlevels true Γ (mkApp d.self (varsFrom k d.params.length ++ idx)) T)
    (hk : k + d.params.length ≤ Γ.length) {ρ : Nat → ZFSet.{u}} (hρ : EM.EnvOf lv Γ ρ)
    {ps : List ZFSet.{u}} (hpslen : ps.length = d.params.length)
    (hps : ∀ i, ρ (i + k) = SModel.pushAll (M := 𝕄) ρ₀ ps i) {W : ZFSet.{u}}
    (hW' : (𝕄).interp E E.rules d.nlevels true EM.cv lv Γ
      (mkApp d.self (varsFrom k d.params.length ++ idx)) ρ = some W) :
    ∃ is, (𝕄).interpList E E.rules d.nlevels true EM.cv lv Γ ρ idx = some is ∧
      is.length = d.indices.length ∧
      (𝕄).TeleVals E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params)
        (is.reverse ++ ps) ∧
      W = famSet V hV hVV E d cv lv ps is := by
  have hE : E.ClosedTypes := hW.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have h₀ : E.AnnotatedBy E := Env.AnnotatedBy.refl hW hK
  have hJ : SortJoin E E.rules d.nlevels true := SortJoin.env hW h₀ hK hKB hI
  have hargslen : (varsFrom k d.params.length ++ idx).length =
      d.indices.length + d.params.length := by
    simp only [List.length_append, varsFrom_length, hidxlen]
    omega
  have hhead := KIsProof.not_famConst hE hK hS hL hJ hDty hΓ (Level.params_length _)
    (Level.params_wf d.nlevels) lv
  have hspine : ∀ i, 1 ≤ i → i ≤ (varsFrom k d.params.length ++ idx).length →
      ¬ KIsProof E E.rules d.nlevels true lv Γ (mkApp (const d.name (Level.params d.nlevels))
        ((varsFrom k d.params.length ++ idx).take i)) :=
    fun i _ _ ↦ KIsProof.not_mkApp_take hE hK hS hL hJ hΓ hinf hhead i
  have hDv' : EM.cv d.name (ModelStructure.levelsVal lv (Level.params d.nlevels)) =
      famCode V hV hVV E d cv lv := by
    rw [hlv]
    exact hDv
  obtain ⟨ps', is, hargs, his, htele, rfl⟩ :=
    interp_famApp_inv hspine hhead hDv' hdefI hargslen hW'
  obtain ⟨as, bs, has, hbs, hab⟩ := SModel.interpList_append_eq_some hargs
  have hvars := SEnvModel.interpList_varsFrom hE hK hJ EM lv hΓ hρ (k := k)
    (n := d.params.length) hk
  rw [has] at hvars
  simp only [hps] at hvars
  have hrev : (List.range d.params.length).reverse.map
      (fun i ↦ SModel.pushAll (M := 𝕄) ρ₀ ps i) = ps.reverse := by
    rw [← hpslen]
    exact SModel.map_range_reverse_pushAll (M := 𝕄) ρ₀ ps
  rw [hrev] at hvars
  obtain rfl := Option.some.inj hvars
  have hps'len : ps'.reverse.length = ps.reverse.length := by
    have h₁ := htele.length
    simp only [List.length_append, List.length_reverse, his] at h₁ ⊢
    omega
  obtain ⟨hps', rfl⟩ := List.append_inj hab hps'len
  obtain rfl := List.reverse_inj.1 hps'
  exact ⟨is, hbs, his, htele, rfl⟩

/-- A recursive argument after `rest`, in a model of the environment in which the family denotes
its code, takes its values among `RecVals` of the fixed point: by non-dependence its telescope
reads the arguments before it through their projection, and by positivity the telescope and the
indices do not read the family's value. -/
theorem recVals_of_mem (hW : E.WF) (hK : E.KTyped E.rules true)
    (hKB : E.KTypedBodies E.rules true) (hI : E.KIndWf) (EM : SEnvModel E d.nlevels true (𝕄))
    (hcv : ∀ c, c ≠ d.name → EM.cv c = cv c)
    (hDv : EM.cv d.name lv = famCode V hV hVV E d cv lv)
    (hDty : E.type? d.name = some (d.nlevels, d.familyType))
    (hlv : ModelStructure.levelsVal lv (Level.params d.nlevels) = lv)
    (hdefI : (𝕄).TeleDefined E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params))
    {ps : List ZFSet.{u}} (hpslen : ps.length = d.params.length)
    {rest : List CtorArg} {Θ idx : List Term}
    (hΓ : KWfCtx E E.rules d.nlevels true (d.argTypes rest ++ d.params))
    (hAK : KType E E.rules d.nlevels true (d.argTypes rest ++ d.params)
      (d.argType rest.length (.recur Θ idx)))
    (hpos : (CtorArg.recur Θ idx).Positive d.name)
    (hnd : ∀ (j : Nat) (hj : j < rest.length), rest[j].IsRecur → TeleFree j Θ)
    (hidxlen : idx.length = d.indices.length)
    {vs : List ZFSet.{u}} (hvslen : vs.length = rest.length)
    (hρ : EM.EnvOf lv (d.argTypes rest ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs))
    {W v : ZFSet.{u}}
    (hW' : (𝕄).interp E E.rules d.nlevels true EM.cv lv (d.argTypes rest ++ d.params)
      (d.argType rest.length (.recur Θ idx))
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) = some W)
    (hv : v ∈ (𝕄).El W)
    (hpW : KIsProp E E.rules d.nlevels true lv (d.argTypes rest ++ d.params)
      (d.argType rest.length (.recur Θ idx)) → (𝕄).IsProp W) :
    RecVals V hV hVV E d cv lv (indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps))
      (d.argTypes rest ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) (projRec rest vs))
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) Θ idx v := by
  have hE : E.ClosedTypes := hW.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have h₀ : E.AnnotatedBy E := Env.AnnotatedBy.refl hW hK
  have hJ : SortJoin E E.rules d.nlevels true := SortJoin.env hW h₀ hK hKB hI
  change KType E E.rules d.nlevels true _ (pis Θ (mkApp d.self
    (varsFrom (Θ.length + rest.length) d.params.length ++ idx))) at hAK
  change (𝕄).interp E E.rules d.nlevels true EM.cv lv _ (pis Θ (mkApp d.self
    (varsFrom (Θ.length + rest.length) d.params.length ++ idx))) _ = some W at hW'
  change KIsProp E E.rules d.nlevels true lv _ (pis Θ (mkApp d.self
    (varsFrom (Θ.length + rest.length) d.params.length ++ idx))) → _ at hpW
  obtain ⟨hΘΓ, Tb, mb, hbinf, -⟩ := KType.pis_inv hΓ hAK
  have hTD := SEnvModel.teleDefined hW h₀ hK hKB hI EM lv hρ hΘΓ
  have hagree : SModel.TeleAgree (𝕄) E E.rules d.nlevels true EM.cv lv
      (d.argTypes rest ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) (projRec rest vs)) Θ :=
    teleAgree_projRec hS hL hvslen hnd
  have hΘcv : ∀ A ∈ Θ, ∀ (Γ' : Ctx) (ρ'' : Nat → ZFSet.{u}),
      (𝕄).interp E E.rules d.nlevels true cv lv Γ' A ρ'' =
        (𝕄).interp E E.rules d.nlevels true EM.cv lv Γ' A ρ'' := fun A hA Γ' ρ'' ↦
    SModel.interp_cv_congr_erase (M := 𝕄) (U := d.nlevels) (k1 := true) (lv := lv) hS hL A
      (fun c hc ↦ (hcv c fun h ↦ hpos.1 A hA (h ▸ hc)).symm) Γ' ρ''
  have hidxcv : ∀ (Γ' : Ctx) (ρ'' : Nat → ZFSet.{u}),
      (𝕄).interpList E E.rules d.nlevels true cv lv Γ' ρ'' idx =
        (𝕄).interpList E E.rules d.nlevels true EM.cv lv Γ' ρ'' idx := fun Γ' ρ'' ↦
    SModel.interpList_cv_congr_erase (M := 𝕄) (U := d.nlevels) (k1 := true) (lv := lv) hS hL idx
      (fun s hs c hc ↦ (hcv c fun h ↦ hpos.2 s hs (h ▸ hc)).symm)
  have hargslen : (varsFrom (Θ.length + rest.length) d.params.length ++ idx).length =
      d.indices.length + d.params.length := by
    simp only [List.length_append, varsFrom_length, hidxlen]
    omega
  have hprop : KIsProp E E.rules d.nlevels true lv (Θ ++ (d.argTypes rest ++ d.params))
      (mkApp d.self (varsFrom (Θ.length + rest.length) d.params.length ++ idx)) ↔
      d.level.eval lv = 0 := by
    rw [IndDecl.self, KIsProp.famApp_iff hE hK hS hL hDty hΘΓ hbinf hargslen lv, hlv]
  -- the codomain at a value list of the telescope is the fiber at the values of the indices
  have hfib : ∀ θs, (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv
      (d.argTypes rest ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) Θ θs → ∀ W'',
      (𝕄).interp E E.rules d.nlevels true EM.cv lv (Θ ++ (d.argTypes rest ++ d.params))
        (mkApp d.self (varsFrom (Θ.length + rest.length) d.params.length ++ idx))
        (SModel.pushAll (M := 𝕄)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) θs) = some W'' →
      ∃ is, (𝕄).interpList E E.rules d.nlevels true cv lv (Θ ++ (d.argTypes rest ++ d.params))
        (SModel.pushAll (M := 𝕄)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) θs) idx = some is ∧
        W'' = famSet V hV hVV E d cv lv ps is := by
    intro θs hθs W'' hW''
    have hρθ := SEnvModel.envOf_pushAll hE hK hJ EM lv hρ hΘΓ hθs
    have hθlen : θs.length = Θ.length := hθs.length
    obtain ⟨is, his, -, -, rfl⟩ := interp_famApp_vars hW hK hKB hI EM hDv hDty hlv hdefI hΘΓ
      hidxlen hbinf (by simp only [List.length_append, IndDecl.argTypes_length]; omega) hρθ
      hpslen (fun i ↦ by
        rw [SModel.pushAll_ge _ (by omega), SModel.pushAll_ge _ (by omega)]
        congr 1
        omega) hW''
    exact ⟨is, by rw [hidxcv]; exact his, rfl⟩
  unfold RecVals
  split_ifs with hlev
  · obtain ⟨hv0, hall⟩ := SModel.mem_pis_prop hE hK hS hL hΓ hAK (hprop.mpr hlev) hW' hv hpW
    refine ⟨hv0, fun θs hθs ↦ ?_⟩
    have hθs' := (hagree.teleVals θs).2 ((SModel.teleVals_cv_congr hΘcv θs).1 hθs)
    obtain ⟨W'', hW'', h0⟩ := hall θs hθs'
    obtain ⟨is, his, rfl⟩ := hfib θs hθs' W'' hW''
    exact ⟨is, his, mem_of_mem_toZF h0⟩
  · obtain ⟨g, rfl, hg⟩ :=
      SModel.mem_pis_lamTele hE hK hS hL hΓ hAK (mt hprop.mp hlev) hTD hW' hv
    refine ⟨g, ?_, fun θs hθs ↦ ?_⟩
    · rw [← SModel.TeleAgree.lamTele hagree.symm hTD]
      exact (SModel.lamTele_cv_congr hΘcv g).symm
    · have hθs' := (hagree.teleVals θs).2 ((SModel.teleVals_cv_congr hΘcv θs).1 hθs)
      obtain ⟨W'', hW'', hgW⟩ := hg θs hθs'
      obtain ⟨is, his, rfl⟩ := hfib θs hθs' W'' hW''
      exact ⟨is, his, mem_of_mem_toZF hgW⟩

/-- The values of a constructor's arguments, in a model of the environment in which the family
denotes its code, are the argument values of the operator at the fixed point. -/
theorem argVals_of_teleVals (hW : E.WF) (hK : E.KTyped E.rules true)
    (hKB : E.KTypedBodies E.rules true) (hI : E.KIndWf) (EM : SEnvModel E d.nlevels true (𝕄))
    (hcv : ∀ c, c ≠ d.name → EM.cv c = cv c)
    (hDv : EM.cv d.name lv = famCode V hV hVV E d cv lv)
    (hDty : E.type? d.name = some (d.nlevels, d.familyType))
    (hlv : ModelStructure.levelsVal lv (Level.params d.nlevels) = lv)
    (hdefI : (𝕄).TeleDefined E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params))
    {ps : List ZFSet.{u}} (hP : KWfCtx E E.rules d.nlevels true d.params)
    (hps : (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv [] ρ₀ d.params ps) :
    ∀ (rest : List CtorArg) (vs : List ZFSet.{u}),
      KWfCtx E E.rules d.nlevels true (d.argTypes rest ++ d.params) →
      (∀ a ∈ rest, a.Positive d.name) → IndDecl.argsNondep rest → d.KArgsRecurTyped E rest →
      (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv d.params
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.argTypes rest) vs →
      ArgVals V hV hVV E d cv lv (indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps))
        (SModel.pushAll (M := 𝕄) ρ₀ ps) rest vs := by
  have hE : E.ClosedTypes := hW.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have h₀ : E.AnnotatedBy E := Env.AnnotatedBy.refl hW hK
  have hJ : SortJoin E E.rules d.nlevels true := SortJoin.env hW h₀ hK hKB hI
  have hρP : EM.EnvOf lv d.params (SModel.pushAll (M := 𝕄) ρ₀ ps) := by
    have := SEnvModel.envOf_pushAll hE hK hJ EM lv (EM.envOf_nil lv ρ₀) (Δ := d.params)
      (by simpa using hP) hps
    simpa using this
  have hpslen : ps.length = d.params.length := hps.length
  intro rest
  induction rest with
  | nil =>
    intro vs _ _ _ _ hvs
    cases vs with
    | nil => trivial
    | cons _ _ => exact hvs.elim
  | cons a rest ih =>
    intro vs hΓ hpos hnd hrec hvs
    cases vs with
    | nil => exact hvs.elim
    | cons v vs =>
      obtain ⟨hvs', W, hW', hv, hpW⟩ := hvs
      have hΓ₂ : KWfCtx E E.rules d.nlevels true
          (d.argType rest.length a :: (d.argTypes rest ++ d.params)) := hΓ
      cases hΓ₂ with
      | cons hΓ' hAK =>
      have hvslen : vs.length = rest.length := by rw [hvs'.length, IndDecl.argTypes_length]
      have hρ := SEnvModel.envOf_pushAll hE hK hJ EM lv hρP hΓ' hvs'
      have hpos' : ∀ b ∈ rest, b.Positive d.name := fun b hb ↦ hpos b (List.mem_cons_of_mem _ hb)
      cases a with
      | plain B =>
        refine ⟨ih vs hΓ' hpos' hnd.2 hrec hvs', W, ?_, hv⟩
        rw [← interp_plain_projRec hS hL hnd.1 hvslen,
          SModel.interp_cv_congr_erase (M := 𝕄) (U := d.nlevels) (k1 := true) (lv := lv) hS hL B
            (fun c hc ↦ (hcv c fun h ↦ hpos _ List.mem_cons_self (h ▸ hc)).symm)]
        exact hW'
      | recur Θ idx =>
        exact ⟨ih vs hΓ' hpos' hnd.2 hrec.2 hvs',
          recVals_of_mem hW hK hKB hI EM hcv hDv hDty hlv hdefI hpslen hΓ' hAK
            (hpos _ List.mem_cons_self) hnd.1 hrec.1.2 hvslen hρ hW' hv hpW⟩

/-- The constructors lie in their types, in a model of the environment in which the family
denotes its code and the fibers of the fixed point are sets: at a value list of a constructor's
telescope, its code lies in the fiber at the values of its result indices, by the link with the
operator, and for a family of propositions `∅` does. -/
theorem ctorVal_mem (hW : E.WF) (hK : E.KTyped E.rules true)
    (hKB : E.KTypedBodies E.rules true) (hI : E.KIndWf) (EM : SEnvModel E d.nlevels true (𝕄))
    (hcv : ∀ c, c ≠ d.name → EM.cv c = cv c)
    (hDv : EM.cv d.name lv = famCode V hV hVV E d cv lv)
    (hDty : E.type? d.name = some (d.nlevels, d.familyType))
    (hlv : ModelStructure.levelsVal lv (Level.params d.nlevels) = lv)
    (hdefI : (𝕄).TeleDefined E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params))
    (hpos : d.Positive) (hnd : d.Nondep) {k : Nat} (hk : k < d.ctors.length)
    (hCt : d.KCtorTyped E d.ctors[k])
    (hcK : KType E E.rules d.nlevels true [] (d.ctorType d.ctors[k]))
    (hset : ∀ ps, (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv [] ρ₀ d.params ps → ∀ is,
      ∃ Z : ZFSet.{u},
        (Z : Set ZFSet.{u}) = indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps) is)
    (ρ : Nat → ZFSet.{u}) :
    ∃ w, (𝕄).interp E E.rules d.nlevels true EM.cv lv [] (d.ctorType d.ctors[k]) ρ = some w ∧
      ctorVal V hV hVV E d lv EM.cv k d.ctors[k] ∈ (𝕄).El w ∧
      (KIsProp E E.rules d.nlevels true lv [] (d.ctorType d.ctors[k]) → (𝕄).IsProp w) := by
  have hE : E.ClosedTypes := hW.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have h₀ : E.AnnotatedBy E := Env.AnnotatedBy.refl hW hK
  have hJ : SortJoin E E.rules d.nlevels true := SortJoin.env hW h₀ hK hKB hI
  have hcmem : d.ctors[k] ∈ d.ctors := List.getElem_mem hk
  obtain ⟨hposA, hposI⟩ := hpos _ hcmem
  -- the value of the closed type does not depend on the environment
  have hcl : (d.ctorType d.ctors[k]).Closed := by
    obtain ⟨m, hm⟩ := KType.sound_sort hE hS hL .empty hcK
    exact (hm.closed hE).1
  have hρ₀ : (𝕄).interp E E.rules d.nlevels true EM.cv lv [] (d.ctorType d.ctors[k]) ρ =
      (𝕄).interp E E.rules d.nlevels true EM.cv lv [] (d.ctorType d.ctors[k]) ρ₀ :=
    SModel.interp_closedN_congr _ hcl [] fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  rw [hρ₀]
  obtain ⟨Dc, mc, hcD, hDmc⟩ := hcK
  obtain ⟨w, hw, -, hpw⟩ :=
    SEnvModel.type_val hW h₀ hK hKB hI EM lv .nil hcD hDmc (EM.envOf_nil lv ρ₀)
  refine ⟨w, hw, ?_, hpw⟩
  have hcK : KType E E.rules d.nlevels true [] (d.ctorType d.ctors[k]) := ⟨Dc, mc, hcD, hDmc⟩
  rw [IndDecl.ctorType_eq] at hcK hw
  obtain ⟨hctx, Tb, mb, hbinf, hTb⟩ := KType.pis_inv .nil hcK
  have hctx' : KWfCtx E E.rules d.nlevels true (d.ctorTele d.ctors[k]) := by simpa using hctx
  have hTD := SEnvModel.teleDefined hW h₀ hK hKB hI EM lv (EM.envOf_nil lv ρ₀)
    (Δ := d.ctorTele d.ctors[k]) hctx
  have hP : KWfCtx E E.rules d.nlevels true d.params := by
    have := hCt.args.drop (d.argTypes d.ctors[k].args).length
    rwa [List.drop_left] at this
  have hprop : KIsProp E E.rules d.nlevels true lv (d.ctorTele d.ctors[k] ++ [])
      (d.ctorBody d.ctors[k]) ↔ d.level.eval lv = 0 := by
    rw [IndDecl.ctorBody, IndDecl.self, KIsProp.famApp_iff hE hK hS hL hDty hctx hbinf
      (by simp [hCt.indices_length]; omega) lv, hlv]
  -- at a value list of the telescope, the body is a fiber containing the constructor's value
  have hbody : ∀ vs, (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv [] ρ₀
      (d.ctorTele d.ctors[k]) vs →
      ∃ W, (𝕄).interp E E.rules d.nlevels true EM.cv lv (d.ctorTele d.ctors[k] ++ [])
        (d.ctorBody d.ctors[k]) (SModel.pushAll (M := 𝕄) ρ₀ vs) = some W ∧
        (if d.level.eval lv = 0 then ∅ else ctorCode k (vs.take d.ctors[k].args.length)) ∈
          (𝕄).El W := by
    intro vs hvs
    have hvslen : vs.length = d.ctors[k].args.length + d.params.length := by
      rw [hvs.length, IndDecl.ctorTele, List.length_append, IndDecl.argTypes_length]
    have hsplit : vs = vs.take d.ctors[k].args.length ++ vs.drop d.ctors[k].args.length :=
      (List.take_append_drop _ _).symm
    have htlen : (vs.take d.ctors[k].args.length).length =
        (d.argTypes d.ctors[k].args).length := by
      rw [List.length_take_of_le (by omega), IndDecl.argTypes_length]
    have hρ := SEnvModel.envOf_pushAll hE hK hJ EM lv (EM.envOf_nil lv ρ₀) hctx hvs
    rw [hsplit, IndDecl.ctorTele] at hvs
    obtain ⟨hps, hargs⟩ := (SModel.teleVals_append d.params _ htlen).1 hvs
    rw [List.append_nil] at hargs
    obtain ⟨W, hW', -, -⟩ := SEnvModel.type_val hW h₀ hK hKB hI EM lv hctx hbinf hTb hρ
    have hpslen : (vs.drop d.ctors[k].args.length).length = d.params.length := by
      rw [List.length_drop]
      omega
    have hpush : SModel.pushAll (M := 𝕄) ρ₀ vs = SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) ρ₀ (vs.drop d.ctors[k].args.length))
        (vs.take d.ctors[k].args.length) := by
      conv_lhs => rw [hsplit]
      rw [SModel.pushAll_append]
    obtain ⟨is, his, -, -, rfl⟩ := interp_famApp_vars hW hK hKB hI EM hDv hDty hlv hdefI hctx
      hCt.indices_length hbinf (by simp [IndDecl.ctorTele]) hρ hpslen (fun i ↦ by
        rw [hpush, SModel.pushAll_ge _ (by rw [List.length_take_of_le (by omega)]; omega)]
        congr 1
        rw [List.length_take_of_le (by omega)]
        omega) hW'
    have hAV := argVals_of_teleVals hW hK hKB hI EM hcv hDv hDty hlv hdefI hP hps d.ctors[k].args
      _ hCt.args hposA (hnd _ hcmem) hCt.recur hargs
    have hidx : (𝕄).interpList E E.rules d.nlevels true cv lv
        (d.argTypes d.ctors[k].args ++ d.params)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ (vs.drop d.ctors[k].args.length))
          (vs.take d.ctors[k].args.length)) d.ctors[k].indices = some is := by
      rw [SModel.interpList_cv_congr_erase (M := 𝕄) (U := d.nlevels) (k1 := true) (lv := lv)
        hS hL _ (fun t ht c hc ↦ (hcv c fun h ↦ hposI t ht (h ▸ hc)).symm), ← hpush]
      simpa [IndDecl.ctorTele] using his
    have hmem : (if d.level.eval lv = 0 then ∅ else ctorCode k (vs.take d.ctors[k].args.length)) ∈
        indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ (vs.drop d.ctors[k].args.length))
          is := by
      rw [← indFam_fix]
      exact ⟨k, hk, _, hAV, hidx, rfl⟩
    refine ⟨_, hW', ?_⟩
    show _ ∈ toZF _
    have h := toZF_eq (hset (vs.drop d.ctors[k].args.length) hps is)
    rw [← h] at hmem
    exact hmem
  unfold ctorVal
  split_ifs with hlev
  · obtain ⟨W, hW', h0⟩ := SModel.pis_mem_empty hE hK hS hL .nil hcK (hprop.mpr hlev) hTD
      fun vs hvs ↦ by simpa [hlev] using hbody vs hvs
    rw [hw] at hW'
    obtain rfl := Option.some.inj hW'
    exact h0
  · obtain ⟨W, hW', hmem⟩ := SModel.pis_mem_lamTele hE hK hS hL .nil _ hcK (mt hprop.mp hlev)
      hTD fun vs hvs ↦ by simpa [hlev] using hbody vs hvs
    rw [hw] at hW'
    obtain rfl := Option.some.inj hW'
    exact hmem

/-- The fibers of the fixed point of a family of propositions have no element but `∅`. -/
theorem eq_empty_of_mem_indFam (hprop : d.level.eval lv = 0) {ρP : Nat → ZFSet.{u}}
    {is : List ZFSet.{u}} {x : ZFSet.{u}} (hx : x ∈ indFam V hV hVV E d cv lv ρP is) : x = ∅ := by
  rw [← indFam_fix] at hx
  obtain ⟨k, hk, vs, -, -, rfl⟩ := hx
  rw [ite_eq_left hprop]

/-- The fibers of a family of propositions are sets. -/
theorem indFam_set_of_prop (hprop : d.level.eval lv = 0) (ρP : Nat → ZFSet.{u})
    (is : List ZFSet.{u}) :
    ∃ Z : ZFSet.{u}, (Z : Set ZFSet.{u}) = indFam V hV hVV E d cv lv ρP is := by
  refine ⟨({∅} : ZFSet.{u}).sep fun x ↦ x ∈ indFam V hV hVV E d cv lv ρP is,
    Set.ext fun x ↦ ?_⟩
  change x ∈ ZFSet.sep _ _ ↔ _
  rw [ZFSet.mem_sep, ZFSet.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨eq_empty_of_mem_indFam hprop h, h⟩⟩

/-- The fibers of a family of propositions are propositions. -/
theorem famSet_mem_prop (hprop : d.level.eval lv = 0) (ps is : List ZFSet.{u}) :
    famSet V hV hVV E d cv lv ps is ∈ (𝕄).El ((𝕄).sortVal 0) := by
  show famSet V hV hVV E d cv lv ps is ∈ ({∅} : ZFSet.{u}).powerset
  rw [ZFSet.mem_powerset]
  intro x hx
  rw [eq_empty_of_mem_indFam hprop (mem_of_mem_toZF hx)]
  exact ZFSet.mem_singleton.2 rfl

/-- The fibers of a data family lie in its universe when the types of the constructors'
arguments do (`ArgsIn`), the universe below containing `ω`. -/
theorem famSet_mem_data (hdata : d.level.eval lv ≠ 0)
    (hω : ZFSet.omega ∈ V (d.level.eval lv - 1)) {ps : List ZFSet.{u}}
    (hA : ∀ (k : Nat) (hk : k < d.ctors.length), ArgsIn V hV hVV E d cv lv
      (V (d.level.eval lv - 1)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args)
    (is : List ZFSet.{u}) :
    famSet V hV hVV E d cv lv ps is ∈ (𝕄).El ((𝕄).sortVal (d.level.eval lv)) := by
  obtain ⟨Z, hZW, hZ⟩ := indFam_mem (hV _) hω hdata hA is
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdata
  show famSet V hV hVV E d cv lv ps is ∈ sortVal V (d.level.eval lv)
  rw [famSet, toZF_eq_of hZ, hn]
  rw [hn] at hZW
  exact hZW

/-- The family's code lies in its type when its fibers lie in its universe. -/
theorem famCode_mem (hE : E.ClosedTypes) (hK : E.KTyped E.rules true)
    (hFK : KType E E.rules d.nlevels true [] d.familyType)
    (hdefI : (𝕄).TeleDefined E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params))
    (hfib : ∀ ps, (𝕄).TeleVals E E.rules d.nlevels true cv lv [] ρ₀ d.params ps → ∀ is,
      famSet V hV hVV E d cv lv ps is ∈ (𝕄).El ((𝕄).sortVal (d.level.eval lv))) :
    ∃ w, (𝕄).interp E E.rules d.nlevels true cv lv [] d.familyType ρ₀ = some w ∧
      famCode V hV hVV E d cv lv ∈ (𝕄).El w := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hF : d.familyType = pis (d.indices ++ d.params) (sort d.level) := by
    rw [IndDecl.familyType, pis_append]
  rw [hF] at hFK ⊢
  have hnp := mt (KIsProp.pis_iff hE hK hS hL (lv := lv) .nil hFK).mpr
    (KIsProp.not_pis_sort hE hK hS hL .nil hFK)
  refine SModel.pis_mem_lamTele hE hK hS hL .nil _ hFK hnp hdefI fun vs hvs ↦ ⟨_, rfl, ?_⟩
  have hlen : vs.length = d.indices.length + d.params.length := by
    rw [hvs.length, List.length_append]
  have hsplit : vs = vs.take d.indices.length ++ vs.drop d.indices.length :=
    (List.take_append_drop _ _).symm
  rw [hsplit, SModel.teleVals_append _ _ (by simp; omega)] at hvs
  exact hfib _ hvs.1 _

/-- In a model in which the family denotes the code of the singletons, a defined application of
the family to its parameters and indices denotes `{∅}`. -/
theorem interp_unitApp {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → ZFSet.{u}} {lv' : Nat → Nat} {Γ : Ctx} {ρ : Nat → ZFSet.{u}}
    {ls : List Level} {args : List Term} {W : ZFSet.{u}}
    (hspine : ∀ i, 1 ≤ i → i ≤ args.length →
      ¬ KIsProof E' S' U' true lv' Γ (mkApp (const d.name ls) (args.take i)))
    (hhead : ¬ KIsProof E' S' U' true lv' Γ (const d.name ls))
    (hD : cv' d.name (ModelStructure.levelsVal lv' ls) = unitCode V hV hVV E d cv lv)
    (hdef : (𝕄).TeleDefined E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params))
    (hlen : args.length = d.indices.length + d.params.length)
    (h : (𝕄).interp E' S' U' true cv' lv' Γ (mkApp (const d.name ls) args) ρ = some W) :
    W = {∅} := by
  rw [SModel.interp_mkApp hspine] at h
  have hc : (𝕄).interp E' S' U' true cv' lv' Γ (const d.name ls) ρ =
      some (unitCode V hV hVV E d cv lv) := by
    simp only [SModel.interp, SModel.ifProof_neg hhead, hD]
  rw [hc, Option.bind_some] at h
  obtain ⟨vals, hvals, happ⟩ := Option.bind_eq_some_iff.1 h
  rw [SModel.appList_eq_appVals, unitCode] at happ
  have hvlen : vals.reverse.length = (d.indices ++ d.params).length := by
    rw [List.length_reverse, SModel.interpList_length hvals, hlen, List.length_append]
  exact (SModel.appVals_lamTele_inv _ hdef hvlen happ).2

/-- The code of the singletons lies in the family's type. -/
theorem unitCode_mem (hE : E.ClosedTypes) (hK : E.KTyped E.rules true)
    (hFK : KType E E.rules d.nlevels true [] d.familyType)
    (hdefI : (𝕄).TeleDefined E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params)) :
    ∃ w, (𝕄).interp E E.rules d.nlevels true cv lv [] d.familyType ρ₀ = some w ∧
      unitCode V hV hVV E d cv lv ∈ (𝕄).El w := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hF : d.familyType = pis (d.indices ++ d.params) (sort d.level) := by
    rw [IndDecl.familyType, pis_append]
  rw [hF] at hFK ⊢
  have hnp := mt (KIsProp.pis_iff hE hK hS hL (lv := lv) .nil hFK).mpr
    (KIsProp.not_pis_sort hE hK hS hL .nil hFK)
  refine SModel.pis_mem_lamTele hE hK hS hL .nil _ hFK hnp hdefI fun vs _ ↦ ⟨_, rfl, ?_⟩
  show ({∅} : ZFSet.{u}) ∈ sortVal V (d.level.eval lv)
  cases d.level.eval lv with
  | zero => exact ZFSet.mem_powerset.2 fun _ hx ↦ hx
  | succ n => exact (hV n).singleton_mem (hV n).empty_mem

/-- Membership of the entries of a telescope in `W` does not depend on the environment where the
entries interpret alike. -/
theorem TeleAgree.teleIn {S : RuleSet} {U : Nat} {cv' : Name → (Nat → Nat) → ZFSet.{u}}
    {W : ZFSet.{u}} {Γ : Ctx} {ρ₁ ρ₂ : Nat → ZFSet.{u}} :
    ∀ {Θ : List Term}, SModel.TeleAgree (𝕄) E S U true cv' lv Γ ρ₁ ρ₂ Θ →
      TeleIn V hV hVV E S U true cv' lv W Γ ρ₂ Θ → TeleIn V hV hVV E S U true cv' lv W Γ ρ₁ Θ
  | [], _, _ => trivial
  | _ :: _, h, ⟨hΘ, hA⟩ => ⟨TeleAgree.teleIn h.1 hΘ, fun θs hθs ↦ by
      rw [h.2 θs ((SModel.TeleVals.length hθs))]
      exact hA θs ((h.1.teleVals θs).1 hθs)⟩

/-- Membership of the entries of a telescope in `W` agrees for two readings of it. -/
theorem TeleSame.teleIn {E₁ E₂ : Env} {S₁ S₂ : RuleSet} {U₁ U₂ : Nat}
    {cv₁ cv₂ : Name → (Nat → Nat) → ZFSet.{u}} {W : ZFSet.{u}} {Γ : Ctx} {ρ : Nat → ZFSet.{u}} :
    ∀ {Θ : List Term}, SModel.TeleSame (𝕄) E₁ S₁ U₁ cv₁ E₂ S₂ U₂ cv₂ true lv Γ Θ →
      TeleIn V hV hVV E₂ S₂ U₂ true cv₂ lv W Γ ρ Θ → TeleIn V hV hVV E₁ S₁ U₁ true cv₁ lv W Γ ρ Θ
  | [], _, _ => trivial
  | _ :: _, h, ⟨hΘ, hA⟩ => ⟨TeleSame.teleIn h.1 hΘ, fun θs hθs ↦ by
      rw [h.2.1, h.2.2]
      exact hA θs ((h.1.teleVals θs).1 hθs)⟩

/-- The entries of a well-formed telescope formed at universes at most `n + 1` lie in `V n` at the
value lists of a telescope over an environment of its context, in a model of the environment. -/
theorem teleIn_of_sortsLe (hW : E.WF) (hK : E.KTyped E.rules true)
    (hKB : E.KTypedBodies E.rules true) (hI : E.KIndWf) (EM : SEnvModel E d.nlevels true (𝕄))
    {n : Nat} {Γ : Ctx} {ρ : Nat → ZFSet.{u}} (hρ : EM.EnvOf lv Γ ρ) :
    ∀ {Θ : List Term}, KWfCtx E E.rules d.nlevels true (Θ ++ Γ) →
      TeleSortsLe E E.rules d.nlevels true lv (n + 1) Γ Θ →
      TeleIn V hV hVV E E.rules d.nlevels true EM.cv lv (V n) Γ ρ Θ
  | [], _, _ => trivial
  | A :: Θ, hΘ, hsl => by
    have h₀ : E.AnnotatedBy E := Env.AnnotatedBy.refl hW hK
    have hJ : SortJoin E E.rules d.nlevels true := SortJoin.env hW h₀ hK hKB hI
    cases hΘ with
    | cons hΘ' hA =>
      obtain ⟨D, ℓ, hAD, hDℓ⟩ := hA
      refine ⟨teleIn_of_sortsLe hW hK hKB hI EM hρ hΘ' hsl.1, fun θs hθs ↦ ?_⟩
      have hρ' := SEnvModel.envOf_pushAll hW.closedTypes hK hJ EM lv hρ hΘ' hθs
      obtain ⟨X, hX, hXs, hpX⟩ := SEnvModel.type_val hW h₀ hK hKB hI EM lv hΘ' hAD hDℓ hρ'
      exact ⟨X, mem_of_mem_sortVal hV hVV hXs (hsl.2 D ℓ hAD hDℓ), hX, hpX⟩

/-- In the model in which the family denotes the code of the singletons, the values of a data
family's constructor arguments that are `∅` at the recursive ones extend to value lists of the
constructor's telescope: a recursive argument there has the constant curried code of `∅`, and
by non-dependence and positivity the other arguments read the same types. -/
theorem exists_teleVals_of_plainVals (hW : E.WF) (hK : E.KTyped E.rules true)
    (hKB : E.KTypedBodies E.rules true) (hI : E.KIndWf) (EM : SEnvModel E d.nlevels true (𝕄))
    (hcv : ∀ c, c ≠ d.name → EM.cv c = cv c)
    (hDu : EM.cv d.name lv = unitCode V hV hVV E d cv lv)
    (hDty : E.type? d.name = some (d.nlevels, d.familyType))
    (hlv : ModelStructure.levelsVal lv (Level.params d.nlevels) = lv)
    (hdefI : (𝕄).TeleDefined E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params))
    (hdata : d.level.eval lv ≠ 0) {ps : List ZFSet.{u}}
    (hP : KWfCtx E E.rules d.nlevels true d.params)
    (hps : (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv [] ρ₀ d.params ps) :
    ∀ (rest : List CtorArg) (vs : List ZFSet.{u}),
      KWfCtx E E.rules d.nlevels true (d.argTypes rest ++ d.params) →
      (∀ a ∈ rest, a.Positive d.name) → IndDecl.argsNondep rest → d.KArgsRecurTyped E rest →
      PlainVals V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps) rest vs →
      ∃ ws, (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv d.params
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.argTypes rest) ws ∧ projRec rest ws = vs := by
  have hE : E.ClosedTypes := hW.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have h₀ : E.AnnotatedBy E := Env.AnnotatedBy.refl hW hK
  have hJ : SortJoin E E.rules d.nlevels true := SortJoin.env hW h₀ hK hKB hI
  have hρP : EM.EnvOf lv d.params (SModel.pushAll (M := 𝕄) ρ₀ ps) := by
    have := SEnvModel.envOf_pushAll hE hK hJ EM lv (EM.envOf_nil lv ρ₀) (Δ := d.params)
      (by simpa using hP) hps
    simpa using this
  have hpslen : ps.length = d.params.length := hps.length
  intro rest
  induction rest with
  | nil =>
    intro vs _ _ _ _ hvs
    cases vs with
    | nil => exact ⟨[], trivial, rfl⟩
    | cons _ _ => exact hvs.elim
  | cons a rest ih =>
    intro vs hΓ hpos hnd hrec hvs
    cases vs with
    | nil => cases a <;> exact hvs.elim
    | cons v vs =>
      have hΓ₂ : KWfCtx E E.rules d.nlevels true
          (d.argType rest.length a :: (d.argTypes rest ++ d.params)) := hΓ
      cases hΓ₂ with
      | cons hΓ' hAK =>
      have hpos' : ∀ b ∈ rest, b.Positive d.name := fun b hb ↦ hpos b (List.mem_cons_of_mem _ hb)
      cases a with
      | plain B =>
        obtain ⟨hpv, W, hW', hv⟩ := hvs
        obtain ⟨ws, hws, hproj⟩ := ih vs hΓ' hpos' hnd.2 hrec hpv
        have hwslen : ws.length = rest.length := by rw [hws.length, IndDecl.argTypes_length]
        have hρ := SEnvModel.envOf_pushAll hE hK hJ EM lv hρP hΓ' hws
        have hval : (𝕄).interp E E.rules d.nlevels true EM.cv lv (d.argTypes rest ++ d.params) B
            (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) ws) = some W := by
          rw [← SModel.interp_cv_congr_erase (M := 𝕄) (U := d.nlevels) (k1 := true) (lv := lv)
            hS hL B (fun c hc ↦ (hcv c fun h ↦ hpos _ List.mem_cons_self (h ▸ hc)).symm),
            interp_plain_projRec hS hL hnd.1 hwslen, hproj]
          exact hW'
        obtain ⟨D, ℓ, hBD, hDℓ⟩ := hAK
        obtain ⟨W'', hW'', -, hpW⟩ := SEnvModel.type_val hW h₀ hK hKB hI EM lv hΓ' hBD hDℓ hρ
        change (𝕄).interp E E.rules d.nlevels true EM.cv lv _ B _ = _ at hW''
        rw [hval] at hW''
        obtain rfl := Option.some.inj hW''
        exact ⟨v :: ws, ⟨hws, W, hval, hv, hpW⟩, by simp [projRec, hproj]⟩
      | recur Θ idx =>
        obtain ⟨hpv, rfl⟩ := hvs
        obtain ⟨ws, hws, hproj⟩ := ih vs hΓ' hpos' hnd.2 hrec.2 hpv
        have hρ := SEnvModel.envOf_pushAll hE hK hJ EM lv hρP hΓ' hws
        have hAK' := hAK
        change KType E E.rules d.nlevels true _ (pis Θ (mkApp d.self
          (varsFrom (Θ.length + rest.length) d.params.length ++ idx))) at hAK'
        obtain ⟨hΘΓ, Tb, mb, hbinf, hTb⟩ := KType.pis_inv hΓ' hAK'
        have hTD := SEnvModel.teleDefined hW h₀ hK hKB hI EM lv hρ hΘΓ
        have hargslen : (varsFrom (Θ.length + rest.length) d.params.length ++ idx).length =
            d.indices.length + d.params.length := by
          simp only [List.length_append, varsFrom_length, hrec.1.2]
          omega
        have hnp : ¬ KIsProp E E.rules d.nlevels true lv (Θ ++ (d.argTypes rest ++ d.params))
            (mkApp d.self (varsFrom (Θ.length + rest.length) d.params.length ++ idx)) := by
          rw [IndDecl.self, KIsProp.famApp_iff hE hK hS hL hDty hΘΓ hbinf hargslen lv, hlv]
          exact hdata
        have hhead := KIsProof.not_famConst hE hK hS hL hJ hDty hΘΓ (Level.params_length _)
          (Level.params_wf d.nlevels) lv
        have hDu' : EM.cv d.name (ModelStructure.levelsVal lv (Level.params d.nlevels)) =
            unitCode V hV hVV E d cv lv := by
          rw [hlv]
          exact hDu
        obtain ⟨W, hW', hu⟩ := SModel.pis_mem_lamTele hE hK hS hL hΓ'
          (fun _ ↦ (∅ : ZFSet.{u})) hAK' hnp hTD
          fun θs hθs ↦ by
            have hρθ := SEnvModel.envOf_pushAll hE hK hJ EM lv hρ hΘΓ hθs
            obtain ⟨Wb, hWb, -, -⟩ :=
              SEnvModel.type_val hW h₀ hK hKB hI EM lv hΘΓ hbinf hTb hρθ
            have := interp_unitApp
              (fun i _ _ ↦ KIsProof.not_mkApp_take hE hK hS hL hJ hΘΓ hbinf hhead i)
              hhead hDu' hdefI hargslen hWb
            subst this
            exact ⟨_, hWb, ZFSet.mem_singleton.2 rfl⟩
        obtain ⟨D, ℓ, hAD, hDℓ⟩ := hAK
        obtain ⟨W'', hW'', -, hpW⟩ := SEnvModel.type_val hW h₀ hK hKB hI EM lv hΓ' hAD hDℓ hρ
        change (𝕄).interp E E.rules d.nlevels true EM.cv lv _ (pis Θ (mkApp d.self
          (varsFrom (Θ.length + rest.length) d.params.length ++ idx))) _ = _ at hW''
        rw [hW'] at hW''
        obtain rfl := Option.some.inj hW''
        exact ⟨_ :: ws, ⟨hws, W, hW', hu, hpW⟩, by simp [projRec, hproj]⟩

/-- The universe constraint read in the model: for a data family, at the values of the
parameters, the types of the constructors' arguments and the telescopes of the recursive ones lie
in the universe below the family's, by validity in the model in which the family denotes the code
of the singletons. -/
theorem argsIn_of_unit (hW : E.WF) (hK : E.KTyped E.rules true)
    (hKB : E.KTypedBodies E.rules true) (hI : E.KIndWf) (EM : SEnvModel E d.nlevels true (𝕄))
    (hcv : ∀ c, c ≠ d.name → EM.cv c = cv c)
    (hDu : EM.cv d.name lv = unitCode V hV hVV E d cv lv)
    (hDty : E.type? d.name = some (d.nlevels, d.familyType))
    (hlv : ModelStructure.levelsVal lv (Level.params d.nlevels) = lv)
    (hdefI : (𝕄).TeleDefined E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params))
    (hdata : d.level.eval lv ≠ 0) {ps : List ZFSet.{u}}
    (hP : KWfCtx E E.rules d.nlevels true d.params)
    (hps : (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv [] ρ₀ d.params ps) :
    ∀ (rest : List CtorArg),
      KWfCtx E E.rules d.nlevels true (d.argTypes rest ++ d.params) →
      (∀ a ∈ rest, a.Positive d.name) → IndDecl.argsNondep rest → d.KArgsRecurTyped E rest →
      d.KArgsUniverseOk E rest →
      ArgsIn V hV hVV E d cv lv (V (d.level.eval lv - 1)) (SModel.pushAll (M := 𝕄) ρ₀ ps)
        rest := by
  have hE : E.ClosedTypes := hW.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have h₀ : E.AnnotatedBy E := Env.AnnotatedBy.refl hW hK
  have hJ : SortJoin E E.rules d.nlevels true := SortJoin.env hW h₀ hK hKB hI
  have hρP : EM.EnvOf lv d.params (SModel.pushAll (M := 𝕄) ρ₀ ps) := by
    have := SEnvModel.envOf_pushAll hE hK hJ EM lv (EM.envOf_nil lv ρ₀) (Δ := d.params)
      (by simpa using hP) hps
    simpa using this
  have hlev : ∀ {ℓ : Level}, (ℓ ≤ d.level ∨ d.level ≈ Level.zero) →
      ℓ.eval lv ≤ d.level.eval lv - 1 + 1 := by
    intro ℓ h
    rcases h with h | h
    · have := h lv
      omega
    · exact absurd (Level.equiv_def.mp h lv) hdata
  intro rest
  induction rest with
  | nil => intros; trivial
  | cons a rest ih =>
    intro hΓ hpos hnd hrec huniv
    have hΓ₂ : KWfCtx E E.rules d.nlevels true
        (d.argType rest.length a :: (d.argTypes rest ++ d.params)) := hΓ
    cases hΓ₂ with
    | cons hΓ' hAK =>
    have hpos' : ∀ b ∈ rest, b.Positive d.name := fun b hb ↦ hpos b (List.mem_cons_of_mem _ hb)
    cases a with
    | plain B =>
      refine ⟨ih hΓ' hpos' hnd.2 hrec huniv.2, fun vs hpv ↦ ?_⟩
      obtain ⟨ws, hws, hproj⟩ := exists_teleVals_of_plainVals hW hK hKB hI EM hcv hDu hDty hlv
        hdefI hdata hP hps rest vs hΓ' hpos' hnd.2 hrec hpv
      have hwslen : ws.length = rest.length := by rw [hws.length, IndDecl.argTypes_length]
      have hρ := SEnvModel.envOf_pushAll hE hK hJ EM lv hρP hΓ' hws
      have hval : (𝕄).interp E E.rules d.nlevels true EM.cv lv (d.argTypes rest ++ d.params) B
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) ws) =
          (𝕄).interp E E.rules d.nlevels true cv lv (d.argTypes rest ++ d.params) B
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) := by
        rw [← SModel.interp_cv_congr_erase (M := 𝕄) (U := d.nlevels) (k1 := true) (lv := lv)
          hS hL B (fun c hc ↦ (hcv c fun h ↦ hpos _ List.mem_cons_self (h ▸ hc)).symm),
          interp_plain_projRec hS hL hnd.1 hwslen, hproj]
      obtain ⟨⟨D₁, ℓ₁, hBD₁, hD₁, hle⟩, -⟩ := huniv
      obtain ⟨D, ℓ, hBD, hDℓ⟩ := hAK
      obtain ⟨X, hX, hXs, -⟩ := SEnvModel.type_val hW h₀ hK hKB hI EM lv hΓ' hBD hDℓ hρ
      have hℓℓ := Level.equiv_def.mp (Inf.typeSort_unique hS hL hBD hDℓ hBD₁ hD₁) lv
      refine ⟨X, mem_of_mem_sortVal hV hVV hXs (hℓℓ ▸ hlev hle), ?_⟩
      rw [← hval]
      exact hX
    | recur Θ idx =>
      refine ⟨ih hΓ' hpos' hnd.2 hrec.2 huniv.2, fun vs hpv ↦ ?_⟩
      obtain ⟨ws, hws, hproj⟩ := exists_teleVals_of_plainVals hW hK hKB hI EM hcv hDu hDty hlv
        hdefI hdata hP hps rest vs hΓ' hpos' hnd.2 hrec.2 hpv
      have hwslen : ws.length = rest.length := by rw [hws.length, IndDecl.argTypes_length]
      have hρ := SEnvModel.envOf_pushAll hE hK hJ EM lv hρP hΓ' hws
      obtain ⟨⟨D₁, ℓ₁, hAD₁, hD₁, hle⟩, -⟩ := huniv
      change Inf E E.rules d.nlevels true _ (pis Θ (mkApp d.self
        (varsFrom (Θ.length + rest.length) d.params.length ++ idx))) D₁ at hAD₁
      change KType E E.rules d.nlevels true _ (pis Θ (mkApp d.self
        (varsFrom (Θ.length + rest.length) d.params.length ++ idx))) at hAK
      obtain ⟨hΘΓ, -⟩ := KType.pis_inv hΓ' hAK
      have hargslen : (varsFrom (Θ.length + rest.length) d.params.length ++ idx).length =
          d.indices.length + d.params.length := by
        simp only [List.length_append, varsFrom_length, hrec.1.2]
        omega
      have hcod : ∀ D' ℓ', Inf E E.rules d.nlevels true (Θ ++ (d.argTypes rest ++ d.params))
          (mkApp d.self (varsFrom (Θ.length + rest.length) d.params.length ++ idx)) D' →
          E.TypeSort E.rules d.nlevels true D' ℓ' → ℓ'.eval lv ≠ 0 := by
        intro D' ℓ' h' hD'
        have := Level.equiv_def.mp (Inf.famApp_sort hS hL hDty h' hargslen h' hD') lv
        rw [this, Level.eval_inst]
        change d.level.eval (ModelStructure.levelsVal lv (Level.params d.nlevels)) ≠ 0
        rw [hlv]
        exact hdata
      have hsl := (Inf.pis_sortsLe hS hL Θ hAD₁ hD₁ hcod).mono (hlev hle)
      have hin := teleIn_of_sortsLe hW hK hKB hI EM hρ hΘΓ hsl
      have hsame : SModel.TeleSame (𝕄) E E.rules d.nlevels cv E E.rules d.nlevels EM.cv true lv
          (d.argTypes rest ++ d.params) Θ :=
        SModel.teleSame_cv hS hL fun A hA c hc ↦
          (hcv c fun h ↦ (hpos _ List.mem_cons_self).1 A hA (h ▸ hc)).symm
      have hagree : SModel.TeleAgree (𝕄) E E.rules d.nlevels true cv lv
          (d.argTypes rest ++ d.params)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) ws)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) (projRec rest ws)) Θ :=
        teleAgree_projRec hS hL hwslen hnd.1
      rw [← hproj]
      exact TeleAgree.teleIn hagree.symm (TeleSame.teleIn hsame hin)

/-- Conversely to `recVals_of_mem`, a value among `RecVals` of the fixed point lies in the
interpretation of the recursive argument's type, in a model of the environment in which the
family denotes its code and the fibers of the fixed point are sets. -/
theorem mem_of_recVals (hW : E.WF) (hK : E.KTyped E.rules true)
    (hKB : E.KTypedBodies E.rules true) (hI : E.KIndWf) (EM : SEnvModel E d.nlevels true (𝕄))
    (hcv : ∀ c, c ≠ d.name → EM.cv c = cv c)
    (hDv : EM.cv d.name lv = famCode V hV hVV E d cv lv)
    (hDty : E.type? d.name = some (d.nlevels, d.familyType))
    (hlv : ModelStructure.levelsVal lv (Level.params d.nlevels) = lv)
    (hdefI : (𝕄).TeleDefined E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params))
    (hset : ∀ ps, (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv [] ρ₀ d.params ps → ∀ is,
      ∃ Z : ZFSet.{u},
        (Z : Set ZFSet.{u}) = indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps) is)
    {ps : List ZFSet.{u}}
    (hps : (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv [] ρ₀ d.params ps)
    {rest : List CtorArg} {Θ idx : List Term}
    (hΓ : KWfCtx E E.rules d.nlevels true (d.argTypes rest ++ d.params))
    (hAK : KType E E.rules d.nlevels true (d.argTypes rest ++ d.params)
      (d.argType rest.length (.recur Θ idx)))
    (hpos : (CtorArg.recur Θ idx).Positive d.name)
    (hnd : ∀ (j : Nat) (hj : j < rest.length), rest[j].IsRecur → TeleFree j Θ)
    (hidxlen : idx.length = d.indices.length)
    {vs : List ZFSet.{u}} (hvslen : vs.length = rest.length)
    (hρ : EM.EnvOf lv (d.argTypes rest ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs))
    {v : ZFSet.{u}}
    (hrv : RecVals V hV hVV E d cv lv (indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps))
      (d.argTypes rest ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) (projRec rest vs))
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) Θ idx v) :
    ∃ W, (𝕄).interp E E.rules d.nlevels true EM.cv lv (d.argTypes rest ++ d.params)
      (d.argType rest.length (.recur Θ idx))
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) = some W ∧ v ∈ (𝕄).El W ∧
      (KIsProp E E.rules d.nlevels true lv (d.argTypes rest ++ d.params)
        (d.argType rest.length (.recur Θ idx)) → (𝕄).IsProp W) := by
  have hE : E.ClosedTypes := hW.closedTypes
  have hpslen : ps.length = d.params.length := hps.length
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have h₀ : E.AnnotatedBy E := Env.AnnotatedBy.refl hW hK
  have hJ : SortJoin E E.rules d.nlevels true := SortJoin.env hW h₀ hK hKB hI
  have hAK₀ := hAK
  obtain ⟨DA, mA, hAD, hDmA⟩ := hAK₀
  obtain ⟨W, hW', -, hpW⟩ := SEnvModel.type_val hW h₀ hK hKB hI EM lv hΓ hAD hDmA hρ
  refine ⟨W, hW', ?_, hpW⟩
  change KType E E.rules d.nlevels true _ (pis Θ (mkApp d.self
    (varsFrom (Θ.length + rest.length) d.params.length ++ idx))) at hAK
  change (𝕄).interp E E.rules d.nlevels true EM.cv lv _ (pis Θ (mkApp d.self
    (varsFrom (Θ.length + rest.length) d.params.length ++ idx))) _ = some W at hW'
  obtain ⟨hΘΓ, Tb, mb, hbinf, hTb⟩ := KType.pis_inv hΓ hAK
  have hTD := SEnvModel.teleDefined hW h₀ hK hKB hI EM lv hρ hΘΓ
  have hagree : SModel.TeleAgree (𝕄) E E.rules d.nlevels true EM.cv lv
      (d.argTypes rest ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) (projRec rest vs)) Θ :=
    teleAgree_projRec hS hL hvslen hnd
  have hΘcv : ∀ A ∈ Θ, ∀ (Γ' : Ctx) (ρ'' : Nat → ZFSet.{u}),
      (𝕄).interp E E.rules d.nlevels true cv lv Γ' A ρ'' =
        (𝕄).interp E E.rules d.nlevels true EM.cv lv Γ' A ρ'' := fun A hA Γ' ρ'' ↦
    SModel.interp_cv_congr_erase (M := 𝕄) (U := d.nlevels) (k1 := true) (lv := lv) hS hL A
      (fun c hc ↦ (hcv c fun h ↦ hpos.1 A hA (h ▸ hc)).symm) Γ' ρ''
  have hidxcv : ∀ (Γ' : Ctx) (ρ'' : Nat → ZFSet.{u}),
      (𝕄).interpList E E.rules d.nlevels true cv lv Γ' ρ'' idx =
        (𝕄).interpList E E.rules d.nlevels true EM.cv lv Γ' ρ'' idx := fun Γ' ρ'' ↦
    SModel.interpList_cv_congr_erase (M := 𝕄) (U := d.nlevels) (k1 := true) (lv := lv) hS hL idx
      (fun s hs c hc ↦ (hcv c fun h ↦ hpos.2 s hs (h ▸ hc)).symm)
  have hargslen : (varsFrom (Θ.length + rest.length) d.params.length ++ idx).length =
      d.indices.length + d.params.length := by
    simp only [List.length_append, varsFrom_length, hidxlen]
    omega
  have hprop : KIsProp E E.rules d.nlevels true lv (Θ ++ (d.argTypes rest ++ d.params))
      (mkApp d.self (varsFrom (Θ.length + rest.length) d.params.length ++ idx)) ↔
      d.level.eval lv = 0 := by
    rw [IndDecl.self, KIsProp.famApp_iff hE hK hS hL hDty hΘΓ hbinf hargslen lv, hlv]
  -- at a value list of the telescope, the codomain is the fiber at the values of the indices
  have hfib : ∀ θs, (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv
      (d.argTypes rest ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) Θ θs →
      ∃ is, (𝕄).interpList E E.rules d.nlevels true cv lv (Θ ++ (d.argTypes rest ++ d.params))
        (SModel.pushAll (M := 𝕄)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) θs) idx = some is ∧
        (𝕄).interp E E.rules d.nlevels true EM.cv lv (Θ ++ (d.argTypes rest ++ d.params))
          (mkApp d.self (varsFrom (Θ.length + rest.length) d.params.length ++ idx))
          (SModel.pushAll (M := 𝕄)
            (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) θs) =
          some (famSet V hV hVV E d cv lv ps is) := by
    intro θs hθs
    have hρθ := SEnvModel.envOf_pushAll hE hK hJ EM lv hρ hΘΓ hθs
    have hθlen : θs.length = Θ.length := hθs.length
    obtain ⟨Wb, hWb, -, -⟩ := SEnvModel.type_val hW h₀ hK hKB hI EM lv hΘΓ hbinf hTb hρθ
    obtain ⟨is, his, -, -, rfl⟩ := interp_famApp_vars hW hK hKB hI EM hDv hDty hlv hdefI hΘΓ
      hidxlen hbinf (by simp only [List.length_append, IndDecl.argTypes_length]; omega) hρθ
      hpslen (fun i ↦ by
        rw [SModel.pushAll_ge _ (by omega), SModel.pushAll_ge _ (by omega)]
        congr 1
        omega) hWb
    exact ⟨is, by rw [hidxcv]; exact his, hWb⟩
  have hmemfib : ∀ {is : List ZFSet.{u}} {x : ZFSet.{u}},
      x ∈ indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps) is →
      x ∈ (𝕄).El (famSet V hV hVV E d cv lv ps is) := by
    intro is x hx
    show x ∈ toZF _
    rw [← toZF_eq (hset ps hps is)] at hx
    exact hx
  unfold RecVals at hrv
  split_ifs at hrv with hlev
  · obtain ⟨rfl, hall⟩ := hrv
    obtain ⟨W₁, hW₁, h0⟩ := SModel.pis_mem_empty hE hK hS hL hΓ hAK (hprop.mpr hlev) hTD
      fun θs hθs ↦ by
        obtain ⟨is, his, hb⟩ := hfib θs hθs
        obtain ⟨is', his', hmem⟩ :=
          hall θs ((SModel.teleVals_cv_congr hΘcv θs).2 ((hagree.teleVals θs).1 hθs))
        rw [his] at his'
        obtain rfl := Option.some.inj his'
        exact ⟨_, hb, hmemfib hmem⟩
    rw [hW'] at hW₁
    obtain rfl := Option.some.inj hW₁
    exact h0
  · obtain ⟨g, rfl, hall⟩ := hrv
    have hv : (𝕄).lamTele E E.rules d.nlevels true cv lv (d.argTypes rest ++ d.params)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) (projRec rest vs)) Θ g =
        (𝕄).lamTele E E.rules d.nlevels true EM.cv lv (d.argTypes rest ++ d.params)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) Θ g := by
      have h₁ : (𝕄).lamTele E E.rules d.nlevels true cv lv (d.argTypes rest ++ d.params)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) (projRec rest vs)) Θ g =
          (𝕄).lamTele E E.rules d.nlevels true EM.cv lv (d.argTypes rest ++ d.params)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) (projRec rest vs)) Θ g :=
        SModel.lamTele_cv_congr (M := 𝕄) (E := E) (S := E.rules) (U := d.nlevels) (k1 := true)
          (lv := lv) hΘcv g
      exact h₁.trans (SModel.TeleAgree.lamTele hagree.symm hTD g)
    rw [hv]
    obtain ⟨W₁, hW₁, hmem⟩ := SModel.pis_mem_lamTele hE hK hS hL hΓ g hAK (mt hprop.mp hlev) hTD
      fun θs hθs ↦ by
        obtain ⟨is, his, hb⟩ := hfib θs hθs
        obtain ⟨is', his', hmem⟩ :=
          hall θs ((SModel.teleVals_cv_congr hΘcv θs).2 ((hagree.teleVals θs).1 hθs))
        rw [his] at his'
        obtain rfl := Option.some.inj his'
        exact ⟨_, hb, hmemfib hmem⟩
    rw [hW'] at hW₁
    obtain rfl := Option.some.inj hW₁
    exact hmem

/-- Conversely to `argVals_of_teleVals`, argument values of the operator at the fixed point are
values of the constructor's telescope, in a model of the environment in which the family denotes
its code and the fibers of the fixed point are sets. -/
theorem teleVals_of_argVals (hW : E.WF) (hK : E.KTyped E.rules true)
    (hKB : E.KTypedBodies E.rules true) (hI : E.KIndWf) (EM : SEnvModel E d.nlevels true (𝕄))
    (hcv : ∀ c, c ≠ d.name → EM.cv c = cv c)
    (hDv : EM.cv d.name lv = famCode V hV hVV E d cv lv)
    (hDty : E.type? d.name = some (d.nlevels, d.familyType))
    (hlv : ModelStructure.levelsVal lv (Level.params d.nlevels) = lv)
    (hdefI : (𝕄).TeleDefined E E.rules d.nlevels true cv lv [] ρ₀ (d.indices ++ d.params))
    (hset : ∀ ps, (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv [] ρ₀ d.params ps → ∀ is,
      ∃ Z : ZFSet.{u},
        (Z : Set ZFSet.{u}) = indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps) is)
    {ps : List ZFSet.{u}} (hP : KWfCtx E E.rules d.nlevels true d.params)
    (hps : (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv [] ρ₀ d.params ps) :
    ∀ (rest : List CtorArg) (vs : List ZFSet.{u}),
      KWfCtx E E.rules d.nlevels true (d.argTypes rest ++ d.params) →
      (∀ a ∈ rest, a.Positive d.name) → IndDecl.argsNondep rest → d.KArgsRecurTyped E rest →
      ArgVals V hV hVV E d cv lv (indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps))
        (SModel.pushAll (M := 𝕄) ρ₀ ps) rest vs →
      (𝕄).TeleVals E E.rules d.nlevels true EM.cv lv d.params
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.argTypes rest) vs := by
  have hE : E.ClosedTypes := hW.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have h₀ : E.AnnotatedBy E := Env.AnnotatedBy.refl hW hK
  have hJ : SortJoin E E.rules d.nlevels true := SortJoin.env hW h₀ hK hKB hI
  have hρP : EM.EnvOf lv d.params (SModel.pushAll (M := 𝕄) ρ₀ ps) := by
    have := SEnvModel.envOf_pushAll hE hK hJ EM lv (EM.envOf_nil lv ρ₀) (Δ := d.params)
      (by simpa using hP) hps
    simpa using this
  have hpslen : ps.length = d.params.length := hps.length
  intro rest
  induction rest with
  | nil =>
    intro vs _ _ _ _ hvs
    cases vs with
    | nil => trivial
    | cons _ _ => exact hvs.elim
  | cons a rest ih =>
    intro vs hΓ hpos hnd hrec hvs
    cases vs with
    | nil => cases a <;> exact hvs.elim
    | cons v vs =>
      have hΓ₂ : KWfCtx E E.rules d.nlevels true
          (d.argType rest.length a :: (d.argTypes rest ++ d.params)) := hΓ
      cases hΓ₂ with
      | cons hΓ' hAK =>
      have hpos' : ∀ b ∈ rest, b.Positive d.name := fun b hb ↦ hpos b (List.mem_cons_of_mem _ hb)
      cases a with
      | plain B =>
        obtain ⟨hav, W, hW', hv⟩ := hvs
        have hvs' := ih vs hΓ' hpos' hnd.2 hrec hav
        have hvslen : vs.length = rest.length := by rw [hvs'.length, IndDecl.argTypes_length]
        have hρ := SEnvModel.envOf_pushAll hE hK hJ EM lv hρP hΓ' hvs'
        have hval : (𝕄).interp E E.rules d.nlevels true EM.cv lv (d.argTypes rest ++ d.params) B
            (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) = some W := by
          rw [← SModel.interp_cv_congr_erase (M := 𝕄) (U := d.nlevels) (k1 := true) (lv := lv)
            hS hL B (fun c hc ↦ (hcv c fun h ↦ hpos _ List.mem_cons_self (h ▸ hc)).symm),
            interp_plain_projRec hS hL hnd.1 hvslen]
          exact hW'
        obtain ⟨D, ℓ, hBD, hDℓ⟩ := hAK
        obtain ⟨W'', hW'', -, hpW⟩ := SEnvModel.type_val hW h₀ hK hKB hI EM lv hΓ' hBD hDℓ hρ
        change (𝕄).interp E E.rules d.nlevels true EM.cv lv _ B _ = _ at hW''
        rw [hval] at hW''
        obtain rfl := Option.some.inj hW''
        exact ⟨hvs', W, hval, hv, hpW⟩
      | recur Θ idx =>
        obtain ⟨hav, hrv⟩ := hvs
        have hvs' := ih vs hΓ' hpos' hnd.2 hrec.2 hav
        have hvslen : vs.length = rest.length := by rw [hvs'.length, IndDecl.argTypes_length]
        have hρ := SEnvModel.envOf_pushAll hE hK hJ EM lv hρP hΓ' hvs'
        exact ⟨hvs', mem_of_recVals hW hK hKB hI EM hcv hDv hDty hlv hdefI hset hps hΓ' hAK
          (hpos _ List.mem_cons_self) hnd.1 hrec.1.2 hvslen hρ hrv⟩

end Link

end SSet

end Eigenius
