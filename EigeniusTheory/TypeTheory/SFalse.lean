module

public import EigeniusTheory.TypeTheory.SSet
public import EigeniusTheory.TypeTheory.KRecursor
public import EigeniusTheory.TypeTheory.FalseDecl

/-!
# The environment of `False` in the set-theoretic model

Chapter 2, Section 2.6 (`def:mltt-inductive`, `def:mltt-recursor`) and Section 2.9.3
(`thm:mltt-declarative-consistency`).

`False` is an inductive proposition with no constructors, whose recursor eliminates into every
universe. The environment that declares it is well formed and kernel-checked: the type of its
recursor is a type of K₁ (`IndDecl.krecType_sort`). Its model in `SSet.modelOf` values `False` as
`∅`, and the recursor as `∅` where its type is a proposition and otherwise as the code of the
constant function `∅` on the interpretation of the type of the motive. At every motive the
codomain of the recursor's type is a `Π̂` over `∅`, which has `∅` as an element whichever former
the oracle chooses. The environment has no `ι`-rule. So, relative to a chain of Grothendieck
universes, no closed term of the declarative system has the type `False` in this environment
(`HasType.consistency_false`), and, relative to the universes of the levels below a bound, no
closed term checks against `False` by a derivation whose universes lie below it
(`ChkB.consistency_false`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-- The environment that declares `False`. -/
def falseEnv : Env := [.ind falseDecl]

/-- The type of the motive of `recFalse`, `False → Sort v`. -/
def falseMotive : Term := .pi (.const "False" []) (.sort (.param 0))

/-- The type of `recFalse`, `Π (C : False → Sort v). Π (x : False). C x`. -/
def falseRecType : Term := .pi falseMotive (.pi (.const "False" []) (.app (.bvar 1) (.bvar 0)))

theorem falseDecl_recType : falseDecl.recType = falseRecType := rfl

theorem falseEnv_find? (c : Name) :
    falseEnv.find? c = if c = "False" ∨ c = "recFalse" then some (.ind falseDecl) else none := by
  by_cases h : c = "False" ∨ c = "recFalse" <;>
    simp [falseEnv, Env.find?, Decl.names, IndDecl.names, falseDecl, h]

theorem falseEnv_type? (c : Name) :
    falseEnv.type? c = if c = "False" then some (0, .sort .zero)
      else if c = "recFalse" then some (1, falseDecl.recType) else none := by
  rw [Env.type?, falseEnv_find?]
  by_cases h₁ : c = "False"
  · subst h₁
    simp [Decl.typeOf?, falseDecl, IndDecl.familyType]
  · by_cases h₂ : c = "recFalse"
    · subst h₂
      simp [Decl.typeOf?, falseDecl, IndDecl.recLevels]
    · simp [h₁, h₂]

/-! ### The kernel's checks -/

theorem falseEnv_wf : falseEnv.WF := by
  have : falseDecl.Admissible [] := by
    refine ⟨?_, ?_, ⟨.succ .zero, .sort .empty trivial⟩, ?_, ?_, ?_⟩
    · intro c hc
      simp [falseDecl] at hc
    · intro c hc
      simp [falseDecl] at hc
    · intro c hc
      simp [falseDecl] at hc
    · intro c hc
      simp [falseDecl] at hc
    · intro _
      exact .inr ⟨Setoid.refl _, by simp [falseDecl], fun c hc ↦ by simp [falseDecl] at hc⟩
  exact Env.WF.ind (E := []) .empty (fun c _ ↦ by simp [Env.find?])
    (by simp [IndDecl.NamesDistinct, IndDecl.names, falseDecl]) this

theorem falseEnv_ktyped : falseEnv.KTyped falseEnv.rules true := by
  intro c n A hc
  rw [falseEnv_type?] at hc
  by_cases h₁ : c = "False"
  · rw [ite_eq_left h₁] at hc
    cases hc
    exact ⟨_, _, .sort trivial, .sort (RuleSet.DefEq.refl _) trivial⟩
  · by_cases h₂ : c = "recFalse"
    · rw [ite_eq_right h₁, ite_eq_left h₂] at hc
      cases hc
      exact IndDecl.krecType_sort (E := []) (d := falseDecl)
        (fun c n A hc ↦ by simp [Env.type?, Env.find?] at hc)
        (fun c _ ↦ by simp [Env.find?])
        (by simp [IndDecl.NamesDistinct, IndDecl.names, falseDecl])
        ⟨_, _, .sort trivial, .sort (RuleSet.DefEq.refl _) trivial⟩
        (fun c hc ↦ by simp [falseDecl] at hc)
    · rw [ite_eq_right h₁, ite_eq_right h₂] at hc
      cases hc

theorem falseEnv_ktypedBodies : falseEnv.KTypedBodies falseEnv.rules true := by
  intro c n A body hc
  rw [falseEnv_find?] at hc
  split_ifs at hc
  cases hc

/-- The declaration in force in the environment is `False`. -/
theorem falseEnv_inForce {d : IndDecl} (h : falseEnv.InForce d) : d = falseDecl := by
  have h₁ := h.1
  rw [falseEnv_find?] at h₁
  split_ifs at h₁
  cases h₁
  rfl

theorem falseEnv_kindWf : falseEnv.KIndWf := by
  intro d hd _ _
  obtain rfl := falseEnv_inForce hd
  refine ⟨trivial, ?_, fun c hc ↦ by simp [falseDecl] at hc, fun c hc ↦ by
    simp [falseDecl] at hc⟩
  rw [falseDecl_recType]
  simp [falseRecType, falseMotive, Term.LevelWF, Level.WF, falseDecl, IndDecl.recLevels]

/-! ### The model -/

namespace SSet

variable (V : Nat → ZFSet.{u}) (B : ℕ∞) (hV : ∀ n, ((n + 1 : ℕ) : ℕ∞) < B → IsGrothendieck (V n))
  (hVV : ∀ n, ((n + 2 : ℕ) : ℕ∞) < B → V n ∈ V (n + 1))

local notation "𝕄" => modelOf V B hV hVV

open Classical in
/-- The value of `recFalse` at a valuation of its level: `∅` where its type is a proposition,
and otherwise the code of the constant function `∅` on the interpretation of the type of the
motive. -/
noncomputable def falseRecVal (lv : Nat → Nat) : (𝕄).Val :=
  if KIsProp falseEnv falseEnv.rules 1 true lv [] falseRecType then (𝕄).empty
  else (𝕄).lam ((𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseMotive) (𝕄).empty
    fun _ ↦ (𝕄).empty) fun _ ↦ (𝕄).empty

/-- The valuation of the constants of the environment of `False`. -/
noncomputable def falseCv (c : Name) (lv : Nat → Nat) : (𝕄).Val :=
  if c = "recFalse" then falseRecVal V B hV hVV lv else (𝕄).empty

theorem falseCv_false (lv : Nat → Nat) : falseCv V B hV hVV "False" lv = (𝕄).empty := by
  simp [falseCv]

theorem lam_empty (f : ZFSet.{u} → ZFSet.{u}) : lam ∅ f = ∅ := by
  ext z
  simp only [mem_lam, ZFSet.notMem_empty, false_and, exists_false]

theorem notMem_El_empty (x : (𝕄).Val) : x ∉ (𝕄).El (𝕄).empty :=
  ZFSet.notMem_empty x

/-- `False` denotes `∅`, whether or not the oracle reads it as a proof. -/
theorem interp_falseConst {U : Nat} {lv : Nat → Nat} (Γ : Ctx) (ρ : Nat → (𝕄).Val) :
    (𝕄).interp falseEnv falseEnv.rules U true (falseCv V B hV hVV) lv Γ (.const "False" []) ρ =
      some (𝕄).empty := by
  simp only [SModel.interp, SModel.ifProof, falseCv_false]
  split_ifs <;> rfl

/-- A `Π̂` over `∅` has `∅` as an element, whichever former it is. -/
theorem empty_mem_piV_empty (P : Prop) (F : (𝕄).Val → (𝕄).Val) :
    (𝕄).empty ∈ (𝕄).El ((𝕄).piV P (𝕄).empty F) := by
  unfold SModel.piV
  split_ifs
  · change (∅ : ZFSet.{u}) ∈ piP (∅ : ZFSet.{u}) F
    exact mem_piP.2 ⟨rfl, fun x hx ↦ absurd hx (ZFSet.notMem_empty x)⟩
  · change (∅ : ZFSet.{u}) ∈ piD (∅ : ZFSet.{u}) F
    exact mem_piD.2 ⟨fun _ ↦ ∅, (lam_empty _).symm, fun x hx ↦ absurd hx (ZFSet.notMem_empty x)⟩

/-- The value of `recFalse` lies in the interpretation of its type, a proposition where the
type is one. -/
theorem falseRec_mem (lv : Nat → Nat) (ρ : Nat → (𝕄).Val) :
    ∃ w, (𝕄).interp falseEnv falseEnv.rules 1 true (falseCv V B hV hVV) lv [] falseRecType ρ =
        some w ∧ falseRecVal V B hV hVV lv ∈ (𝕄).El w ∧
      (KIsProp falseEnv falseEnv.rules 1 true lv [] falseRecType → (𝕄).IsProp w) := by
  -- the type of the motive denotes a `Π̂` over `∅`
  obtain ⟨g₀, hg₀, -⟩ := SModel.fam_of (M := 𝕄) (a := (𝕄).empty)
    (G := fun v ↦ (𝕄).interp falseEnv falseEnv.rules 1 true (falseCv V B hV hVV) lv
      [.const "False" []] (.sort (.param 0)) (SemEnv.push ρ v)) (P := fun _ _ ↦ True)
    fun v hv ↦ absurd hv (notMem_El_empty V B hV hVV v)
  have hmot : (𝕄).interp falseEnv falseEnv.rules 1 true (falseCv V B hV hVV) lv [] falseMotive ρ =
      some ((𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseMotive) (𝕄).empty g₀) := by
    show ((𝕄).interp falseEnv falseEnv.rules 1 true (falseCv V B hV hVV) lv []
      (.const "False" []) ρ).bind _ = _
    rw [interp_falseConst]
    exact congrArg (Option.map _) hg₀
  -- at every motive the codomain denotes a `Π̂` over `∅`
  have hcod : ∀ C ∈ (𝕄).El ((𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseMotive)
      (𝕄).empty g₀), ∃ b,
      (𝕄).interp falseEnv falseEnv.rules 1 true (falseCv V B hV hVV) lv [falseMotive]
        (.pi (.const "False" []) (.app (.bvar 1) (.bvar 0))) (SemEnv.push ρ C) = some b ∧
        (𝕄).empty ∈ (𝕄).El b := by
    intro C _
    obtain ⟨g₁, hg₁, -⟩ := SModel.fam_of (M := 𝕄) (a := (𝕄).empty)
      (G := fun x ↦ (𝕄).interp falseEnv falseEnv.rules 1 true (falseCv V B hV hVV) lv
        [.const "False" [], falseMotive] (.app (.bvar 1) (.bvar 0))
        (SemEnv.push (SemEnv.push ρ C) x)) (P := fun _ _ ↦ True)
      fun v hv ↦ absurd hv (notMem_El_empty V B hV hVV v)
    refine ⟨(𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [falseMotive]
      (.pi (.const "False" []) (.app (.bvar 1) (.bvar 0)))) (𝕄).empty g₁, ?_,
      empty_mem_piV_empty V B hV hVV _ _⟩
    show ((𝕄).interp falseEnv falseEnv.rules 1 true (falseCv V B hV hVV) lv [falseMotive]
      (.const "False" []) (SemEnv.push ρ C)).bind _ = _
    rw [interp_falseConst]
    exact congrArg (Option.map _) hg₁
  obtain ⟨G, hG, hGmem⟩ := SModel.fam_of hcod
  refine ⟨(𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseRecType)
    ((𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseMotive) (𝕄).empty g₀) G,
    ?_, ?_, ?_⟩
  · show ((𝕄).interp falseEnv falseEnv.rules 1 true (falseCv V B hV hVV) lv [] falseMotive
      ρ).bind _ = _
    rw [hmot]
    exact congrArg (Option.map _) hG
  · have hdom : (𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseMotive) (𝕄).empty
        (fun _ ↦ (𝕄).empty) =
        (𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseMotive) (𝕄).empty g₀ :=
      SModel.piV_ext _ fun v hv ↦ absurd hv (notMem_El_empty V B hV hVV v)
    by_cases hP : KIsProp falseEnv falseEnv.rules 1 true lv [] falseRecType
    · have hv : falseRecVal V B hV hVV lv = (𝕄).empty := by
        unfold falseRecVal
        rw [ite_eq_left hP]
      have hw : (𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseRecType)
          ((𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseMotive) (𝕄).empty g₀) G =
          (𝕄).piP ((𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseMotive)
            (𝕄).empty g₀) G := by
        unfold SModel.piV
        rw [ite_eq_left hP]
      rw [hv, hw, SModel.El_piP]
      exact ⟨rfl, fun C hC ↦ (hGmem C hC).2⟩
    · have hv : falseRecVal V B hV hVV lv = (𝕄).lam ((𝕄).piV (KIsProp falseEnv falseEnv.rules 1
          true lv [] falseMotive) (𝕄).empty g₀) fun _ ↦ (𝕄).empty := by
        unfold falseRecVal
        rw [ite_eq_right hP, hdom]
      have hw : (𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseRecType)
          ((𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseMotive) (𝕄).empty g₀) G =
          (𝕄).piD ((𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseMotive)
            (𝕄).empty g₀) G := by
        unfold SModel.piV
        rw [ite_eq_right hP]
      rw [hv, hw, SModel.El_piD]
      exact ⟨fun _ ↦ (𝕄).empty, rfl, fun C hC ↦ (hGmem C hC).2⟩
  · intro hP
    have hw : (𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseRecType)
        ((𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseMotive) (𝕄).empty g₀) G =
        (𝕄).piP ((𝕄).piV (KIsProp falseEnv falseEnv.rules 1 true lv [] falseMotive)
          (𝕄).empty g₀) G := by
      unfold SModel.piV
      rw [ite_eq_left hP]
    rw [hw]
    change piP _ G ⊆ ({∅} : ZFSet.{u})
    exact ZFSet.sep_subset

/-- The model of the environment of `False`: `False` denotes `∅`, the recursor the value of
`falseRecVal`, and there is no `ι`-rule. -/
noncomputable def falseModel (U : Nat) : SEnvModel falseEnv U true (𝕄) where
  cv := falseCv V B hV hVV
  const_mem {c n A} hc lv ρ := by
    rw [falseEnv_type?] at hc
    by_cases h₁ : c = "False"
    · subst h₁
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      refine ⟨(𝕄).sortVal 0, rfl, ?_, fun hP ↦ absurd hP ?_⟩
      · rw [falseCv_false]
        change (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}).powerset
        exact ZFSet.mem_powerset.2 (ZFSet.empty_subset _)
      · exact KIsProp.not_sort falseEnv_wf.closedTypes falseEnv_ktyped
          (Env.rules_stable _) (Env.rules_levelCompat _) KWfCtx.nil trivial
    · by_cases h₂ : c = "recFalse"
      · subst h₂
        simp only [String.reduceEq, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        rw [falseDecl_recType]
        obtain ⟨w, hw, hmem, hprop⟩ := falseRec_mem V B hV hVV lv ρ
        have hcv : falseCv V B hV hVV "recFalse" lv = falseRecVal V B hV hVV lv := by
          simp [falseCv]
        exact ⟨w, hw, hcv ▸ hmem, hprop⟩
      · rw [ite_eq_right h₁, ite_eq_right h₂] at hc
        cases hc
  body_val hc := by
    rw [falseEnv_find?] at hc
    split_ifs at hc
    cases hc
  iota_sound _ hι := by
    obtain ⟨d, hd, -, -, hι⟩ := hι
    obtain rfl := falseEnv_inForce hd
    obtain ⟨-, k₀, hk, -⟩ := hι
    exact absurd hk (Nat.not_lt_zero _)
  kg_ent hc := by
    obtain ⟨k, hk, -⟩ := hc
    rw [falseEnv_find?] at hk
    split_ifs at hk
    cases hk
  kg_anc hc := by
    obtain ⟨k, hk, -⟩ := hc
    rw [falseEnv_find?] at hk
    split_ifs at hk
    cases hk
  kg_join hj := by
    obtain ⟨k, hk, -⟩ := hj
    rw [falseEnv_find?] at hk
    split_ifs at hk
    cases hk
  kg_sing hs := by
    obtain ⟨k, hk, -⟩ := hs
    rw [falseEnv_find?] at hk
    split_ifs at hk
    cases hk
  kg_cls_sub_set hc := by
    obtain ⟨k, hk, -⟩ := hc
    rw [falseEnv_find?] at hk
    split_ifs at hk
    cases hk
  kg_cls_mem hc := by
    obtain ⟨k, hk, -⟩ := hc
    rw [falseEnv_find?] at hk
    split_ifs at hk
    cases hk
  kg_cls_ent hc := by
    obtain ⟨k, hk, -⟩ := hc
    rw [falseEnv_find?] at hk
    split_ifs at hk
    cases hk
  kg_ref hr := by
    obtain ⟨k, hk, -⟩ := hr
    rw [falseEnv_find?] at hk
    split_ifs at hk
    cases hk

@[simp] theorem falseModel_cv (U : Nat) : (falseModel V B hV hVV U).cv = falseCv V B hV hVV := rfl

end SSet

/-- Theorem `thm:mltt-declarative-consistency` for the environment of `False`, relative to a
chain of Grothendieck universes: no closed term of the declarative system has the type
`False`. -/
theorem HasType.consistency_false
    (hV : ∃ V : Nat → ZFSet.{u}, (∀ n, IsGrothendieck (V n)) ∧ ∀ n, V n ∈ V (n + 1))
    (U : Nat) (a : Term) : ¬ HasType falseEnv falseEnv.rules U [] a (.const "False" []) := by
  obtain ⟨V, hV, hVV⟩ := hV
  refine HasType.consistency_of_kernel (M := SSet.model V hV hVV) falseEnv_wf falseEnv_ktyped
    falseEnv_ktypedBodies falseEnv_kindWf (SSet.falseModel V ⊤ (fun n _ ↦ hV n)
      (fun n _ ↦ hVV n) U) (fun _ ↦ 0) (fun _ ↦ (∅ : ZFSet.{u})) fun W hW ↦ ?_
  rw [SSet.falseModel_cv, SSet.interp_falseConst] at hW
  obtain rfl := Option.some.inj hW
  exact Set.eq_empty_iff_forall_notMem.2 (SSet.notMem_El_empty V ⊤ _ _)

/-- Theorem `thm:mltt-k1-consistency` for the environment of `False` with bounded universes,
relative to the universes of the levels below a bound `B`: no closed term checks in K₁ against
`False` by a derivation whose universes lie below `B`. -/
theorem ChkB.consistency_false (V : Nat → ZFSet.{u}) (B : ℕ∞)
    (hV : ∀ n, ((n + 1 : ℕ) : ℕ∞) < B → IsGrothendieck (V n))
    (hVV : ∀ n, ((n + 2 : ℕ) : ℕ∞) < B → V n ∈ V (n + 1)) (U : Nat) (lv : Nat → Nat)
    (a : Term) : ¬ ChkB falseEnv falseEnv.rules U true lv B [] a (.const "False" []) := by
  refine SEnvModel.consistencyB falseEnv_wf (Env.AnnotatedBy.refl falseEnv_wf falseEnv_ktyped)
    falseEnv_ktyped falseEnv_ktypedBodies falseEnv_kindWf (SSet.falseModel V B hV hVV U) lv
    le_rfl (fun _ ↦ (∅ : ZFSet.{u})) fun W hW ↦ ?_
  rw [SSet.falseModel_cv, SSet.interp_falseConst] at hW
  obtain rfl := Option.some.inj hW
  exact Set.eq_empty_iff_forall_notMem.2 (SSet.notMem_El_empty V B hV hVV)

end Eigenius
