module

public import EigeniusTheory.TypeTheory.KJudgmental
public import EigeniusTheory.TypeTheory.Interpretation
public import EigeniusTheory.TypeTheory.Environment

/-!
# Consistency of K₀ᴶ

Chapter 2, Section 2.9.3 (`def:mltt-obligation`; the remark on the typed-equality route after
`thm:mltt-k0-consistency`).

The model of an environment is a valuation of the constants under which each constant lies in
the interpretation of its declared type, a semantic type, and under which the rules `δ` and `ι`
of the environment preserve the value of a redex whose arguments lie in the telescope of the
constant's declared type (`SemArgs`), the semantic reading of the premise `args` of the rule.
For `δ` this holds when each transparent definition denotes its body (`EnvModel.delta_sound`);
for `ι` it is the fixed-point semantics of the recursor.

The consistency theorem is one induction over the derivations of K₀ᴶ (`EnvModel.kj_sound`): a
typing judgment holds in the model, its type denoting a semantic type; a subsumption is an
inclusion of the elements; an equation `Γ ⊢ a ≡ b : A` gives `⟦a⟧ρ = ⟦b⟧ρ ∈ El ⟦A⟧ρ`; and the
arguments of an `args` judgment lie in the telescope, for every environment `ρ` of the context.
Since every premise of every rule is a judgment of K₀ᴶ, each case uses only the induction
hypotheses: the `β`-case reads the membership of the argument in the domain of the abstraction
off its typing premise. No lemma on untyped reduction enters. In particular no closed term
checks against a type whose interpretation is empty.
-/

@[expose] public section

namespace Eigenius

universe u

open Term

namespace ModelStructure

variable (M : ModelStructure.{u}) (cv : Name → (Nat → Nat) → M.Val) (lv : Nat → Nat)

/-- The arguments `as` lie in the telescope of the `Π`-type `T` under `ρ`: each in the domain,
the rest in the telescope of the codomain instantiated by it (the reading of `args`). -/
def SemArgs (ρ : Nat → M.Val) : List Term → Term → Prop
  | [], _ => True
  | a :: as, .pi A B => M.interp cv lv a ρ ∈ M.El (M.interp cv lv A ρ) ∧ SemArgs ρ as (B.inst a)
  | _ :: _, _ => False

end ModelStructure

/-! ### Environment models -/

/-- A model of a global environment over a model structure (`def:mltt-obligation`): a valuation
of the constants at each valuation of their level parameters, under which every declared type
denotes a semantic type containing the constant's value, and under which the rules of the
environment preserve the value of a redex whose arguments lie in the telescope of the declared
type of its head. -/
structure EnvModel (E : Env) (M : ModelStructure.{u}) where
  /-- The valuation of the constants. -/
  cv : Name → (Nat → Nat) → M.Val
  /-- Each constant inhabits its declared type, which is a semantic type. -/
  const_mem : ∀ {c : Name} {m : Nat} {A : Term}, E.type? c = some (m, A) →
    ∀ (lv : Nat → Nat) (ρ : Nat → M.Val),
      cv c lv ∈ M.El (M.interp cv lv A ρ) ∧ M.IsTy (M.interp cv lv A ρ)
  /-- The rules `δ` and `ι` are sound on redexes whose arguments lie in the telescope. -/
  rules_sound : ∀ {t u : Term} {c : Name} {ls : List Level} {as : List Term} {n : Nat}
    {A : Term}, E.rules.R t u → t = mkApp (const c ls) as → E.type? c = some (n, A) →
    ∀ (lv : Nat → Nat) (ρ : Nat → M.Val), M.SemArgs cv lv ρ as (A.instL ls) →
      M.interp cv lv u ρ = M.interp cv lv t ρ

namespace EnvModel

variable {E : Env} {M : ModelStructure.{u}}

/-- The `δ`-rule is sound when each transparent definition denotes its closed body: `c.{ℓ̄}` and
`t[ℓ̄/ū]` have one value, by level substitution. -/
theorem delta_sound (cv : Name → (Nat → Nat) → M.Val)
    (hbody : ∀ (c : Name) (body : Term), E.body? c = some body → body.Closed →
      ∀ (lv : Nat → Nat) (ρ : Nat → M.Val), cv c lv = M.interp cv lv body ρ)
    {t u : Term} (h : E.DeltaR t u) (lv : Nat → Nat) (ρ : Nat → M.Val) :
    M.interp cv lv u ρ = M.interp cv lv t ρ := by
  obtain ⟨c, ls, body, hb, hcl, rfl, rfl⟩ := h
  rw [ModelStructure.interp_instL]
  exact (hbody c body hb hcl (ModelStructure.levelsVal lv ls) ρ).symm

variable (EM : EnvModel E M) (lv : Nat → Nat)

/-! ### Environments of a context -/

/-- An environment of a context: each variable denotes an element
of the interpretation of its type, which is a semantic type. -/
def EnvOf (Γ : Ctx) (ρ : Nat → M.Val) : Prop :=
  ∀ i A, Γ.Lookup i A →
    ρ i ∈ M.El (M.interp EM.cv lv A ρ) ∧ M.IsTy (M.interp EM.cv lv A ρ)

theorem envOf_nil (ρ : Nat → M.Val) : EM.EnvOf lv [] ρ :=
  fun _ _ h ↦ by cases h

/-- Extending an environment at a variable of a semantic type. -/
theorem envOf_push {Γ : Ctx} {ρ : Nat → M.Val} (hρ : EM.EnvOf lv Γ ρ) {A : Term} {v : M.Val}
    (hv : v ∈ M.El (M.interp EM.cv lv A ρ)) (hT : M.IsTy (M.interp EM.cv lv A ρ)) :
    EM.EnvOf lv (A :: Γ) (SemEnv.push ρ v) := by
  intro i B hB
  cases hB with
  | zero =>
    rw [ModelStructure.interp_lift_push]
    exact ⟨hv, hT⟩
  | succ hB' =>
    obtain ⟨h1, h2⟩ := hρ _ _ hB'
    rw [ModelStructure.interp_lift_push]
    exact ⟨h1, h2⟩

/-- A term whose type equals a universe lies in that universe. -/
theorem mem_sort {X D : Term} {ℓ : Level} {ρ : Nat → M.Val}
    (hX : M.interp EM.cv lv X ρ ∈ M.El (M.interp EM.cv lv D ρ))
    (hD : M.interp EM.cv lv D ρ = M.interp EM.cv lv (sort ℓ) ρ) :
    M.interp EM.cv lv X ρ ∈ M.El (M.sortVal (ℓ.eval lv)) := by
  rw [hD] at hX
  exact hX

/-! ### The induction -/

/-- The statement proved for each judgment of K₀ᴶ, for every environment `ρ` of the context:
membership and that the type is a semantic type, for typing; the inclusion of the elements, for
subsumption; equal values in the type, for an equation; and `SemArgs`, for arguments. -/
def JMotive : JJudgment → Prop
  | .inf Γ a A => ∀ ρ : Nat → M.Val, EM.EnvOf lv Γ ρ →
      M.interp EM.cv lv a ρ ∈ M.El (M.interp EM.cv lv A ρ) ∧ M.IsTy (M.interp EM.cv lv A ρ)
  | .chk Γ a A => ∀ ρ : Nat → M.Val, EM.EnvOf lv Γ ρ →
      M.interp EM.cv lv a ρ ∈ M.El (M.interp EM.cv lv A ρ) ∧ M.IsTy (M.interp EM.cv lv A ρ)
  | .sub Γ A B => ∀ ρ : Nat → M.Val, EM.EnvOf lv Γ ρ →
      M.El (M.interp EM.cv lv A ρ) ⊆ M.El (M.interp EM.cv lv B ρ)
  | .eq Γ a b A => ∀ ρ : Nat → M.Val, EM.EnvOf lv Γ ρ →
      M.interp EM.cv lv a ρ = M.interp EM.cv lv b ρ ∧
        M.interp EM.cv lv a ρ ∈ M.El (M.interp EM.cv lv A ρ) ∧ M.IsTy (M.interp EM.cv lv A ρ)
  | .args Γ T as => ∀ ρ : Nat → M.Val, EM.EnvOf lv Γ ρ → M.SemArgs EM.cv lv ρ as T

/-- The consistency of K₀ᴶ, by induction on its derivations. -/
theorem kj_sound {U : Nat} {j : JJudgment} (h : BidirJ E U j) : EM.JMotive lv j := by
  induction h with
  | var hL =>
    intro ρ hρ
    exact hρ _ _ hL
  | sort _ =>
    intro ρ _
    exact ⟨M.sort_mem _, M.isTy_sort _⟩
  | @const _ _ ls _ _ hc _ _ =>
    intro ρ _
    obtain ⟨h1, h2⟩ := EM.const_mem hc (ModelStructure.levelsVal lv ls) ρ
    rw [ModelStructure.interp_instL]
    exact ⟨h1, h2⟩
  | @piF _ A B _ _ _ ℓ₂ _ _ _ _ _ _ _ _ ihA ihC₁ ihB ihC₂ =>
    intro ρ hρ
    have hAm := EM.mem_sort lv (ihA ρ hρ).1 (ihC₁ ρ hρ).1
    have hAty := M.isTy_of_mem_sort _ _ hAm
    have hB' : ∀ v ∈ M.El (M.interp EM.cv lv A ρ),
        M.interp EM.cv lv B (SemEnv.push ρ v) ∈ M.El (M.sortVal (ℓ₂.eval lv)) := by
      intro v hv
      have hρ' := EM.envOf_push lv hρ hv hAty
      exact EM.mem_sort lv (ihB _ hρ').1 (ihC₂ _ hρ').1
    exact ⟨M.pi_mem _ _ _ _ hAm hB', M.isTy_sort _⟩
  | @infLam _ A b B _ _ _ _ _ _ _ ihA ihC ihb =>
    intro ρ hρ
    have hAm := EM.mem_sort lv (ihA ρ hρ).1 (ihC ρ hρ).1
    have hAty := M.isTy_of_mem_sort _ _ hAm
    have hb' := fun v (hv : v ∈ M.El (M.interp EM.cv lv A ρ)) ↦
      ihb _ (EM.envOf_push lv hρ hv hAty)
    have hFty : ∀ v ∈ M.El (M.interp EM.cv lv A ρ),
        M.IsTy (M.interp EM.cv lv B (SemEnv.push ρ v)) := fun v hv ↦ (hb' v hv).2
    exact ⟨(M.mem_pi_iff hAty hFty).mpr ⟨_, rfl, fun v hv ↦ (hb' v hv).1⟩,
      M.isTy_pi _ _ hAty hFty⟩
  | @infApp _ _ a _ A B _ _ _ _ _ _ ihf ihC ihpi iha =>
    intro ρ hρ
    obtain ⟨hfm, -⟩ := ihf ρ hρ
    obtain ⟨hCe, -, -⟩ := ihC ρ hρ
    obtain ⟨hpim, -⟩ := ihpi ρ hρ
    obtain ⟨ham, hAty⟩ := iha ρ hρ
    rw [hCe] at hfm
    obtain ⟨-, hFty⟩ := M.pi_mem_inv _ _ _ hpim
    have hsub : M.interp EM.cv lv (B.inst (ann a A)) ρ =
        M.interp EM.cv lv B (SemEnv.push ρ (M.interp EM.cv lv a ρ)) :=
      ModelStructure.interp_inst₀ ..
    rw [hsub]
    exact ⟨M.app_mem hAty hFty hfm ham, hFty _ ham⟩
  | @sigmaF _ A B _ _ _ ℓ₂ _ _ _ _ _ _ _ _ ihA ihC₁ ihB ihC₂ =>
    intro ρ hρ
    have hAm := EM.mem_sort lv (ihA ρ hρ).1 (ihC₁ ρ hρ).1
    have hAty := M.isTy_of_mem_sort _ _ hAm
    have hB' : ∀ v ∈ M.El (M.interp EM.cv lv A ρ),
        M.interp EM.cv lv B (SemEnv.push ρ v) ∈ M.El (M.sortVal (ℓ₂.eval lv)) := by
      intro v hv
      have hρ' := EM.envOf_push lv hρ hv hAty
      exact EM.mem_sort lv (ihB _ hρ').1 (ihC₂ _ hρ').1
    exact ⟨M.sigma_mem _ _ _ _ hAm hB', M.isTy_sort _⟩
  | @infFst _ p _ _ _ _ _ _ _ _ ihp ihC ihsig =>
    intro ρ hρ
    obtain ⟨hpm, -⟩ := ihp ρ hρ
    obtain ⟨hCe, -, -⟩ := ihC ρ hρ
    obtain ⟨hsigm, -⟩ := ihsig ρ hρ
    rw [hCe] at hpm
    obtain ⟨hAty, hFty⟩ := M.sigma_mem_inv _ _ _ hsigm
    obtain ⟨x, y, hxy, hx, -⟩ := (M.mem_sigma_iff hAty hFty).mp hpm
    refine ⟨?_, hAty⟩
    show M.fst (M.interp EM.cv lv p ρ) ∈ _
    rw [hxy, M.fst_pair]
    exact hx
  | @infSnd _ p _ _ B _ _ _ _ _ ihp ihC ihsig =>
    intro ρ hρ
    obtain ⟨hpm, -⟩ := ihp ρ hρ
    obtain ⟨hCe, -, -⟩ := ihC ρ hρ
    obtain ⟨hsigm, -⟩ := ihsig ρ hρ
    rw [hCe] at hpm
    obtain ⟨hAty, hFty⟩ := M.sigma_mem_inv _ _ _ hsigm
    obtain ⟨x, y, hxy, hx, hy⟩ := (M.mem_sigma_iff hAty hFty).mp hpm
    have hfst : M.interp EM.cv lv (fst p) ρ = x := by
      show M.fst (M.interp EM.cv lv p ρ) = x
      rw [hxy, M.fst_pair]
    have hsub : M.interp EM.cv lv (B.inst (fst p)) ρ =
        M.interp EM.cv lv B (SemEnv.push ρ x) := by
      rw [ModelStructure.interp_inst₀, hfst]
    rw [hsub]
    refine ⟨?_, hFty x hx⟩
    show M.snd (M.interp EM.cv lv p ρ) ∈ _
    rw [hxy, M.snd_pair]
    exact hy
  | idF _ _ _ _ _ _ _ _ _ =>
    intro ρ _
    exact ⟨M.ident_mem _ _, M.isTy_sort _⟩
  | @infJ _ a C d b p _ A v _ _ _ _ _ _ _ _ ihC ihT ihTpi ihd ihb ihp =>
    intro ρ hρ
    obtain ⟨hCm, -⟩ := ihC ρ hρ
    obtain ⟨hTe, -, -⟩ := ihT ρ hρ
    obtain ⟨hTpim, -⟩ := ihTpi ρ hρ
    obtain ⟨hdm, -⟩ := ihd ρ hρ
    obtain ⟨hbm, hAty⟩ := ihb ρ hρ
    obtain ⟨hpm, -⟩ := ihp ρ hρ
    obtain ⟨hp0, hab⟩ := M.eq_of_mem_ident hpm
    have hTpi' : M.interp EM.cv lv (pi A (pi (ident A.lift a.lift (bvar 0)) (sort v))) ρ =
        M.pi (M.interp EM.cv lv A ρ) fun y ↦
          M.pi (M.ident (M.interp EM.cv lv a ρ) y) fun _ ↦ M.sortVal (v.eval lv) := by
      simp only [ModelStructure.interp, ModelStructure.interp_lift_push, SemEnv.push]
    rw [hTe, hTpi'] at hCm
    rw [hTpi'] at hTpim
    obtain ⟨-, hGty⟩ := M.pi_mem_inv _ _ _ hTpim
    have h1 := M.app_mem hAty hGty hCm hbm
    have h2 := M.app_mem (M.isTy_ident _ _) (fun _ _ ↦ M.isTy_sort _) h1 hpm
    refine ⟨?_, M.isTy_of_mem_sort _ _ h2⟩
    show M.interp EM.cv lv d ρ ∈
      M.El (M.app (M.app (M.interp EM.cv lv C ρ) (M.interp EM.cv lv b ρ)) (M.interp EM.cv lv p ρ))
    rw [hp0, ← hab]
    exact hdm
  | infAnn _ _ _ _ _ _ iha =>
    intro ρ hρ
    exact iha ρ hρ
  | @chkLam _ A b _ _ A' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihC ihD ihCpi ihpi ihA ihC' ihAA'
      ihb =>
    intro ρ hρ
    have hCm := EM.mem_sort lv (ihC ρ hρ).1 (ihD ρ hρ).1
    have hCty := M.isTy_of_mem_sort _ _ hCm
    obtain ⟨hCe, -, -⟩ := ihCpi ρ hρ
    obtain ⟨hpim, -⟩ := ihpi ρ hρ
    have hAm := EM.mem_sort lv (ihA ρ hρ).1 (ihC' ρ hρ).1
    have hAty := M.isTy_of_mem_sort _ _ hAm
    obtain ⟨hAe, -, -⟩ := ihAA' ρ hρ
    obtain ⟨hA'ty, hFty⟩ := M.pi_mem_inv _ _ _ hpim
    have hb' := fun v (hv : v ∈ M.El (M.interp EM.cv lv A ρ)) ↦
      ihb _ (EM.envOf_push lv hρ hv hAty)
    refine ⟨?_, hCty⟩
    rw [hCe]
    refine (M.mem_pi_iff hA'ty hFty).mpr
      ⟨fun v ↦ M.interp EM.cv lv b (SemEnv.push ρ v), ?_, fun v hv ↦ ?_⟩
    · show M.lam (M.interp EM.cv lv A ρ) _ = M.lam (M.interp EM.cv lv A' ρ) _
      rw [hAe]
    · rw [← hAe] at hv
      exact (hb' v hv).1
  | chkPair _ _ _ _ _ _ _ ihC ihD ihCsig ihsig iha ihb =>
    intro ρ hρ
    have hCm := EM.mem_sort lv (ihC ρ hρ).1 (ihD ρ hρ).1
    have hCty := M.isTy_of_mem_sort _ _ hCm
    obtain ⟨hCe, -, -⟩ := ihCsig ρ hρ
    obtain ⟨hsigm, -⟩ := ihsig ρ hρ
    obtain ⟨ham, -⟩ := iha ρ hρ
    obtain ⟨hbm, -⟩ := ihb ρ hρ
    obtain ⟨hAty, hFty⟩ := M.sigma_mem_inv _ _ _ hsigm
    refine ⟨?_, hCty⟩
    rw [hCe]
    refine (M.mem_sigma_iff hAty hFty).mpr ⟨_, _, rfl, ham, ?_⟩
    rw [ModelStructure.interp_inst₀] at hbm
    exact hbm
  | chkRefl _ _ _ _ _ _ _ _ ihC ihD ihCid _ _ ihxa ihay =>
    intro ρ hρ
    have hCm := EM.mem_sort lv (ihC ρ hρ).1 (ihD ρ hρ).1
    have hCty := M.isTy_of_mem_sort _ _ hCm
    obtain ⟨hCe, -, -⟩ := ihCid ρ hρ
    obtain ⟨hxa, -, -⟩ := ihxa ρ hρ
    obtain ⟨hay, -, -⟩ := ihay ρ hρ
    refine ⟨?_, hCty⟩
    rw [hCe]
    exact M.empty_mem_ident (hxa.trans hay)
  | chkSub _ _ _ _ _ ihB ihD iha ihsub =>
    intro ρ hρ
    have hBm := EM.mem_sort lv (ihB ρ hρ).1 (ihD ρ hρ).1
    exact ⟨ihsub ρ hρ (iha ρ hρ).1, M.isTy_of_mem_sort _ _ hBm⟩
  | subConv _ ih =>
    intro ρ hρ x hx
    rw [← (ih ρ hρ).1]
    exact hx
  | subCum _ _ hle _ _ ihA ihB =>
    intro ρ hρ
    rw [(ihA ρ hρ).1, (ihB ρ hρ).1]
    exact M.El_sort_mono _ _ (hle lv).1 (hle lv).2
  | eqRefl _ ih =>
    intro ρ hρ
    obtain ⟨hm, ht⟩ := ih ρ hρ
    exact ⟨rfl, hm, ht⟩
  | eqSymm _ ih =>
    intro ρ hρ
    obtain ⟨he, hm, ht⟩ := ih ρ hρ
    refine ⟨he.symm, ?_, ht⟩
    rw [← he]
    exact hm
  | eqTrans _ _ ih₁ ih₂ =>
    intro ρ hρ
    obtain ⟨he₁, hm, ht⟩ := ih₁ ρ hρ
    exact ⟨he₁.trans (ih₂ ρ hρ).1, hm, ht⟩
  | eqSub _ _ _ _ _ ih ihsub ihB ihD =>
    intro ρ hρ
    obtain ⟨he, hm, -⟩ := ih ρ hρ
    have hBm := EM.mem_sort lv (ihB ρ hρ).1 (ihD ρ hρ).1
    exact ⟨he, ihsub ρ hρ hm, M.isTy_of_mem_sort _ _ hBm⟩
  | eqLEquiv hl _ ih =>
    intro ρ hρ
    obtain ⟨hm, ht⟩ := ih ρ hρ
    exact ⟨M.interp_lequiv EM.cv lv hl ρ, hm, ht⟩
  | @eqPi _ A A' B B' _ _ _ _ ihA ihB =>
    intro ρ hρ
    obtain ⟨hAe, hAm, -⟩ := ihA ρ hρ
    have hAty := M.isTy_of_mem_sort _ _ hAm
    have hB' := fun v (hv : v ∈ M.El (M.interp EM.cv lv A ρ)) ↦
      ihB _ (EM.envOf_push lv hρ hv hAty)
    refine ⟨?_, M.pi_mem _ _ _ _ hAm fun v hv ↦ (hB' v hv).2.1, M.isTy_sort _⟩
    show M.pi (M.interp EM.cv lv A ρ) _ = M.pi (M.interp EM.cv lv A' ρ) _
    rw [← hAe]
    exact M.pi_ext _ _ _ fun v hv ↦ (hB' v hv).1
  | @eqSigma _ A A' B B' _ _ _ _ ihA ihB =>
    intro ρ hρ
    obtain ⟨hAe, hAm, -⟩ := ihA ρ hρ
    have hAty := M.isTy_of_mem_sort _ _ hAm
    have hB' := fun v (hv : v ∈ M.El (M.interp EM.cv lv A ρ)) ↦
      ihB _ (EM.envOf_push lv hρ hv hAty)
    refine ⟨?_, M.sigma_mem _ _ _ _ hAm fun v hv ↦ (hB' v hv).2.1, M.isTy_sort _⟩
    show M.sigma (M.interp EM.cv lv A ρ) _ = M.sigma (M.interp EM.cv lv A' ρ) _
    rw [← hAe]
    exact M.sigma_ext _ _ _ fun v hv ↦ (hB' v hv).1
  | @eqLam _ A A' b b' B _ _ _ ihA ihb =>
    intro ρ hρ
    obtain ⟨hAe, hAm, -⟩ := ihA ρ hρ
    have hAty := M.isTy_of_mem_sort _ _ hAm
    have hb' := fun v (hv : v ∈ M.El (M.interp EM.cv lv A ρ)) ↦
      ihb _ (EM.envOf_push lv hρ hv hAty)
    have hFty : ∀ v ∈ M.El (M.interp EM.cv lv A ρ),
        M.IsTy (M.interp EM.cv lv B (SemEnv.push ρ v)) := fun v hv ↦ (hb' v hv).2.2
    refine ⟨?_, (M.mem_pi_iff hAty hFty).mpr ⟨_, rfl, fun v hv ↦ (hb' v hv).2.1⟩,
      M.isTy_pi _ _ hAty hFty⟩
    show M.lam (M.interp EM.cv lv A ρ) _ = M.lam (M.interp EM.cv lv A' ρ) _
    rw [← hAe]
    exact M.lam_ext _ _ _ fun v hv ↦ (hb' v hv).1
  | @eqApp _ f f' a a' A B _ _ _ _ ihf ihpi iha =>
    intro ρ hρ
    obtain ⟨hfe, hfm, -⟩ := ihf ρ hρ
    obtain ⟨hpim, -⟩ := ihpi ρ hρ
    obtain ⟨hae, ham, hAty⟩ := iha ρ hρ
    obtain ⟨-, hFty⟩ := M.pi_mem_inv _ _ _ hpim
    have hsub : M.interp EM.cv lv (B.inst (ann a A)) ρ =
        M.interp EM.cv lv B (SemEnv.push ρ (M.interp EM.cv lv a ρ)) :=
      ModelStructure.interp_inst₀ ..
    rw [hsub]
    refine ⟨?_, M.app_mem hAty hFty hfm ham, hFty _ ham⟩
    show M.app (M.interp EM.cv lv f ρ) (M.interp EM.cv lv a ρ) =
      M.app (M.interp EM.cv lv f' ρ) (M.interp EM.cv lv a' ρ)
    rw [hfe, hae]
  | @eqPair _ a a' b b' A B _ _ _ _ iha ihb ihsig =>
    intro ρ hρ
    obtain ⟨hae, ham, -⟩ := iha ρ hρ
    obtain ⟨hbe, hbm, -⟩ := ihb ρ hρ
    obtain ⟨hsigm, -⟩ := ihsig ρ hρ
    obtain ⟨hAty, hFty⟩ := M.sigma_mem_inv _ _ _ hsigm
    rw [ModelStructure.interp_inst₀] at hbm
    refine ⟨?_, (M.mem_sigma_iff hAty hFty).mpr ⟨_, _, rfl, ham, hbm⟩,
      M.isTy_of_mem_sort _ _ hsigm⟩
    show M.pair (M.interp EM.cv lv a ρ) (M.interp EM.cv lv b ρ) =
      M.pair (M.interp EM.cv lv a' ρ) (M.interp EM.cv lv b' ρ)
    rw [hae, hbe]
  | @eqFst _ p p' _ _ _ _ _ ihp ihsig =>
    intro ρ hρ
    obtain ⟨hpe, hpm, -⟩ := ihp ρ hρ
    obtain ⟨hsigm, -⟩ := ihsig ρ hρ
    obtain ⟨hAty, hFty⟩ := M.sigma_mem_inv _ _ _ hsigm
    obtain ⟨x, y, hxy, hx, -⟩ := (M.mem_sigma_iff hAty hFty).mp hpm
    refine ⟨?_, ?_, hAty⟩
    · show M.fst (M.interp EM.cv lv p ρ) = M.fst (M.interp EM.cv lv p' ρ)
      rw [hpe]
    · show M.fst (M.interp EM.cv lv p ρ) ∈ _
      rw [hxy, M.fst_pair]
      exact hx
  | @eqSnd _ p p' _ B _ _ _ ihp ihsig =>
    intro ρ hρ
    obtain ⟨hpe, hpm, -⟩ := ihp ρ hρ
    obtain ⟨hsigm, -⟩ := ihsig ρ hρ
    obtain ⟨hAty, hFty⟩ := M.sigma_mem_inv _ _ _ hsigm
    obtain ⟨x, y, hxy, hx, hy⟩ := (M.mem_sigma_iff hAty hFty).mp hpm
    have hfst : M.interp EM.cv lv (fst p) ρ = x := by
      show M.fst (M.interp EM.cv lv p ρ) = x
      rw [hxy, M.fst_pair]
    have hsub : M.interp EM.cv lv (B.inst (fst p)) ρ =
        M.interp EM.cv lv B (SemEnv.push ρ x) := by
      rw [ModelStructure.interp_inst₀, hfst]
    rw [hsub]
    refine ⟨?_, ?_, hFty x hx⟩
    · show M.snd (M.interp EM.cv lv p ρ) = M.snd (M.interp EM.cv lv p' ρ)
      rw [hpe]
    · show M.snd (M.interp EM.cv lv p ρ) ∈ _
      rw [hxy, M.snd_pair]
      exact hy
  | @eqIdent _ _ _ a a' b b' _ _ _ _ _ iha ihb =>
    intro ρ hρ
    obtain ⟨hae, -, -⟩ := iha ρ hρ
    obtain ⟨hbe, -, -⟩ := ihb ρ hρ
    refine ⟨?_, M.ident_mem _ _, M.isTy_sort _⟩
    show M.ident (M.interp EM.cv lv a ρ) (M.interp EM.cv lv b ρ) =
      M.ident (M.interp EM.cv lv a' ρ) (M.interp EM.cv lv b' ρ)
    rw [hae, hbe]
  | eqReflC _ _ _ ihr =>
    intro ρ hρ
    obtain ⟨hm, ht⟩ := ihr ρ hρ
    exact ⟨rfl, hm, ht⟩
  | eqJ _ _ _ _ _ _ _ _ ihd _ _ ihJ =>
    intro ρ hρ
    obtain ⟨hm, ht⟩ := ihJ ρ hρ
    exact ⟨(ihd ρ hρ).1, hm, ht⟩
  | eqAnn _ _ iha _ =>
    intro ρ hρ
    exact iha ρ hρ
  | @eqBeta _ A b a B _ _ _ _ _ _ _ ihA ihC ihb iha =>
    intro ρ hρ
    have hAm := EM.mem_sort lv (ihA ρ hρ).1 (ihC ρ hρ).1
    have hAty := M.isTy_of_mem_sort _ _ hAm
    obtain ⟨ham, -⟩ := iha ρ hρ
    obtain ⟨hbm, hBty⟩ := ihb _ (EM.envOf_push lv hρ ham hAty)
    have h1 : M.interp EM.cv lv (app (lam A b) a) ρ =
        M.interp EM.cv lv b (SemEnv.push ρ (M.interp EM.cv lv a ρ)) := by
      show M.app (M.lam (M.interp EM.cv lv A ρ) _) (M.interp EM.cv lv a ρ) = _
      rw [M.app_lam _ _ _ ham]
    have h2 : M.interp EM.cv lv (b.inst a) ρ =
        M.interp EM.cv lv b (SemEnv.push ρ (M.interp EM.cv lv a ρ)) :=
      ModelStructure.interp_inst₀ ..
    have h3 : M.interp EM.cv lv (B.inst (ann a A)) ρ =
        M.interp EM.cv lv B (SemEnv.push ρ (M.interp EM.cv lv a ρ)) :=
      ModelStructure.interp_inst₀ ..
    rw [h1, h2, h3]
    exact ⟨rfl, hbm, hBty⟩
  | @eqFstPair _ a b _ _ _ _ _ _ iha _ _ =>
    intro ρ hρ
    obtain ⟨ham, hAty⟩ := iha ρ hρ
    have hfp : M.interp EM.cv lv (fst (pair a b)) ρ = M.interp EM.cv lv a ρ := by
      show M.fst (M.pair (M.interp EM.cv lv a ρ) (M.interp EM.cv lv b ρ)) = _
      exact M.fst_pair _ _
    rw [hfp]
    exact ⟨rfl, ham, hAty⟩
  | @eqSndPair _ a b _ _ _ _ _ _ _ ihb _ =>
    intro ρ hρ
    obtain ⟨hbm, hBty⟩ := ihb ρ hρ
    have hsp : M.interp EM.cv lv (snd (pair a b)) ρ = M.interp EM.cv lv b ρ := by
      show M.snd (M.pair (M.interp EM.cv lv a ρ) (M.interp EM.cv lv b ρ)) = _
      exact M.snd_pair _ _
    rw [hsp]
    exact ⟨rfl, hbm, hBty⟩
  | eqAnnE _ ih =>
    intro ρ hρ
    obtain ⟨hm, ht⟩ := ih ρ hρ
    exact ⟨rfl, hm, ht⟩
  | eqJRefl _ _ ihJ _ =>
    intro ρ hρ
    obtain ⟨hm, ht⟩ := ihJ ρ hρ
    exact ⟨rfl, hm, ht⟩
  | eqRule hR hteq hc _ _ _ ihargs ihinf _ =>
    intro ρ hρ
    obtain ⟨hm, ht⟩ := ihinf ρ hρ
    exact ⟨(EM.rules_sound hR hteq hc lv ρ (ihargs ρ hρ)).symm, hm, ht⟩
  | argsNil =>
    intro ρ _
    trivial
  | argsCons _ _ iha ihargs =>
    intro ρ hρ
    exact ⟨(iha ρ hρ).1, ihargs ρ hρ⟩

/-! ### The consistency theorem -/

/-- The consistency of K₀ᴶ: `⟦a⟧ρ ∈ El ⟦A⟧ρ` for every environment `ρ` of the
context. -/
theorem interp_mem_of_chk {U : Nat} {Γ : Ctx} {a A : Term} (h : BidirJ E U (.chk Γ a A))
    {ρ : Nat → M.Val} (hρ : EM.EnvOf lv Γ ρ) :
    M.interp EM.cv lv a ρ ∈ M.El (M.interp EM.cv lv A ρ) :=
  (EM.kj_sound lv h ρ hρ).1

theorem interp_mem_of_inf {U : Nat} {Γ : Ctx} {a A : Term} (h : BidirJ E U (.inf Γ a A))
    {ρ : Nat → M.Val} (hρ : EM.EnvOf lv Γ ρ) :
    M.interp EM.cv lv a ρ ∈ M.El (M.interp EM.cv lv A ρ) :=
  (EM.kj_sound lv h ρ hρ).1

/-- An equation of K₀ᴶ holds in the model. -/
theorem interp_eq_of_eq {U : Nat} {Γ : Ctx} {a b A : Term} (h : BidirJ E U (.eq Γ a b A))
    {ρ : Nat → M.Val} (hρ : EM.EnvOf lv Γ ρ) :
    M.interp EM.cv lv a ρ = M.interp EM.cv lv b ρ :=
  (EM.kj_sound lv h ρ hρ).1

/-- The consistency of K₀ᴶ, in particular: no closed term checks against a type
whose interpretation has no element, such as `False`. -/
theorem not_chk_of_El_eq_empty {U : Nat} {a A : Term} (ρ : Nat → M.Val)
    (hA : M.El (M.interp EM.cv lv A ρ) = ∅) : ¬ BidirJ E U (.chk [] a A) := by
  intro h
  have := EM.interp_mem_of_chk lv h (EM.envOf_nil lv ρ)
  rw [hA] at this
  exact this

end EnvModel

end Eigenius
