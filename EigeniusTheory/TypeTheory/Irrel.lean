module

public import EigeniusTheory.TypeTheory.Wellformed
public import EigeniusTheory.TypeTheory.Interpretation

/-!
# Proof irrelevance

Chapter 2, Section 2.8 (Rule `PI`, `fig:mltt-prop`).

Proof irrelevance is the axiom `irrel : Π P:Prop. Π p:P. Π q:P. Id P p q`, a declaration of the
environment without `δ`- or `ι`-rule. Rule `PI`, `Γ ⊢ irrel P p q : Id P p q` for proofs `p` and
`q` of a proposition `P`, is Rule `Const` followed by three applications of Rule `Π-E`. No rule
reduces `irrel P p q`, so `J` applied to it is stuck, and `J` reduces only on `refl a`, at the
identity of `a` with itself. The declaration is well formed, and it meets its obligation
(`def:mltt-obligation`): in every model structure a proposition has at most one element, so the
code of the constant function with value `∅` inhabits the interpretation of its type.
-/

@[expose] public section

namespace Eigenius

open Term

/-- The name of the axiom of proof irrelevance. -/
def irrelName : Name := "irrel"

/-- The type of the axiom, `Π P:Prop. Π p:P. Π q:P. Id P p q`. -/
def irrelType : Term :=
  pi (sort .zero) (pi (bvar 0) (pi (bvar 1) (ident (bvar 2) (bvar 1) (bvar 0))))

/-- The declaration `axiom irrel : Π P:Prop. Π p:P. Π q:P. Id P p q`, without level
parameters. -/
def irrelDecl : Decl := .ax irrelName 0 irrelType

/-- The proof `irrel P p q` of `Id P p q`. -/
def irrelTm (P p q : Term) : Term :=
  app (app (app (const irrelName []) P) p) q

theorem irrelType_closed : irrelType.Closed := by
  simp [irrelType, Closed, ClosedN]

theorem irrelType_instL (ls : List Level) : irrelType.instL ls = irrelType := rfl

theorem irrelTm_closedN {P p q : Term} {k : Nat} (hP : P.ClosedN k) (hp : p.ClosedN k)
    (hq : q.ClosedN k) : (irrelTm P p q).ClosedN k :=
  ⟨⟨⟨trivial, hP⟩, hp⟩, hq⟩

variable {E : Env} {S : RuleSet} {U : Nat}

/-- Rule `PI`: in an environment declaring the axiom, `irrel P p q : Id P p q` for proofs `p`
and `q` of a proposition `P`. -/
theorem HasType.irrel {Γ : Ctx} {P p q : Term} (hc : E.type? irrelName = some (0, irrelType))
    (hP : HasType E S U Γ P (sort .zero)) (hp : HasType E S U Γ p P)
    (hq : HasType E S U Γ q P) : HasType E S U Γ (irrelTm P p q) (ident P p q) := by
  have h₀ : HasType E S U Γ (const irrelName []) irrelType := by
    have h := Derivable.const (ls := []) hP.wfCtx hc rfl (by simp)
    rwa [irrelType_instL] at h
  have h₁ : HasType E S U Γ (app (const irrelName []) P)
      (pi P (pi P.lift (ident P.lift.lift (bvar 1) (bvar 0)))) := by
    have h := Derivable.piE h₀ hP
    simp only [Term.inst, instVar] at h
    simpa [liftN_liftN] using h
  have h₂ : HasType E S U Γ (app (app (const irrelName []) P) p)
      (pi P (ident P.lift p.lift (bvar 0))) := by
    have h := Derivable.piE h₁ hp
    have e : liftN 2 P = liftN 1 (liftN 1 P) 1 :=
      (liftN'_liftN' (e := P) (n1 := 1) (n2 := 1) (k1 := 0) (k2 := 1) (by omega) (by omega)).symm
    simp only [Term.inst, instVar] at h
    simpa [inst_lift, liftN_liftN, e, inst_liftN] using h
  have h := Derivable.piE h₂ hq
  simp only [Term.inst, instVar] at h
  simpa [irrelTm, inst_lift] using h

/-- The type of the axiom is a proposition, at the level `imax 1 (imax 0 (imax 0 0))`, which is
equivalent to `0`. -/
theorem irrelType_typed {Γ : Ctx} (hΓ : WfCtx E S U Γ) :
    HasType E S U Γ irrelType (sort (.imax (.succ .zero) (.imax .zero (.imax .zero .zero)))) := by
  have hT₀ : HasType E S U Γ (sort .zero) (sort (.succ .zero)) := .sort hΓ trivial
  have hΓ₁ : WfCtx E S U (sort .zero :: Γ) := .ext hT₀
  have hP₁ : HasType E S U (sort .zero :: Γ) (bvar 0) (sort .zero) := .var hΓ₁ .zero
  have hΓ₂ : WfCtx E S U (bvar 0 :: sort .zero :: Γ) := .ext hP₁
  have hP₂ : HasType E S U (bvar 0 :: sort .zero :: Γ) (bvar 1) (sort .zero) :=
    .var hΓ₂ (.succ .zero)
  have hΓ₃ : WfCtx E S U (bvar 1 :: bvar 0 :: sort .zero :: Γ) := .ext hP₂
  have hId : HasType E S U (bvar 1 :: bvar 0 :: sort .zero :: Γ)
      (ident (bvar 2) (bvar 1) (bvar 0)) (sort .zero) :=
    .idF (ℓ := .zero) (.var hΓ₃ (.succ (.succ .zero))) (.var hΓ₃ (.succ .zero)) (.var hΓ₃ .zero)
  exact .piF hT₀ (.piF hP₁ (.piF hP₂ hId))

/-- Rule `E-Ax` for the axiom: an environment that does not bind `irrel` extends by its
declaration. -/
theorem Env.WF.irrel (hE : E.WF) (hf : E.find? irrelName = none) : (E ++ [irrelDecl]).WF :=
  .ax hE hf (irrelType_typed .empty)

/-- In the extension by the declaration, `irrel` has the declared type. -/
theorem Env.type?_irrel (hf : E.find? irrelName = none) :
    (E ++ [irrelDecl]).type? irrelName = some (0, irrelType) := by
  unfold Env.type?
  rw [Env.find?_append_singleton_new hf (by simp [irrelDecl, Decl.names])]
  simp [irrelDecl, Decl.typeOf?]

/-- The obligation of the axiom (`def:mltt-obligation`): the code of `λP. λp. λq. ∅` inhabits the
interpretation of its type, which is a semantic type, in every model structure and at every
valuation. -/
theorem ModelStructure.irrel_mem (M : ModelStructure) (cv : Name → (Nat → Nat) → M.Val)
    (lv : Nat → Nat) (ρ : Nat → M.Val) :
    M.lam (M.sortVal 0) (fun P ↦ M.lam P fun _ ↦ M.lam P fun _ ↦ M.empty) ∈
      M.El (M.interp cv lv irrelType ρ) ∧ M.IsTy (M.interp cv lv irrelType ρ) := by
  have hT : M.interp cv lv irrelType ρ =
      M.pi (M.sortVal 0) fun P ↦ M.pi P fun p ↦ M.pi P fun q ↦ M.ident p q := rfl
  have hP : ∀ P ∈ M.El (M.sortVal 0), M.IsTy P := fun P h ↦ M.isTy_of_mem_sort 0 P h
  have hF₂ : ∀ P ∈ M.El (M.sortVal 0), ∀ p ∈ M.El P, M.IsTy (M.pi P fun q ↦ M.ident p q) :=
    fun P hP' p _ ↦ M.isTy_pi _ _ (hP P hP') fun q _ ↦ M.isTy_ident p q
  have hF₁ : ∀ P ∈ M.El (M.sortVal 0), M.IsTy (M.pi P fun p ↦ M.pi P fun q ↦ M.ident p q) :=
    fun P hP' ↦ M.isTy_pi _ _ (hP P hP') fun p hp ↦ hF₂ P hP' p hp
  rw [hT]
  refine ⟨?_, M.isTy_pi _ _ (M.isTy_sort 0) hF₁⟩
  rw [M.mem_pi_iff (M.isTy_sort 0) hF₁]
  refine ⟨_, rfl, fun P hP' ↦ ?_⟩
  rw [M.mem_pi_iff (hP P hP') (fun p hp ↦ hF₂ P hP' p hp)]
  refine ⟨_, rfl, fun p hp ↦ ?_⟩
  rw [M.mem_pi_iff (hP P hP') (fun q _ ↦ M.isTy_ident p q)]
  refine ⟨_, rfl, fun q hq ↦ ?_⟩
  exact M.empty_mem_ident (M.prop_subsingleton P (M.isProp_of_mem_sort_zero P hP') p hp q hq)

end Eigenius
