module

public import EigeniusTheory.TypeTheory.Validity
public import EigeniusTheory.TypeTheory.Irrel

/-!
# Identity types: uniqueness of identity proofs and the inductive presentation

Chapter 2, Section 2.5 (`prop:mltt-uip`, `prop:mltt-id-inductive`).

In an environment declaring the axiom of proof irrelevance (Rule `PI`), any two proofs of an
identity are identified by `irrel`, and Streicher's axiom K is inhabited (`prop:mltt-uip`). The
inhabitant applies `J` to a proof by `irrel`, on which no rule fires, so applied to its arguments
it does not reduce to its minor premise. The identity type is a primitive former
of the theory; the inductive declaration `Eq` with the parameters `(A : Sort u) (a : A)`, one
index of type `A`, the result level `0`, and the constructor `rfl : Eq A a a` is a
subsingleton, its recursor has the type of `J` in Rule `Id-E` with `Eq` for `Id` and `rfl A a`
for `refl a`, and its `ι`-rule is Rule `Id-ι` (`prop:mltt-id-inductive`). The translation
between the two presentations is not formalized.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat}

/-! ### Uniqueness of identity proofs -/

/-- `prop:mltt-uip`: two proofs of an identity are identified by `irrel`, by Rule `PI`. -/
theorem HasType.uip (hE : E.ClosedTypes) (hT : E.TypedDecls S)
    (hc : E.type? irrelName = some (0, irrelType)) {Γ : Ctx} {A a b p q : Term}
    (hp : HasType E S U Γ p (ident A a b)) (hq : HasType E S U Γ q (ident A a b)) :
    HasType E S U Γ (irrelTm (ident A a b) p q) (ident (ident A a b) p q) := by
  obtain ⟨_, hI⟩ := hp.valid hE hT
  obtain ⟨_, hA, ha, hb⟩ := hI.ident_inv
  exact .irrel hc (.idF hA ha hb) hp hq

/-- The motive of axiom K, `λ y:Id A a a. λ _:Id (Id A a a) (refl a) y. C y`, over the context
of `C`, `d`, and `p` (`prop:mltt-uip`); `A` and `a` are terms over the context below `C`. -/
def kMotive (A a : Term) : Term :=
  lam (ident A.lift.lift.lift a.lift.lift.lift a.lift.lift.lift)
    (lam (ident (ident A.lift.lift.lift.lift a.lift.lift.lift.lift a.lift.lift.lift.lift)
        (refl a.lift.lift.lift.lift) (bvar 0))
      (app (bvar 4) (bvar 1)))

/-- The proof `irrel (Id A a a) (refl a) p` of `Id (Id A a a) (refl a) p`, over the context of
`C`, `d`, and `p` (`prop:mltt-uip`). -/
def kProof (A a : Term) : Term :=
  irrelTm (ident A.lift.lift.lift a.lift.lift.lift a.lift.lift.lift) (refl a.lift.lift.lift)
    (bvar 0)

/-- Axiom K as a term,
`λ C:Id A a a → Sort v. λ d:C (refl a). λ p:Id A a a.
  J (refl a) M d p (irrel (Id A a a) (refl a) p)`
(`prop:mltt-uip`). -/
def kTerm (A a : Term) (v : Level) : Term :=
  lam (pi (ident A a a) (sort v))
    (lam (app (bvar 0) (refl a.lift))
      (lam (ident A.lift.lift a.lift.lift a.lift.lift)
        (jelim (refl a.lift.lift.lift) (kMotive A a) (bvar 1) (bvar 0) (kProof A a))))

/-- The type of axiom K, `Π C:Id A a a → Sort v. C (refl a) → Π p:Id A a a. C p`. -/
def kType (A a : Term) (v : Level) : Term :=
  pi (pi (ident A a a) (sort v))
    (pi (app (bvar 0) (refl a.lift))
      (pi (ident A.lift.lift a.lift.lift a.lift.lift) (app (bvar 2) (bvar 0))))

/-- The context under the three abstractions of axiom K: `p : Id A a a`, `d : C (refl a)`, and
`C : Id A a a → Sort v`, over `Γ`. -/
def kCtx (A a : Term) (v : Level) (Γ : Ctx) : Ctx :=
  ident A.lift.lift a.lift.lift a.lift.lift :: app (bvar 0) (refl a.lift) ::
    pi (ident A a a) (sort v) :: Γ

/-- `prop:mltt-uip`: axiom K is inhabited. -/
theorem HasType.axiomK (hE : E.ClosedTypes) (hc : E.type? irrelName = some (0, irrelType))
    {Γ : Ctx} {A a : Term} {ℓ v : Level}
    (hA : HasType E S U Γ A (sort ℓ)) (ha : HasType E S U Γ a A) (hv : v.WF U) :
    HasType E S U Γ (kTerm A a v) (kType A a v) := by
  -- the entry `C : Id A a a → Sort v`
  have hI₀ : HasType E S U Γ (ident A a a) (sort .zero) := .idF hA ha ha
  have hTC : HasType E S U Γ (pi (ident A a a) (sort v)) (sort (.imax .zero (.succ v))) :=
    .piF hI₀ (.sort (.ext hI₀) hv)
  have hΓ₁ : WfCtx E S U (pi (ident A a a) (sort v) :: Γ) := .ext hTC
  have hA₁ : HasType E S U (pi (ident A a a) (sort v) :: Γ) A.lift (sort ℓ) :=
    hA.weaken₀ hE hTC
  have ha₁ : HasType E S U (pi (ident A a a) (sort v) :: Γ) a.lift A.lift := ha.weaken₀ hE hTC
  -- the entry `d : C (refl a)`
  have hTd : HasType E S U (pi (ident A a a) (sort v) :: Γ) (app (bvar 0) (refl a.lift))
      (sort v) :=
    .piE (.var hΓ₁ .zero) (.idI ha₁)
  have hA₂ : HasType E S U (app (bvar 0) (refl a.lift) :: pi (ident A a a) (sort v) :: Γ)
      A.lift.lift (sort ℓ) :=
    hA₁.weaken₀ hE hTd
  have ha₂ : HasType E S U (app (bvar 0) (refl a.lift) :: pi (ident A a a) (sort v) :: Γ)
      a.lift.lift A.lift.lift :=
    ha₁.weaken₀ hE hTd
  -- the entry `p : Id A a a`
  have hTp : HasType E S U (app (bvar 0) (refl a.lift) :: pi (ident A a a) (sort v) :: Γ)
      (ident A.lift.lift a.lift.lift a.lift.lift) (sort .zero) :=
    .idF hA₂ ha₂ ha₂
  have hΓ₃ : WfCtx E S U (kCtx A a v Γ) := .ext hTp
  have hA₃ : HasType E S U (kCtx A a v Γ) A.lift.lift.lift (sort ℓ) := hA₂.weaken₀ hE hTp
  have ha₃ : HasType E S U (kCtx A a v Γ) a.lift.lift.lift A.lift.lift.lift :=
    ha₂.weaken₀ hE hTp
  -- the entry `y : Id A a a` of the motive
  have hTy : HasType E S U (kCtx A a v Γ)
      (ident A.lift.lift.lift a.lift.lift.lift a.lift.lift.lift) (sort .zero) :=
    .idF hA₃ ha₃ ha₃
  have hΓ₄ : WfCtx E S U
      (ident A.lift.lift.lift a.lift.lift.lift a.lift.lift.lift :: kCtx A a v Γ) :=
    .ext hTy
  have hA₄ : HasType E S U
      (ident A.lift.lift.lift a.lift.lift.lift a.lift.lift.lift :: kCtx A a v Γ)
      A.lift.lift.lift.lift (sort ℓ) :=
    hA₃.weaken₀ hE hTy
  have ha₄ : HasType E S U
      (ident A.lift.lift.lift a.lift.lift.lift a.lift.lift.lift :: kCtx A a v Γ)
      a.lift.lift.lift.lift A.lift.lift.lift.lift :=
    ha₃.weaken₀ hE hTy
  -- the entry `_ : Id (Id A a a) (refl a) y` of the motive
  have hTe : HasType E S U
      (ident A.lift.lift.lift a.lift.lift.lift a.lift.lift.lift :: kCtx A a v Γ)
      (ident (ident A.lift.lift.lift.lift a.lift.lift.lift.lift a.lift.lift.lift.lift)
        (refl a.lift.lift.lift.lift) (bvar 0)) (sort .zero) :=
    .idF (.idF hA₄ ha₄ ha₄) (.idI ha₄) (.var hΓ₄ .zero)
  have hΓ₅ : WfCtx E S U
      (ident (ident A.lift.lift.lift.lift a.lift.lift.lift.lift a.lift.lift.lift.lift)
        (refl a.lift.lift.lift.lift) (bvar 0) ::
        ident A.lift.lift.lift a.lift.lift.lift a.lift.lift.lift :: kCtx A a v Γ) :=
    .ext hTe
  -- the motive
  have hbody : HasType E S U
      (ident (ident A.lift.lift.lift.lift a.lift.lift.lift.lift a.lift.lift.lift.lift)
        (refl a.lift.lift.lift.lift) (bvar 0) ::
        ident A.lift.lift.lift a.lift.lift.lift a.lift.lift.lift :: kCtx A a v Γ)
      (app (bvar 4) (bvar 1)) (sort v) :=
    .piE (.var hΓ₅ (.succ (.succ (.succ (.succ .zero))))) (.var hΓ₅ (.succ .zero))
  have hM : HasType E S U (kCtx A a v Γ) (kMotive A a)
      (pi (ident A.lift.lift.lift a.lift.lift.lift a.lift.lift.lift)
        (pi (ident (ident A.lift.lift.lift.lift a.lift.lift.lift.lift a.lift.lift.lift.lift)
          (refl a.lift.lift.lift.lift) (bvar 0)) (sort v))) :=
    .piI (.piI hbody)
  -- the minor premise `d`, at the type the motive gives
  have hM₁ : HasType E S U (kCtx A a v Γ) (app (kMotive A a) (refl a.lift.lift.lift))
      (pi (ident (ident A.lift.lift.lift a.lift.lift.lift a.lift.lift.lift)
        (refl a.lift.lift.lift) (refl a.lift.lift.lift)) (sort v)) := by
    have h := Derivable.piE hM (.idI ha₃)
    simpa [Term.inst, inst_lift] using h
  have hTyM : HasType E S U (kCtx A a v Γ)
      (app (app (kMotive A a) (refl a.lift.lift.lift)) (refl (refl a.lift.lift.lift)))
      (sort v) :=
    .piE hM₁ (.idI (.idI ha₃))
  have hred : S.RedStar
      (app (app (kMotive A a) (refl a.lift.lift.lift)) (refl (refl a.lift.lift.lift)))
      (app (bvar 2) (refl a.lift.lift.lift)) := by
    refine .head (.app₁ (.beta _ _ _)) (.single ?_)
    have h := RuleSet.Red.beta (S := S)
      ((ident (ident A.lift.lift.lift.lift a.lift.lift.lift.lift a.lift.lift.lift.lift)
        (refl a.lift.lift.lift.lift) (bvar 0)).inst (refl a.lift.lift.lift))
      (app (bvar 3) (refl a.lift.lift.lift.lift)) (refl (refl a.lift.lift.lift))
    simpa [kMotive, Term.inst, Term.liftN, liftVar_base', inst_lift] using h
  have hd : HasType E S U (kCtx A a v Γ) (bvar 1)
      (app (app (kMotive A a) (refl a.lift.lift.lift)) (refl (refl a.lift.lift.lift))) :=
    .conv (.var hΓ₃ (.succ .zero)) (RuleSet.DefEq.of_redStar hred).symm hTyM
  -- the proof `irrel (Id A a a) (refl a) p : Id (Id A a a) (refl a) p`, by `PI`
  have hp : HasType E S U (kCtx A a v Γ) (kProof A a)
      (ident (ident A.lift.lift.lift a.lift.lift.lift a.lift.lift.lift)
        (refl a.lift.lift.lift) (bvar 0)) :=
    .irrel hc (.idF hA₃ ha₃ ha₃) (.idI ha₃) (.var hΓ₃ .zero)
  have hJ : HasType E S U (kCtx A a v Γ)
      (jelim (refl a.lift.lift.lift) (kMotive A a) (bvar 1) (bvar 0) (kProof A a))
      (app (app (kMotive A a) (bvar 0)) (kProof A a)) :=
    .idE hM hd (.var hΓ₃ .zero) hp
  -- the type `M p (irrel (Id A a a) (refl a) p)` reduces to `C p`
  have hTy₂ : HasType E S U (kCtx A a v Γ) (app (bvar 2) (bvar 0)) (sort v) :=
    .piE (.var hΓ₃ (.succ (.succ .zero))) (.var hΓ₃ .zero)
  have hred₂ : S.RedStar (app (app (kMotive A a) (bvar 0)) (kProof A a))
      (app (bvar 2) (bvar 0)) :=
    .head (.app₁ (.beta _ _ _)) (.single (.beta _ _ _))
  exact .piI (.piI (.piI (.conv hJ (RuleSet.DefEq.of_redStar hred₂) hTy₂)))

/-! ### The identity family as an inductive declaration -/

/-- The inductive family `Eq` of `prop:mltt-id-inductive`: the parameters `(A : Sort u) (a : A)`,
one index of type `A`, the result level `0`, the constructor `rfl : Eq A a a`, and elimination
into every universe. -/
def eqDecl (D r rec : Name) : IndDecl where
  name := D
  recName := rec
  nlevels := 1
  params := [bvar 0, sort (.param 0)]
  indices := [bvar 1]
  level := .zero
  largeElim := true
  ctors := [{ name := r, args := [], indices := [bvar 0] }]

/-- The type of `J` in Rule `Id-E` with `Eq` for `Id` and `rfl A a` for `refl a`:
`Π A:Sort u. Π a:A. Π C:(Π y:A. Eq A a y → Sort v). C a (rfl A a) → Π y:A. Π p:Eq A a y. C y p`,
with the level parameters `u` and `v`. -/
def eqRecType (D r : Name) : Term :=
  pi (sort (.param 0)) (pi (bvar 0)
    (pi (pi (bvar 1) (pi (mkApp (const D [.param 0]) [bvar 2, bvar 1, bvar 0]) (sort (.param 1))))
      (pi (app (app (bvar 0) (bvar 1)) (mkApp (const r [.param 0]) [bvar 2, bvar 1]))
        (pi (bvar 3) (pi (mkApp (const D [.param 0]) [bvar 4, bvar 3, bvar 0])
          (app (app (bvar 3) (bvar 1)) (bvar 0)))))))

/-- `prop:mltt-id-inductive`: the recursor of `Eq` has the type of `J`. -/
theorem eqDecl_recType (D r rec : Name) : (eqDecl D r rec).recType = eqRecType D r := by
  rfl

/-- `prop:mltt-id-inductive`: the `ι`-rule of `Eq` is Rule `Id-ι`: the recursor applied to the
parameters, a motive, the minor premise `m`, an index, and a constructor term reduces to `m`. -/
theorem eqDecl_iotaR (D r rec : Name) {u v : Level} {A a C m y A' a' : Term}
    {ls' : List Level} :
    (eqDecl D r rec).iotaR
      (mkApp (const rec [u, v]) [A, a, C, m, y, mkApp (const r ls') [A', a']]) m :=
  ⟨[u, v], 0, Nat.zero_lt_one, [A, a], C, [m], [y], ls', [A', a'], [], rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, by simp [eqDecl, IndDecl.template, IndDecl.ihTermsFrom, IndDecl.forceFields,
      IndDecl.forceFieldsFrom, Term.instRev, Term.inst, Term.varsFrom, Term.instL]⟩

/-- `prop:mltt-id-inductive`: `Eq` is a subsingleton, vacuously. -/
theorem eqDecl_subsingleton (D r rec : Name) (E : Env) : (eqDecl D r rec).Subsingleton E :=
  ⟨Setoid.refl _, Nat.le_refl 1, by simp [eqDecl, IndDecl.ArgsProofOrIndex]⟩

/-- `Eq` is strictly positive, vacuously. -/
theorem eqDecl_positive (D r rec : Name) : (eqDecl D r rec).Positive := by
  simp [eqDecl, IndDecl.Positive, Term.Mentions, Term.erase]

/-- The parameter context `(A : Sort u) (a : A)` of `Eq` is well formed. -/
theorem eqDecl_params_wf (E : Env) {U : Nat} (hu : Level.WF U (.param 0)) :
    WfCtx E E.rules U [bvar 0, sort (.param 0)] :=
  .ext (.var (.ext (.sort .empty hu)) .zero)

/-- `prop:mltt-id-inductive`: the declaration of `Eq` is admissible in every environment in
which its names are fresh and distinct, so Rule `E-Ind` accepts it. The derivations are the
ones of the chapter's proof, written out. -/
theorem eqDecl_admissible {D r rec : Name} {E : Env}
    (hfresh : ∀ c ∈ (eqDecl D r rec).names, E.find? c = none)
    (hdist : (eqDecl D r rec).NamesDistinct) : (eqDecl D r rec).Admissible E := by
  have hDr : D ≠ r := fun h ↦ by
    subst h; simp [IndDecl.NamesDistinct, eqDecl, IndDecl.names] at hdist
  have hrecr : rec ≠ r := fun h ↦ by
    subst h; simp [IndDecl.NamesDistinct, eqDecl, IndDecl.names] at hdist
  have hD₁ : ((eqDecl D r rec).withFamily E).type? D =
      some (1, (eqDecl D r rec).familyType) := by
    unfold Env.type? IndDecl.withFamily
    rw [Env.find?_append_singleton_new (hfresh D (by simp [IndDecl.names, eqDecl]))
      (by simp [Decl.names, eqDecl])]
    simp [Decl.typeOf?, eqDecl]
  have hu₁ : Level.WF 1 (.param 0) := by decide
  have hls₁ : ∀ l ∈ [Level.param 0], Level.WF 1 l := by decide
  refine ⟨eqDecl_positive D r rec, ?_, ?_, ?_, ?_,
    fun _ ↦ Or.inr (eqDecl_subsingleton D r rec _)⟩
  · -- no recursive argument
    intro c hc
    simp only [eqDecl, List.mem_singleton] at hc
    subst hc
    trivial
  · -- the type of the family, `Π A:Sort u. Π a:A. Π y:A. Sort 0`
    have hs : HasType E E.rules 1 [] (sort (.param 0)) (sort (.succ (.param 0))) :=
      .sort .empty hu₁
    have h₁ : WfCtx E E.rules 1 [sort (.param 0)] := .ext hs
    have hx₁ : HasType E E.rules 1 [sort (.param 0)] (bvar 0) (sort (.param 0)) := .var h₁ .zero
    have h₂ : WfCtx E E.rules 1 [bvar 0, sort (.param 0)] := .ext hx₁
    have hx₂ : HasType E E.rules 1 [bvar 0, sort (.param 0)] (bvar 1) (sort (.param 0)) :=
      .var h₂ (.succ .zero)
    have h₃ : WfCtx E E.rules 1 [bvar 1, bvar 0, sort (.param 0)] := .ext hx₂
    exact ⟨_, .piF hs (.piF hx₁ (.piF hx₂ (.sort h₃ trivial)))⟩
  · -- the constructor: no arguments, the index `a : A`
    intro c hc
    simp only [eqDecl, List.mem_singleton] at hc
    subst hc
    have h₂ := eqDecl_params_wf ((eqDecl D r rec).withFamily E) hu₁
    refine ⟨h₂, ⟨Nat.le_refl 1, fun i hi ↦ ?_⟩, rfl, trivial⟩
    match i, hi with
    | 0, _ => exact .var h₂ .zero
  · -- the universe constraint, vacuous
    intro c hc
    simp only [eqDecl, List.mem_singleton] at hc
    subst hc
    trivial

/-- `prop:mltt-id-inductive`: `Eq` extends every well-formed environment in which its names are
fresh and distinct. -/
theorem eqDecl_wf {D r rec : Name} {E : Env} (hW : E.WF)
    (hfresh : ∀ c ∈ (eqDecl D r rec).names, E.find? c = none)
    (hdist : (eqDecl D r rec).NamesDistinct) : (E ++ [Decl.ind (eqDecl D r rec)]).WF :=
  .ind hW hfresh hdist (eqDecl_admissible hfresh hdist)

end Eigenius
