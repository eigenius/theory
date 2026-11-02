module

public import EigeniusTheory.TypeTheory.SConsistency

/-!
# The environment of `Acc`

Chapter 2, Section 2.6 (`def:mltt-inductive`, `def:mltt-subsingleton`, Rule `ι`) and
Section 2.9.3 (`thm:mltt-declarative-consistency`).

The accessibility predicate `Acc (A : Sort u) (R : A → A → Prop) : A → Prop`, with the
constructor `intro (x : A) (h : Π y:A. R y x → Acc A R y) : Acc A R x`, is a subsingleton: `h` is
a proof, and `x` is the result index at its type `A`, so that its recursor eliminates into every
universe and Rule `ι` reads `x` off the index argument of the recursor
(`IndDecl.forcedIndex`). The environment that declares it is well formed (`accEnv_wf`), with the
declarative derivations of `def:mltt-admissible` written out, and checked by the kernel
(`accEnv_kchecked`), with the derivations in K₁. So, relative to a chain of Grothendieck
universes, no closed term of the declarative system has the type `Π P:Prop. P` in it
(`HasType.consistency_acc`): the consistency theorems cover the large elimination of `Acc`.
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-- The accessibility predicate: `Acc (A : Sort u) (R : A → A → Prop) : A → Prop` with the
constructor `intro (x : A) (h : Π y:A. R y x → Acc A R y) : Acc A R x`, its recursor eliminating
into every universe. -/
def accDecl : IndDecl where
  name := "Acc"
  recName := "Acc.rec"
  nlevels := 1
  params := [pi (bvar 0) (pi (bvar 1) (sort .zero)), sort (.param 0)]
  indices := [bvar 1]
  level := .zero
  largeElim := true
  ctors := [{ name := "Acc.intro"
              args := [.recur [app (app (bvar 2) (bvar 0)) (bvar 1), bvar 2] [bvar 1],
                .plain (bvar 1)]
              indices := [bvar 1] }]

/-- The environment that declares `Acc`. -/
def accEnv : Env := [.ind accDecl]

namespace AccDecl

/-- The type of the relation, `A → A → Prop`, over `A`. -/
def relT : Term := pi (bvar 0) (pi (bvar 1) (sort .zero))

/-- `R y x`, over `y`, `x`, `R`, and `A`. -/
def ryx : Term := app (app (bvar 2) (bvar 0)) (bvar 1)

/-- `Acc A R y`, over `hy`, `y`, `x`, `R`, and `A`. -/
def accy : Term := app (app (app (const "Acc" [.param 0]) (bvar 4)) (bvar 3)) (bvar 1)

/-- The type of the recursive argument, `Π y:A. R y x → Acc A R y`, over `x`, `R`, and `A`. -/
def hT : Term := pi (bvar 2) (pi ryx accy)

theorem familyType_eq :
    accDecl.familyType = pi (sort (.param 0)) (pi relT (pi (bvar 1) (sort .zero))) := rfl

theorem argTypes_eq : accDecl.argTypes (accDecl.ctors[0]'(by simp [accDecl])).args =
    [hT, bvar 1] := rfl

theorem hu : Level.WF 1 (.param 0) := by decide

/-! ### The declarative derivations -/

section Declarative

variable (E : Env)

theorem wfA : WfCtx E E.rules 1 [sort (.param 0)] := .ext (.sort .empty hu)

theorem relT_typed : HasType E E.rules 1 [sort (.param 0)] relT
    (sort (.imax (.param 0) (.imax (.param 0) (.succ .zero)))) := by
  have h0 : HasType E E.rules 1 [sort (.param 0)] (bvar 0) (sort (.param 0)) := .var (wfA E) .zero
  have w1 : WfCtx E E.rules 1 [bvar 0, sort (.param 0)] := .ext h0
  have h1 : HasType E E.rules 1 [bvar 0, sort (.param 0)] (bvar 1) (sort (.param 0)) :=
    .var w1 (.succ .zero)
  have w2 : WfCtx E E.rules 1 [bvar 1, bvar 0, sort (.param 0)] := .ext h1
  exact .piF h0 (.piF h1 (.sort w2 trivial))

theorem wfR : WfCtx E E.rules 1 [relT, sort (.param 0)] := .ext (relT_typed E)

theorem xT_typed : HasType E E.rules 1 [relT, sort (.param 0)] (bvar 1) (sort (.param 0)) :=
  .var (wfR E) (.succ .zero)

theorem wfx : WfCtx E E.rules 1 [bvar 1, relT, sort (.param 0)] := .ext (xT_typed E)

/-- The type of the family is a type, in every environment. -/
theorem family_typed : ∃ ℓ, HasType E E.rules 1 [] accDecl.familyType (sort ℓ) :=
  ⟨_, .piF (.sort .empty hu) (.piF (relT_typed E) (.piF (xT_typed E) (.sort (wfx E) trivial)))⟩

theorem yT_typed : HasType E E.rules 1 [bvar 1, relT, sort (.param 0)] (bvar 2) (sort (.param 0)) :=
  .var (wfx E) (.succ (.succ .zero))

theorem wfy : WfCtx E E.rules 1 [bvar 2, bvar 1, relT, sort (.param 0)] := .ext (yT_typed E)

theorem ryx_typed : HasType E E.rules 1 [bvar 2, bvar 1, relT, sort (.param 0)] ryx
    (sort .zero) := by
  have hR : HasType E E.rules 1 [bvar 2, bvar 1, relT, sort (.param 0)] (bvar 2)
      (pi (bvar 3) (pi (bvar 4) (sort .zero))) := .var (wfy E) (.succ (.succ .zero))
  have hy : HasType E E.rules 1 [bvar 2, bvar 1, relT, sort (.param 0)] (bvar 0) (bvar 3) :=
    .var (wfy E) .zero
  have hx : HasType E E.rules 1 [bvar 2, bvar 1, relT, sort (.param 0)] (bvar 1) (bvar 3) :=
    .var (wfy E) (.succ .zero)
  exact .piE (.piE hR hy) hx

theorem wfh : WfCtx E E.rules 1 [ryx, bvar 2, bvar 1, relT, sort (.param 0)] :=
  .ext (ryx_typed E)

variable {E}

theorem accy_typed (hD : E.type? "Acc" = some (1, accDecl.familyType)) :
    HasType E E.rules 1 [ryx, bvar 2, bvar 1, relT, sort (.param 0)] accy (sort .zero) := by
  have hc : HasType E E.rules 1 [ryx, bvar 2, bvar 1, relT, sort (.param 0)]
      (const "Acc" [.param 0]) (pi (sort (.param 0)) (pi relT (pi (bvar 1) (sort .zero)))) :=
    .const (wfh E) hD rfl (by simp [hu])
  have hA : HasType E E.rules 1 [ryx, bvar 2, bvar 1, relT, sort (.param 0)] (bvar 4)
      (sort (.param 0)) := .var (wfh E) (.succ (.succ (.succ (.succ .zero))))
  have hR : HasType E E.rules 1 [ryx, bvar 2, bvar 1, relT, sort (.param 0)] (bvar 3)
      (pi (bvar 4) (pi (bvar 5) (sort .zero))) := .var (wfh E) (.succ (.succ (.succ .zero)))
  have hy : HasType E E.rules 1 [ryx, bvar 2, bvar 1, relT, sort (.param 0)] (bvar 1) (bvar 4) :=
    .var (wfh E) (.succ .zero)
  exact .piE (.piE (.piE hc hA) hR) hy

theorem hT_typed (hD : E.type? "Acc" = some (1, accDecl.familyType)) :
    HasType E E.rules 1 [bvar 1, relT, sort (.param 0)] hT
      (sort (.imax (.param 0) (.imax .zero .zero))) :=
  .piF (yT_typed E) (.piF (ryx_typed E) (accy_typed hD))

theorem imax_zero_equiv : Level.imax (.param 0) (.imax .zero .zero) ≈ Level.zero :=
  Level.equiv_def.mpr fun ρ ↦ by simp [Level.eval, Level.natImax]

/-- The recursive argument is a proof. -/
theorem hT_prop (hD : E.type? "Acc" = some (1, accDecl.familyType)) :
    HasType E E.rules 1 [bvar 1, relT, sort (.param 0)] hT (sort .zero) :=
  .conv (hT_typed hD) (RuleSet.DefEq.sort imax_zero_equiv) (.sort (wfx E) trivial)

end Declarative

theorem withFamily_type? :
    (accDecl.withFamily []).type? "Acc" = some (1, accDecl.familyType) := rfl

/-! ### The kernel's derivations, in K₁ -/

section Kernel

variable {E : Env}

/-- A term checks against a type it infers, that type being a type. -/
theorem chk_self {Γ : Ctx} {a B : Term} {ℓ : Level} (hB : Inf E E.rules 1 true Γ B (sort ℓ))
    (hℓ : ℓ.WF 1) (ha : Inf E E.rules 1 true Γ a B) : Chk E E.rules 1 true Γ a B :=
  .chkSub hB (RuleSet.DefEq.refl _) hℓ ha (.subConv (RuleSet.DefEq.refl _))

theorem kinf_relT (Γ : Ctx) : Inf E E.rules 1 true (sort (.param 0) :: Γ) relT
    (sort (.imax (.param 0) (.imax (.param 0) (.succ .zero)))) :=
  .piF (.var .zero) (RuleSet.DefEq.refl _) hu
    (.piF (.var (.succ .zero)) (RuleSet.DefEq.refl _) hu (.sort trivial) (RuleSet.DefEq.refl _)
      trivial) (RuleSet.DefEq.refl _) (by decide)

/-- The type of the family infers a universe, in every context. -/
theorem kinf_family (Γ : Ctx) : Inf E E.rules 1 true Γ accDecl.familyType
    (sort (.imax (.succ (.param 0)) (.imax (.imax (.param 0) (.imax (.param 0) (.succ .zero)))
      (.imax (.param 0) (.succ .zero))))) :=
  .piF (.sort hu) (RuleSet.DefEq.refl _) (by decide) (.piF (kinf_relT Γ) (RuleSet.DefEq.refl _)
    (by decide) (.piF (.var (.succ .zero)) (RuleSet.DefEq.refl _) hu (.sort trivial)
      (RuleSet.DefEq.refl _) trivial) (RuleSet.DefEq.refl _) (by decide))
    (RuleSet.DefEq.refl _) (by decide)

theorem kinf_ryx :
    Inf E E.rules 1 true [bvar 2, bvar 1, relT, sort (.param 0)] ryx (sort .zero) := by
  have hA3 : Inf E E.rules 1 true [bvar 2, bvar 1, relT, sort (.param 0)] (bvar 3)
      (sort (.param 0)) := .var (.succ (.succ (.succ .zero)))
  have hpiR : Inf E E.rules 1 true [bvar 2, bvar 1, relT, sort (.param 0)]
      (pi (bvar 3) (pi (bvar 4) (sort .zero)))
      (sort (.imax (.param 0) (.imax (.param 0) (.succ .zero)))) :=
    .piF hA3 (RuleSet.DefEq.refl _) hu
      (.piF (.var (.succ (.succ (.succ (.succ .zero))))) (RuleSet.DefEq.refl _) hu (.sort trivial)
        (RuleSet.DefEq.refl _) trivial) (RuleSet.DefEq.refl _) (by decide)
  have hpi1 : Inf E E.rules 1 true [bvar 2, bvar 1, relT, sort (.param 0)]
      (pi (bvar 3) (sort .zero)) (sort (.imax (.param 0) (.succ .zero))) :=
    .piF hA3 (RuleSet.DefEq.refl _) hu (.sort trivial) (RuleSet.DefEq.refl _) trivial
  have hRy : Inf E E.rules 1 true [bvar 2, bvar 1, relT, sort (.param 0)] (app (bvar 2) (bvar 0))
      (pi (bvar 3) (sort .zero)) :=
    .infApp (.var (.succ (.succ .zero))) (RuleSet.DefEq.refl _) hpiR
      (chk_self hA3 hu (.var .zero))
  exact .infApp hRy (RuleSet.DefEq.refl _) hpi1 (chk_self hA3 hu (.var (.succ .zero)))

theorem kinf_accy (hD : E.type? "Acc" = some (1, accDecl.familyType)) :
    Inf E E.rules 1 true [ryx, bvar 2, bvar 1, relT, sort (.param 0)] accy (sort .zero) := by
  have hA4 : Inf E E.rules 1 true [ryx, bvar 2, bvar 1, relT, sort (.param 0)] (bvar 4)
      (sort (.param 0)) := .var (.succ (.succ (.succ (.succ .zero))))
  have hc : Inf E E.rules 1 true [ryx, bvar 2, bvar 1, relT, sort (.param 0)]
      (const "Acc" [.param 0]) accDecl.familyType := .const hD rfl (by simp [hu])
  have hpiR : Inf E E.rules 1 true [ryx, bvar 2, bvar 1, relT, sort (.param 0)]
      (pi (bvar 4) (pi (bvar 5) (sort .zero)))
      (sort (.imax (.param 0) (.imax (.param 0) (.succ .zero)))) :=
    .piF hA4 (RuleSet.DefEq.refl _) hu
      (.piF (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (RuleSet.DefEq.refl _) hu
        (.sort trivial) (RuleSet.DefEq.refl _) trivial) (RuleSet.DefEq.refl _) (by decide)
  have hpi1 : Inf E E.rules 1 true [ryx, bvar 2, bvar 1, relT, sort (.param 0)]
      (pi (pi (bvar 4) (pi (bvar 5) (sort .zero))) (pi (bvar 5) (sort .zero)))
      (sort (.imax (.imax (.param 0) (.imax (.param 0) (.succ .zero)))
        (.imax (.param 0) (.succ .zero)))) :=
    .piF hpiR (RuleSet.DefEq.refl _) (by decide)
      (.piF (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (RuleSet.DefEq.refl _) hu
        (.sort trivial) (RuleSet.DefEq.refl _) trivial) (RuleSet.DefEq.refl _) (by decide)
  have hpi2 : Inf E E.rules 1 true [ryx, bvar 2, bvar 1, relT, sort (.param 0)]
      (pi (bvar 4) (sort .zero)) (sort (.imax (.param 0) (.succ .zero))) :=
    .piF hA4 (RuleSet.DefEq.refl _) hu (.sort trivial) (RuleSet.DefEq.refl _) trivial
  have h1 := Bidir.infApp hc (RuleSet.DefEq.refl _) (kinf_family _)
    (chk_self (.sort hu) (by decide) hA4)
  have h2 := Bidir.infApp (A := pi (bvar 4) (pi (bvar 5) (sort .zero)))
    (B := pi (bvar 5) (sort .zero)) h1 (RuleSet.DefEq.of_erase_eq rfl) hpi1
    (chk_self hpiR (by decide) (.var (.succ (.succ (.succ .zero)))))
  exact Bidir.infApp h2 (RuleSet.DefEq.refl _) hpi2 (chk_self hA4 hu (.var (.succ .zero)))

theorem kinf_hT (hD : E.type? "Acc" = some (1, accDecl.familyType)) :
    Inf E E.rules 1 true [bvar 1, relT, sort (.param 0)] hT
      (sort (.imax (.param 0) (.imax .zero .zero))) :=
  .piF (.var (.succ (.succ .zero))) (RuleSet.DefEq.refl _) hu
    (.piF kinf_ryx (RuleSet.DefEq.refl _) trivial (kinf_accy hD) (RuleSet.DefEq.refl _) trivial)
    (RuleSet.DefEq.refl _) (by decide)

end Kernel

end AccDecl

open AccDecl in
/-- `Acc` is admissible in the empty environment, a subsingleton whose data argument `x` is its
result index at its type, so that its recursor eliminates into every universe. -/
theorem accDecl_admissible : accDecl.Admissible [] := by
  have hD := withFamily_type?
  refine ⟨?_, ?_, family_typed [], ?_, ?_, fun _ ↦ Or.inr ⟨Setoid.refl _, by simp [accDecl],
    fun c hc ↦ ?_⟩⟩
  · simp [IndDecl.Positive, accDecl, CtorArg.Positive, Term.Mentions, Term.erase]
  · simp [IndDecl.Nondep, accDecl, IndDecl.argsNondep, CtorArg.IsRecur]
  · intro c hc
    simp only [accDecl, List.mem_singleton] at hc
    subst hc
    have hc : WfCtx (accDecl.withFamily []) (accDecl.withFamily []).rules 1
        [hT, bvar 1, relT, sort (.param 0)] := .ext (hT_typed hD)
    refine ⟨hc, ⟨by simp [accDecl], fun i hi ↦ ?_⟩, rfl,
      ⟨⟨⟨by simp [accDecl], fun i hi ↦ ?_⟩, rfl⟩, trivial⟩⟩
    · match i, hi with
      | 0, _ => exact .var hc (.succ .zero)
    · match i, hi with
      | 0, _ => exact .var (wfh _) (.succ .zero)
  · intro c hc
    simp only [accDecl, List.mem_singleton] at hc
    subst hc
    exact ⟨⟨_, hT_typed hD, Or.inr (Setoid.refl _)⟩, ⟨_, xT_typed _, Or.inr (Setoid.refl _)⟩,
      trivial⟩
  · simp only [accDecl, List.mem_singleton] at hc
    subst hc
    exact ⟨Or.inl (hT_prop hD), Or.inr ⟨0, by decide, rfl, rfl⟩, trivial⟩

/-- The environment of `Acc` is well formed. -/
theorem accEnv_wf : accEnv.WF :=
  Env.WF.ind (E := []) .empty (fun c _ ↦ by simp [Env.find?])
    (by simp [IndDecl.NamesDistinct, IndDecl.names, accDecl]) accDecl_admissible

open AccDecl in
/-- The kernel checks `Acc`: in K₁, the type of the family is a type, the constructor is typed
over the family, the universe constraint holds, and the declaration is a subsingleton whose data
argument Rule `ι` reads off the index (`IndDecl.forcedIndex`). -/
theorem accDecl_kchecked : accDecl.KChecked [] := by
  have hD := withFamily_type?
  have hx : KType (accDecl.withFamily []) (accDecl.withFamily []).rules 1 true
      [relT, sort (.param 0)] (bvar 1) :=
    ⟨_, _, .var (.succ .zero), RuleSet.DefEq.refl _, hu⟩
  have hctx : KWfCtx (accDecl.withFamily []) (accDecl.withFamily []).rules 1 true
      [hT, bvar 1, relT, sort (.param 0)] :=
    .cons (.cons (.cons (.cons .nil ⟨_, _, .sort hu, RuleSet.DefEq.refl _, by decide⟩)
      ⟨_, _, kinf_relT [], RuleSet.DefEq.refl _, by decide⟩) hx)
      ⟨_, _, kinf_hT hD, RuleSet.DefEq.refl _, by decide⟩
  refine ⟨⟨_, _, kinf_family [], RuleSet.DefEq.refl _, by decide⟩, ?_, ?_,
    fun _ ↦ Or.inr ⟨by simp [accDecl], fun c hc p hp ↦ ?_⟩⟩
  · intro c hc
    simp only [accDecl, List.mem_singleton] at hc
    subst hc
    refine ⟨hctx, ⟨by simp [accDecl], fun i hi ↦ ?_⟩, rfl,
      ⟨⟨⟨by simp [accDecl], fun i hi ↦ ?_⟩, rfl⟩, trivial⟩⟩
    · match i, hi with
      | 0, _ => exact ⟨bvar 3, rfl, chk_self (.var (.succ (.succ (.succ .zero)))) hu
          (.var (.succ .zero))⟩
    · match i, hi with
      | 0, _ => exact ⟨bvar 4, rfl, chk_self (.var (.succ (.succ (.succ (.succ .zero))))) hu
          (.var (.succ .zero))⟩
  · intro c hc
    simp only [accDecl, List.mem_singleton] at hc
    subst hc
    exact ⟨⟨_, _, kinf_hT hD, RuleSet.DefEq.refl _, Or.inr (Setoid.refl _)⟩,
      ⟨_, _, .var (.succ .zero), RuleSet.DefEq.refl _, Or.inr (Setoid.refl _)⟩, trivial⟩
  · simp only [accDecl, List.mem_singleton] at hc
    subst hc
    match p, hp with
    | 0, _ => exact Or.inl ⟨_, _, kinf_hT hD, RuleSet.DefEq.refl _, imax_zero_equiv⟩
    | 1, _ => exact Or.inr (by decide)

/-- The environment of `Acc` is checked by the kernel. -/
theorem accEnv_kchecked : accEnv.KChecked := .ind (E := []) .empty accDecl_kchecked

/-- Theorem `thm:mltt-declarative-consistency` for the environment of `Acc`, whose recursor
eliminates into every universe, relative to a chain of Grothendieck universes: no closed term of
the declarative system has the type `Π P:Prop. P`. -/
theorem HasType.consistency_acc
    (hV : ∃ V : Nat → ZFSet.{u}, (∀ n, IsGrothendieck (V n)) ∧ ∀ n, V n ∈ V (n + 1))
    (U : Nat) (a : Term) : ¬ HasType accEnv accEnv.rules U [] a (.pi (.sort .zero) (.bvar 0)) :=
  HasType.consistency_of_checked hV accEnv_wf accEnv_kchecked
    (fun c n A h ↦ by simp [accEnv] at h) U a

end Eigenius
