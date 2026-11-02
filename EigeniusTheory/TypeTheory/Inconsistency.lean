module

public import EigeniusTheory.TypeTheory.Validity
public import EigeniusTheory.TypeTheory.Irrel
public import EigeniusTheory.TypeTheory.FalseDecl

/-!
# Strict positivity and the elimination restriction are necessary

Chapter 2, Sections 2.6 and 2.8 (`prop:mltt-negative`, `prop:mltt-pi-large-elim`).

Two environments that the well-formedness judgment rejects, in which `False`, the proposition
without constructors, is inhabited by a closed term: a family `Bad : Set` with the constructor
`mk : (Bad → False) → Bad`, whose argument is taken as non-recursive, and the proposition
`Two : Prop` with two constructors and a recursor eliminating into every universe, beside the
axiom of proof irrelevance. The
derivations are the chapter's, written out over concrete environments; the typing rules are
relative to any environment, so no well-formedness is assumed. In the first environment the
inhabitant `g (mk g)` reduces to itself in two steps.
-/

@[expose] public section

namespace Eigenius

open Term

/-! ### Strict positivity -/

/-- `Bad : Set` with `mk : (Bad → False) → Bad`, the argument taken as non-recursive
(`prop:mltt-negative`). -/
def badDecl : IndDecl where
  name := "Bad"
  recName := "recBad"
  nlevels := 0
  params := []
  indices := []
  level := .succ .zero
  largeElim := true
  ctors := [⟨"mk", [.plain (pi (const "Bad" []) (const "False" []))], []⟩]

/-- The environment of `prop:mltt-negative`. -/
def badEnv : Env := [.ind badDecl, .ind falseDecl]

/-- The motive `λ x:Bad. False`. -/
def badMotive : Term := lam (const "Bad" []) (const "False" [])

/-- The minor premise `λ h:Bad → False. h (mk h)`. -/
def badMinor : Term :=
  lam (pi (const "Bad" []) (const "False" [])) (app (bvar 0) (app (const "mk" []) (bvar 0)))

/-- `g := rec_Bad (λ x. False) (λ h. h (mk h))`, of type `Bad → False`. -/
def badG : Term := app (app (const "recBad" [.zero]) badMotive) badMinor

/-- `prop:mltt-negative`: `g (mk g)` is a closed term of type `False`. -/
theorem badEnv_false :
    HasType badEnv badEnv.rules 0 [] (app badG (app (const "mk" []) badG)) (const "False" []) := by
  have tBad : badEnv.type? "Bad" = some (0, sort (.succ .zero)) := rfl
  have tFalse : badEnv.type? "False" = some (0, sort .zero) := rfl
  have tmk : badEnv.type? "mk" =
      some (0, pi (pi (const "Bad" []) (const "False" [])) (const "Bad" [])) := rfl
  have trec : badEnv.type? "recBad" = some (1, badDecl.recType) := rfl
  have hBad : ∀ {Γ}, WfCtx badEnv badEnv.rules 0 Γ →
      HasType badEnv badEnv.rules 0 Γ (const "Bad" []) (sort (.succ .zero)) :=
    fun hΓ ↦ .const hΓ tBad rfl (by simp)
  have hFalse : ∀ {Γ}, WfCtx badEnv badEnv.rules 0 Γ →
      HasType badEnv badEnv.rules 0 Γ (const "False" []) (sort .zero) :=
    fun hΓ ↦ .const hΓ tFalse rfl (by simp)
  have hmk : ∀ {Γ}, WfCtx badEnv badEnv.rules 0 Γ →
      HasType badEnv badEnv.rules 0 Γ (const "mk" [])
        (pi (pi (const "Bad" []) (const "False" [])) (const "Bad" [])) :=
    fun hΓ ↦ .const hΓ tmk rfl (by simp)
  have hrec : ∀ {Γ}, WfCtx badEnv badEnv.rules 0 Γ →
      HasType badEnv badEnv.rules 0 Γ (const "recBad" [.zero]) (badDecl.recType.instL [.zero]) :=
    fun hΓ ↦ .const hΓ trec rfl (by decide)
  have hBF : ∀ {Γ}, WfCtx badEnv badEnv.rules 0 Γ →
      HasType badEnv badEnv.rules 0 Γ (pi (const "Bad" []) (const "False" []))
        (sort (.imax (.succ .zero) .zero)) :=
    fun hΓ ↦ .piF (hBad hΓ) (hFalse (.ext (hBad hΓ)))
  have hM : ∀ {Γ}, WfCtx badEnv badEnv.rules 0 Γ →
      HasType badEnv badEnv.rules 0 Γ badMotive (pi (const "Bad" []) (sort .zero)) :=
    fun hΓ ↦ .piI (hFalse (.ext (hBad hΓ)))
  -- the minor premise
  have hΓ₁ : WfCtx badEnv badEnv.rules 0 [pi (const "Bad" []) (const "False" [])] :=
    .ext (hBF .empty)
  have hh : HasType badEnv badEnv.rules 0 [pi (const "Bad" []) (const "False" [])] (bvar 0)
      (pi (const "Bad" []) (const "False" [])) :=
    .var hΓ₁ .zero
  have hmkh : HasType badEnv badEnv.rules 0 [pi (const "Bad" []) (const "False" [])]
      (app (const "mk" []) (bvar 0)) (const "Bad" []) :=
    .piE (hmk hΓ₁) hh
  have hbody : HasType badEnv badEnv.rules 0 [pi (const "Bad" []) (const "False" [])]
      (app (bvar 0) (app (const "mk" []) (bvar 0))) (const "False" []) :=
    .piE hh hmkh
  have hmT : HasType badEnv badEnv.rules 0 [pi (const "Bad" []) (const "False" [])]
      (app badMotive (app (const "mk" []) (bvar 0))) (sort .zero) :=
    .piE (hM hΓ₁) hmkh
  have hm : HasType badEnv badEnv.rules 0 [] badMinor
      (pi (pi (const "Bad" []) (const "False" []))
        (app badMotive (app (const "mk" []) (bvar 0)))) :=
    .piI (.conv hbody (RuleSet.DefEq.of_red
      (.beta (const "Bad" []) (const "False" []) (app (const "mk" []) (bvar 0)))).symm hmT)
  -- `g`
  have hg : HasType badEnv badEnv.rules 0 [] badG (pi (const "Bad" []) (app badMotive (bvar 0))) :=
    .piE (.piE (hrec .empty) (hM .empty)) hm
  have hg' : HasType badEnv badEnv.rules 0 [] badG (pi (const "Bad" []) (const "False" [])) :=
    .conv hg (RuleSet.DefEq.of_red (.pi₂ (.beta _ _ _))) (hBF .empty)
  have hmkg : HasType badEnv badEnv.rules 0 [] (app (const "mk" []) badG) (const "Bad" []) :=
    .piE (hmk .empty) hg'
  exact .conv (.piE hg hmkg) (RuleSet.DefEq.of_red (.beta _ _ _)) (hFalse .empty)

/-- `prop:mltt-negative`: `g (mk g)` reduces to itself in two steps, by `ι` and `β`. -/
theorem badEnv_cycle :
    badEnv.rules.Red (app badG (app (const "mk" []) badG)) (app badMinor badG) ∧
    badEnv.rules.Red (app badMinor badG) (app badG (app (const "mk" []) badG)) := by
  refine ⟨.rule (Or.inr ⟨badDecl, ⟨rfl, rfl, ?_⟩, ?_, by unfold IndDecl.NamesDistinct; decide,
    ⟨[.zero], 0, Nat.zero_lt_one, [], badMotive, [badMinor], [], [], [], [badG],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩), .beta _ _ _⟩
  · intro c hc
    simp only [badDecl, List.mem_singleton] at hc
    subst hc
    rfl
  · simp [IndDecl.Closed, badDecl, IndDecl.argsClosed, CtorArg.ClosedAt, Term.ClosedN,
      Term.TeleClosed]

/-! ### Large elimination from `Prop` -/

/-- `Two : Prop` with the constructors `l` and `r` and a recursor eliminating into every
universe (`prop:mltt-pi-large-elim`). -/
def twoDecl : IndDecl where
  name := "Two"
  recName := "recTwo"
  nlevels := 0
  params := []
  indices := []
  level := .zero
  largeElim := true
  ctors := [{ name := "l", args := [], indices := [] }, { name := "r", args := [], indices := [] }]

/-- `Bool : Set` with the constructors `tt` and `ff`. -/
def boolDecl : IndDecl where
  name := "Bool"
  recName := "recBool"
  nlevels := 0
  params := []
  indices := []
  level := .succ .zero
  largeElim := true
  ctors := [{ name := "tt", args := [], indices := [] },
    { name := "ff", args := [], indices := [] }]

/-- The unit proposition `True` with the proof `star`. -/
def trueDecl : IndDecl where
  name := "True"
  recName := "recTrue"
  nlevels := 0
  params := []
  indices := []
  level := .zero
  largeElim := false
  ctors := [{ name := "star", args := [], indices := [] }]

/-- The environment of `prop:mltt-pi-large-elim`, with the axiom of proof irrelevance. -/
def largeElimEnv : Env := [.ind twoDecl, .ind boolDecl, .ind trueDecl, .ind falseDecl, irrelDecl]

/-- The motive `λ _:Bool. Prop`. -/
def boolMotive : Term := lam (const "Bool" []) (sort .zero)

/-- `U := rec_Bool (λ _. Prop) True False`, of type `Bool → Prop`. -/
def uTerm : Term :=
  app (app (app (const "recBool" [.succ .zero]) boolMotive) (const "True" [])) (const "False" [])

/-- The motive `λ _:Two. Bool`. -/
def twoMotive : Term := lam (const "Two" []) (const "Bool" [])

/-- `f := rec_Two (λ _. Bool) tt ff`, of type `Two → Bool`. -/
def fTerm : Term :=
  app (app (app (const "recTwo" [.succ .zero]) twoMotive) (const "tt" [])) (const "ff" [])

/-- The motive `λ y:Two. λ _:Id Two l y. Id Bool (f l) (f y)`. -/
def motive₁ : Term :=
  lam (const "Two" []) (lam (ident (const "Two" []) (const "l" []) (bvar 0))
    (ident (const "Bool" []) (app fTerm (const "l" [])) (app fTerm (bvar 1))))

/-- `J l M₁ (refl (f l)) r (irrel Two l r)`, of type `Id Bool tt ff`. -/
def transport₁ : Term :=
  jelim (const "l" []) motive₁ (refl (app fTerm (const "l" []))) (const "r" [])
    (irrelTm (const "Two" []) (const "l" []) (const "r" []))

/-- The motive `λ y:Bool. λ _:Id Bool tt y. U y`. -/
def motive₂ : Term :=
  lam (const "Bool" []) (lam (ident (const "Bool" []) (const "tt" []) (bvar 0))
    (app uTerm (bvar 1)))

/-- `J tt M₂ star ff transport₁`, of type `False`. -/
def falseTerm : Term :=
  jelim (const "tt" []) motive₂ (const "star" []) (const "ff" []) transport₁

/-- `prop:mltt-pi-large-elim`: `False` has a closed inhabitant. -/
theorem largeElimEnv_false :
    HasType largeElimEnv largeElimEnv.rules 0 [] falseTerm (const "False" []) := by
  have tTwo : largeElimEnv.type? "Two" = some (0, sort .zero) := rfl
  have tl : largeElimEnv.type? "l" = some (0, const "Two" []) := rfl
  have tr : largeElimEnv.type? "r" = some (0, const "Two" []) := rfl
  have tBool : largeElimEnv.type? "Bool" = some (0, sort (.succ .zero)) := rfl
  have ttt : largeElimEnv.type? "tt" = some (0, const "Bool" []) := rfl
  have tff : largeElimEnv.type? "ff" = some (0, const "Bool" []) := rfl
  have tTrue : largeElimEnv.type? "True" = some (0, sort .zero) := rfl
  have tstar : largeElimEnv.type? "star" = some (0, const "True" []) := rfl
  have tFalse : largeElimEnv.type? "False" = some (0, sort .zero) := rfl
  have trecBool : largeElimEnv.type? "recBool" = some (1, boolDecl.recType) := rfl
  have trecTwo : largeElimEnv.type? "recTwo" = some (1, twoDecl.recType) := rfl
  have tirrel : largeElimEnv.type? irrelName = some (0, irrelType) := rfl
  have hTwo : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "Two" []) (sort .zero) :=
    fun hΓ ↦ .const hΓ tTwo rfl (by simp)
  have hl : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "l" []) (const "Two" []) :=
    fun hΓ ↦ .const hΓ tl rfl (by simp)
  have hr : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "r" []) (const "Two" []) :=
    fun hΓ ↦ .const hΓ tr rfl (by simp)
  have hBool : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "Bool" []) (sort (.succ .zero)) :=
    fun hΓ ↦ .const hΓ tBool rfl (by simp)
  have htt : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "tt" []) (const "Bool" []) :=
    fun hΓ ↦ .const hΓ ttt rfl (by simp)
  have hff : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "ff" []) (const "Bool" []) :=
    fun hΓ ↦ .const hΓ tff rfl (by simp)
  have hTrue : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "True" []) (sort .zero) :=
    fun hΓ ↦ .const hΓ tTrue rfl (by simp)
  have hstar : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "star" []) (const "True" []) :=
    fun hΓ ↦ .const hΓ tstar rfl (by simp)
  have hFalse : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "False" []) (sort .zero) :=
    fun hΓ ↦ .const hΓ tFalse rfl (by simp)
  have hrecBool : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "recBool" [.succ .zero])
        (boolDecl.recType.instL [.succ .zero]) :=
    fun hΓ ↦ .const hΓ trecBool rfl (by decide)
  have hrecTwo : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "recTwo" [.succ .zero])
        (twoDecl.recType.instL [.succ .zero]) :=
    fun hΓ ↦ .const hΓ trecTwo rfl (by decide)
  -- the `ι`-steps
  have hInTwo : largeElimEnv.InForce twoDecl := by
    refine ⟨rfl, rfl, fun c hc ↦ ?_⟩
    simp only [twoDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl
  have hInBool : largeElimEnv.InForce boolDecl := by
    refine ⟨rfl, rfl, fun c hc ↦ ?_⟩
    simp only [boolDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl
  have hClTwo : twoDecl.Closed := by
    simp [IndDecl.Closed, twoDecl, IndDecl.argsClosed, Term.TeleClosed]
  have hClBool : boolDecl.Closed := by
    simp [IndDecl.Closed, boolDecl, IndDecl.argsClosed, Term.TeleClosed]
  have hιl : largeElimEnv.rules.Red (app fTerm (const "l" [])) (const "tt" []) :=
    .rule (Or.inr ⟨twoDecl, hInTwo, hClTwo, by unfold IndDecl.NamesDistinct; decide,
      ⟨[.succ .zero], 0, by decide, [], twoMotive, [const "tt" [], const "ff" []], [], [], [], [],
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
  have hιr : largeElimEnv.rules.Red (app fTerm (const "r" [])) (const "ff" []) :=
    .rule (Or.inr ⟨twoDecl, hInTwo, hClTwo, by unfold IndDecl.NamesDistinct; decide,
      ⟨[.succ .zero], 1, by decide, [], twoMotive, [const "tt" [], const "ff" []], [], [], [], [],
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
  have hιtt : largeElimEnv.rules.Red (app uTerm (const "tt" [])) (const "True" []) :=
    .rule (Or.inr ⟨boolDecl, hInBool, hClBool, by unfold IndDecl.NamesDistinct; decide,
      ⟨[.succ .zero], 0, by decide, [], boolMotive, [const "True" [], const "False" []], [], [],
        [], [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
  have hιff : largeElimEnv.rules.Red (app uTerm (const "ff" [])) (const "False" []) :=
    .rule (Or.inr ⟨boolDecl, hInBool, hClBool, by unfold IndDecl.NamesDistinct; decide,
      ⟨[.succ .zero], 1, by decide, [], boolMotive, [const "True" [], const "False" []], [], [],
        [], [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
  -- `U : Bool → Prop`
  have hMB : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ boolMotive
        (pi (const "Bool" []) (sort (.succ .zero))) :=
    fun hΓ ↦ .piI (.sort (.ext (hBool hΓ)) trivial)
  have hTrue' : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "True" [])
        (app boolMotive (const "tt" [])) :=
    fun hΓ ↦ .conv (hTrue hΓ)
      (RuleSet.DefEq.of_red (.beta (const "Bool" []) (sort .zero) (const "tt" []))).symm
      (.piE (hMB hΓ) (htt hΓ))
  have hFalse' : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "False" [])
        (app boolMotive (const "ff" [])) :=
    fun hΓ ↦ .conv (hFalse hΓ)
      (RuleSet.DefEq.of_red (.beta (const "Bool" []) (sort .zero) (const "ff" []))).symm
      (.piE (hMB hΓ) (hff hΓ))
  have hU : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ uTerm
        (pi (const "Bool" []) (app boolMotive (bvar 0))) :=
    fun hΓ ↦ .piE (.piE (.piE (hrecBool hΓ) (hMB hΓ)) (hTrue' hΓ)) (hFalse' hΓ)
  -- `f : Two → Bool`
  have hMT : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ twoMotive
        (pi (const "Two" []) (sort (.succ .zero))) :=
    fun hΓ ↦ .piI (hBool (.ext (hTwo hΓ)))
  have htt' : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "tt" []) (app twoMotive (const "l" [])) :=
    fun hΓ ↦ .conv (htt hΓ)
      (RuleSet.DefEq.of_red (.beta (const "Two" []) (const "Bool" []) (const "l" []))).symm
      (.piE (hMT hΓ) (hl hΓ))
  have hff' : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (const "ff" []) (app twoMotive (const "r" [])) :=
    fun hΓ ↦ .conv (hff hΓ)
      (RuleSet.DefEq.of_red (.beta (const "Two" []) (const "Bool" []) (const "r" []))).symm
      (.piE (hMT hΓ) (hr hΓ))
  have hf : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ fTerm
        (pi (const "Two" []) (app twoMotive (bvar 0))) :=
    fun hΓ ↦ .piE (.piE (.piE (hrecTwo hΓ) (hMT hΓ)) (htt' hΓ)) (hff' hΓ)
  have hfl : ∀ {Γ}, WfCtx largeElimEnv largeElimEnv.rules 0 Γ →
      HasType largeElimEnv largeElimEnv.rules 0 Γ (app fTerm (const "l" [])) (const "Bool" []) :=
    fun hΓ ↦ .conv (.piE (hf hΓ) (hl hΓ)) (RuleSet.DefEq.of_red (.beta _ _ _)) (hBool hΓ)
  -- the first motive, over `y : Two` and `_ : Id Two l y`
  have hΓ₁ : WfCtx largeElimEnv largeElimEnv.rules 0 [const "Two" []] := .ext (hTwo .empty)
  have hΓ₂ : WfCtx largeElimEnv largeElimEnv.rules 0
      [ident (const "Two" []) (const "l" []) (bvar 0), const "Two" []] :=
    .ext (.idF (hTwo hΓ₁) (hl hΓ₁) (.var hΓ₁ .zero))
  have hfy : HasType largeElimEnv largeElimEnv.rules 0
      [ident (const "Two" []) (const "l" []) (bvar 0), const "Two" []]
      (app fTerm (bvar 1)) (const "Bool" []) :=
    .conv (.piE (hf hΓ₂) (.var hΓ₂ (.succ .zero))) (RuleSet.DefEq.of_red (.beta _ _ _)) (hBool hΓ₂)
  have hM₁ : HasType largeElimEnv largeElimEnv.rules 0 [] motive₁
      (pi (const "Two" []) (pi (ident (const "Two" []) (const "l" []) (bvar 0)) (sort .zero))) :=
    .piI (.piI (.idF (hBool hΓ₂) (hfl hΓ₂) hfy))
  -- the transport of `refl (f l)` along `irrel Two l r : Id Two l r`
  have hd₁T : HasType largeElimEnv largeElimEnv.rules 0 []
      (app (app motive₁ (const "l" [])) (refl (const "l" []))) (sort .zero) :=
    .piE (.piE hM₁ (hl .empty)) (.idI (hl .empty))
  have hd₁ : HasType largeElimEnv largeElimEnv.rules 0 [] (refl (app fTerm (const "l" [])))
      (app (app motive₁ (const "l" [])) (refl (const "l" []))) :=
    .conv (.idI (hfl .empty))
      (RuleSet.DefEq.of_redStar (.head (.app₁ (.beta _ _ _)) (.single (.beta _ _ _)))).symm hd₁T
  have hp₁ : HasType largeElimEnv largeElimEnv.rules 0 []
      (irrelTm (const "Two" []) (const "l" []) (const "r" []))
      (ident (const "Two" []) (const "l" []) (const "r" [])) :=
    .irrel tirrel (hTwo .empty) (hl .empty) (hr .empty)
  have hJ₁ : HasType largeElimEnv largeElimEnv.rules 0 [] transport₁
      (app (app motive₁ (const "r" [])) (irrelTm (const "Two" []) (const "l" []) (const "r" []))) :=
    .idE hM₁ hd₁ (hr .empty) hp₁
  have hred₁ : largeElimEnv.rules.RedStar
      (app (app motive₁ (const "r" [])) (irrelTm (const "Two" []) (const "l" []) (const "r" [])))
      (ident (const "Bool" []) (const "tt" []) (const "ff" [])) :=
    .head (.app₁ (.beta _ _ _)) (.head (.beta _ _ _) (.head (.ident₂ hιl) (.single (.ident₃ hιr))))
  have hq : HasType largeElimEnv largeElimEnv.rules 0 [] transport₁
      (ident (const "Bool" []) (const "tt" []) (const "ff" [])) :=
    .conv hJ₁ (RuleSet.DefEq.of_redStar hred₁) (.idF (hBool .empty) (htt .empty) (hff .empty))
  -- the second motive, over `y : Bool` and `_ : Id Bool tt y`
  have hΓ₃ : WfCtx largeElimEnv largeElimEnv.rules 0 [const "Bool" []] := .ext (hBool .empty)
  have hΓ₄ : WfCtx largeElimEnv largeElimEnv.rules 0
      [ident (const "Bool" []) (const "tt" []) (bvar 0), const "Bool" []] :=
    .ext (.idF (hBool hΓ₃) (htt hΓ₃) (.var hΓ₃ .zero))
  have hUy : HasType largeElimEnv largeElimEnv.rules 0
      [ident (const "Bool" []) (const "tt" []) (bvar 0), const "Bool" []]
      (app uTerm (bvar 1)) (sort .zero) :=
    .conv (.piE (hU hΓ₄) (.var hΓ₄ (.succ .zero))) (RuleSet.DefEq.of_red (.beta _ _ _))
      (.sort hΓ₄ trivial)
  have hM₂ : HasType largeElimEnv largeElimEnv.rules 0 [] motive₂
      (pi (const "Bool" []) (pi (ident (const "Bool" []) (const "tt" []) (bvar 0)) (sort .zero))) :=
    .piI (.piI hUy)
  -- the transport of `star : U tt` along `transport₁ : Id Bool tt ff`
  have hd₂T : HasType largeElimEnv largeElimEnv.rules 0 []
      (app (app motive₂ (const "tt" [])) (refl (const "tt" []))) (sort .zero) :=
    .piE (.piE hM₂ (htt .empty)) (.idI (htt .empty))
  have hd₂ : HasType largeElimEnv largeElimEnv.rules 0 [] (const "star" [])
      (app (app motive₂ (const "tt" [])) (refl (const "tt" []))) :=
    .conv (hstar .empty)
      (RuleSet.DefEq.of_redStar
        (.head (.app₁ (.beta _ _ _)) (.head (.beta _ _ _) (.single hιtt)))).symm
      hd₂T
  have hJ₂ : HasType largeElimEnv largeElimEnv.rules 0 [] falseTerm
      (app (app motive₂ (const "ff" [])) transport₁) :=
    .idE hM₂ hd₂ (hff .empty) hq
  have hred₂ : largeElimEnv.rules.RedStar (app (app motive₂ (const "ff" [])) transport₁)
      (const "False" []) :=
    .head (.app₁ (.beta _ _ _)) (.head (.beta _ _ _) (.single hιff))
  exact .conv hJ₂ (RuleSet.DefEq.of_redStar hred₂) (hFalse .empty)

end Eigenius
