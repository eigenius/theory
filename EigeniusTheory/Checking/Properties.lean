module

public import EigeniusTheory.Checking.Termination

/-!
# Properties of the checker used in Chapters 3 and 4

Chapter 6, Section 6.8 (`prop:checking-compositional`, `cor:checking-jl`).

Compositionality (`prop:checking-compositional`): (1) the program of every input calls the
procedure only on inputs for the immediate subterms of its term, on subsumption between types,
and, for checking, on the alternatives for the same term, among them `A-Chk-Sing` and
`A-Chk-Join`, which check the term against a component of the weak-head normal form of the type
(`checker_calls`); every other step of a run is a weak-head normalization, a conversion test, or
a decision about levels or the class system. (2) The conversion test accepts terms that are equal
up to equivalent levels (`ConvRun.true_of_lequiv`). (3) The redex of
`thm:inst-cut-redex`, an abstraction annotated by the `Π`-type over closed propositions applied
to arguments, is derivable in 𝒜ᵢ from derivations of its body and its arguments, over a strategy
that leaves `Π`-types unchanged, as the strategy of `def:checking-wh` does (`Alg.cut_redex`,
`Env.whStrategy_nf_pi`), and so every run of the procedure on it accepts (`Run.cut_redex_yes`).
Its conversion premises compare each `φⱼ` and `ψ` with themselves.

`cor:checking-jl` (`Run.decides_jl`): under the hypotheses of completeness, for closed types the
conversion test terminates and decides definitional equality, their weak-head normal forms
exist, and the procedure decides checking of an instance against a closed type. The instance
`kernelPS` of Chapter 3 decides its relations classically and types instances in the declarative
system; the statement here is for checking in Kᵢ.
-/

@[expose] public section

namespace Eigenius

open Term

variable {U : Nat} {k1 : Bool}

/-! ### Compositionality -/

/-- Every call that a program can make satisfies `R`, whatever the answers of the calls before
it. -/
inductive Prog.CallsIn (R : Query → Prop) : Prog → Prop
  | ret (r : Answer) : Prog.CallsIn R (.ret r)
  | call {q : Query} {k : Answer → Prog} :
      R q → (∀ r, Prog.CallsIn R (k r)) → Prog.CallsIn R (.call q k)
  | whnf {t : Term} {k : Term → Prog} : (∀ w, Prog.CallsIn R (k w)) → Prog.CallsIn R (.whnf t k)
  | conv {a b : Term} {k : Bool → Prog} :
      (∀ c, Prog.CallsIn R (k c)) → Prog.CallsIn R (.conv a b k)
  | test {p : Prop} {k : Bool → Prog} : (∀ c, Prog.CallsIn R (k c)) → Prog.CallsIn R (.test p k)

/-- The calls that the rules for an input may make: inference and checking of immediate
subterms, in any context and at any type; for checking, the checking rules other than
`A-Chk-Sub`, inference of the term, and subsumption; for those checking rules, checking of
immediate subterms and of the same term against a type; and for subsumption, subsumption. -/
def Query.Calls : Query → Query → Prop
  | .inf _ a, q' => ∃ Γ' b, b ∈ a.comps ∧ (q' = .inf Γ' b ∨ ∃ T, q' = .chk Γ' b T)
  | .chk Γ a C, q' => q' = .chkForm Γ a C ∨ q' = .inf Γ a ∨ ∃ T T', q' = .sub Γ T T'
  | .chkForm Γ a _, q' => (∃ Γ' b, b ∈ a.comps ∧ (q' = .inf Γ' b ∨ ∃ T, q' = .chk Γ' b T)) ∨
      ∃ T, q' = .chk Γ a T
  | .sub _ _ _, q' => ∃ Γ' T T', q' = .sub Γ' T T'

namespace Prog.CallsIn

variable {R : Query → Prop}

theorem inferThen {q : Query} {k : Term → Prog} (hq : R q) (hk : ∀ T, Prog.CallsIn R (k T)) :
    Prog.CallsIn R (.inferThen q k) :=
  .call hq fun r ↦ by cases r <;> first | exact hk _ | exact .ret _

theorem yesThen {q : Query} {k : Prog} (hq : R q) (hk : Prog.CallsIn R k) :
    Prog.CallsIn R (.yesThen q k) :=
  .call hq fun r ↦ by cases r <;> first | exact hk | exact .ret _

theorem whSort {t : Term} {k : Level → Prog} (hk : ∀ ℓ, Prog.CallsIn R (k ℓ)) :
    Prog.CallsIn R (.whSort t k) :=
  .whnf fun w ↦ by cases w <;> first | exact hk _ | exact .ret _

theorem whPi {t : Term} {k : Term → Term → Prog} (hk : ∀ A B, Prog.CallsIn R (k A B)) :
    Prog.CallsIn R (.whPi t k) :=
  .whnf fun w ↦ by cases w <;> first | exact hk _ _ | exact .ret _

theorem whSigma {t : Term} {k : Term → Term → Prog} (hk : ∀ A B, Prog.CallsIn R (k A B)) :
    Prog.CallsIn R (.whSigma t k) :=
  .whnf fun w ↦ by cases w <;> first | exact hk _ _ | exact .ret _

theorem whIdent {t : Term} {k : Term → Term → Term → Prog}
    (hk : ∀ A a b, Prog.CallsIn R (k A a b)) : Prog.CallsIn R (.whIdent t k) :=
  .whnf fun w ↦ by cases w <;> first | exact hk _ _ _ | exact .ret _

theorem convThen {a b : Term} {k : Prog} (hk : Prog.CallsIn R k) :
    Prog.CallsIn R (.convThen a b k) :=
  .conv fun c ↦ by cases c <;> first | exact hk | exact .ret _

theorem testThen {p : Prop} {k : Prog} (hk : Prog.CallsIn R k) :
    Prog.CallsIn R (.testThen p k) :=
  .test fun c ↦ by cases c <;> first | exact hk | exact .ret _

theorem orElse {p q : Prog} (hp : Prog.CallsIn R p) (hq : Prog.CallsIn R q) :
    Prog.CallsIn R (p.orElse q) := by
  induction hp with
  | ret r => cases r <;> first | exact hq | exact .ret _
  | call h _ ih => exact .call h ih
  | whnf _ ih => exact .whnf ih
  | conv _ ih => exact .conv ih
  | test _ ih => exact .test ih

end Prog.CallsIn

theorem Query.Calls.inf {Γ Γ' : Ctx} {a b : Term} (h : b ∈ a.comps) :
    Query.Calls (.inf Γ a) (.inf Γ' b) := ⟨Γ', b, h, .inl rfl⟩

theorem Query.Calls.inf_chk {Γ Γ' : Ctx} {a b T : Term} (h : b ∈ a.comps) :
    Query.Calls (.inf Γ a) (.chk Γ' b T) := ⟨Γ', b, h, .inr ⟨T, rfl⟩⟩

theorem Query.Calls.form_inf {Γ Γ' : Ctx} {a b C : Term} (h : b ∈ a.comps) :
    Query.Calls (.chkForm Γ a C) (.inf Γ' b) := .inl ⟨Γ', b, h, .inl rfl⟩

theorem Query.Calls.form_chk {Γ Γ' : Ctx} {a b C T : Term} (h : b ∈ a.comps) :
    Query.Calls (.chkForm Γ a C) (.chk Γ' b T) := .inl ⟨Γ', b, h, .inr ⟨T, rfl⟩⟩

theorem Query.Calls.form_same {Γ : Ctx} {a C T : Term} :
    Query.Calls (.chkForm Γ a C) (.chk Γ a T) := .inr ⟨T, rfl⟩

theorem checkerIntro_calls {Γ : Ctx} {a C : Term} :
    (checkerIntro Γ a C).CallsIn (Query.chkForm Γ a C).Calls := by
  cases a with
  | lam A b =>
    exact .whPi fun _ _ ↦ .inferThen (.form_inf (by simp [comps])) fun _ ↦ .whSort fun _ ↦
      .convThen (.yesThen (.form_chk (by simp [comps])) (.ret _))
  | pair a b =>
    exact .whSigma fun _ _ ↦ .yesThen (.form_chk (by simp [comps]))
      (.yesThen (.form_chk (by simp [comps])) (.ret _))
  | refl a =>
    exact .whIdent fun _ _ _ ↦ .yesThen (.form_chk (by simp [comps]))
      (.convThen (.convThen (.ret _)))
  | _ => exact .ret _

theorem chkKGProg_calls {E' : Env} {k1 : Bool} {Γ : Ctx} {a C : Term} :
    (chkKGProg E' k1 Γ a C).CallsIn (Query.chkForm Γ a C).Calls := by
  cases k1 with
  | false => exact .ret _
  | true =>
    refine .orElse ?_ (.orElse ?_ ?_)
    · refine .whnf fun w ↦ ?_
      split
      · exact .testThen (.yesThen .form_same (.convThen (.ret _)))
      · exact .ret _
    all_goals
      refine .whnf fun w ↦ ?_
      split
      · exact .testThen (.yesThen .form_same (.ret _))
      · exact .ret _

theorem subStructProg_calls {k1 : Bool} {Γ Γₐ : Ctx} {A B w₁ w₂ : Term} :
    (subStructProg k1 Γ w₁ w₂).CallsIn (Query.sub Γₐ A B).Calls := by
  unfold subStructProg
  split
  · exact .testThen (.ret _)
  · exact .convThen (.yesThen ⟨_, _, _, rfl⟩ (.ret _))
  · exact .ret _

theorem subKGProg_calls {E' : Env} {k1 : Bool} {Γ Γₐ : Ctx} {A B A' B' w₁ w₂ : Term} :
    (subKGProg E' k1 Γ A B w₁ w₂).CallsIn (Query.sub Γₐ A' B').Calls := by
  cases k1 with
  | false => exact .ret _
  | true =>
    refine .orElse ?_ (.orElse ?_ (.orElse ?_ (.orElse ?_ (.orElse ?_ ?_))))
    · unfold subClassEntProg; split
      · exact .testThen (.ret _)
      · exact .ret _
    · unfold subClassSubProg; split
      · exact .testThen (.ret _)
      · exact .ret _
    · unfold subJoinIProg; split
      · exact .testThen (.yesThen ⟨_, _, _, rfl⟩ (.ret _))
      · exact .ret _
    · unfold subJoinIProg; split
      · exact .testThen (.yesThen ⟨_, _, _, rfl⟩ (.ret _))
      · exact .ret _
    · unfold subJoinLProg; split
      · exact .testThen (.yesThen ⟨_, _, _, rfl⟩ (.yesThen ⟨_, _, _, rfl⟩ (.ret _)))
      · exact .ret _
    · unfold subSingProg; split
      · exact .testThen (.yesThen ⟨_, _, _, rfl⟩ (.ret _))
      · exact .ret _

/-- `prop:checking-compositional` (1): the program of an input calls the procedure only as
`Query.Calls` permits. -/
theorem checker_calls (E' : Env) (U : Nat) (k1 : Bool) (q : Query) :
    (checker E' U k1 q).CallsIn q.Calls := by
  cases q with
  | inf Γ a =>
    cases a with
    | bvar => exact .ret _
    | sort => exact .testThen (.ret _)
    | const c ls =>
      simp only [checker]
      split
      · exact .testThen (.ret _)
      · exact .ret _
    | pi A B =>
      exact .inferThen (.inf (by simp [comps])) fun _ ↦ .whSort fun _ ↦
        .inferThen (.inf (by simp [comps])) fun _ ↦ .whSort fun _ ↦ .ret _
    | sigma A B =>
      exact .inferThen (.inf (by simp [comps])) fun _ ↦ .whSort fun _ ↦
        .inferThen (.inf (by simp [comps])) fun _ ↦ .whSort fun _ ↦ .ret _
    | lam A b =>
      exact .inferThen (.inf (by simp [comps])) fun _ ↦ .whSort fun _ ↦
        .inferThen (.inf (by simp [comps])) fun _ ↦ .ret _
    | app f a =>
      exact .inferThen (.inf (by simp [comps])) fun _ ↦ .whPi fun _ _ ↦
        .yesThen (.inf_chk (by simp [comps])) (.ret _)
    | fst p => exact .inferThen (.inf (by simp [comps])) fun _ ↦ .whSigma fun _ _ ↦ .ret _
    | snd p => exact .inferThen (.inf (by simp [comps])) fun _ ↦ .whSigma fun _ _ ↦ .ret _
    | ident A a b =>
      exact .inferThen (.inf (by simp [comps])) fun _ ↦ .whSort fun _ ↦
        .yesThen (.inf_chk (by simp [comps])) (.yesThen (.inf_chk (by simp [comps])) (.ret _))
    | jelim a C d b p =>
      exact .inferThen (.inf (by simp [comps])) fun _ ↦ .whPi fun _ _ ↦ .whPi fun _ _ ↦
        .whIdent fun _ _ _ ↦ .whSort fun _ ↦ .convThen <| .convThen <|
        .yesThen (.inf_chk (by simp [comps])) <| .convThen <|
        .yesThen (.inf_chk (by simp [comps])) <| .yesThen (.inf_chk (by simp [comps])) <|
        .yesThen (.inf_chk (by simp [comps])) (.ret _)
    | ann a A =>
      exact .inferThen (.inf (by simp [comps])) fun _ ↦ .whSort fun _ ↦
        .yesThen (.inf_chk (by simp [comps])) (.ret _)
    | pair => exact .ret _
    | refl => exact .ret _
    | recEmpty => exact .ret _
    | recCons => exact .ret _
    | rvalEmpty => exact .ret _
    | rvalCons => exact .ret _
    | proj => exact .ret _
  | chk Γ a C =>
    refine .call (.inl rfl) fun r ↦ ?_
    cases r with
    | yes => exact .ret _
    | _ => exact .inferThen (.inr (.inl rfl)) fun _ ↦ .yesThen (.inr (.inr ⟨_, _, rfl⟩)) (.ret _)
  | chkForm Γ a C => exact .orElse checkerIntro_calls chkKGProg_calls
  | sub Γ A B =>
    refine .conv fun c ↦ ?_
    cases c with
    | true => exact .ret _
    | false => exact .whnf fun _ ↦ .whnf fun _ ↦ .orElse subStructProg_calls subKGProg_calls

/-- `prop:checking-compositional` (2): the conversion test accepts two terms that are equal up to
equivalent levels, whenever it terminates. -/
theorem ConvRun.true_of_lequiv {S : RuleSet} {W : S.WHStrategy} (hS : S.Stable)
    (hL : S.LevelCompat) {a b : Term} {r : Bool} (h : RuleSet.ConvRun W a b r)
    (hab : LEquiv a b) : r = true :=
  (RuleSet.ConvRun.correct hS hL h).mpr ⟨a, b, .refl, .refl, hab⟩

/-! ### The redex of `thm:inst-cut-redex` -/

/-- Abstraction over a list of domains, the first outermost. -/
def Term.lamsO : List Term → Term → Term
  | [], s => s
  | φ :: Φ, s => lam φ (lamsO Φ s)

/-- The `Π`-type over a list of domains, the first outermost. -/
def Term.pisO : List Term → Term → Term
  | [], ψ => ψ
  | φ :: Φ, ψ => pi φ (pisO Φ ψ)

theorem Term.closedN_pisO {ψ : Term} (hψ : ψ.ClosedN) :
    ∀ {Φ : List Term}, (∀ φ ∈ Φ, φ.ClosedN) → (pisO Φ ψ).ClosedN
  | [], _ => hψ
  | φ :: Φ, hΦ => ⟨hΦ φ List.mem_cons_self, ClosedN.mono (Nat.zero_le 1)
      (Term.closedN_pisO hψ (Φ := Φ) fun x hx ↦ hΦ x (List.mem_cons_of_mem φ hx))⟩

theorem Term.erase_pisO {ψ : Term} (hψ : ψ.erase = ψ) :
    ∀ {Φ : List Term}, (∀ φ ∈ Φ, φ.erase = φ) → (pisO Φ ψ).erase = pisO Φ ψ
  | [], _ => hψ
  | φ :: Φ, hΦ => by
    have ih := Term.erase_pisO hψ (Φ := Φ) fun x hx ↦ hΦ x (List.mem_cons_of_mem φ hx)
    simp only [pisO, erase, hΦ φ List.mem_cons_self, ih]

/-- The normal forms of the strategy of `def:checking-wh` leave `Π`-types unchanged. -/
theorem Env.whStrategy_nf_pi (E : Env) (A B : Term) : E.whStrategy.nf (pi A B) (pi A B) :=
  ⟨.refl, RuleSet.whnf_pi A B⟩

section CutRedex

variable {E' : Env} {S : RuleSet} {W : S.WHStrategy} (hpi : ∀ A B, W.nf (pi A B) (pi A B))
include hpi

/-- The abstraction over annotation-free domains checks against the `Π`-type over them, when
that type is a type and the body checks against the codomain under the domains. -/
theorem Alg.lamsO_chk : ∀ {Φ : List Term} {Δ : Ctx} {s ψ : Term}, (∀ φ ∈ Φ, φ.erase = φ) →
    (∃ C ℓ, Alg E' W U k1 (.inf Δ (pisO Φ ψ) C) ∧ W.nf C (Term.sort ℓ)) →
    Alg E' W U k1 (.chk (Φ.reverse ++ Δ) s ψ) →
    Alg E' W U k1 (.chk Δ (lamsO Φ s) (pisO Φ ψ))
  | [], _, _, _, _, _, hs => hs
  | φ :: Φ, Δ, s, ψ, he, ⟨C, ℓ, hC, _⟩, hs => by
    change Alg E' W U k1 (.inf Δ (pi φ (pisO Φ ψ)) C) at hC
    cases hC with
    | piF hφ hn₁ hR hn₂ =>
      have hφe : φ.erase = φ := he φ List.mem_cons_self
      refine .chkLam (hpi φ (pisO Φ ψ)) hφ hn₁ (by rw [hφe]; exact RuleSet.DefEq.refl _) ?_
      have hs' : Alg E' W U k1 (.chk (Φ.reverse ++ (φ.erase :: Δ)) s ψ) := by
        rw [hφe]; simpa [List.reverse_cons, List.append_assoc] using hs
      exact Alg.lamsO_chk (Φ := Φ) (fun x hx ↦ he x (List.mem_cons_of_mem φ hx)) ⟨_, _, hR, hn₂⟩
        hs'

/-- A head that infers the `Π`-type over closed domains, applied to arguments that check against
the domains, infers the codomain. -/
theorem Alg.mkApp_inf {ψ : Term} (hψ : ψ.ClosedN) :
    ∀ {Φ ts : List Term} {Δ : Ctx} {f : Term}, (∀ φ ∈ Φ, φ.ClosedN) →
      Alg E' W U k1 (.inf Δ f (pisO Φ ψ)) →
      List.Forall₂ (fun t φ ↦ Alg E' W U k1 (.chk Δ t φ)) ts Φ →
      Alg E' W U k1 (.inf Δ (mkApp f ts) ψ)
  | _, _, _, _, _, hf, .nil => hf
  | φ :: Φ, t :: ts, Δ, f, hΦ, hf, .cons ht hts => by
    have hcl : (pisO Φ ψ).ClosedN := Term.closedN_pisO hψ fun x hx ↦ hΦ x (by simp [hx])
    have happ := Alg.infApp hf (hpi φ (pisO Φ ψ)) ht
    rw [hcl.instN_eq (Nat.zero_le 0)] at happ
    exact Alg.mkApp_inf (f := app f t) hψ (fun x hx ↦ hΦ x (List.mem_cons_of_mem φ hx)) happ hts

/-- `prop:checking-compositional` (3): the redex of `thm:inst-cut-redex`, the abstraction over
closed, annotation-free propositions `φⱼ`, annotated by the `Π`-type over them, applied to
arguments `tⱼ`, checks against `ψ` when the body checks against `ψ` under the `φⱼ`, each `tⱼ`
against `φⱼ`, and the annotation is a type. -/
theorem Alg.cut_redex {Δ : Ctx} {Φ ts : List Term} {s ψ : Term}
    (hΦ : ∀ φ ∈ Φ, φ.ClosedN ∧ φ.erase = φ) (hψ : ψ.ClosedN ∧ ψ.erase = ψ)
    (hann : ∃ C ℓ, Alg E' W U k1 (.inf Δ (pisO Φ ψ) C) ∧ W.nf C (Term.sort ℓ))
    (hs : Alg E' W U k1 (.chk (Φ.reverse ++ Δ) s ψ))
    (ht : List.Forall₂ (fun t φ ↦ Alg E' W U k1 (.chk Δ t φ)) ts Φ) :
    Alg E' W U k1 (.chk Δ (mkApp (ann (lamsO Φ s) (pisO Φ ψ)) ts) ψ) := by
  obtain ⟨C, ℓ, hC, hn⟩ := hann
  have hP : (pisO Φ ψ).erase = pisO Φ ψ := Term.erase_pisO hψ.2 fun φ h ↦ (hΦ φ h).2
  have hL := Alg.lamsO_chk hpi (fun φ h ↦ (hΦ φ h).2) ⟨C, ℓ, hC, hn⟩ hs
  have hhead := Alg.infAnn hC hn (hP.symm ▸ hL)
  rw [hP] at hhead
  exact .chkSub (Alg.mkApp_inf hpi hψ.1 (fun φ h ↦ (hΦ φ h).1) hhead ht)
    (.subConv (RuleSet.DefEq.refl _))

/-- Every run of the procedure on the redex of `thm:inst-cut-redex` accepts. -/
theorem Run.cut_redex_yes (hS : S.Stable) (hL : S.LevelCompat) {Δ : Ctx} {Φ ts : List Term}
    {s ψ : Term} (hΦ : ∀ φ ∈ Φ, φ.ClosedN ∧ φ.erase = φ) (hψ : ψ.ClosedN ∧ ψ.erase = ψ)
    (hann : ∃ C ℓ, Alg E' W U k1 (.inf Δ (pisO Φ ψ) C) ∧ W.nf C (Term.sort ℓ))
    (hs : Alg E' W U k1 (.chk (Φ.reverse ++ Δ) s ψ))
    (ht : List.Forall₂ (fun t φ ↦ Alg E' W U k1 (.chk Δ t φ)) ts Φ) {r : Answer}
    (h : Run W E' U k1 (.chk Δ (mkApp (ann (lamsO Φ s) (pisO Φ ψ)) ts) ψ) r) : r = .yes := by
  have hc := Run.correct hS hL h
  cases r with
  | yes => rfl
  | type _ => exact hc.elim
  | no => exact (hc (Alg.cut_redex hpi hΦ hψ hann hs ht)).elim

end CutRedex

/-! ### `cor:checking-jl` -/

section JL

variable {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
  (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
  (hAF : ∀ {t u : Term}, E.rules.R t u → AnnFree t → AnnFree u)
  (hN : ∀ {Γ : Ctx} {t T : Term}, KWfCtx E' E'.rules U k1 Γ → Inf E' E'.rules U k1 Γ t T →
    E.rules.SN t.erase)
  (W : E.rules.WHStrategy) (hWh : ∀ {t w : Term}, W.nf t w → E.rules.Whnf w)
include hW h₀ hK hB hI hAF hN hWh

/-- `cor:checking-jl`, the assumptions of `thm:jl-decidable` for closed types: under the
normalization hypothesis, the conversion test terminates on two closed types and decides their
definitional equality, a closed type has a weak-head normal form, and the procedure terminates on
a closed term and a closed type and decides whether the term checks against the type. -/
theorem Run.decides_jl {φ ψ : Term} (hφ : KType E' E'.rules U k1 [] φ)
    (hψ : KType E' E'.rules U k1 [] ψ) :
    (∃ r, RuleSet.ConvRun W φ.erase ψ.erase r ∧ (r = true ↔ E.rules.DefEq φ ψ)) ∧
      (∃ w, W.nf φ.erase w) ∧
      ∀ a, ∃ r, Run W E' U k1 (.chk [] a φ.erase) r ∧ (r = .yes ↔ Chk E' E'.rules U k1 [] a φ) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hΓ : KWfCtx E' E'.rules U k1 [] := .nil
  have snφ := Run.sn_type hN hΓ hφ
  have snψ := Run.sn_type hN hΓ hψ
  obtain ⟨r, hr⟩ := RuleSet.ConvRun.total (W := W) snφ snψ
  refine ⟨⟨r, hr, (RuleSet.ConvRun.correct hS hL hr).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩,
    W.total snφ, fun a ↦ Run.decides_chk hW h₀ hK hB hI hAF hN W hWh hΓ a hφ⟩
  · exact ((RuleSet.DefEq.erase φ).trans hS hL h).trans hS hL (RuleSet.DefEq.erase ψ).symm
  · exact ((RuleSet.DefEq.erase φ).symm.trans hS hL h).trans hS hL (RuleSet.DefEq.erase ψ)

end JL

end Eigenius
