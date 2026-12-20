module

public import EigeniusTheory.Checking.AlgCompleteness

/-!
# The type checker as a procedure

Chapter 6, Sections 6.6 and 6.7 (the procedure of `def:checking-alg`, `thm:checking-sound`,
`thm:checking-complete`, `fig:checking-alg-kg`).

The procedure for 𝒜ᵢ is a program for each input (`checker`): the program of the rule whose
conclusion matches the input, with the premises evaluated from left to right in the order of the
figures. A program (`Prog`) is in continuation-passing form: it answers, or it calls the
procedure on an input, computes a weak-head normal form, runs the conversion test, or decides a
proposition about levels or about the class system, and continues with the program for the
result; `Prog.orElse` tries a second program when the first rejects. The checking rules other
than `A-Chk-Sub` are an input of their own (`Query.chkForm`): the rule for the form of the term
(`checkerIntro`), then `A-Chk-Sing` and `A-Chk-Join` with either component (`chkKGProg`), so that
checking tries them before `A-Chk-Sub`. Subsumption tries `A-Sub-Conv`, then `A-Sub-Cum` and
`A-Sub-Π` (`subStructProg`), then the rules of Chapter 5 in the order of `fig:checking-alg-kg`
(`subKGProg`).

A run of a program (`Exec`) is the finite tree of the premises it evaluates, with the calls run
by the procedure, the weak-head normal forms computed by the strategy, the conversion test run
as `ConvRun`, and the propositions about levels decided by their truth, the decision procedure of
`prop:mltt-levels`. A run that ends in an answer is a terminating run. The answers of terminating
runs are correct (`Run.correct`): an inferred type is derivable in 𝒜ᵢ, an acceptance is a
derivation, and a rejection excludes one. Each alternative decides a proposition about the
weak-head normal forms (`Prog.Decides`), and a derivation of checking or subsumption is one of
the alternatives (`Alg.chk_iff_form`, `Alg.sub_iff_nf`). With `thm:checking-sound` and
`thm:checking-complete` this is the correctness of the type checker on the inputs on which it
terminates.
-/

@[expose] public section

namespace Eigenius

open Term

variable {U : Nat} {k1 : Bool}

/-- The variable at position `i` of a context, lifted over the entries up to its own. -/
def Ctx.lookup? : Ctx → Nat → Option Term
  | [], _ => none
  | A :: _, 0 => some A.lift
  | _ :: Γ, i + 1 => (Ctx.lookup? Γ i).map lift

theorem Ctx.lookup?_iff : ∀ {Γ : Ctx} {i : Nat} {A : Term}, Γ.lookup? i = some A ↔ Γ.Lookup i A
  | [], _, _ => ⟨nofun, nofun⟩
  | _ :: _, 0, _ => by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h; exact .zero
    · cases h; rfl
  | _ :: Γ, i + 1, A => by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨A', hA', rfl⟩ := Option.map_eq_some_iff.mp h
      exact .succ (Ctx.lookup?_iff.mp hA')
    · cases h with
      | succ h => exact Option.map_eq_some_iff.mpr ⟨_, Ctx.lookup?_iff.mpr h, rfl⟩

/-- A term whose head and arguments are a constant and a list is that constant applied to the
list. -/
theorem Term.eq_mkApp_of_headArgs {c : Name} {ls : List Level} :
    ∀ {t : Term} {as : List Term}, headArgs t = (const c ls, as) → t = mkApp (const c ls) as
  | .app f a, as, h => by
    rw [headArgs_app] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, rfl⟩ := h
    have ha' : headArgs f = (const c ls, (headArgs f).2) := Prod.ext h₁ rfl
    rw [mkApp_concat]
    exact congrArg (app · a) (Term.eq_mkApp_of_headArgs ha')
  | .const _ _, _, h => by cases h; rfl
  | .bvar _, _, h | .sort _, _, h | .pi _ _, _, h | .lam _ _, _, h | .sigma _ _, _, h
  | .pair _ _, _, h | .fst _, _, h | .snd _, _, h | .ident _ _ _, _, h | .refl _, _, h
  | .jelim _ _ _ _ _, _, h | .ann _ _, _, h => by cases h

/-- The inputs of the procedure: inference of a term in a context, checking against a type,
the checking rule for the form of the term alone, and subsumption between two types. -/
inductive Query where
  | inf (Γ : Ctx) (a : Term)
  | chk (Γ : Ctx) (a T : Term)
  | chkForm (Γ : Ctx) (a T : Term)
  | sub (Γ : Ctx) (T T' : Term)

/-- The answers of the procedure: an inferred type, acceptance, and rejection. -/
inductive Answer where
  | type (T : Term)
  | yes
  | no

/-- The programs of the procedure, in continuation-passing form: an answer, a call of the
procedure, the weak-head normal form of a term, the conversion test on two terms, and the
decision of a proposition about levels, each continued by a program for its result. -/
inductive Prog where
  | ret (r : Answer)
  | call (q : Query) (k : Answer → Prog)
  | whnf (t : Term) (k : Term → Prog)
  | conv (a b : Term) (k : Bool → Prog)
  | test (p : Prop) (k : Bool → Prog)

namespace Prog

/-- Infer a type and continue with it; reject otherwise. -/
def inferThen (q : Query) (k : Term → Prog) : Prog :=
  .call q fun | .type T => k T | _ => .ret .no

/-- Continue on acceptance; reject otherwise. -/
def yesThen (q : Query) (k : Prog) : Prog :=
  .call q fun | .yes => k | _ => .ret .no

/-- Match the weak-head normal form against `Sort ℓ`. -/
def whSort (t : Term) (k : Level → Prog) : Prog :=
  .whnf t fun | sort ℓ => k ℓ | _ => .ret .no

/-- Match the weak-head normal form against `Π x:A. B`. -/
def whPi (t : Term) (k : Term → Term → Prog) : Prog :=
  .whnf t fun | pi A B => k A B | _ => .ret .no

/-- Match the weak-head normal form against `Σ x:A. B`. -/
def whSigma (t : Term) (k : Term → Term → Prog) : Prog :=
  .whnf t fun | sigma A B => k A B | _ => .ret .no

/-- Match the weak-head normal form against `Id A a b`. -/
def whIdent (t : Term) (k : Term → Term → Term → Prog) : Prog :=
  .whnf t fun | ident A a b => k A a b | _ => .ret .no

/-- Continue when the conversion test accepts; reject otherwise. -/
def convThen (a b : Term) (k : Prog) : Prog :=
  .conv a b fun | true => k | false => .ret .no

/-- Continue when the proposition about levels holds; reject otherwise. -/
def testThen (p : Prop) (k : Prog) : Prog :=
  .test p fun | true => k | false => .ret .no

/-- Try a program and, when it rejects, another. -/
def orElse : Prog → Prog → Prog
  | ret .no, q => q
  | ret (.type T), _ => ret (.type T)
  | ret .yes, _ => ret .yes
  | call qq k, q => call qq fun r ↦ (k r).orElse q
  | whnf t k, q => whnf t fun w ↦ (k w).orElse q
  | conv a b k, q => conv a b fun c ↦ (k c).orElse q
  | test p k, q => test p fun c ↦ (k c).orElse q

end Prog

/-! ### The programs of the rules -/

/-- The checking rule for the form of the term: `A-Chk-Lam`, `A-Chk-Pair`, `A-Chk-Refl`. -/
def checkerIntro (Γ : Ctx) : Term → Term → Prog
  | lam A b, C =>
    .whPi C fun A' B ↦ .inferThen (.inf Γ A) fun D ↦ .whSort D fun _ ↦
    .convThen A.erase A' <| .yesThen (.chk (A.erase :: Γ) b B) (.ret .yes)
  | pair a b, C =>
    .whSigma C fun A B ↦
    .yesThen (.chk Γ a A) <| .yesThen (.chk Γ b (B.inst a.erase)) (.ret .yes)
  | .refl a, C =>
    .whIdent C fun A x y ↦
    .yesThen (.chk Γ a A) <| .convThen x a.erase <| .convThen a.erase y (.ret .yes)
  | _, _ => .ret .no

/-- Rule `A-Chk-Sing`. -/
def chkSingProg (E' : Env) (Γ : Ctx) (a C : Term) : Prog :=
  .whnf C fun
    | app (app (const s [_]) T) b =>
      .testThen (E'.KGSing E'.rules s) <| .yesThen (.chk Γ a T) <| .convThen a.erase b (.ret .yes)
    | _ => .ret .no

/-- Rule `A-Chk-Join`, with the first or the second component. -/
def chkJoinProg (E' : Env) (Γ : Ctx) (a C : Term) (first : Bool) : Prog :=
  .whnf C fun
    | app (app (const j [_]) T₁) T₂ =>
      .testThen (E'.KGJoin E'.rules j) <|
        .yesThen (.chk Γ a (bif first then T₁ else T₂)) (.ret .yes)
    | _ => .ret .no

/-- The checking rules of Chapter 5, in 𝒜₁: `A-Chk-Sing`, then `A-Chk-Join`. -/
def chkKGProg (E' : Env) (k1 : Bool) (Γ : Ctx) (a C : Term) : Prog :=
  match k1 with
  | true =>
    (chkSingProg E' Γ a C).orElse <| (chkJoinProg E' Γ a C true).orElse (chkJoinProg E' Γ a C false)
  | false => .ret .no

/-- `A-Sub-Cum` and `A-Sub-Π` on the weak-head normal forms of the two types. -/
def subStructProg (k1 : Bool) (Γ : Ctx) (w₁ w₂ : Term) : Prog :=
  match w₁, w₂, k1 with
  | sort m, sort n, _ => .testThen (m.CumLe n) (.ret .yes)
  | pi A₁ B₁, pi A₂ B₂, true =>
    .convThen A₁ A₂ <| .yesThen (.sub (A₂ :: Γ) B₁ B₂) (.ret .yes)
  | _, _, _ => .ret .no

/-- Rule `A-Class-Ent`. -/
def subClassEntProg (E' : Env) (w₁ w₂ : Term) : Prog :=
  match w₁, w₂ with
  | const C [], const e [] => .testThen (E'.KGClass E'.rules C e) (.ret .yes)
  | _, _ => .ret .no

/-- Rule `A-Class-Sub`. -/
def subClassSubProg (E' : Env) (w₁ w₂ : Term) : Prog :=
  match w₁, w₂ with
  | const C [], const D [] => .testThen (E'.KGAnc E'.rules C D) (.ret .yes)
  | _, _ => .ret .no

/-- Rule `A-Join-I`, into the first or the second component. -/
def subJoinIProg (E' : Env) (Γ : Ctx) (A w₂ : Term) (first : Bool) : Prog :=
  match w₂ with
  | app (app (const j [_]) T₁) T₂ =>
    .testThen (E'.KGJoin E'.rules j) <| .yesThen (.sub Γ A (bif first then T₁ else T₂)) (.ret .yes)
  | _ => .ret .no

/-- Rule `A-Join-L`, into a graph type. -/
def subJoinLProg (E' : Env) (Γ : Ctx) (B w₁ w₂ : Term) : Prog :=
  match w₁, headArgs w₂ with
  | app (app (const j [_]) T₁) T₂, (const c _, _) =>
    .testThen (E'.KGJoin E'.rules j ∧ E'.KGConst E'.rules c) <|
      .yesThen (.sub Γ T₁ B) <| .yesThen (.sub Γ T₂ B) (.ret .yes)
  | _, _ => .ret .no

/-- Rule `A-Sing-Sub`, into a graph type. -/
def subSingProg (E' : Env) (Γ : Ctx) (B w₁ w₂ : Term) : Prog :=
  match w₁, headArgs w₂ with
  | app (app (const s [_]) T) _, (const c _, _) =>
    .testThen (E'.KGSing E'.rules s ∧ E'.KGConst E'.rules c) <| .yesThen (.sub Γ T B) (.ret .yes)
  | _, _ => .ret .no

/-- The subsumption rules of Chapter 5, in 𝒜₁, in the order of `fig:checking-alg-kg`. -/
def subKGProg (E' : Env) (k1 : Bool) (Γ : Ctx) (A B w₁ w₂ : Term) : Prog :=
  match k1 with
  | true =>
    (subClassEntProg E' w₁ w₂).orElse <| (subClassSubProg E' w₁ w₂).orElse <|
    (subJoinIProg E' Γ A w₂ true).orElse <| (subJoinIProg E' Γ A w₂ false).orElse <|
    (subJoinLProg E' Γ B w₁ w₂).orElse (subSingProg E' Γ B w₁ w₂)
  | false => .ret .no

/-- The procedure for 𝒜ᵢ over the declarations of `E'` (`def:checking-alg` and the paragraph
after it): the program of the rule whose conclusion matches the input. -/
def checker (E' : Env) (U : Nat) (k1 : Bool) : Query → Prog
  | .inf Γ (bvar i) => .ret (match Γ.lookup? i with | some A => .type A | none => .no)
  | .inf _ (sort ℓ) => .testThen (ℓ.WF U) (.ret (.type (sort (.succ ℓ))))
  | .inf _ (const c ls) =>
    match E'.type? c with
    | some (m, A) =>
      .testThen (ls.length = m ∧ ∀ l ∈ ls, l.WF U) (.ret (.type (A.instL ls).erase))
    | none => .ret .no
  | .inf Γ (pi A B) =>
    .inferThen (.inf Γ A) fun C₁ ↦ .whSort C₁ fun ℓ₁ ↦
    .inferThen (.inf (A.erase :: Γ) B) fun C₂ ↦ .whSort C₂ fun ℓ₂ ↦
    .ret (.type (sort (.imax ℓ₁ ℓ₂)))
  | .inf Γ (lam A b) =>
    .inferThen (.inf Γ A) fun C ↦ .whSort C fun _ ↦
    .inferThen (.inf (A.erase :: Γ) b) fun B ↦ .ret (.type (pi A.erase B))
  | .inf Γ (app f a) =>
    .inferThen (.inf Γ f) fun C ↦ .whPi C fun A B ↦
    .yesThen (.chk Γ a A) (.ret (.type (B.inst a.erase)))
  | .inf Γ (sigma A B) =>
    .inferThen (.inf Γ A) fun C₁ ↦ .whSort C₁ fun ℓ₁ ↦
    .inferThen (.inf (A.erase :: Γ) B) fun C₂ ↦ .whSort C₂ fun ℓ₂ ↦
    .ret (.type (sort (.max ℓ₁ ℓ₂)))
  | .inf Γ (fst p) => .inferThen (.inf Γ p) fun C ↦ .whSigma C fun A _ ↦ .ret (.type A)
  | .inf Γ (snd p) =>
    .inferThen (.inf Γ p) fun C ↦ .whSigma C fun _ B ↦ .ret (.type (B.inst (fst p.erase)))
  | .inf Γ (ident A a b) =>
    .inferThen (.inf Γ A) fun C ↦ .whSort C fun _ ↦
    .yesThen (.chk Γ a A.erase) <| .yesThen (.chk Γ b A.erase) <| .ret (.type (sort .zero))
  | .inf Γ (jelim a C d b p) =>
    .inferThen (.inf Γ C) fun T ↦ .whPi T fun A T₁ ↦ .whPi T₁ fun T₂ T₃ ↦
    .whIdent T₂ fun A' a' y' ↦ .whSort T₃ fun _ ↦
    .convThen A' A.lift <| .convThen y' (bvar 0) <| .yesThen (.chk Γ a A) <|
    .convThen a' a.erase.lift <| .yesThen (.chk Γ b A) <|
    .yesThen (.chk Γ d (app (app C.erase a.erase) (refl a.erase))) <|
    .yesThen (.chk Γ p (ident A a.erase b.erase)) <|
    .ret (.type (app (app C.erase b.erase) p.erase))
  | .inf Γ (ann a A) =>
    .inferThen (.inf Γ A) fun C ↦ .whSort C fun _ ↦
    .yesThen (.chk Γ a A.erase) (.ret (.type A.erase))
  | .inf _ (pair _ _) => .ret .no
  | .inf _ (.refl _) => .ret .no
  | .inf _ (recEmpty _) => .ret .no
  | .inf _ (recCons _ _ _) => .ret .no
  | .inf _ rvalEmpty => .ret .no
  | .inf _ (rvalCons _ _ _) => .ret .no
  | .inf _ (proj _ _) => .ret .no
  | .chk Γ a C =>
    .call (.chkForm Γ a C) fun
      | .yes => .ret .yes
      | _ => .inferThen (.inf Γ a) fun A ↦ .yesThen (.sub Γ A C) (.ret .yes)
  | .chkForm Γ a C => (checkerIntro Γ a C).orElse (chkKGProg E' k1 Γ a C)
  | .sub Γ A B =>
    .conv A B fun
      | true => .ret .yes
      | false => .whnf A fun w₁ ↦ .whnf B fun w₂ ↦
        (subStructProg k1 Γ w₁ w₂).orElse (subKGProg E' k1 Γ A B w₁ w₂)

variable {S : RuleSet} (W : S.WHStrategy)

/-- The runs of a program, with the calls run by the procedure `P` (`def:checking-alg`): a run is
the finite tree of the premises evaluated, and it ends in an answer. -/
inductive Exec (P : Query → Prog) : Prog → Answer → Prop
  | ret {r : Answer} : Exec P (.ret r) r
  | call {q : Query} {k : Answer → Prog} {r' r : Answer} :
      Exec P (P q) r' → Exec P (k r') r → Exec P (.call q k) r
  | whnf {t w : Term} {k : Term → Prog} {r : Answer} :
      W.nf t w → Exec P (k w) r → Exec P (.whnf t k) r
  | conv {a b : Term} {c : Bool} {k : Bool → Prog} {r : Answer} :
      RuleSet.ConvRun W a b c → Exec P (k c) r → Exec P (.conv a b k) r
  | testT {p : Prop} {k : Bool → Prog} {r : Answer} : p → Exec P (k true) r → Exec P (.test p k) r
  | testF {p : Prop} {k : Bool → Prog} {r : Answer} :
      ¬ p → Exec P (k false) r → Exec P (.test p k) r

/-- The evaluation of a program with the calls answered by a relation `C`. -/
inductive Eval (C : Query → Answer → Prop) : Prog → Answer → Prop
  | ret {r : Answer} : Eval C (.ret r) r
  | call {q : Query} {k : Answer → Prog} {r' r : Answer} :
      C q r' → Eval C (k r') r → Eval C (.call q k) r
  | whnf {t w : Term} {k : Term → Prog} {r : Answer} :
      W.nf t w → Eval C (k w) r → Eval C (.whnf t k) r
  | conv {a b : Term} {c : Bool} {k : Bool → Prog} {r : Answer} :
      RuleSet.ConvRun W a b c → Eval C (k c) r → Eval C (.conv a b k) r
  | testT {p : Prop} {k : Bool → Prog} {r : Answer} : p → Eval C (k true) r → Eval C (.test p k) r
  | testF {p : Prop} {k : Bool → Prog} {r : Answer} :
      ¬ p → Eval C (k false) r → Eval C (.test p k) r

/-- A run of the procedure for 𝒜ᵢ on an input, ending in an answer. -/
abbrev Run (E' : Env) (U : Nat) (k1 : Bool) (q : Query) (r : Answer) : Prop :=
  Exec W (checker E' U k1) (checker E' U k1 q) r

variable {W}

/-- A relation that the procedure respects on every input, given its answers on the calls,
contains the answers of its runs. -/
theorem Exec.eval {P : Query → Prog} {C : Query → Answer → Prop}
    (hP : ∀ {q r}, Eval W C (P q) r → C q r) {p : Prog} {r : Answer} (h : Exec W P p r) :
    Eval W C p r := by
  induction h with
  | ret => exact .ret
  | call _ _ ih₁ ih₂ => exact .call (hP ih₁) ih₂
  | whnf hw _ ih => exact .whnf hw ih
  | conv hc _ ih => exact .conv hc ih
  | testT hp _ ih => exact .testT hp ih
  | testF hp _ ih => exact .testF hp ih

/-! ### Inversion of the evaluation of the combinators -/

section Inversion

variable {C : Query → Answer → Prop}

theorem Eval.ret_inv {r r' : Answer} (h : Eval W C (.ret r) r') : r' = r := by
  cases h; rfl

theorem Eval.inferThen_inv {q : Query} {k : Term → Prog} {r : Answer}
    (h : Eval W C (.inferThen q k) r) :
    (∃ T, C q (.type T) ∧ Eval W C (k T) r) ∨
      (∃ r', C q r' ∧ (∀ T, r' ≠ .type T) ∧ r = .no) := by
  cases h with
  | call hq hk =>
    rename_i r'
    cases r' with
    | type T => exact .inl ⟨T, hq, hk⟩
    | yes => exact .inr ⟨_, hq, nofun, Eval.ret_inv hk⟩
    | no => exact .inr ⟨_, hq, nofun, Eval.ret_inv hk⟩

theorem Eval.yesThen_inv {q : Query} {k : Prog} {r : Answer} (h : Eval W C (.yesThen q k) r) :
    (C q .yes ∧ Eval W C k r) ∨ (∃ r', C q r' ∧ r' ≠ .yes ∧ r = .no) := by
  cases h with
  | call hq hk =>
    rename_i r'
    cases r' with
    | yes => exact .inl ⟨hq, hk⟩
    | type T => exact .inr ⟨_, hq, nofun, Eval.ret_inv hk⟩
    | no => exact .inr ⟨_, hq, nofun, Eval.ret_inv hk⟩

theorem Eval.whSort_inv {t : Term} {k : Level → Prog} {r : Answer}
    (h : Eval W C (.whSort t k) r) :
    (∃ ℓ, W.nf t (sort ℓ) ∧ Eval W C (k ℓ) r) ∨
      (∃ w, W.nf t w ∧ (∀ ℓ, w ≠ sort ℓ) ∧ r = .no) := by
  cases h with
  | whnf hw hk =>
    rename_i w
    cases w with
    | sort ℓ => exact .inl ⟨ℓ, hw, hk⟩
    | _ => exact .inr ⟨_, hw, nofun, Eval.ret_inv hk⟩

theorem Eval.whPi_inv {t : Term} {k : Term → Term → Prog} {r : Answer}
    (h : Eval W C (.whPi t k) r) :
    (∃ A B, W.nf t (pi A B) ∧ Eval W C (k A B) r) ∨
      (∃ w, W.nf t w ∧ (∀ A B, w ≠ pi A B) ∧ r = .no) := by
  cases h with
  | whnf hw hk =>
    rename_i w
    cases w with
    | pi A B => exact .inl ⟨A, B, hw, hk⟩
    | _ => exact .inr ⟨_, hw, nofun, Eval.ret_inv hk⟩

theorem Eval.whSigma_inv {t : Term} {k : Term → Term → Prog} {r : Answer}
    (h : Eval W C (.whSigma t k) r) :
    (∃ A B, W.nf t (sigma A B) ∧ Eval W C (k A B) r) ∨
      (∃ w, W.nf t w ∧ (∀ A B, w ≠ sigma A B) ∧ r = .no) := by
  cases h with
  | whnf hw hk =>
    rename_i w
    cases w with
    | sigma A B => exact .inl ⟨A, B, hw, hk⟩
    | _ => exact .inr ⟨_, hw, nofun, Eval.ret_inv hk⟩

theorem Eval.whIdent_inv {t : Term} {k : Term → Term → Term → Prog} {r : Answer}
    (h : Eval W C (.whIdent t k) r) :
    (∃ A a b, W.nf t (ident A a b) ∧ Eval W C (k A a b) r) ∨
      (∃ w, W.nf t w ∧ (∀ A a b, w ≠ ident A a b) ∧ r = .no) := by
  cases h with
  | whnf hw hk =>
    rename_i w
    cases w with
    | ident A a b => exact .inl ⟨A, a, b, hw, hk⟩
    | _ => exact .inr ⟨_, hw, nofun, Eval.ret_inv hk⟩

theorem Eval.convThen_inv {a b : Term} {k : Prog} {r : Answer}
    (h : Eval W C (.convThen a b k) r) :
    (RuleSet.ConvRun W a b true ∧ Eval W C k r) ∨ (RuleSet.ConvRun W a b false ∧ r = .no) := by
  cases h with
  | conv hc hk =>
    rename_i c
    cases c with
    | true => exact .inl ⟨hc, hk⟩
    | false => exact .inr ⟨hc, Eval.ret_inv hk⟩

theorem Eval.testThen_inv {p : Prop} {k : Prog} {r : Answer} (h : Eval W C (.testThen p k) r) :
    (p ∧ Eval W C k r) ∨ (¬ p ∧ r = .no) := by
  cases h with
  | testT hp hk => exact .inl ⟨hp, hk⟩
  | testF hp hk => exact .inr ⟨hp, Eval.ret_inv hk⟩

end Inversion

/-! ### Correctness of the answers -/

/-- A derivation of checking in 𝒜ᵢ whose last rule is the checking rule for the form of the
term: `A-Chk-Lam`, `A-Chk-Pair`, or `A-Chk-Refl`. -/
def Alg.ChkIntro (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) (Γ : Ctx) :
    Term → Term → Prop
  | Term.lam A b, C => ∃ A' B D ℓ, W.nf C (Term.pi A' B) ∧ Alg E' W U k1 (.inf Γ A D) ∧
      W.nf D (Term.sort ℓ) ∧ S.DefEq A.erase A' ∧ Alg E' W U k1 (.chk (A.erase :: Γ) b B)
  | Term.pair a b, C => ∃ A B, W.nf C (Term.sigma A B) ∧ Alg E' W U k1 (.chk Γ a A) ∧
      Alg E' W U k1 (.chk Γ b (B.inst a.erase))
  | Term.refl a, C => ∃ A x y, W.nf C (Term.ident A x y) ∧ Alg E' W U k1 (.chk Γ a A) ∧
      S.DefEq x a.erase ∧ S.DefEq a.erase y
  | _, _ => False

/-- A derivation of checking ending in `A-Chk-Sing`. -/
def Alg.ChkSingP (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) (Γ : Ctx)
    (a C : Term) : Prop :=
  ∃ s l T b, W.nf C (mkSing s l T b) ∧ E'.KGSing E'.rules s ∧ Alg E' W U k1 (.chk Γ a T) ∧
    S.DefEq a.erase b

/-- A derivation of checking ending in `A-Chk-Join` with the first or the second component. -/
def Alg.ChkJoinP (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) (Γ : Ctx)
    (a C : Term) (first : Bool) : Prop :=
  ∃ j l T₁ T₂, W.nf C (mkJoin j l T₁ T₂) ∧ E'.KGJoin E'.rules j ∧
    Alg E' W U k1 (.chk Γ a (bif first then T₁ else T₂))

/-- A derivation of checking ending in a checking rule other than `A-Chk-Sub`. -/
def Alg.ChkForm (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) (Γ : Ctx)
    (a C : Term) : Prop :=
  Alg.ChkIntro E' W U k1 Γ a C ∨ (k1 = true ∧ (Alg.ChkSingP E' W U k1 Γ a C ∨
    Alg.ChkJoinP E' W U k1 Γ a C true ∨ Alg.ChkJoinP E' W U k1 Γ a C false))

/-- A checking derivation of 𝒜ᵢ ends in a checking rule other than `A-Chk-Sub` or in
`A-Chk-Sub`. -/
theorem Alg.chk_iff_form {E' : Env} {Γ : Ctx} {a C : Term} :
    Alg E' W U k1 (.chk Γ a C) ↔
      Alg.ChkForm E' W U k1 Γ a C ∨
        ∃ A, Alg E' W U k1 (.inf Γ a A) ∧ Alg E' W U k1 (.sub Γ A C) := by
  constructor
  · intro h
    cases h with
    | chkLam hC hA hD hAA' hb => exact .inl (.inl ⟨_, _, _, _, hC, hA, hD, hAA', hb⟩)
    | chkPair hC ha hb => exact .inl (.inl ⟨_, _, hC, ha, hb⟩)
    | chkRefl hC ha hx hy => exact .inl (.inl ⟨_, _, _, hC, ha, hx, hy⟩)
    | chkSub ha hs => exact .inr ⟨_, ha, hs⟩
    | chkSing hk hn hs ha hab => exact .inl (.inr ⟨hk, .inl ⟨_, _, _, _, hn, hs, ha, hab⟩⟩)
    | chkJoin hk hn hj hT ha =>
      rcases hT with rfl | rfl
      · exact .inl (.inr ⟨hk, .inr (.inl ⟨_, _, _, _, hn, hj, ha⟩)⟩)
      · exact .inl (.inr ⟨hk, .inr (.inr ⟨_, _, _, _, hn, hj, ha⟩)⟩)
  · rintro ((h | ⟨hk, ⟨s, l, T, b, hn, hs, ha, hab⟩ | ⟨j, l, T₁, T₂, hn, hj, ha⟩ |
      ⟨j, l, T₁, T₂, hn, hj, ha⟩⟩) | ⟨A, ha, hs⟩)
    · cases a <;> try exact (h : False).elim
      · obtain ⟨_, _, _, _, hC, hA, hD, hAA', hb⟩ := h
        exact .chkLam hC hA hD hAA' hb
      · obtain ⟨_, _, hC, ha, hb⟩ := h
        exact .chkPair hC ha hb
      · obtain ⟨_, _, _, hC, ha, hx, hy⟩ := h
        exact .chkRefl hC ha hx hy
    · exact .chkSing hk hn hs ha hab
    · exact .chkJoin hk hn hj (.inl rfl) ha
    · exact .chkJoin hk hn hj (.inr rfl) ha
    · exact .chkSub ha hs

/-- A derivation of subsumption ending in `A-Sub-Cum` or `A-Sub-Π`, at the weak-head normal forms
of the two types. -/
def Alg.SubStruct (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) (Γ : Ctx)
    (w₁ w₂ : Term) : Prop :=
  (∃ m n, w₁ = Term.sort m ∧ w₂ = Term.sort n ∧ m.CumLe n) ∨
  (k1 = true ∧ ∃ A₁ B₁ A₂ B₂, w₁ = Term.pi A₁ B₁ ∧ w₂ = Term.pi A₂ B₂ ∧ S.DefEq A₁ A₂ ∧
    Alg E' W U k1 (.sub (A₂ :: Γ) B₁ B₂))

/-- A derivation of subsumption ending in a rule of Chapter 5, at the weak-head normal forms of
the two types. -/
def Alg.SubKG (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) (Γ : Ctx)
    (A B w₁ w₂ : Term) : Prop :=
  k1 = true ∧
  ((∃ C e, w₁ = Term.const C [] ∧ w₂ = Term.const e [] ∧ E'.KGClass E'.rules C e) ∨
   (∃ C D, w₁ = Term.const C [] ∧ w₂ = Term.const D [] ∧ E'.KGAnc E'.rules C D) ∨
   (∃ j l T₁ T₂, w₂ = mkJoin j l T₁ T₂ ∧ E'.KGJoin E'.rules j ∧
     Alg E' W U k1 (.sub Γ A (bif true then T₁ else T₂))) ∨
   (∃ j l T₁ T₂, w₂ = mkJoin j l T₁ T₂ ∧ E'.KGJoin E'.rules j ∧
     Alg E' W U k1 (.sub Γ A (bif false then T₁ else T₂))) ∨
   (∃ j l T₁ T₂ c ls as, w₁ = mkJoin j l T₁ T₂ ∧ E'.KGJoin E'.rules j ∧
     w₂ = Term.mkApp (Term.const c ls) as ∧ E'.KGConst E'.rules c ∧
     Alg E' W U k1 (.sub Γ T₁ B) ∧ Alg E' W U k1 (.sub Γ T₂ B)) ∨
   (∃ s l T b c ls as, w₁ = mkSing s l T b ∧ E'.KGSing E'.rules s ∧
     w₂ = Term.mkApp (Term.const c ls) as ∧ E'.KGConst E'.rules c ∧
     Alg E' W U k1 (.sub Γ T B)))

/-- A subsumption derivation of 𝒜ᵢ, at the weak-head normal forms of the two types, is
`A-Sub-Conv`, `A-Sub-Cum` or `A-Sub-Π`, or a rule of Chapter 5. -/
theorem Alg.sub_iff_nf {E' : Env} {Γ : Ctx} {A B w₁ w₂ : Term} (h₁ : W.nf A w₁)
    (h₂ : W.nf B w₂) :
    Alg E' W U k1 (.sub Γ A B) ↔
      S.DefEq A B ∨ Alg.SubStruct E' W U k1 Γ w₁ w₂ ∨ Alg.SubKG E' W U k1 Γ A B w₁ w₂ := by
  constructor
  · intro h
    cases h with
    | subConv hd => exact .inl hd
    | subCum hA hB hmn => exact .inr (.inl (.inl ⟨_, _, W.det h₁ hA, W.det h₂ hB, hmn⟩))
    | subPi hk hA hB hd hs =>
      exact .inr (.inl (.inr ⟨hk, _, _, _, _, W.det h₁ hA, W.det h₂ hB, hd, hs⟩))
    | subClassEnt hk hA hB hc =>
      exact .inr (.inr ⟨hk, .inl ⟨_, _, W.det h₁ hA, W.det h₂ hB, hc⟩⟩)
    | subClassSub hk hA hB hc =>
      exact .inr (.inr ⟨hk, .inr (.inl ⟨_, _, W.det h₁ hA, W.det h₂ hB, hc⟩)⟩)
    | subJoinI hk hB hj hT hs =>
      rcases hT with rfl | rfl
      · exact .inr (.inr ⟨hk, .inr (.inr (.inl ⟨_, _, _, _, W.det h₂ hB, hj, hs⟩))⟩)
      · exact .inr (.inr ⟨hk, .inr (.inr (.inr (.inl ⟨_, _, _, _, W.det h₂ hB, hj, hs⟩)))⟩)
    | subJoinL hk hA hj hB hc hs₁ hs₂ =>
      exact .inr (.inr ⟨hk, .inr (.inr (.inr (.inr (.inl
        ⟨_, _, _, _, _, _, _, W.det h₁ hA, hj, W.det h₂ hB, hc, hs₁, hs₂⟩))))⟩)
    | subSing hk hA hs hB hc hsub =>
      exact .inr (.inr ⟨hk, .inr (.inr (.inr (.inr (.inr
        ⟨_, _, _, _, _, _, _, W.det h₁ hA, hs, W.det h₂ hB, hc, hsub⟩))))⟩)
  · rintro (hd | (⟨m, n, rfl, rfl, hmn⟩ | ⟨hk, A₁, B₁, A₂, B₂, rfl, rfl, hd, hs⟩) |
      ⟨hk, ⟨C, e, rfl, rfl, hc⟩ | ⟨C, D, rfl, rfl, hc⟩ | ⟨j, l, T₁, T₂, rfl, hj, hs⟩ |
        ⟨j, l, T₁, T₂, rfl, hj, hs⟩ | ⟨j, l, T₁, T₂, c, ls, as, rfl, hj, rfl, hc, hs₁, hs₂⟩ |
        ⟨s, l, T, b, c, ls, as, rfl, hs, rfl, hc, hsub⟩⟩)
    · exact .subConv hd
    · exact .subCum h₁ h₂ hmn
    · exact .subPi hk h₁ h₂ hd hs
    · exact .subClassEnt hk h₁ h₂ hc
    · exact .subClassSub hk h₁ h₂ hc
    · exact .subJoinI hk h₂ hj (.inl rfl) hs
    · exact .subJoinI hk h₂ hj (.inr rfl) hs
    · exact .subJoinL hk h₁ hj h₂ hc hs₁ hs₂
    · exact .subSing hk h₁ hs h₂ hc hsub

/-- The answers that are correct for an input: an inferred type is derivable, an acceptance is a
derivation, and a rejection excludes one. -/
def Answer.Correct (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) :
    Query → Answer → Prop
  | .inf Γ a, .type T => Alg E' W U k1 (.inf Γ a T)
  | .inf Γ a, .no => ∀ T, ¬ Alg E' W U k1 (.inf Γ a T)
  | .chk Γ a T, .yes => Alg E' W U k1 (.chk Γ a T)
  | .chk Γ a T, .no => ¬ Alg E' W U k1 (.chk Γ a T)
  | .chkForm Γ a T, .yes => Alg.ChkForm E' W U k1 Γ a T
  | .chkForm Γ a T, .no => ¬ Alg.ChkForm E' W U k1 Γ a T
  | .sub Γ T T', .yes => Alg E' W U k1 (.sub Γ T T')
  | .sub Γ T T', .no => ¬ Alg E' W U k1 (.sub Γ T T')
  | _, _ => False

section Correct

variable {E' : Env}

theorem Answer.Correct.inf_no {Γ : Ctx} {a : Term} {r : Answer}
    (h : Answer.Correct E' W U k1 (.inf Γ a) r) (hr : ∀ T, r ≠ .type T) :
    ∀ T, ¬ Alg E' W U k1 (.inf Γ a T) := by
  cases r with
  | type T => exact (hr T rfl).elim
  | yes => exact h.elim
  | no => exact h

theorem Answer.Correct.chk_no {Γ : Ctx} {a T : Term} {r : Answer}
    (h : Answer.Correct E' W U k1 (.chk Γ a T) r) (hr : r ≠ .yes) :
    ¬ Alg E' W U k1 (.chk Γ a T) := by
  cases r with
  | type _ => exact h.elim
  | yes => exact (hr rfl).elim
  | no => exact h

theorem Answer.Correct.sub_no {Γ : Ctx} {T T' : Term} {r : Answer}
    (h : Answer.Correct E' W U k1 (.sub Γ T T') r) (hr : r ≠ .yes) :
    ¬ Alg E' W U k1 (.sub Γ T T') := by
  cases r with
  | type _ => exact h.elim
  | yes => exact (hr rfl).elim
  | no => exact h

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

theorem ConvRun.defEq_of_true {a b : Term} (h : RuleSet.ConvRun W a b true) : S.DefEq a b :=
  (RuleSet.ConvRun.correct hS hL h).mp rfl

theorem ConvRun.not_defEq_of_false {a b : Term} (h : RuleSet.ConvRun W a b false) :
    ¬ S.DefEq a b :=
  fun hd ↦ Bool.false_ne_true ((RuleSet.ConvRun.correct hS hL h).mpr hd)

end Correct

/-! ### Programs that decide a proposition -/

/-- A program decides a proposition when it accepts exactly if the proposition holds and rejects
otherwise, the calls answered by `C`. -/
def Prog.Decides (W : S.WHStrategy) (C : Query → Answer → Prop) (p : Prog) (P : Prop) : Prop :=
  ∀ r, Eval W C p r → (r = .yes ∧ P) ∨ (r = .no ∧ ¬ P)

section Decides

variable {C : Query → Answer → Prop}

theorem Eval.orElse_inv {q : Prog} : ∀ {p : Prog} {r : Answer}, Eval W C (p.orElse q) r →
    (Eval W C p r ∧ r ≠ .no) ∨ (Eval W C p .no ∧ Eval W C q r)
  | .ret .no, _, h => .inr ⟨.ret, h⟩
  | .ret (.type _), _, h => by cases Eval.ret_inv h; exact .inl ⟨.ret, nofun⟩
  | .ret .yes, _, h => by cases Eval.ret_inv h; exact .inl ⟨.ret, nofun⟩
  | .call _ k, _, h => by
    cases h with
    | call hq hk =>
      rcases Eval.orElse_inv (p := k _) hk with ⟨h₁, hr⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨.call hq h₁, hr⟩
      · exact .inr ⟨.call hq h₁, h₂⟩
  | .whnf _ k, _, h => by
    cases h with
    | whnf hw hk =>
      rcases Eval.orElse_inv (p := k _) hk with ⟨h₁, hr⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨.whnf hw h₁, hr⟩
      · exact .inr ⟨.whnf hw h₁, h₂⟩
  | .conv _ _ k, _, h => by
    cases h with
    | conv hc hk =>
      rcases Eval.orElse_inv (p := k _) hk with ⟨h₁, hr⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨.conv hc h₁, hr⟩
      · exact .inr ⟨.conv hc h₁, h₂⟩
  | .test _ k, _, h => by
    cases h with
    | testT hp hk =>
      rcases Eval.orElse_inv (p := k _) hk with ⟨h₁, hr⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨.testT hp h₁, hr⟩
      · exact .inr ⟨.testT hp h₁, h₂⟩
    | testF hp hk =>
      rcases Eval.orElse_inv (p := k _) hk with ⟨h₁, hr⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨.testF hp h₁, hr⟩
      · exact .inr ⟨.testF hp h₁, h₂⟩

namespace Prog.Decides

theorem orElse {p q : Prog} {P Q : Prop} (hp : Prog.Decides W C p P) (hq : Prog.Decides W C q Q) :
    Prog.Decides W C (p.orElse q) (P ∨ Q) := by
  intro r h
  rcases Eval.orElse_inv h with ⟨hp', hr⟩ | ⟨hp', hq'⟩
  · rcases hp r hp' with ⟨rfl, hP⟩ | ⟨rfl, -⟩
    · exact .inl ⟨rfl, .inl hP⟩
    · exact (hr rfl).elim
  · rcases hp _ hp' with ⟨h, -⟩ | ⟨-, hnP⟩
    · cases h
    · rcases hq r hq' with ⟨rfl, hQ⟩ | ⟨rfl, hnQ⟩
      · exact .inl ⟨rfl, .inr hQ⟩
      · exact .inr ⟨rfl, fun h ↦ h.elim hnP hnQ⟩

theorem congr {p : Prog} {P Q : Prop} (hp : Prog.Decides W C p P) (h : P ↔ Q) :
    Prog.Decides W C p Q := fun r hr ↦ (hp r hr).imp (And.imp_right h.mp) (And.imp_right
      (mt h.mpr))

theorem ret_no : Prog.Decides W C (.ret .no) False :=
  fun _ h ↦ .inr ⟨Eval.ret_inv h, id⟩

theorem ret_yes : Prog.Decides W C (.ret .yes) True :=
  fun _ h ↦ .inl ⟨Eval.ret_inv h, trivial⟩

theorem testThen {p : Prop} {k : Prog} {P : Prop} (hk : Prog.Decides W C k P) :
    Prog.Decides W C (.testThen p k) (p ∧ P) := by
  intro r h
  rcases Eval.testThen_inv h with ⟨hp, hk'⟩ | ⟨hnp, rfl⟩
  · rcases hk r hk' with ⟨rfl, hP⟩ | ⟨rfl, hnP⟩
    · exact .inl ⟨rfl, hp, hP⟩
    · exact .inr ⟨rfl, fun h ↦ hnP h.2⟩
  · exact .inr ⟨rfl, fun h ↦ hnp h.1⟩

theorem convThen (hS : S.Stable) (hL : S.LevelCompat) {a b : Term} {k : Prog} {P : Prop}
    (hk : Prog.Decides W C k P) : Prog.Decides W C (.convThen a b k) (S.DefEq a b ∧ P) := by
  intro r h
  rcases Eval.convThen_inv h with ⟨hc, hk'⟩ | ⟨hc, rfl⟩
  · rcases hk r hk' with ⟨rfl, hP⟩ | ⟨rfl, hnP⟩
    · exact .inl ⟨rfl, ConvRun.defEq_of_true hS hL hc, hP⟩
    · exact .inr ⟨rfl, fun h ↦ hnP h.2⟩
  · exact .inr ⟨rfl, fun h ↦ ConvRun.not_defEq_of_false hS hL hc h.1⟩

end Prog.Decides

end Decides

/-! ### The procedure answers correctly -/

section CheckerCorrect

variable {E' : Env} (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

theorem checker_correct_inf {Γ : Ctx} {a : Term} {r : Answer}
    (h : Eval W (Answer.Correct E' W U k1) (checker E' U k1 (.inf Γ a)) r) :
    Answer.Correct E' W U k1 (.inf Γ a) r := by
  cases a with
  | bvar i =>
    simp only [checker] at h
    cases hl : Γ.lookup? i with
    | some A =>
      simp only [hl] at h
      cases Eval.ret_inv h
      exact .var (Ctx.lookup?_iff.mp hl)
    | none =>
      simp only [hl] at h
      cases Eval.ret_inv h
      intro T hT
      cases hT with
      | var hl' => rw [Ctx.lookup?_iff.mpr hl'] at hl; cases hl
  | sort ℓ =>
    rcases Eval.testThen_inv h with ⟨hℓ, h⟩ | ⟨hℓ, rfl⟩
    · cases Eval.ret_inv h; exact .sort hℓ
    · intro T hT; cases hT with | sort hℓ' => exact hℓ hℓ'
  | const c ls =>
    simp only [checker] at h
    cases hc : E'.type? c with
    | none =>
      simp only [hc] at h
      cases Eval.ret_inv h
      intro T hT
      cases hT with | const hc' => rw [hc] at hc'; cases hc'
    | some mA =>
      obtain ⟨m, A⟩ := mA
      simp only [hc] at h
      rcases Eval.testThen_inv h with ⟨⟨hlen, hls⟩, h⟩ | ⟨hp, rfl⟩
      · cases Eval.ret_inv h; exact .const hc hlen hls
      · intro T hT
        cases hT with
        | const hc' hlen hls => rw [hc] at hc'; cases hc'; exact hp ⟨hlen, hls⟩
  | pi A B =>
    rcases Eval.inferThen_inv h with ⟨C₁, hC₁, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | piF hA _ _ _ => exact hr'.inf_no hne _ hA
    rcases Eval.whSort_inv h with ⟨ℓ₁, hn₁, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · intro T hT
      cases hT with
      | piF hA hD₁ _ _ => cases Alg.inf_det hC₁ hA; exact hne _ (W.det hw hD₁)
    rcases Eval.inferThen_inv h with ⟨C₂, hC₂, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | piF _ _ hB _ => exact hr'.inf_no hne _ hB
    rcases Eval.whSort_inv h with ⟨ℓ₂, hn₂, h⟩ | ⟨w, hw, hne, rfl⟩
    · cases Eval.ret_inv h; exact .piF hC₁ hn₁ hC₂ hn₂
    · intro T hT
      cases hT with
      | piF _ _ hB hD₂ => cases Alg.inf_det hC₂ hB; exact hne _ (W.det hw hD₂)
  | sigma A B =>
    rcases Eval.inferThen_inv h with ⟨C₁, hC₁, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | sigmaF hA _ _ _ => exact hr'.inf_no hne _ hA
    rcases Eval.whSort_inv h with ⟨ℓ₁, hn₁, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · intro T hT
      cases hT with
      | sigmaF hA hD₁ _ _ => cases Alg.inf_det hC₁ hA; exact hne _ (W.det hw hD₁)
    rcases Eval.inferThen_inv h with ⟨C₂, hC₂, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | sigmaF _ _ hB _ => exact hr'.inf_no hne _ hB
    rcases Eval.whSort_inv h with ⟨ℓ₂, hn₂, h⟩ | ⟨w, hw, hne, rfl⟩
    · cases Eval.ret_inv h; exact .sigmaF hC₁ hn₁ hC₂ hn₂
    · intro T hT
      cases hT with
      | sigmaF _ _ hB hD₂ => cases Alg.inf_det hC₂ hB; exact hne _ (W.det hw hD₂)
  | lam A b =>
    rcases Eval.inferThen_inv h with ⟨C, hC, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | infLam hA _ _ => exact hr'.inf_no hne _ hA
    rcases Eval.whSort_inv h with ⟨ℓ, hn, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · intro T hT
      cases hT with
      | infLam hA hD _ => cases Alg.inf_det hC hA; exact hne _ (W.det hw hD)
    rcases Eval.inferThen_inv h with ⟨B, hB, h⟩ | ⟨r', hr', hne, rfl⟩
    · cases Eval.ret_inv h; exact .infLam hC hn hB
    · intro T hT; cases hT with | infLam _ _ hb => exact hr'.inf_no hne _ hb
  | app f a =>
    rcases Eval.inferThen_inv h with ⟨C, hC, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | infApp hf _ _ => exact hr'.inf_no hne _ hf
    rcases Eval.whPi_inv h with ⟨A, B, hn, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · intro T hT
      cases hT with
      | infApp hf hD _ => cases Alg.inf_det hC hf; exact hne _ _ (W.det hw hD)
    rcases Eval.yesThen_inv h with ⟨ha, h⟩ | ⟨r', hr', hne, rfl⟩
    · cases Eval.ret_inv h; exact .infApp hC hn ha
    · intro T hT
      cases hT with
      | infApp hf hD ha' =>
        cases Alg.inf_det hC hf; cases W.det hn hD; exact hr'.chk_no hne ha'
  | fst p =>
    rcases Eval.inferThen_inv h with ⟨C, hC, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | infFst hp _ => exact hr'.inf_no hne _ hp
    rcases Eval.whSigma_inv h with ⟨A, B, hn, h⟩ | ⟨w, hw, hne, rfl⟩
    · cases Eval.ret_inv h; exact .infFst hC hn
    · intro T hT
      cases hT with
      | infFst hp hD => cases Alg.inf_det hC hp; exact hne _ _ (W.det hw hD)
  | snd p =>
    rcases Eval.inferThen_inv h with ⟨C, hC, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | infSnd hp _ => exact hr'.inf_no hne _ hp
    rcases Eval.whSigma_inv h with ⟨A, B, hn, h⟩ | ⟨w, hw, hne, rfl⟩
    · cases Eval.ret_inv h; exact .infSnd hC hn
    · intro T hT
      cases hT with
      | infSnd hp hD => cases Alg.inf_det hC hp; exact hne _ _ (W.det hw hD)
  | ident A a b =>
    rcases Eval.inferThen_inv h with ⟨C, hC, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | idF hA _ _ _ => exact hr'.inf_no hne _ hA
    rcases Eval.whSort_inv h with ⟨ℓ, hn, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · intro T hT
      cases hT with
      | idF hA hD _ _ => cases Alg.inf_det hC hA; exact hne _ (W.det hw hD)
    rcases Eval.yesThen_inv h with ⟨ha, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | idF _ _ ha' _ => exact hr'.chk_no hne ha'
    rcases Eval.yesThen_inv h with ⟨hb, h⟩ | ⟨r', hr', hne, rfl⟩
    · cases Eval.ret_inv h; exact .idF hC hn ha hb
    · intro T hT; cases hT with | idF _ _ _ hb' => exact hr'.chk_no hne hb'
  | jelim a C d b p =>
    rcases Eval.inferThen_inv h with ⟨T, hT, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro X hX; cases hX with | infJ h₁ => exact hr'.inf_no hne _ h₁
    rcases Eval.whPi_inv h with ⟨A, T₁, hn₁, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · intro X hX
      cases hX with
      | infJ h₁ h₂ => cases Alg.inf_det hT h₁; exact hne _ _ (W.det hw h₂)
    rcases Eval.whPi_inv h with ⟨T₂, T₃, hn₂, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · intro X hX
      cases hX with
      | infJ h₁ h₂ h₃ =>
        cases Alg.inf_det hT h₁; cases W.det hn₁ h₂; exact hne _ _ (W.det hw h₃)
    rcases Eval.whIdent_inv h with ⟨A', a', y', hn₃, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · intro X hX
      cases hX with
      | infJ h₁ h₂ h₃ h₄ =>
        cases Alg.inf_det hT h₁; cases W.det hn₁ h₂; cases W.det hn₂ h₃
        exact hne _ _ _ (W.det hw h₄)
    rcases Eval.whSort_inv h with ⟨v, hn₄, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · intro X hX
      cases hX with
      | infJ h₁ h₂ h₃ h₄ h₅ =>
        cases Alg.inf_det hT h₁; cases W.det hn₁ h₂; cases W.det hn₂ h₃; cases W.det hn₃ h₄
        exact hne _ (W.det hw h₅)
    have inv : ∀ {X : Term}, Alg E' W U k1 (.inf Γ (jelim a C d b p) X) →
        S.DefEq A' A.lift ∧ S.DefEq y' (bvar 0) ∧ Alg E' W U k1 (.chk Γ a A) ∧
        S.DefEq a' a.erase.lift ∧ Alg E' W U k1 (.chk Γ b A) ∧
        Alg E' W U k1 (.chk Γ d (app (app C.erase a.erase) (.refl a.erase))) ∧
        Alg E' W U k1 (.chk Γ p (ident A a.erase b.erase)) := by
      intro X hX
      cases hX with
      | infJ h₁ h₂ h₃ h₄ _ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ =>
        cases Alg.inf_det hT h₁; cases W.det hn₁ h₂; cases W.det hn₂ h₃; cases W.det hn₃ h₄
        exact ⟨h₆, h₇, h₈, h₉, h₁₁, h₁₀, h₁₂⟩
    rcases Eval.convThen_inv h with ⟨hc₁, h⟩ | ⟨hc₁, rfl⟩
    swap
    · intro X hX; exact ConvRun.not_defEq_of_false hS hL hc₁ (inv hX).1
    rcases Eval.convThen_inv h with ⟨hc₂, h⟩ | ⟨hc₂, rfl⟩
    swap
    · intro X hX; exact ConvRun.not_defEq_of_false hS hL hc₂ (inv hX).2.1
    rcases Eval.yesThen_inv h with ⟨ha, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro X hX; exact hr'.chk_no hne (inv hX).2.2.1
    rcases Eval.convThen_inv h with ⟨hc₃, h⟩ | ⟨hc₃, rfl⟩
    swap
    · intro X hX; exact ConvRun.not_defEq_of_false hS hL hc₃ (inv hX).2.2.2.1
    rcases Eval.yesThen_inv h with ⟨hb, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro X hX; exact hr'.chk_no hne (inv hX).2.2.2.2.1
    rcases Eval.yesThen_inv h with ⟨hd, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro X hX; exact hr'.chk_no hne (inv hX).2.2.2.2.2.1
    rcases Eval.yesThen_inv h with ⟨hp, h⟩ | ⟨r', hr', hne, rfl⟩
    · cases Eval.ret_inv h
      exact .infJ hT hn₁ hn₂ hn₃ hn₄ (ConvRun.defEq_of_true hS hL hc₁)
        (ConvRun.defEq_of_true hS hL hc₂) ha (ConvRun.defEq_of_true hS hL hc₃) hd hb hp
    · intro X hX; exact hr'.chk_no hne (inv hX).2.2.2.2.2.2
  | ann a A =>
    rcases Eval.inferThen_inv h with ⟨C, hC, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | infAnn hA _ _ => exact hr'.inf_no hne _ hA
    rcases Eval.whSort_inv h with ⟨ℓ, hn, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · intro T hT
      cases hT with
      | infAnn hA hD _ => cases Alg.inf_det hC hA; exact hne _ (W.det hw hD)
    rcases Eval.yesThen_inv h with ⟨ha, h⟩ | ⟨r', hr', hne, rfl⟩
    · cases Eval.ret_inv h; exact .infAnn hC hn ha
    · intro T hT; cases hT with | infAnn _ _ ha' => exact hr'.chk_no hne ha'
  | pair a b => cases Eval.ret_inv h; intro T hT; cases hT
  | refl a => cases Eval.ret_inv h; intro T hT; cases hT
  | recEmpty _ => cases Eval.ret_inv h; intro T hT; cases hT
  | recCons _ _ _ => cases Eval.ret_inv h; intro T hT; cases hT
  | rvalEmpty => cases Eval.ret_inv h; intro T hT; cases hT
  | rvalCons _ _ _ => cases Eval.ret_inv h; intro T hT; cases hT
  | proj _ _ => cases Eval.ret_inv h; intro T hT; cases hT

omit hS hL in
theorem checker_correct_chk {Γ : Ctx} {a C : Term} {r : Answer}
    (h : Eval W (Answer.Correct E' W U k1) (checker E' U k1 (.chk Γ a C)) r) :
    Answer.Correct E' W U k1 (.chk Γ a C) r := by
  simp only [checker] at h
  cases h with
  | call hq hk =>
    rename_i r'
    cases r' with
    | yes => cases Eval.ret_inv hk; exact Alg.chk_iff_form.mpr (.inl hq)
    | type _ => exact hq.elim
    | no =>
      rcases Eval.inferThen_inv hk with ⟨A, hA, hk⟩ | ⟨r'', hr'', hne, rfl⟩
      · rcases Eval.yesThen_inv hk with ⟨hs, hk⟩ | ⟨r₃, hr₃, hne₃, rfl⟩
        · cases Eval.ret_inv hk; exact .chkSub hA hs
        · intro hc
          rcases Alg.chk_iff_form.mp hc with hf | ⟨A', ha', hs'⟩
          · exact hq hf
          · cases Alg.inf_det hA ha'; exact hr₃.sub_no hne₃ hs'
      · intro hc
        rcases Alg.chk_iff_form.mp hc with hf | ⟨A', ha', -⟩
        · exact hq hf
        · exact hr''.inf_no hne _ ha'

/-- The program of the checking rule for the form of the term decides it. -/
theorem checkerIntro_decides {Γ : Ctx} {a C : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (checkerIntro Γ a C)
      (Alg.ChkIntro E' W U k1 Γ a C) := by
  intro r h
  cases a with
  | lam A b =>
    rcases Eval.whPi_inv h with ⟨A', B, hn, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, _, _, hn', -⟩; exact hne _ _ (W.det hw hn')
    rcases Eval.inferThen_inv h with ⟨D, hD, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, _, _, -, hA, -⟩; exact hr'.inf_no hne _ hA
    rcases Eval.whSort_inv h with ⟨ℓ, hnD, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, _, _, -, hA, hnD', -⟩
      cases Alg.inf_det hD hA; exact hne _ (W.det hw hnD')
    rcases Eval.convThen_inv h with ⟨hc, h⟩ | ⟨hc, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, _, _, hn', -, -, hAA', -⟩
      cases W.det hn hn'; exact ConvRun.not_defEq_of_false hS hL hc hAA'
    rcases Eval.yesThen_inv h with ⟨hb, h⟩ | ⟨r', hr', hne, rfl⟩
    · cases Eval.ret_inv h
      exact .inl ⟨rfl, A', B, D, ℓ, hn, hD, hnD, ConvRun.defEq_of_true hS hL hc, hb⟩
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, _, _, hn', -, -, -, hb'⟩
      cases W.det hn hn'; exact hr'.chk_no hne hb'
  | pair a b =>
    rcases Eval.whSigma_inv h with ⟨A, B, hn, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, hn', -⟩; exact hne _ _ (W.det hw hn')
    rcases Eval.yesThen_inv h with ⟨ha, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, hn', ha', -⟩; cases W.det hn hn'; exact hr'.chk_no hne ha'
    rcases Eval.yesThen_inv h with ⟨hb, h⟩ | ⟨r', hr', hne, rfl⟩
    · cases Eval.ret_inv h; exact .inl ⟨rfl, A, B, hn, ha, hb⟩
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, hn', -, hb'⟩; cases W.det hn hn'; exact hr'.chk_no hne hb'
  | refl a =>
    rcases Eval.whIdent_inv h with ⟨A, x, y, hn, h⟩ | ⟨w, hw, hne, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, _, hn', -⟩; exact hne _ _ _ (W.det hw hn')
    rcases Eval.yesThen_inv h with ⟨ha, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, _, hn', ha', -⟩; cases W.det hn hn'; exact hr'.chk_no hne ha'
    rcases Eval.convThen_inv h with ⟨hx, h⟩ | ⟨hx, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, _, hn', -, hx', -⟩
      cases W.det hn hn'; exact ConvRun.not_defEq_of_false hS hL hx hx'
    rcases Eval.convThen_inv h with ⟨hy, h⟩ | ⟨hy, rfl⟩
    · cases Eval.ret_inv h
      exact .inl ⟨rfl, A, x, y, hn, ha, ConvRun.defEq_of_true hS hL hx,
        ConvRun.defEq_of_true hS hL hy⟩
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, _, hn', -, -, hy'⟩
      cases W.det hn hn'; exact ConvRun.not_defEq_of_false hS hL hy hy'
  | _ =>
    change Eval W _ (.ret .no) r at h
    cases Eval.ret_inv h
    exact .inr ⟨rfl, fun h' ↦ h'⟩



omit hS hL in
theorem Prog.Decides.yesThen_chk {Γ : Ctx} {a T : Term} {k : Prog} {P : Prop}
    (hk : Prog.Decides W (Answer.Correct E' W U k1) k P) :
    Prog.Decides W (Answer.Correct E' W U k1) (.yesThen (.chk Γ a T) k)
      (Alg E' W U k1 (.chk Γ a T) ∧ P) := by
  intro r h
  rcases Eval.yesThen_inv h with ⟨hq, hk'⟩ | ⟨r', hr', hne, rfl⟩
  · rcases hk r hk' with ⟨rfl, hP⟩ | ⟨rfl, hnP⟩
    · exact .inl ⟨rfl, hq, hP⟩
    · exact .inr ⟨rfl, fun h ↦ hnP h.2⟩
  · exact .inr ⟨rfl, fun h ↦ hr'.chk_no hne h.1⟩

omit hS hL in
theorem Prog.Decides.yesThen_sub {Γ : Ctx} {A B : Term} {k : Prog} {P : Prop}
    (hk : Prog.Decides W (Answer.Correct E' W U k1) k P) :
    Prog.Decides W (Answer.Correct E' W U k1) (.yesThen (.sub Γ A B) k)
      (Alg E' W U k1 (.sub Γ A B) ∧ P) := by
  intro r h
  rcases Eval.yesThen_inv h with ⟨hq, hk'⟩ | ⟨r', hr', hne, rfl⟩
  · rcases hk r hk' with ⟨rfl, hP⟩ | ⟨rfl, hnP⟩
    · exact .inl ⟨rfl, hq, hP⟩
    · exact .inr ⟨rfl, fun h ↦ hnP h.2⟩
  · exact .inr ⟨rfl, fun h ↦ hr'.sub_no hne h.1⟩

omit hS hL in
/-- A weak-head normal form decides the matching against a pattern: on a match the program of
the pattern decides, and otherwise no witness exists. -/
theorem Prog.Decides.whnf {t : Term} {k : Term → Prog} {P : Prop}
    (hk : ∀ w, W.nf t w → Prog.Decides W (Answer.Correct E' W U k1) (k w) P) :
    Prog.Decides W (Answer.Correct E' W U k1) (.whnf t k) P := by
  intro r h
  cases h with
  | whnf hw hk' => exact hk _ hw r hk'

theorem chkSingProg_decides {Γ : Ctx} {a C : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (chkSingProg E' Γ a C)
      (Alg.ChkSingP E' W U k1 Γ a C) := by
  refine Prog.Decides.whnf fun w hw ↦ ?_
  split
  · refine (Prog.Decides.testThen (Prog.Decides.yesThen_chk
      (Prog.Decides.convThen hS hL Prog.Decides.ret_yes))).congr ⟨?_, ?_⟩
    · rintro ⟨hs, ha, hab, -⟩
      exact ⟨_, _, _, _, hw, hs, ha, hab⟩
    · rintro ⟨s', l', T', b', hn', hs', ha', hab'⟩
      have he := W.det hw hn'
      simp only [mkSing, app.injEq, const.injEq, List.cons.injEq] at he
      obtain ⟨⟨⟨rfl, rfl, -⟩, rfl⟩, rfl⟩ := he
      exact ⟨hs', ha', hab', trivial⟩
  · rename_i hne
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨s', l', T', b', hn', -⟩
    exact hne s' l' T' b' (W.det hw hn')

omit hS hL in
theorem chkJoinProg_decides {Γ : Ctx} {a C : Term} {first : Bool} :
    Prog.Decides W (Answer.Correct E' W U k1) (chkJoinProg E' Γ a C first)
      (Alg.ChkJoinP E' W U k1 Γ a C first) := by
  refine Prog.Decides.whnf fun w hw ↦ ?_
  split
  · refine (Prog.Decides.testThen (Prog.Decides.yesThen_chk Prog.Decides.ret_yes)).congr ⟨?_, ?_⟩
    · rintro ⟨hj, ha, -⟩
      exact ⟨_, _, _, _, hw, hj, ha⟩
    · rintro ⟨j', l', T₁', T₂', hn', hj', ha'⟩
      have he := W.det hw hn'
      simp only [mkJoin, app.injEq, const.injEq, List.cons.injEq] at he
      obtain ⟨⟨⟨rfl, rfl, -⟩, rfl⟩, rfl⟩ := he
      exact ⟨hj', ha', trivial⟩
  · rename_i hne
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨j', l', T₁', T₂', hn', -⟩
    exact hne j' l' T₁' T₂' (W.det hw hn')

theorem chkKGProg_decides {Γ : Ctx} {a C : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (chkKGProg E' k1 Γ a C)
      (k1 = true ∧ (Alg.ChkSingP E' W U k1 Γ a C ∨ Alg.ChkJoinP E' W U k1 Γ a C true ∨
        Alg.ChkJoinP E' W U k1 Γ a C false)) := by
  cases k1 with
  | true =>
    exact (chkSingProg_decides hS hL |>.orElse (chkJoinProg_decides |>.orElse
      chkJoinProg_decides)).congr ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩
  | false => exact Prog.Decides.ret_no.congr ⟨False.elim, fun h ↦ nomatch h.1⟩

theorem checker_correct_form {Γ : Ctx} {a C : Term} {r : Answer}
    (h : Eval W (Answer.Correct E' W U k1) (checker E' U k1 (.chkForm Γ a C)) r) :
    Answer.Correct E' W U k1 (.chkForm Γ a C) r := by
  rcases ((checkerIntro_decides hS hL).orElse (chkKGProg_decides hS hL)) r h with
    ⟨rfl, hP⟩ | ⟨rfl, hnP⟩
  · exact hP
  · exact hnP

theorem subStructProg_decides {Γ : Ctx} {w₁ w₂ : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (subStructProg k1 Γ w₁ w₂)
      (Alg.SubStruct E' W U k1 Γ w₁ w₂) := by
  unfold subStructProg
  split
  · refine (Prog.Decides.testThen Prog.Decides.ret_yes).congr ⟨?_, ?_⟩
    · rintro ⟨hmn, -⟩
      exact .inl ⟨_, _, rfl, rfl, hmn⟩
    · rintro (⟨m', n', h₁, h₂, hmn⟩ | ⟨-, _, _, _, _, h₁, -⟩)
      · cases h₁; cases h₂; exact ⟨hmn, trivial⟩
      · cases h₁
  · refine (Prog.Decides.convThen hS hL (Prog.Decides.yesThen_sub Prog.Decides.ret_yes)).congr
      ⟨?_, ?_⟩
    · rintro ⟨hd, hs, -⟩
      exact .inr ⟨rfl, _, _, _, _, rfl, rfl, hd, hs⟩
    · rintro (⟨_, _, h₁, -⟩ | ⟨-, A₁', B₁', A₂', B₂', h₁, h₂, hd, hs⟩)
      · cases h₁
      · cases h₁; cases h₂; exact ⟨hd, hs, trivial⟩
  · rename_i hns hnp
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro (⟨m, n, rfl, rfl, -⟩ | ⟨hk, _, _, _, _, rfl, rfl, -⟩)
    · exact hns m n rfl rfl
    · exact hnp _ _ _ _ rfl rfl hk

omit hS hL in
theorem subClassEntProg_decides {w₁ w₂ : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (subClassEntProg E' w₁ w₂)
      (∃ C e, w₁ = Term.const C [] ∧ w₂ = Term.const e [] ∧ E'.KGClass E'.rules C e) := by
  unfold subClassEntProg
  split
  · refine (Prog.Decides.testThen Prog.Decides.ret_yes).congr ⟨?_, ?_⟩
    · rintro ⟨hc, -⟩; exact ⟨_, _, rfl, rfl, hc⟩
    · rintro ⟨C', e', h₁, h₂, hc⟩; cases h₁; cases h₂; exact ⟨hc, trivial⟩
  · rename_i hne
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨C, e, rfl, rfl, -⟩
    exact hne C e rfl rfl

omit hS hL in
theorem subClassSubProg_decides {w₁ w₂ : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (subClassSubProg E' w₁ w₂)
      (∃ C D, w₁ = Term.const C [] ∧ w₂ = Term.const D [] ∧ E'.KGAnc E'.rules C D) := by
  unfold subClassSubProg
  split
  · refine (Prog.Decides.testThen Prog.Decides.ret_yes).congr ⟨?_, ?_⟩
    · rintro ⟨hc, -⟩; exact ⟨_, _, rfl, rfl, hc⟩
    · rintro ⟨C', D', h₁, h₂, hc⟩; cases h₁; cases h₂; exact ⟨hc, trivial⟩
  · rename_i hne
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨C, D, rfl, rfl, -⟩
    exact hne C D rfl rfl

omit hS hL in
theorem subJoinIProg_decides {Γ : Ctx} {A w₂ : Term} {first : Bool} :
    Prog.Decides W (Answer.Correct E' W U k1) (subJoinIProg E' Γ A w₂ first)
      (∃ j l T₁ T₂, w₂ = mkJoin j l T₁ T₂ ∧ E'.KGJoin E'.rules j ∧
        Alg E' W U k1 (.sub Γ A (bif first then T₁ else T₂))) := by
  unfold subJoinIProg
  split
  · refine (Prog.Decides.testThen (Prog.Decides.yesThen_sub Prog.Decides.ret_yes)).congr
      ⟨?_, ?_⟩
    · rintro ⟨hj, hs, -⟩; exact ⟨_, _, _, _, rfl, hj, hs⟩
    · rintro ⟨j', l', T₁', T₂', he, hj, hs⟩
      simp only [mkJoin, app.injEq, const.injEq, List.cons.injEq] at he
      obtain ⟨⟨⟨rfl, rfl, -⟩, rfl⟩, rfl⟩ := he
      exact ⟨hj, hs, trivial⟩
  · rename_i hne
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨j, l, T₁, T₂, rfl, -⟩
    exact hne j l T₁ T₂ rfl

omit hS hL in
theorem subJoinLProg_decides {Γ : Ctx} {B w₁ w₂ : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (subJoinLProg E' Γ B w₁ w₂)
      (∃ j l T₁ T₂ c ls as, w₁ = mkJoin j l T₁ T₂ ∧ E'.KGJoin E'.rules j ∧
        w₂ = Term.mkApp (Term.const c ls) as ∧ E'.KGConst E'.rules c ∧
        Alg E' W U k1 (.sub Γ T₁ B) ∧ Alg E' W U k1 (.sub Γ T₂ B)) := by
  unfold subJoinLProg
  split
  · rename_i heq
    refine (Prog.Decides.testThen (Prog.Decides.yesThen_sub (Prog.Decides.yesThen_sub
      Prog.Decides.ret_yes))).congr ⟨?_, ?_⟩
    · rintro ⟨⟨hj, hc⟩, h₁, h₂, -⟩
      exact ⟨_, _, _, _, _, _, _, rfl, hj, Term.eq_mkApp_of_headArgs heq, hc, h₁, h₂⟩
    · rintro ⟨j', l', T₁', T₂', c', ls', as', he₁, hj, rfl, hc, h₁, h₂⟩
      simp only [mkJoin, app.injEq, const.injEq, List.cons.injEq] at he₁
      obtain ⟨⟨⟨rfl, rfl, -⟩, rfl⟩, rfl⟩ := he₁
      rw [headArgs_mkApp_const] at heq
      simp only [Prod.mk.injEq, const.injEq] at heq
      obtain ⟨⟨rfl, -⟩, -⟩ := heq
      exact ⟨⟨hj, hc⟩, h₁, h₂, trivial⟩
  · rename_i hne
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨j, l, T₁, T₂, c, ls, as, rfl, -, rfl, -⟩
    exact hne _ _ _ _ _ _ _ rfl (headArgs_mkApp_const c ls as)

omit hS hL in
theorem subSingProg_decides {Γ : Ctx} {B w₁ w₂ : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (subSingProg E' Γ B w₁ w₂)
      (∃ s l T b c ls as, w₁ = mkSing s l T b ∧ E'.KGSing E'.rules s ∧
        w₂ = Term.mkApp (Term.const c ls) as ∧ E'.KGConst E'.rules c ∧
        Alg E' W U k1 (.sub Γ T B)) := by
  unfold subSingProg
  split
  · rename_i heq
    refine (Prog.Decides.testThen (Prog.Decides.yesThen_sub Prog.Decides.ret_yes)).congr
      ⟨?_, ?_⟩
    · rintro ⟨⟨hs, hc⟩, h₁, -⟩
      exact ⟨_, _, _, _, _, _, _, rfl, hs, Term.eq_mkApp_of_headArgs heq, hc, h₁⟩
    · rintro ⟨s', l', T', b', c', ls', as', he₁, hs, rfl, hc, h₁⟩
      simp only [mkSing, app.injEq, const.injEq, List.cons.injEq] at he₁
      obtain ⟨⟨⟨rfl, rfl, -⟩, rfl⟩, rfl⟩ := he₁
      rw [headArgs_mkApp_const] at heq
      simp only [Prod.mk.injEq, const.injEq] at heq
      obtain ⟨⟨rfl, -⟩, -⟩ := heq
      exact ⟨⟨hs, hc⟩, h₁, trivial⟩
  · rename_i hne
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨s, l, T, b, c, ls, as, rfl, -, rfl, -⟩
    exact hne _ _ _ _ _ _ _ rfl (headArgs_mkApp_const c ls as)

omit hS hL in
theorem subKGProg_decides {Γ : Ctx} {A B w₁ w₂ : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (subKGProg E' k1 Γ A B w₁ w₂)
      (Alg.SubKG E' W U k1 Γ A B w₁ w₂) := by
  cases k1 with
  | true =>
    exact (subClassEntProg_decides.orElse (subClassSubProg_decides.orElse
      (subJoinIProg_decides.orElse (subJoinIProg_decides.orElse
      (subJoinLProg_decides.orElse subSingProg_decides))))).congr
      ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩
  | false => exact Prog.Decides.ret_no.congr ⟨False.elim, fun h ↦ nomatch h.1⟩

theorem checker_correct_sub {Γ : Ctx} {A B : Term} {r : Answer}
    (h : Eval W (Answer.Correct E' W U k1) (checker E' U k1 (.sub Γ A B)) r) :
    Answer.Correct E' W U k1 (.sub Γ A B) r := by
  simp only [checker] at h
  cases h with
  | conv hc hk =>
    rename_i c
    cases c with
    | true => cases Eval.ret_inv hk; exact .subConv (ConvRun.defEq_of_true hS hL hc)
    | false =>
      have hnc := ConvRun.not_defEq_of_false hS hL hc
      cases hk with
      | whnf hw₁ hk =>
        cases hk with
        | whnf hw₂ hk =>
          rcases ((subStructProg_decides hS hL).orElse subKGProg_decides) _ hk with
            ⟨rfl, hP⟩ | ⟨rfl, hnP⟩
          · exact (Alg.sub_iff_nf hw₁ hw₂).mpr (.inr hP)
          · intro hs
            rcases (Alg.sub_iff_nf hw₁ hw₂).mp hs with hd | hP
            · exact hnc hd
            · exact hnP hP

theorem checker_correct {q : Query} {r : Answer}
    (h : Eval W (Answer.Correct E' W U k1) (checker E' U k1 q) r) :
    Answer.Correct E' W U k1 q r := by
  cases q with
  | inf => exact checker_correct_inf hS hL h
  | chk => exact checker_correct_chk h
  | chkForm => exact checker_correct_form hS hL h
  | sub => exact checker_correct_sub hS hL h

/-- The answers of the terminating runs of the procedure for 𝒜ᵢ are correct: an inferred type
is derivable, an acceptance is a derivation, and a rejection excludes one. -/
theorem Run.correct {q : Query} {r : Answer} (h : Run W E' U k1 q r) :
    Answer.Correct E' W U k1 q r :=
  checker_correct hS hL (h.eval (checker_correct hS hL))

/-- A run of the procedure has one answer. -/
theorem Run.det {q : Query} {r r' : Answer} (h : Run W E' U k1 q r) (h' : Run W E' U k1 q r') :
    r = r' := by
  have hc := Run.correct hS hL h
  have hc' := Run.correct hS hL h'
  cases q <;> cases r <;> cases r' <;> simp only [Answer.Correct] at hc hc' <;>
    first
    | rfl
    | exact (hc' _ hc).elim
    | exact (hc _ hc').elim
    | exact (hc' hc).elim
    | exact (hc hc').elim
    | exact congrArg Answer.type (Alg.inf_det hc hc')


end CheckerCorrect

end Eigenius
