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
proposition about levels, about the class system, or about the shape of a record type, and
continues with the program for the result; `Prog.orElse` tries a second program when the first
rejects. A universe premise is read off the weak-head normal form as `AlgSort` reads it
(`Prog.whUniv`). The readings `AlgNe`, `AlgUniv`, and `AlgRecOf` are inputs of their own
(`Query.ne`, `Query.univ`, `Query.recOf`, with the programs `neProg`, `univProg`, `recOfProg`):
`A-Rec-I` for an extra field asks for the universe of the inferred type (`Prog.univThen`), and
`A-Class-Var` for the principal type of the weak-head normal form of its left side; a reading
that holds is computed, the run on its input terminates with what is read (`Run.of_algNe`,
`Run.of_algUniv`, `Run.of_algRecOf`). The reading of the right side of `A-Join-L` as graph data
(`AlgJoinTarget`) is an input too (`Query.data`, the program `dataProg`), since it recurs through
the weak-head normal forms of the type a singleton is formed over and of the components of a
record type; its program decides the reading (`dataProg_decides`), and a reading that holds is
accepted (`Run.of_algJoinTarget`). The checking rules other than `A-Chk-Sub` are an input of
their own (`Query.chkForm`): the rule for the form of the term (`checkerIntro`), then, in 𝒜₁,
`A-Rec-I` and the rule for a declared class (`chkRecProg`), `A-Chk-Sing`, and `A-Chk-Join` with
either component (`chkKGProg`), so that checking tries them before `A-Chk-Sub`. Subsumption tries
`A-Sub-Conv`, then `A-Sub-Cum` and `A-Sub-Π` (`subStructProg`), then the rules of Chapter 5 in
the order of `fig:checking-alg-kg`, the rules for `Class`, `A-Rec-Sub`, and `A-Ref-Sub`
(`subKGProg`). `A-Rec-Sub` compares the fields of the right record type in order
(`subRecFields`), each with the field of the left record type that has its label, over the
telescope of the left record type; `A-Ref-Sub` reads each side as an iterated refinement, layer
by layer, by an input of its own (`Query.refs`, the reading `AlgRefs`), whose answer is the
refinement of the record type by the classes read (`Term.refs?`).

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
  | .jelim _ _ _ _ _, _, h | .ann _ _, _, h | .recEmpty _, _, h | .recCons _ _ _, _, h
  | .rvalEmpty, _, h | .rvalCons _ _ _, _, h | .proj _ _, _, h => by cases h

/-! ### Record and refinement types read by the procedure -/

/-- The index and the type of the field with a label in a list of record fields. -/
def Term.fieldAt? (l : Name) : List (Name × Term) → Option (Nat × Term)
  | [] => none
  | (k, A) :: fs => if k = l then some (0, A) else (fieldAt? l fs).map fun p ↦ (p.1 + 1, p.2)

/-- The field that `Term.fieldAt?` finds is a field with the label. -/
theorem Term.fieldAt?_some {l : Name} : ∀ {fs : List (Name × Term)} {i : Nat} {A : Term},
    fieldAt? l fs = some (i, A) → fs[i]? = some (l, A)
  | (k, B) :: fs, i, A, h => by
    simp only [fieldAt?] at h
    split at h
    · rename_i hk
      cases h
      simp [hk]
    · obtain ⟨⟨i', A'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
      cases he
      simpa using Term.fieldAt?_some h'

/-- `Term.fieldAt?` finds no field only when no field has the label. -/
theorem Term.fieldAt?_none {l : Name} : ∀ {fs : List (Name × Term)},
    fieldAt? l fs = none → l ∉ fs.map Prod.fst
  | [], _ => by simp
  | (k, B) :: fs, h => by
    simp only [fieldAt?] at h
    split at h
    · cases h
    · rename_i hk
      have := Term.fieldAt?_none (Option.map_eq_none_iff.mp h)
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun e ↦ hk e.symm, this⟩

/-- Among fields with distinct labels, `Term.fieldAt?` finds every field. -/
theorem Term.fieldAt?_of_getElem? {l : Name} : ∀ {fs : List (Name × Term)} {i : Nat} {A : Term},
    (fs.map Prod.fst).Nodup → fs[i]? = some (l, A) → fieldAt? l fs = some (i, A)
  | (k, B) :: fs, 0, A, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [fieldAt?]
  | (k, B) :: fs, i + 1, A, hnd, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hmem : l ∈ fs.map Prod.fst :=
      List.mem_map.mpr ⟨(l, A), List.mem_of_getElem? h, rfl⟩
    have hk : ¬ k = l := fun e ↦ hnd.1 (e ▸ hmem)
    simp [fieldAt?, hk, Term.fieldAt?_of_getElem? hnd.2 h]

/-- The level `w` of a universe `Sort (w + 2)`, the universe of the record types at `w`. -/
def Term.recSortLevel? : Term → Option Level
  | sort (.succ (.succ w)) => some w
  | _ => none

/-- `Term.recSortLevel?` reads exactly the universes `Sort (w + 2)`. -/
theorem Term.recSortLevel?_eq_some {T : Term} {w : Level} :
    T.recSortLevel? = some w ↔ T = sort (.succ (.succ w)) := by
  constructor
  · intro h
    unfold Term.recSortLevel? at h
    split at h
    · cases h; rfl
    · cases h
  · rintro rfl; rfl

/-- A record type has its level and its fields. -/
theorem Term.IsRecTy.recFields? {R : Term} {w : Level} (h : R.IsRecTy w) :
    ∃ fs, R.recFields? = some (w, fs) := by
  obtain ⟨fs, rfl, -⟩ := h.exists_mkRecTy
  exact ⟨fs, Term.recFields?_mkRecTy w fs⟩

/-- The refinement of a term of the shape of a record type by a nonempty list of classes, read
off a term: the refinement former, its level, the refined term, and the classes, the outermost
first. -/
def Term.refs? : Term → Option (Name × Level × Term × List Name)
  | app (app (const r [l]) X) (const C []) =>
    match refs? X with
    | some (r', l', R, cs) => if r' = r ∧ l' = l then some (r, l, R, C :: cs) else none
    | none => if X.recFields?.isSome then some (r, l, X, [C]) else none
  | _ => none

/-- What `Term.refs?` reads is an iterated refinement. -/
theorem Term.refs?_some : ∀ (t : Term) {r : Name} {l : Level} {R : Term} {cs : List Name},
    t.refs? = some (r, l, R, cs) → t = mkRefs r l R cs ∧ cs ≠ [] ∧ R.recFields?.isSome := by
  intro t
  fun_induction Term.refs? t with
  | case1 r₀ l₀ X C r' l' R' cs' hX hc ih =>
    intro r l R cs h
    cases h
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨rfl, -, hR⟩ := ih hX
    exact ⟨rfl, by simp, hR⟩
  | case2 => intro r l R cs h; cases h
  | case3 r₀ l₀ X C hX hR =>
    intro r l R cs h
    cases h
    exact ⟨rfl, by simp, hR⟩
  | case4 => intro r l R cs h; cases h
  | case5 => intro r l R cs h; cases h

/-- `Term.refs?` reads every iterated refinement of a term of the shape of a record type by a
nonempty list of classes. -/
theorem Term.refs?_mkRefs {r : Name} {l : Level} {R : Term} (hR : R.recFields?.isSome) :
    ∀ {cs : List Name}, cs ≠ [] → (mkRefs r l R cs).refs? = some (r, l, R, cs)
  | [C], _ => by
    have hn : R.refs? = none := by
      cases R <;> simp [recFields?] at hR <;> simp [refs?]
    simp [mkRefs, mkRef, refs?, hn, hR]
  | C :: C' :: cs, _ => by
    have ih := Term.refs?_mkRefs (r := r) (l := l) hR (cs := C' :: cs) (by simp)
    rw [mkRefs, mkRef, refs?, ih]
    simp

/-- The weak-head normal form of a graph type (`def:kg-graph-type`): a constant of a class
system applied to arguments, or a record type. -/
def Term.GraphNf (E' : Env) (w : Term) : Prop :=
  (∃ c ls as, w = mkApp (const c ls) as ∧ E'.KGConst E'.rules c) ∨ ∃ v, w.IsRecTy v

/-- The reading of a graph type by `AlgGraph`, at the weak-head normal form of the type. -/
theorem AlgGraph.iff_nf {E' : Env} {S : RuleSet} {W : S.WHStrategy} {B w : Term}
    (h : W.nf B w) : AlgGraph E' W B ↔ w.GraphNf E' := by
  constructor
  · rintro (⟨c, ls, as, hn, hc⟩ | ⟨R, v, hn, hR⟩)
    · exact .inl ⟨c, ls, as, W.det h hn, hc⟩
    · exact .inr ⟨v, by rw [W.det h hn]; exact hR⟩
  · rintro (⟨c, ls, as, rfl, hc⟩ | ⟨v, hR⟩)
    · exact .inl ⟨c, ls, as, h, hc⟩
    · exact .inr ⟨w, v, h, hR⟩

/-- The components of a term of the shape of a refinement. -/
theorem Term.mkRef_inj {r r' : Name} {l l' : Level} {A A' C C' : Term}
    (h : app (app (const r [l]) A) C = mkRef r' l' A' C') :
    r = r' ∧ l = l' ∧ A = A' ∧ C = C' := by
  simp only [mkRef, app.injEq, const.injEq, List.cons.injEq, and_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- A type whose weak-head normal form has the shape of a refinement is read by `AlgRefs` with
at least one class. -/
theorem AlgRefs.ne_nil_of_nf {E' : Env} {S : RuleSet} {W : S.WHStrategy} {r r' : Name}
    {l l' : Level} {A R X c : Term} {cs : List Name} (h : AlgRefs E' W r l A R cs)
    (hn : W.nf A (app (app (const r' [l']) X) c)) : cs ≠ [] := by
  cases h with
  | base hn₀ hR => cases W.det hn hn₀; cases hR
  | step => exact List.cons_ne_nil _ _

/-- The weak-head normal form of a type that `AlgRefs` reads with at least one class is a
refinement by the former, at an equivalent level. -/
theorem AlgRefs.nf_shape {E' : Env} {S : RuleSet} {W : S.WHStrategy} {r r' : Name}
    {l l' : Level} {A R X c : Term} {cs : List Name} (h : AlgRefs E' W r l A R cs)
    (hcs : cs ≠ []) (hn : W.nf A (app (app (const r' [l']) X) c)) : r' = r ∧ l' ≈ l := by
  cases h with
  | base => exact absurd rfl hcs
  | step hn₀ hl₀ _ _ _ =>
    obtain ⟨rfl, rfl, -, -⟩ := Term.mkRef_inj (W.det hn hn₀)
    exact ⟨rfl, hl₀⟩

/-- The inputs of the procedure: inference of a term in a context, checking against a type,
the checking rule for the form of the term alone, subsumption between two types, the reading of
a type as an iterated refinement by a refinement former at a level (`AlgRefs`), the principal
type of a weak-head neutral in a context (`AlgNe`), the universe of a type in a context
(`AlgUniv`), the record type under the singleton layers of a type (`AlgRecOf`), and the reading
of a type as graph data, the target of `A-Join-L` (`AlgJoinTarget`). -/
inductive Query where
  | inf (Γ : Ctx) (a : Term)
  | chk (Γ : Ctx) (a T : Term)
  | chkForm (Γ : Ctx) (a T : Term)
  | sub (Γ : Ctx) (T T' : Term)
  | refs (r : Name) (l : Level) (A : Term)
  | ne (Γ : Ctx) (n : Term)
  | univ (Γ : Ctx) (T : Term)
  | recOf (C : Term)
  | data (B : Term)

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

/-- Read a universe premise as `AlgSort` does: match the weak-head normal form against `Sort ℓ`
or, in 𝒜₁, against the class universe `Class`, read at level `1`. -/
def whUniv (E' : Env) (k1 : Bool) (t : Term) (k : Level → Prog) : Prog :=
  .whnf t fun
    | sort ℓ => k ℓ
    | const cls [] => .testThen (k1 = true ∧ E'.KGCls E'.rules cls) (k (.succ .zero))
    | _ => .ret .no

/-- Read the universe of a type as `AlgUniv` does, by the input for it (`Query.univ`), whose
answer is the universe at the level read. -/
def univThen (Γ : Ctx) (T : Term) (k : Level → Prog) : Prog :=
  .inferThen (.univ Γ T) fun | sort u => k u | _ => .ret .no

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
def checkerIntro (E' : Env) (k1 : Bool) (Γ : Ctx) : Term → Term → Prog
  | lam A b, C =>
    .whPi C fun A' B ↦ .inferThen (.inf Γ A) fun D ↦ .whUniv E' k1 D fun _ ↦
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

/-- Rule `A-Rec-I` for a field with the label of the first field of the record type, on the
weak-head normal form of the type. -/
def chkRvalHitProg (Γ : Ctx) (l : Name) (a r : Term) : Term → Prog
  | recCons k A R =>
    .testThen (k = l ∧ ∃ w, (recCons k A R).IsRecTy w) <|
      .yesThen (.chk Γ a A) <| .yesThen (.chk Γ r (R.inst a.erase)) (.ret .yes)
  | _ => .ret .no

/-- Rule `A-Rec-I` for a field with a label that the record type does not have, on the weak-head
normal form `R` of the type. -/
def chkRvalExtraProg (Γ : Ctx) (l : Name) (a r R : Term) : Prog :=
  match R.recFields? with
  | some (w, _) =>
    .testThen (R.IsRecTy w ∧ l ∉ R.recLabels) <| .inferThen (.inf Γ a) fun T ↦
    .univThen Γ T fun u ↦ .testThen (u ≤ .succ w) <| .yesThen (.chk Γ r R) (.ret .yes)
  | none => .ret .no

/-- The checking rules of 𝒜₁ for the form of the term: `A-Rec-I` for the empty record and for a
field, and the rule for a declared class against `Class`. -/
def chkRecProg (E' : Env) (Γ : Ctx) : Term → Term → Prog
  | rvalEmpty, C => .whnf C fun | recEmpty _ => .ret .yes | _ => .ret .no
  | rvalCons l a r, C =>
    .whnf C fun R ↦ (chkRvalHitProg Γ l a r R).orElse (chkRvalExtraProg Γ l a r R)
  | const c [], T =>
    .whnf T fun
      | const cls [] => .testThen (E'.KGClassCls E'.rules c cls) (.ret .yes)
      | _ => .ret .no
  | _, _ => .ret .no

/-- The checking rules of Chapter 5, in 𝒜₁: `A-Rec-I` and the rule for a declared class, then
`A-Chk-Sing`, then `A-Chk-Join`. -/
def chkKGProg (E' : Env) (k1 : Bool) (Γ : Ctx) (a C : Term) : Prog :=
  match k1 with
  | true =>
    (chkRecProg E' Γ a C).orElse <| (chkSingProg E' Γ a C).orElse <|
      (chkJoinProg E' Γ a C true).orElse (chkJoinProg E' Γ a C false)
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

/-- Rule `A-Join-L`, into graph data: the right side is read as graph data by the input for it
(`Query.data`). -/
def subJoinLProg (E' : Env) (Γ : Ctx) (B w₁ : Term) : Prog :=
  match w₁ with
  | app (app (const j [_]) T₁) T₂ =>
    .testThen (E'.KGJoin E'.rules j) <| .yesThen (.data B) <|
      .yesThen (.sub Γ T₁ B) <| .yesThen (.sub Γ T₂ B) (.ret .yes)
  | _ => .ret .no

/-- Rule `A-Sing-Sub`, into a graph type. -/
def subSingProg (E' : Env) (Γ : Ctx) (B w₁ w₂ : Term) : Prog :=
  match w₁ with
  | app (app (const s [_]) T) _ =>
    .testThen (E'.KGSing E'.rules s ∧ w₂.GraphNf E') <| .yesThen (.sub Γ T B) (.ret .yes)
  | _ => .ret .no

/-- `Class ⊑ Sort ℓ` for `1 ≤_cum ℓ` (`def:kg-class-type`). -/
def subClassSetProg (E' : Env) (w₁ w₂ : Term) : Prog :=
  match w₁, w₂ with
  | const cls [], sort ℓ =>
    .testThen (E'.KGCls E'.rules cls ∧ (Level.succ .zero).CumLe ℓ) (.ret .yes)
  | _, _ => .ret .no

/-- Rule `A-Class-Var`: the right side is `Entity`, and the left side is a weak-head neutral
whose principal type (`Query.ne`) normalizes to `Class`. -/
def subClassVarProg (E' : Env) (Γ : Ctx) (w₁ w₂ : Term) : Prog :=
  match w₂ with
  | const e [] =>
    .inferThen (.ne Γ w₁) fun C ↦ .whnf C fun
      | const cls [] => .testThen (E'.KGClassEnt E'.rules cls e) (.ret .yes)
      | _ => .ret .no
  | _ => .ret .no

/-- The class universe of the class system that declares a constant. -/
def Env.clsOf? (E : Env) (c : Name) : Option Name :=
  match E.find? c with
  | some (.kg k) => some k.cls
  | _ => none

/-- The class universe of the class system of a declared class. -/
theorem Env.KGClassCls.clsOf? {E : Env} {S : RuleSet} {C cls : Name}
    (h : E.KGClassCls S C cls) : E.clsOf? C = some cls := by
  obtain ⟨k, hC, -, -, -, rfl, -⟩ := h
  simp [Env.clsOf?, hC]

/-- The program of `AlgNe`: the principal type of a weak-head neutral, by its form. A declared
class without levels has the class universe of its class system in 𝒜₁. -/
def neProg (E' : Env) (k1 : Bool) (Γ : Ctx) : Term → Prog
  | bvar i => .ret (match Γ.lookup? i with | some A => .type A | none => .no)
  | const c ls =>
    .test (k1 = true ∧ ls = [] ∧ ∃ cls, E'.KGClassCls E'.rules c cls) fun
      | true => .ret (match E'.clsOf? c with | some cls => .type (const cls []) | none => .no)
      | false =>
        .ret (match E'.type? c with | some (_, A) => .type (A.instL ls).erase | none => .no)
  | app n a => .inferThen (.ne Γ n) fun C ↦ .whPi C fun _ B ↦ .ret (.type (B.inst a))
  | fst n => .inferThen (.ne Γ n) fun C ↦ .whSigma C fun A _ ↦ .ret (.type A)
  | snd n => .inferThen (.ne Γ n) fun C ↦ .whSigma C fun _ B ↦ .ret (.type (B.inst (fst n)))
  | proj n l =>
    .inferThen (.ne Γ n) fun C ↦ .inferThen (.recOf C) fun R ↦
      .ret (match recFieldType? n l R with | some A => .type A | none => .no)
  | jelim _ C _ b p => .ret (.type (app (app C b) p))
  | _ => .ret .no

/-- The program of `AlgRecOf`: the record type that a type normalizes to, under its singleton
layers. -/
def recOfProg (E' : Env) (C : Term) : Prog :=
  .whnf C fun
    | app (app (const s [_]) T) _ =>
      .testThen (E'.KGSing E'.rules s) <| .inferThen (.recOf T) fun R ↦ .ret (.type R)
    | w => .testThen (∃ v, w.IsRecTy v) (.ret (.type w))

/-- The program of `AlgUniv`: the universe of a type, by its weak-head normal form; the answer
is the universe at the level read. -/
def univProg (E' : Env) (k1 : Bool) (Γ : Ctx) (T : Term) : Prog :=
  .whnf T fun
    | sort ℓ => .ret (.type (sort (.succ ℓ)))
    | pi A B =>
      .univThen Γ A fun u₁ ↦ .univThen (A :: Γ) B fun u₂ ↦ .ret (.type (sort (.imax u₁ u₂)))
    | sigma A B =>
      .univThen Γ A fun u₁ ↦ .univThen (A :: Γ) B fun u₂ ↦ .ret (.type (sort (.max u₁ u₂)))
    | ident _ _ _ => .ret (.type (sort .zero))
    | recEmpty w => .ret (.type (sort (.succ (.succ w))))
    | recCons l A R =>
      match (recCons l A R).recFields? with
      | some (w, _) =>
        .testThen ((recCons l A R).IsRecTy w) (.ret (.type (sort (.succ (.succ w)))))
      | none => .ret .no
    | n => .inferThen (.ne Γ n) fun C ↦ .whUniv E' k1 C fun u ↦ .ret (.type (sort u))

/-- The program of `AlgJoinTarget`: the reading of a type as graph data, by its weak-head normal
form. `Entity` and a class are constants of a class system declared at `Set`; a join and a
refinement are graph data whatever their components; a singleton is read at the type it is
formed over, and a record type at the type of its first field and at the record type after
it. -/
def dataProg (E' : Env) (B : Term) : Prog :=
  .whnf B fun
    | const c [] =>
      .testThen (E'.KGData E'.rules c ∧ E'.type? c = some (0, sort (.succ .zero))) (.ret .yes)
    | app (app (const c [_]) T) _ =>
      (Prog.testThen (E'.KGJoin E'.rules c ∨ E'.KGRef E'.rules c) (.ret .yes)).orElse <|
        .testThen (E'.KGSing E'.rules c) <| .yesThen (.data T) (.ret .yes)
    | recEmpty _ => .ret .yes
    | recCons l A R =>
      .testThen ((∃ w, R.IsRecTy w) ∧ l ∉ R.recLabels) <|
        .yesThen (.data A) <| .yesThen (.data R) (.ret .yes)
    | _ => .ret .no

/-- The premises of `A-Rec-Sub` for the fields `rest` of the right record type from the index
`j` on, in order: the field of the left record type with the label lies below the field, over the
telescope of the left record type. -/
def subRecFields (Γ : Ctx) (fs fs' : List (Name × Term)) : Nat → List (Name × Term) → Prog
  | _, [] => .ret .yes
  | j, (l, A') :: rest =>
    match fieldAt? l fs with
    | some (i, A₀) =>
      .yesThen (.sub (recTel fs ++ Γ) (A₀.liftN (fs.length - i))
        (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)))
        (subRecFields Γ fs fs' (j + 1) rest)
    | none => .ret .no

/-- Rule `A-Rec-Sub`, on the weak-head normal forms of the two types. -/
def subRecProg (Γ : Ctx) (w₁ w₂ : Term) : Prog :=
  match w₁.recFields? with
  | some (w, fs) =>
    match w₂.recFields? with
    | some (w', fs') =>
      .testThen ((fs.map Prod.fst).Nodup ∧ (fs'.map Prod.fst).Nodup ∧ w ≤ w')
        (subRecFields Γ fs fs' 0 fs')
    | none => .ret .no
  | none => .ret .no

/-- Rule `A-Ref-Sub`: when the weak-head normal forms of the two types are refinements by one
refinement former, the two types are read as iterated refinements, layer by layer
(`Query.refs`); the answers are the refinements of the record types by the classes, which
`Term.refs?` reads. -/
def subRefProg (E' : Env) (Γ : Ctx) (A B w₁ w₂ : Term) : Prog :=
  match w₁, w₂ with
  | app (app (const r [l]) _) _, app (app (const r' [l']) _) _ =>
    .testThen (r' = r ∧ E'.KGRef E'.rules r) <|
    .inferThen (.refs r l A) fun N ↦ .inferThen (.refs r l' B) fun N' ↦
      match N.refs?, N'.refs? with
      | some (_, _, R, cs), some (_, _, R', cs') =>
        .testThen (∀ D' ∈ cs', ∃ D ∈ cs, E'.KGAnc E'.rules D D') <|
          .yesThen (.sub Γ R R') (.ret .yes)
      | _, _ => .ret .no
  | _, _ => .ret .no

/-- The subsumption rules of Chapter 5, in 𝒜₁, in the order of `fig:checking-alg-kg`, then the
rules for `Class`, for record types, and for refinements. -/
def subKGProg (E' : Env) (k1 : Bool) (Γ : Ctx) (A B w₁ w₂ : Term) : Prog :=
  match k1 with
  | true =>
    (subClassEntProg E' w₁ w₂).orElse <| (subClassSubProg E' w₁ w₂).orElse <|
    (subJoinIProg E' Γ A w₂ true).orElse <| (subJoinIProg E' Γ A w₂ false).orElse <|
    (subJoinLProg E' Γ B w₁).orElse <| (subSingProg E' Γ B w₁ w₂).orElse <|
    (subClassSetProg E' w₁ w₂).orElse <| (subClassVarProg E' Γ w₁ w₂).orElse <|
    (subRecProg Γ w₁ w₂).orElse (subRefProg E' Γ A B w₁ w₂)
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
    .inferThen (.inf Γ A) fun C₁ ↦ .whUniv E' k1 C₁ fun ℓ₁ ↦
    .inferThen (.inf (A.erase :: Γ) B) fun C₂ ↦ .whUniv E' k1 C₂ fun ℓ₂ ↦
    .ret (.type (sort (.imax ℓ₁ ℓ₂)))
  | .inf Γ (lam A b) =>
    .inferThen (.inf Γ A) fun C ↦ .whUniv E' k1 C fun _ ↦
    .inferThen (.inf (A.erase :: Γ) b) fun B ↦ .ret (.type (pi A.erase B))
  | .inf Γ (app f a) =>
    .inferThen (.inf Γ f) fun C ↦ .whPi C fun A B ↦
    .yesThen (.chk Γ a A) (.ret (.type (B.inst a.erase)))
  | .inf Γ (sigma A B) =>
    .inferThen (.inf Γ A) fun C₁ ↦ .whUniv E' k1 C₁ fun ℓ₁ ↦
    .inferThen (.inf (A.erase :: Γ) B) fun C₂ ↦ .whUniv E' k1 C₂ fun ℓ₂ ↦
    .ret (.type (sort (.max ℓ₁ ℓ₂)))
  | .inf Γ (fst p) => .inferThen (.inf Γ p) fun C ↦ .whSigma C fun A _ ↦ .ret (.type A)
  | .inf Γ (snd p) =>
    .inferThen (.inf Γ p) fun C ↦ .whSigma C fun _ B ↦ .ret (.type (B.inst (fst p.erase)))
  | .inf Γ (ident A a b) =>
    .inferThen (.inf Γ A) fun C ↦ .whUniv E' k1 C fun _ ↦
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
    .inferThen (.inf Γ A) fun C ↦ .whUniv E' k1 C fun _ ↦
    .yesThen (.chk Γ a A.erase) (.ret (.type A.erase))
  | .inf _ (pair _ _) => .ret .no
  | .inf _ (.refl _) => .ret .no
  | .inf _ (recEmpty w) =>
    .testThen (k1 = true ∧ w.WF U) (.ret (.type (sort (.succ (.succ w)))))
  | .inf Γ (recCons l A R) =>
    .testThen (k1 = true) <| .inferThen (.inf Γ A) fun C₁ ↦ .whUniv E' k1 C₁ fun u ↦
    .inferThen (.inf (A.erase :: Γ) R) fun T ↦
      match T.recSortLevel? with
      | some w => .testThen (u ≤ .succ w ∧ R.IsRecTy w ∧ l ∉ R.recLabels) (.ret (.type T))
      | none => .ret .no
  | .inf _ rvalEmpty => .ret .no
  | .inf _ (rvalCons _ _ _) => .ret .no
  | .inf Γ (proj r l) =>
    .testThen (k1 = true) <| .inferThen (.inf Γ r) fun C ↦ .whnf C fun R ↦
      match recFieldType? r.erase l R with
      | some A => .testThen (∃ w, R.IsRecTy w) (.ret (.type A))
      | none => .ret .no
  | .chk Γ a C =>
    .call (.chkForm Γ a C) fun
      | .yes => .ret .yes
      | _ => .inferThen (.inf Γ a) fun A ↦ .yesThen (.sub Γ A C) (.ret .yes)
  | .chkForm Γ a C => (checkerIntro E' k1 Γ a C).orElse (chkKGProg E' k1 Γ a C)
  | .sub Γ A B =>
    .conv A B fun
      | true => .ret .yes
      | false => .whnf A fun w₁ ↦ .whnf B fun w₂ ↦
        (subStructProg k1 Γ w₁ w₂).orElse (subKGProg E' k1 Γ A B w₁ w₂)
  | .refs r l A =>
    .whnf A fun
      | app (app (const r' [l']) A₁) c =>
        .testThen (r' = r ∧ l' ≈ l) <| .whnf c fun
          | const C [] =>
            .testThen (E'.KGClassIn E'.rules C r) <|
              .inferThen (.refs r l A₁) fun N ↦ .ret (.type (mkRef r l N (const C [])))
          | _ => .ret .no
      | w => .testThen (∃ v, w.IsRecTy v) (.ret (.type w))
  | .ne Γ n => neProg E' k1 Γ n
  | .univ Γ T => univProg E' k1 Γ T
  | .recOf C => recOfProg E' C
  | .data B => dataProg E' B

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

/-- An evaluation of `Prog.whUniv` continues at the level that `AlgSort` reads, or rejects when
`AlgSort` reads none. -/
theorem Eval.whUniv_inv {E' : Env} {k1 : Bool} {t : Term} {k : Level → Prog} {r : Answer}
    (h : Eval W C (.whUniv E' k1 t k) r) :
    (∃ ℓ, AlgSort E' W k1 t ℓ ∧ Eval W C (k ℓ) r) ∨
      ((∀ ℓ, ¬ AlgSort E' W k1 t ℓ) ∧ r = .no) := by
  cases h with
  | whnf hw hk =>
    rename_i w
    cases w with
    | sort ℓ => exact .inl ⟨ℓ, .inl hw, hk⟩
    | const c ls =>
      cases ls with
      | nil =>
        rcases Eval.testThen_inv hk with ⟨⟨hk1, hc⟩, hk⟩ | ⟨hn, rfl⟩
        · exact .inl ⟨_, .inr ⟨hk1, rfl, c, hc, hw⟩, hk⟩
        · refine .inr ⟨?_, rfl⟩
          rintro ℓ (h | ⟨hk1, -, cls, hc, h⟩)
          · cases W.det hw h
          · cases W.det hw h; exact hn ⟨hk1, hc⟩
      | cons =>
        refine .inr ⟨?_, Eval.ret_inv hk⟩
        rintro ℓ (h | ⟨-, -, cls, -, h⟩) <;> cases W.det hw h
    | _ =>
      refine .inr ⟨?_, Eval.ret_inv hk⟩
      rintro ℓ (h | ⟨-, -, cls, -, h⟩) <;> cases W.det hw h

end Inversion

/-! ### Correctness of the answers -/

/-- A derivation of checking in 𝒜ᵢ whose last rule is the checking rule for the form of the
term: `A-Chk-Lam`, `A-Chk-Pair`, or `A-Chk-Refl`. -/
def Alg.ChkIntro (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) (Γ : Ctx) :
    Term → Term → Prop
  | Term.lam A b, C => ∃ A' B D ℓ, W.nf C (Term.pi A' B) ∧ Alg E' W U k1 (.inf Γ A D) ∧
      AlgSort E' W k1 D ℓ ∧ S.DefEq A.erase A' ∧ Alg E' W U k1 (.chk (A.erase :: Γ) b B)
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

/-- A derivation of checking ending in a checking rule of 𝒜₁ for the form of the term: `A-Rec-I`
for the empty record, for a field with the label of the first field of the type, or for a field
with a label that the type does not have, or the rule for a declared class. -/
def Alg.ChkRec (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) (Γ : Ctx) :
    Term → Term → Prop
  | Term.rvalEmpty, C => ∃ w, W.nf C (Term.recEmpty w)
  | Term.rvalCons l a r, C =>
      (∃ A R w, W.nf C (Term.recCons l A R) ∧ (Term.recCons l A R).IsRecTy w ∧
        Alg E' W U k1 (.chk Γ a A) ∧ Alg E' W U k1 (.chk Γ r (R.inst a.erase))) ∨
      ∃ R T u w, W.nf C R ∧ R.IsRecTy w ∧ l ∉ R.recLabels ∧ Alg E' W U k1 (.inf Γ a T) ∧
        AlgUniv E' W k1 Γ T u ∧ u ≤ .succ w ∧ Alg E' W U k1 (.chk Γ r R)
  | Term.const c [], T => ∃ cls, W.nf T (Term.const cls []) ∧ E'.KGClassCls E'.rules c cls
  | _, _ => False

/-- A derivation of checking ending in a checking rule other than `A-Chk-Sub`. -/
def Alg.ChkForm (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) (Γ : Ctx)
    (a C : Term) : Prop :=
  Alg.ChkIntro E' W U k1 Γ a C ∨ (k1 = true ∧ (Alg.ChkRec E' W U k1 Γ a C ∨
    Alg.ChkSingP E' W U k1 Γ a C ∨ Alg.ChkJoinP E' W U k1 Γ a C true ∨
    Alg.ChkJoinP E' W U k1 Γ a C false))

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
    | chkSing hk hn hs ha hab =>
      exact .inl (.inr ⟨hk, .inr (.inl ⟨_, _, _, _, hn, hs, ha, hab⟩)⟩)
    | chkJoin hk hn hj hT ha =>
      rcases hT with rfl | rfl
      · exact .inl (.inr ⟨hk, .inr (.inr (.inl ⟨_, _, _, _, hn, hj, ha⟩))⟩)
      · exact .inl (.inr ⟨hk, .inr (.inr (.inr ⟨_, _, _, _, hn, hj, ha⟩))⟩)
    | chkRvalEmpty hk hn => exact .inl (.inr ⟨hk, .inl ⟨_, hn⟩⟩)
    | chkRvalConsHit hk hn hR ha hr =>
      exact .inl (.inr ⟨hk, .inl (.inl ⟨_, _, _, hn, hR, ha, hr⟩)⟩)
    | chkRvalConsExtra hk hn hR hl ha hu hle hr =>
      exact .inl (.inr ⟨hk, .inl (.inr ⟨_, _, _, _, hn, hR, hl, ha, hu, hle, hr⟩)⟩)
    | chkClassMem hk hn hc => exact .inl (.inr ⟨hk, .inl ⟨_, hn, hc⟩⟩)
  · rintro ((h | ⟨hk, h | ⟨s, l, T, b, hn, hs, ha, hab⟩ | ⟨j, l, T₁, T₂, hn, hj, ha⟩ |
      ⟨j, l, T₁, T₂, hn, hj, ha⟩⟩) | ⟨A, ha, hs⟩)
    · cases a <;> try exact (h : False).elim
      · obtain ⟨_, _, _, _, hC, hA, hD, hAA', hb⟩ := h
        exact .chkLam hC hA hD hAA' hb
      · obtain ⟨_, _, hC, ha, hb⟩ := h
        exact .chkPair hC ha hb
      · obtain ⟨_, _, _, hC, ha, hx, hy⟩ := h
        exact .chkRefl hC ha hx hy
    · cases a with
      | rvalEmpty =>
        obtain ⟨w, hn⟩ := h
        exact .chkRvalEmpty hk hn
      | rvalCons l a r =>
        rcases h with ⟨A, R, w, hn, hR, ha, hr⟩ | ⟨R, T, u, w, hn, hR, hl, ha, hu, hle, hr⟩
        · exact .chkRvalConsHit hk hn hR ha hr
        · exact .chkRvalConsExtra hk hn hR hl ha hu hle hr
      | const c ls =>
        cases ls with
        | nil =>
          obtain ⟨cls, hn, hc⟩ := h
          exact .chkClassMem hk hn hc
        | cons => exact (h : False).elim
      | _ => exact (h : False).elim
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

/-- A derivation of subsumption ending in `A-Rec-Sub`, at the weak-head normal forms of the two
types. -/
def Alg.SubRecP (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) (Γ : Ctx)
    (w₁ w₂ : Term) : Prop :=
  ∃ w w' fs fs', w₁ = mkRecTy w fs ∧ w₂ = mkRecTy w' fs' ∧ (fs.map Prod.fst).Nodup ∧
    (fs'.map Prod.fst).Nodup ∧ w ≤ w' ∧
    (∀ (j : Nat) (l : Name) (A' : Term), fs'[j]? = some (l, A') → l ∈ fs.map Prod.fst) ∧
    ∀ (j : Nat) (l : Name) (A' : Term) (i : Nat) (A₀ : Term),
      fs'[j]? = some (l, A') → fs[i]? = some (l, A₀) →
      Alg E' W U k1 (.sub (recTel fs ++ Γ) (A₀.liftN (fs.length - i))
        (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)))

/-- A derivation of subsumption ending in `A-Ref-Sub`. -/
def Alg.SubRefP (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) (Γ : Ctx)
    (A B : Term) : Prop :=
  ∃ r l l' R R' cs cs', E'.KGRef E'.rules r ∧ AlgRefs E' W r l A R cs ∧
    AlgRefs E' W r l' B R' cs' ∧ cs ≠ [] ∧ cs' ≠ [] ∧ Alg E' W U k1 (.sub Γ R R') ∧
    ∀ D' ∈ cs', ∃ D ∈ cs, E'.KGAnc E'.rules D D'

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
   (∃ j l T₁ T₂, w₁ = mkJoin j l T₁ T₂ ∧ E'.KGJoin E'.rules j ∧ AlgJoinTarget E' W B ∧
     Alg E' W U k1 (.sub Γ T₁ B) ∧ Alg E' W U k1 (.sub Γ T₂ B)) ∨
   (∃ s l T b, w₁ = mkSing s l T b ∧ E'.KGSing E'.rules s ∧ w₂.GraphNf E' ∧
     Alg E' W U k1 (.sub Γ T B)) ∨
   (∃ cls ℓ, w₁ = Term.const cls [] ∧ w₂ = Term.sort ℓ ∧ E'.KGCls E'.rules cls ∧
     (Level.succ .zero).CumLe ℓ) ∨
   (∃ e C cls, w₂ = Term.const e [] ∧ AlgNe E' W k1 Γ w₁ C ∧
     W.nf C (Term.const cls []) ∧ E'.KGClassEnt E'.rules cls e) ∨
   Alg.SubRecP E' W U k1 Γ w₁ w₂ ∨ Alg.SubRefP E' W U k1 Γ A B)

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
    | subJoinL hk hA hj hg hs₁ hs₂ =>
      exact .inr (.inr ⟨hk, .inr (.inr (.inr (.inr (.inl
        ⟨_, _, _, _, W.det h₁ hA, hj, hg, hs₁, hs₂⟩))))⟩)
    | subSing hk hA hs hg hsub =>
      exact .inr (.inr ⟨hk, .inr (.inr (.inr (.inr (.inr (.inl
        ⟨_, _, _, _, W.det h₁ hA, hs, (AlgGraph.iff_nf h₂).mp hg, hsub⟩)))))⟩)
    | subClassSet hk hA hB hc hℓ =>
      exact .inr (.inr ⟨hk, .inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨_, _, W.det h₁ hA, W.det h₂ hB, hc, hℓ⟩))))))⟩)
    | subClassVar hk hce hA hne hC hB =>
      cases W.det h₁ hA
      exact .inr (.inr ⟨hk, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨_, _, _, W.det h₂ hB, hne, hC, hce⟩)))))))⟩)
    | subRec hk hA hB hnd hnd' hww hsub hf =>
      exact .inr (.inr ⟨hk, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨_, _, _, _, W.det h₁ hA, W.det h₂ hB, hnd, hnd', hww, hsub, hf⟩))))))))⟩)
    | subRef hk hr hA hB hcs hcs' hs hanc =>
      exact .inr (.inr ⟨hk, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨_, _, _, _, _, _, _, hr, hA, hB, hcs, hcs', hs, hanc⟩))))))))⟩)
  · rintro (hd | (⟨m, n, rfl, rfl, hmn⟩ | ⟨hk, A₁, B₁, A₂, B₂, rfl, rfl, hd, hs⟩) |
      ⟨hk, ⟨C, e, rfl, rfl, hc⟩ | ⟨C, D, rfl, rfl, hc⟩ | ⟨j, l, T₁, T₂, rfl, hj, hs⟩ |
        ⟨j, l, T₁, T₂, rfl, hj, hs⟩ | ⟨j, l, T₁, T₂, rfl, hj, hg, hs₁, hs₂⟩ |
        ⟨s, l, T, b, rfl, hs, hg, hsub⟩ | ⟨cls, ℓ, rfl, rfl, hc, hℓ⟩ |
        ⟨e, C, cls, rfl, hne, hC, hce⟩ |
        ⟨w, w', fs, fs', rfl, rfl, hnd, hnd', hww, hsub, hf⟩ |
        ⟨r, l, l', R, R', cs, cs', hr, hA, hB, hcs, hcs', hs, hanc⟩⟩)
    · exact .subConv hd
    · exact .subCum h₁ h₂ hmn
    · exact .subPi hk h₁ h₂ hd hs
    · exact .subClassEnt hk h₁ h₂ hc
    · exact .subClassSub hk h₁ h₂ hc
    · exact .subJoinI hk h₂ hj (.inl rfl) hs
    · exact .subJoinI hk h₂ hj (.inr rfl) hs
    · exact .subJoinL hk h₁ hj hg hs₁ hs₂
    · exact .subSing hk h₁ hs ((AlgGraph.iff_nf h₂).mpr hg) hsub
    · exact .subClassSet hk h₁ h₂ hc hℓ
    · exact .subClassVar hk hce h₁ hne hC h₂
    · exact .subRec hk h₁ h₂ hnd hnd' hww hsub hf
    · exact .subRef hk hr hA hB hcs hcs' hs hanc

/-- The answers that are correct for an input: an inferred type is derivable, an acceptance is a
derivation, and a rejection excludes one; the answer to the reading of an iterated refinement is
the refinement, by the classes read, of the record type read; the answers to the readings of
`AlgNe`, `AlgUniv`, and `AlgRecOf` are the type, the universe at the level, and the record type
read; and the reading of graph data is accepted when `AlgJoinTarget` holds and rejected
otherwise. -/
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
  | .refs r l A, .type N => ∃ R cs, N = Term.mkRefs r l R cs ∧ AlgRefs E' W r l A R cs
  | .refs r l A, .no => ¬ ∃ R cs, AlgRefs E' W r l A R cs
  | .ne Γ n, .type C => AlgNe E' W k1 Γ n C
  | .ne Γ n, .no => ∀ C, ¬ AlgNe E' W k1 Γ n C
  | .univ Γ T, .type N => ∃ u, N = Term.sort u ∧ AlgUniv E' W k1 Γ T u
  | .univ Γ T, .no => ∀ u, ¬ AlgUniv E' W k1 Γ T u
  | .recOf C, .type R => AlgRecOf E' W C R
  | .recOf C, .no => ∀ R, ¬ AlgRecOf E' W C R
  | .data B, .yes => AlgJoinTarget E' W B
  | .data B, .no => ¬ AlgJoinTarget E' W B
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

/-- An answer to the reading of an iterated refinement that is not a type excludes a reading. -/
theorem Answer.Correct.refs_no {r : Name} {l : Level} {A : Term} {ans : Answer}
    (h : Answer.Correct E' W U k1 (.refs r l A) ans) (hr : ∀ T, ans ≠ .type T) :
    ¬ ∃ R cs, AlgRefs E' W r l A R cs := by
  cases ans with
  | type T => exact (hr T rfl).elim
  | yes => exact h.elim
  | no => exact h

/-- An answer to the reading of the principal type of a neutral that is not a type excludes a
reading. -/
theorem Answer.Correct.ne_no {Γ : Ctx} {n : Term} {ans : Answer}
    (h : Answer.Correct E' W U k1 (.ne Γ n) ans) (hr : ∀ T, ans ≠ .type T) :
    ∀ C, ¬ AlgNe E' W k1 Γ n C := by
  cases ans with
  | type T => exact (hr T rfl).elim
  | yes => exact h.elim
  | no => exact h

/-- An answer to the reading of the universe of a type that is not a type excludes a reading. -/
theorem Answer.Correct.univ_no {Γ : Ctx} {T : Term} {ans : Answer}
    (h : Answer.Correct E' W U k1 (.univ Γ T) ans) (hr : ∀ T, ans ≠ .type T) :
    ∀ u, ¬ AlgUniv E' W k1 Γ T u := by
  cases ans with
  | type T => exact (hr T rfl).elim
  | yes => exact h.elim
  | no => exact h

/-- An answer to the reading of the record type under the singleton layers of a type that is not
a type excludes a reading. -/
theorem Answer.Correct.recOf_no {C : Term} {ans : Answer}
    (h : Answer.Correct E' W U k1 (.recOf C) ans) (hr : ∀ T, ans ≠ .type T) :
    ∀ R, ¬ AlgRecOf E' W C R := by
  cases ans with
  | type T => exact (hr T rfl).elim
  | yes => exact h.elim
  | no => exact h

/-- An answer to the reading of graph data that is not an acceptance excludes a reading. -/
theorem Answer.Correct.data_no {B : Term} {ans : Answer}
    (h : Answer.Correct E' W U k1 (.data B) ans) (hr : ans ≠ .yes) : ¬ AlgJoinTarget E' W B := by
  cases ans with
  | type _ => exact h.elim
  | yes => exact (hr rfl).elim
  | no => exact h

/-- An evaluation of `Prog.univThen` continues at the level that `AlgUniv` reads, or rejects
when `AlgUniv` reads none. -/
theorem Eval.univThen_inv {Γ : Ctx} {T : Term} {k : Level → Prog} {r : Answer}
    (h : Eval W (Answer.Correct E' W U k1) (.univThen Γ T k) r) :
    (∃ u, AlgUniv E' W k1 Γ T u ∧ Eval W (Answer.Correct E' W U k1) (k u) r) ∨
      ((∀ u, ¬ AlgUniv E' W k1 Γ T u) ∧ r = .no) := by
  rcases Eval.inferThen_inv h with ⟨N, hN, hk⟩ | ⟨r₁, hr₁, hne, rfl⟩
  · obtain ⟨u, rfl, hu⟩ := hN
    exact .inl ⟨u, hu, hk⟩
  · exact .inr ⟨hr₁.univ_no hne, rfl⟩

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

/-- A test decides a conjunction with what the program after it decides when the test holds. -/
theorem testThen' {p : Prop} {k : Prog} {P : Prop} (hk : p → Prog.Decides W C k P) :
    Prog.Decides W C (.testThen p k) (p ∧ P) := by
  intro r h
  rcases Eval.testThen_inv h with ⟨hp, hk'⟩ | ⟨hnp, rfl⟩
  · rcases hk hp r hk' with ⟨rfl, hP⟩ | ⟨rfl, hnP⟩
    · exact .inl ⟨rfl, hp, hP⟩
    · exact .inr ⟨rfl, fun h ↦ hnP h.2⟩
  · exact .inr ⟨rfl, fun h ↦ hnp h.1⟩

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
    rcases Eval.whUniv_inv h with ⟨ℓ₁, hn₁, h⟩ | ⟨hne, rfl⟩
    swap
    · intro T hT
      cases hT with
      | piF hA hD₁ _ _ => cases Alg.inf_det hC₁ hA; exact hne _ hD₁
    rcases Eval.inferThen_inv h with ⟨C₂, hC₂, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | piF _ _ hB _ => exact hr'.inf_no hne _ hB
    rcases Eval.whUniv_inv h with ⟨ℓ₂, hn₂, h⟩ | ⟨hne, rfl⟩
    · cases Eval.ret_inv h; exact .piF hC₁ hn₁ hC₂ hn₂
    · intro T hT
      cases hT with
      | piF _ _ hB hD₂ => cases Alg.inf_det hC₂ hB; exact hne _ hD₂
  | sigma A B =>
    rcases Eval.inferThen_inv h with ⟨C₁, hC₁, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | sigmaF hA _ _ _ => exact hr'.inf_no hne _ hA
    rcases Eval.whUniv_inv h with ⟨ℓ₁, hn₁, h⟩ | ⟨hne, rfl⟩
    swap
    · intro T hT
      cases hT with
      | sigmaF hA hD₁ _ _ => cases Alg.inf_det hC₁ hA; exact hne _ hD₁
    rcases Eval.inferThen_inv h with ⟨C₂, hC₂, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | sigmaF _ _ hB _ => exact hr'.inf_no hne _ hB
    rcases Eval.whUniv_inv h with ⟨ℓ₂, hn₂, h⟩ | ⟨hne, rfl⟩
    · cases Eval.ret_inv h; exact .sigmaF hC₁ hn₁ hC₂ hn₂
    · intro T hT
      cases hT with
      | sigmaF _ _ hB hD₂ => cases Alg.inf_det hC₂ hB; exact hne _ hD₂
  | lam A b =>
    rcases Eval.inferThen_inv h with ⟨C, hC, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | infLam hA _ _ => exact hr'.inf_no hne _ hA
    rcases Eval.whUniv_inv h with ⟨ℓ, hn, h⟩ | ⟨hne, rfl⟩
    swap
    · intro T hT
      cases hT with
      | infLam hA hD _ => cases Alg.inf_det hC hA; exact hne _ hD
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
    rcases Eval.whUniv_inv h with ⟨ℓ, hn, h⟩ | ⟨hne, rfl⟩
    swap
    · intro T hT
      cases hT with
      | idF hA hD _ _ => cases Alg.inf_det hC hA; exact hne _ hD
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
    rcases Eval.whUniv_inv h with ⟨ℓ, hn, h⟩ | ⟨hne, rfl⟩
    swap
    · intro T hT
      cases hT with
      | infAnn hA hD _ => cases Alg.inf_det hC hA; exact hne _ hD
    rcases Eval.yesThen_inv h with ⟨ha, h⟩ | ⟨r', hr', hne, rfl⟩
    · cases Eval.ret_inv h; exact .infAnn hC hn ha
    · intro T hT; cases hT with | infAnn _ _ ha' => exact hr'.chk_no hne ha'
  | pair a b => cases Eval.ret_inv h; intro T hT; cases hT
  | refl a => cases Eval.ret_inv h; intro T hT; cases hT
  | recEmpty w =>
    rcases Eval.testThen_inv h with ⟨⟨hk, hw⟩, h⟩ | ⟨hn, rfl⟩
    · cases Eval.ret_inv h; exact .recEmptyF hk hw
    · intro T hT; cases hT with | recEmptyF hk hw => exact hn ⟨hk, hw⟩
  | recCons l A R =>
    rcases Eval.testThen_inv h with ⟨hk, h⟩ | ⟨hn, rfl⟩
    swap
    · intro T hT; cases hT with | recConsF hk => exact hn hk
    rcases Eval.inferThen_inv h with ⟨C₁, hC₁, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | recConsF _ hA => exact hr'.inf_no hne _ hA
    rcases Eval.whUniv_inv h with ⟨u, hu, h⟩ | ⟨hne, rfl⟩
    swap
    · intro T hT
      cases hT with
      | recConsF _ hA hu' => cases Alg.inf_det hC₁ hA; exact hne _ hu'
    rcases Eval.inferThen_inv h with ⟨T, hT, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | recConsF _ _ _ _ hR => exact hr'.inf_no hne _ hR
    cases hw : T.recSortLevel? with
    | none =>
      simp only [hw] at h
      cases Eval.ret_inv h
      intro T' hT'
      cases hT' with
      | recConsF _ _ _ _ hR => cases Alg.inf_det hT hR; simp [Term.recSortLevel?] at hw
    | some w =>
      simp only [hw] at h
      cases Term.recSortLevel?_eq_some.mp hw
      rcases Eval.testThen_inv h with ⟨⟨hle, hRt, hl⟩, h⟩ | ⟨hn, rfl⟩
      · cases Eval.ret_inv h; exact .recConsF hk hC₁ hu hle hT hRt hl
      · intro T' hT'
        cases hT' with
        | recConsF _ hA hu' hle hR hRt hl =>
          cases Alg.inf_det hC₁ hA; cases AlgSort.det hu hu'
          cases Alg.inf_det hT hR
          exact hn ⟨hle, hRt, hl⟩
  | rvalEmpty => cases Eval.ret_inv h; intro T hT; cases hT
  | rvalCons _ _ _ => cases Eval.ret_inv h; intro T hT; cases hT
  | proj r l =>
    rcases Eval.testThen_inv h with ⟨hk, h⟩ | ⟨hn, rfl⟩
    swap
    · intro T hT; cases hT with | infProj hk => exact hn hk
    rcases Eval.inferThen_inv h with ⟨C, hC, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · intro T hT; cases hT with | infProj _ hr => exact hr'.inf_no hne _ hr
    cases h with
    | whnf hw h =>
      rename_i R
      cases hf : recFieldType? r.erase l R with
      | none =>
        simp only [hf] at h
        cases Eval.ret_inv h
        intro T hT
        cases hT with
        | infProj _ hr hn' _ hf' =>
          cases Alg.inf_det hC hr; cases W.det hw hn'; rw [hf] at hf'; cases hf'
      | some A =>
        simp only [hf] at h
        rcases Eval.testThen_inv h with ⟨⟨w, hR⟩, h⟩ | ⟨hn, rfl⟩
        · cases Eval.ret_inv h; exact .infProj hk hC hw hR hf
        · intro T hT
          cases hT with
          | infProj _ hr hn' hR =>
            cases Alg.inf_det hC hr; cases W.det hw hn'; exact hn ⟨_, hR⟩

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
    Prog.Decides W (Answer.Correct E' W U k1) (checkerIntro E' k1 Γ a C)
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
    rcases Eval.whUniv_inv h with ⟨ℓ, hnD, h⟩ | ⟨hne, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, _, _, -, hA, hnD', -⟩
      cases Alg.inf_det hD hA; exact hne _ hnD'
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
/-- A call of the reading of graph data decides `AlgJoinTarget`, in conjunction with what the
program after it decides. -/
theorem Prog.Decides.yesThen_data {B : Term} {k : Prog} {P : Prop}
    (hk : Prog.Decides W (Answer.Correct E' W U k1) k P) :
    Prog.Decides W (Answer.Correct E' W U k1) (.yesThen (.data B) k)
      (AlgJoinTarget E' W B ∧ P) := by
  intro r h
  rcases Eval.yesThen_inv h with ⟨hq, hk'⟩ | ⟨r', hr', hne, rfl⟩
  · rcases hk r hk' with ⟨rfl, hP⟩ | ⟨rfl, hnP⟩
    · exact .inl ⟨rfl, hq, hP⟩
    · exact .inr ⟨rfl, fun h ↦ hnP h.2⟩
  · exact .inr ⟨rfl, fun h ↦ hr'.data_no hne h.1⟩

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

omit hS hL in
/-- The program of `A-Rec-I` for a field with the label of the first field of the type decides
its premises, on the weak-head normal form of the type. -/
theorem chkRvalHitProg_decides {Γ : Ctx} {l : Name} {a r R : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (chkRvalHitProg Γ l a r R)
      (∃ A R' w, R = Term.recCons l A R' ∧ (Term.recCons l A R').IsRecTy w ∧
        Alg E' W U k1 (.chk Γ a A) ∧ Alg E' W U k1 (.chk Γ r (R'.inst a.erase))) := by
  cases R with
  | recCons k A R' =>
    refine (Prog.Decides.testThen (Prog.Decides.yesThen_chk (Prog.Decides.yesThen_chk
      Prog.Decides.ret_yes))).congr ⟨?_, ?_⟩
    · rintro ⟨⟨rfl, w, hR⟩, ha, hr, -⟩
      exact ⟨A, R', w, rfl, hR, ha, hr⟩
    · rintro ⟨A', R'', w, he, hR, ha, hr⟩
      cases he
      exact ⟨⟨rfl, w, hR⟩, ha, hr, trivial⟩
  | _ =>
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨_, _, _, he, -⟩
    cases he

omit hS hL in
/-- The program of `A-Rec-I` for an extra field decides its premises, on the weak-head normal
form of the type. -/
theorem chkRvalExtraProg_decides {Γ : Ctx} {l : Name} {a r R : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (chkRvalExtraProg Γ l a r R)
      (∃ T u w, R.IsRecTy w ∧ l ∉ R.recLabels ∧ Alg E' W U k1 (.inf Γ a T) ∧
        AlgUniv E' W k1 Γ T u ∧ u ≤ .succ w ∧ Alg E' W U k1 (.chk Γ r R)) := by
  intro res h
  unfold chkRvalExtraProg at h
  cases hf : R.recFields? with
  | none =>
    simp only [hf] at h
    cases Eval.ret_inv h
    refine .inr ⟨rfl, ?_⟩
    rintro ⟨T, u, w, hR, -⟩
    obtain ⟨fs, hfs⟩ := hR.recFields?
    rw [hf] at hfs; cases hfs
  | some p =>
    obtain ⟨w, fs⟩ := p
    simp only [hf] at h
    have lvl : ∀ {w' : Level}, R.IsRecTy w' → w' = w := by
      intro w' hR'
      obtain ⟨fs', hfs⟩ := hR'.recFields?
      rw [hf] at hfs; cases hfs; rfl
    rcases Eval.testThen_inv h with ⟨⟨hR, hl⟩, h⟩ | ⟨hn, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨T, u, w', hR', hl', -⟩
      cases lvl hR'
      exact hn ⟨hR', hl'⟩
    rcases Eval.inferThen_inv h with ⟨T, hT, h⟩ | ⟨r', hr', hne, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨T, u, w', -, -, ha, -⟩
      exact hr'.inf_no hne _ ha
    rcases Eval.univThen_inv h with ⟨u, hu, h⟩ | ⟨hnu, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨T', u, w', -, -, ha, hu, -⟩
      cases Alg.inf_det hT ha
      exact hnu u hu
    rcases Eval.testThen_inv h with ⟨hle, h⟩ | ⟨hnle, rfl⟩
    swap
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨T', u', w', hR', -, ha, hu', hle', -⟩
      cases Alg.inf_det hT ha
      cases AlgUniv.det hu hu'
      cases lvl hR'
      exact hnle hle'
    rcases Eval.yesThen_inv h with ⟨hr, h⟩ | ⟨r', hr', hne, rfl⟩
    · cases Eval.ret_inv h
      exact .inl ⟨rfl, T, u, w, hR, hl, hT, hu, hle, hr⟩
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨_, _, _, -, -, -, -, -, hr⟩
      exact hr'.chk_no hne hr

omit hS hL in
/-- The program of the checking rules of 𝒜₁ for the form of the term decides them. -/
theorem chkRecProg_decides {Γ : Ctx} {a C : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (chkRecProg E' Γ a C)
      (Alg.ChkRec E' W U k1 Γ a C) := by
  cases a with
  | rvalEmpty =>
    refine Prog.Decides.whnf fun w hw ↦ ?_
    cases w with
    | recEmpty v => exact Prog.Decides.ret_yes.congr ⟨fun _ ↦ ⟨v, hw⟩, fun _ ↦ trivial⟩
    | _ =>
      refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
      rintro ⟨v, hv⟩
      cases W.det hw hv
  | rvalCons l a r =>
    refine Prog.Decides.whnf fun R hw ↦ ?_
    refine (chkRvalHitProg_decides.orElse chkRvalExtraProg_decides).congr ⟨?_, ?_⟩
    · rintro (⟨A, R', w, rfl, hR, ha, hr⟩ | ⟨T, u, w, hR, hl, ha, hu, hle, hr⟩)
      · exact .inl ⟨A, R', w, hw, hR, ha, hr⟩
      · exact .inr ⟨R, T, u, w, hw, hR, hl, ha, hu, hle, hr⟩
    · rintro (⟨A, R', w, hn, hR, ha, hr⟩ | ⟨R', T, u, w, hn, hR, hl, ha, hu, hle, hr⟩)
      · cases W.det hw hn
        exact .inl ⟨A, R', w, rfl, hR, ha, hr⟩
      · cases W.det hw hn
        exact .inr ⟨T, u, w, hR, hl, ha, hu, hle, hr⟩
  | const c ls =>
    cases ls with
    | nil =>
      refine Prog.Decides.whnf fun w hw ↦ ?_
      cases w with
      | const cls ls' =>
        cases ls' with
        | nil =>
          refine (Prog.Decides.testThen Prog.Decides.ret_yes).congr ⟨?_, ?_⟩
          · rintro ⟨hc, -⟩
            exact ⟨cls, hw, hc⟩
          · rintro ⟨cls', hn, hc⟩
            cases W.det hw hn
            exact ⟨hc, trivial⟩
        | cons =>
          refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
          rintro ⟨cls', hn, -⟩
          cases W.det hw hn
      | _ =>
        refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
        rintro ⟨cls', hn, -⟩
        cases W.det hw hn
    | cons => exact Prog.Decides.ret_no.congr ⟨False.elim, fun h ↦ h⟩
  | _ => exact Prog.Decides.ret_no.congr ⟨False.elim, fun h ↦ h⟩

theorem chkKGProg_decides {Γ : Ctx} {a C : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (chkKGProg E' k1 Γ a C)
      (k1 = true ∧ (Alg.ChkRec E' W U k1 Γ a C ∨ Alg.ChkSingP E' W U k1 Γ a C ∨
        Alg.ChkJoinP E' W U k1 Γ a C true ∨ Alg.ChkJoinP E' W U k1 Γ a C false)) := by
  cases k1 with
  | true =>
    exact (chkRecProg_decides.orElse (chkSingProg_decides hS hL |>.orElse
      (chkJoinProg_decides |>.orElse chkJoinProg_decides))).congr
      ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩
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
theorem subJoinLProg_decides {Γ : Ctx} {B w₁ : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (subJoinLProg E' Γ B w₁)
      (∃ j l T₁ T₂, w₁ = mkJoin j l T₁ T₂ ∧ E'.KGJoin E'.rules j ∧ AlgJoinTarget E' W B ∧
        Alg E' W U k1 (.sub Γ T₁ B) ∧ Alg E' W U k1 (.sub Γ T₂ B)) := by
  unfold subJoinLProg
  split
  · refine (Prog.Decides.testThen (Prog.Decides.yesThen_data (Prog.Decides.yesThen_sub
      (Prog.Decides.yesThen_sub Prog.Decides.ret_yes)))).congr ⟨?_, ?_⟩
    · rintro ⟨hj, hg, h₁, h₂, -⟩
      exact ⟨_, _, _, _, rfl, hj, hg, h₁, h₂⟩
    · rintro ⟨j', l', T₁', T₂', he₁, hj, hg, h₁, h₂⟩
      simp only [mkJoin, app.injEq, const.injEq, List.cons.injEq] at he₁
      obtain ⟨⟨⟨rfl, rfl, -⟩, rfl⟩, rfl⟩ := he₁
      exact ⟨hj, hg, h₁, h₂, trivial⟩
  · rename_i hne
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨j, l, T₁, T₂, rfl, -⟩
    exact hne j l T₁ T₂ rfl

omit hS hL in
theorem subSingProg_decides {Γ : Ctx} {B w₁ w₂ : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (subSingProg E' Γ B w₁ w₂)
      (∃ s l T b, w₁ = mkSing s l T b ∧ E'.KGSing E'.rules s ∧ w₂.GraphNf E' ∧
        Alg E' W U k1 (.sub Γ T B)) := by
  unfold subSingProg
  split
  · refine (Prog.Decides.testThen (Prog.Decides.yesThen_sub Prog.Decides.ret_yes)).congr
      ⟨?_, ?_⟩
    · rintro ⟨⟨hs, hg⟩, h₁, -⟩
      exact ⟨_, _, _, _, rfl, hs, hg, h₁⟩
    · rintro ⟨s', l', T', b', he₁, hs, hg, h₁⟩
      simp only [mkSing, app.injEq, const.injEq, List.cons.injEq] at he₁
      obtain ⟨⟨⟨rfl, rfl, -⟩, rfl⟩, rfl⟩ := he₁
      exact ⟨⟨hs, hg⟩, h₁, trivial⟩
  · rename_i hne
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨s, l, T, b, rfl, -⟩
    exact hne s l T b rfl

omit hS hL in
/-- The program of `Class ⊑ Sort ℓ` decides the rule on the weak-head normal forms. -/
theorem subClassSetProg_decides {w₁ w₂ : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (subClassSetProg E' w₁ w₂)
      (∃ cls ℓ, w₁ = Term.const cls [] ∧ w₂ = Term.sort ℓ ∧ E'.KGCls E'.rules cls ∧
        (Level.succ .zero).CumLe ℓ) := by
  unfold subClassSetProg
  split
  · refine (Prog.Decides.testThen Prog.Decides.ret_yes).congr ⟨?_, ?_⟩
    · rintro ⟨⟨hc, hℓ⟩, -⟩; exact ⟨_, _, rfl, rfl, hc, hℓ⟩
    · rintro ⟨cls', ℓ', h₁, h₂, hc, hℓ⟩; cases h₁; cases h₂; exact ⟨⟨hc, hℓ⟩, trivial⟩
  · rename_i hne
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨cls, ℓ, rfl, rfl, -⟩
    exact hne cls ℓ rfl rfl

omit hS hL in
/-- The program of `A-Class-Var` decides the rule on the weak-head normal forms. -/
theorem subClassVarProg_decides {Γ : Ctx} {w₁ w₂ : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (subClassVarProg E' Γ w₁ w₂)
      (∃ e C cls, w₂ = Term.const e [] ∧ AlgNe E' W k1 Γ w₁ C ∧
        W.nf C (Term.const cls []) ∧ E'.KGClassEnt E'.rules cls e) := by
  unfold subClassVarProg
  split
  · rename_i e
    intro r h
    rcases Eval.inferThen_inv h with ⟨C, hC, hk⟩ | ⟨r₁, hr₁, hne, rfl⟩
    · have hC' : AlgNe E' W k1 Γ w₁ C := hC
      cases hk with
      | whnf hw hk =>
        beta_reduce at hk
        split at hk
        · rename_i cls
          rcases Eval.testThen_inv hk with ⟨hce, hk⟩ | ⟨hnce, rfl⟩
          · cases Eval.ret_inv hk
            exact .inl ⟨rfl, e, C, cls, rfl, hC', hw, hce⟩
          · refine .inr ⟨rfl, ?_⟩
            rintro ⟨e', C₁, cls', he, hC₁, hn, hce⟩
            cases he
            cases hC'.det hC₁
            cases W.det hw hn
            exact hnce hce
        · rename_i hncls
          cases Eval.ret_inv hk
          refine .inr ⟨rfl, ?_⟩
          rintro ⟨e', C₁, cls', -, hC₁, hn, -⟩
          cases hC'.det hC₁
          exact hncls _ (W.det hw hn)
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨e', C₁, cls', -, hC₁, -⟩
      exact hr₁.ne_no hne C₁ hC₁
  · rename_i hne
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨e, C, cls, rfl, -⟩
    exact hne e rfl

omit hS hL in
/-- The program of the premises of `A-Rec-Sub` for the fields from an index on decides them. -/
theorem subRecFields_decides {Γ : Ctx} {fs fs' : List (Name × Term)}
    (hnd : (fs.map Prod.fst).Nodup) : ∀ (rest : List (Name × Term)) (j : Nat),
    Prog.Decides W (Answer.Correct E' W U k1) (subRecFields Γ fs fs' j rest)
      (∀ (m : Nat) (l : Name) (A' : Term), rest[m]? = some (l, A') →
        l ∈ fs.map Prod.fst ∧ ∀ (i : Nat) (A₀ : Term), fs[i]? = some (l, A₀) →
          Alg E' W U k1 (.sub (recTel fs ++ Γ) (A₀.liftN (fs.length - i))
            (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) (j + m)))))
  | [], j => Prog.Decides.ret_yes.congr ⟨fun _ m l A' h ↦ by simp at h, fun _ ↦ trivial⟩
  | (l, A') :: rest, j => by
    unfold subRecFields
    cases hf : fieldAt? l fs with
    | none =>
      refine Prog.Decides.ret_no.congr ⟨False.elim, fun h ↦ ?_⟩
      exact Term.fieldAt?_none hf (h 0 l A' rfl).1
    | some p =>
      obtain ⟨i, A₀⟩ := p
      have hi := Term.fieldAt?_some hf
      refine (Prog.Decides.yesThen_sub (subRecFields_decides hnd rest (j + 1))).congr ⟨?_, ?_⟩
      · rintro ⟨hs, hrest⟩ m k B' hm
        cases m with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          refine ⟨List.mem_map.mpr ⟨(l, A₀), List.mem_of_getElem? hi, rfl⟩, fun i' A₁ hi' ↦ ?_⟩
          have he := Term.fieldAt?_of_getElem? hnd hi'
          rw [hf] at he
          cases he
          exact hs
        | succ m =>
          have := hrest m k B' (by simpa using hm)
          rwa [show j + 1 + m = j + (m + 1) by omega] at this
      · intro h
        refine ⟨(h 0 l A' rfl).2 i A₀ hi, fun m k B' hm ↦ ?_⟩
        have := h (m + 1) k B' (by simpa using hm)
        rwa [show j + (m + 1) = j + 1 + m by omega] at this

omit hS hL in
/-- The program of `A-Rec-Sub` decides the rule on the weak-head normal forms. -/
theorem subRecProg_decides {Γ : Ctx} {w₁ w₂ : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (subRecProg Γ w₁ w₂)
      (Alg.SubRecP E' W U k1 Γ w₁ w₂) := by
  unfold subRecProg
  cases h₁ : w₁.recFields? with
  | none =>
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨w, w', fs, fs', rfl, -⟩
    simp at h₁
  | some p₁ =>
    obtain ⟨w, fs⟩ := p₁
    cases h₂ : w₂.recFields? with
    | none =>
      refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
      rintro ⟨v, v', gs, gs', -, rfl, -⟩
      simp at h₂
    | some p₂ =>
      obtain ⟨w', fs'⟩ := p₂
      cases Term.eq_mkRecTy_of_recFields? h₁
      cases Term.eq_mkRecTy_of_recFields? h₂
      refine (Prog.Decides.testThen' fun hp ↦ subRecFields_decides hp.1 fs' 0).congr ⟨?_, ?_⟩
      · rintro ⟨⟨hnd, hnd', hww⟩, hf⟩
        exact ⟨w, w', fs, fs', rfl, rfl, hnd, hnd', hww, fun j l A' hj ↦ (hf j l A' hj).1,
          fun j l A' i A₀ hj hi ↦ by simpa using (hf j l A' hj).2 i A₀ hi⟩
      · rintro ⟨v, v', gs, gs', he, he', hnd, hnd', hww, hsub, hf⟩
        have e₁ := congrArg Term.recFields? he
        have e₂ := congrArg Term.recFields? he'
        simp only [Term.recFields?_mkRecTy, Option.some.injEq, Prod.mk.injEq] at e₁ e₂
        obtain ⟨rfl, rfl⟩ := e₁
        obtain ⟨rfl, rfl⟩ := e₂
        exact ⟨⟨hnd, hnd', hww⟩, fun m l A' hm ↦ ⟨hsub m l A' hm, fun i A₀ hi ↦ by
          simpa using hf m l A' i A₀ hm hi⟩⟩

omit hS hL in
/-- The program of `A-Ref-Sub` decides the rule, at the weak-head normal forms of the two
types. -/
theorem subRefProg_decides {Γ : Ctx} {A B w₁ w₂ : Term} (h₁ : W.nf A w₁) (h₂ : W.nf B w₂) :
    Prog.Decides W (Answer.Correct E' W U k1) (subRefProg E' Γ A B w₁ w₂)
      (Alg.SubRefP E' W U k1 Γ A B) := by
  unfold subRefProg
  split
  · rename_i r l X₁ c₁ r' l' X₂ c₂
    intro ans h
    rcases Eval.testThen_inv h with ⟨⟨rfl, hr⟩, hk⟩ | ⟨hnp, rfl⟩
    · rcases Eval.inferThen_inv hk with ⟨N, hN, hk⟩ | ⟨r₁, hr₁, hne, rfl⟩
      · obtain ⟨R, cs, rfl, hrefs⟩ := hN
        have hcs := hrefs.ne_nil_of_nf h₁
        rcases Eval.inferThen_inv hk with ⟨N', hN', hk⟩ | ⟨r₂, hr₂, hne, rfl⟩
        · obtain ⟨R', cs', rfl, hrefs'⟩ := hN'
          have hcs' := hrefs'.ne_nil_of_nf h₂
          obtain ⟨w, hR⟩ := hrefs.isRecTy
          obtain ⟨w', hR'⟩ := hrefs'.isRecTy
          obtain ⟨fs, hfs⟩ := hR.recFields?
          obtain ⟨fs', hfs'⟩ := hR'.recFields?
          rw [Term.refs?_mkRefs (by rw [hfs]; rfl) hcs,
            Term.refs?_mkRefs (by rw [hfs']; rfl) hcs'] at hk
          rcases (Prog.Decides.testThen (Prog.Decides.yesThen_sub Prog.Decides.ret_yes)) _ hk
            with ⟨rfl, hanc, hs, -⟩ | ⟨rfl, hn⟩
          · exact .inl ⟨rfl, _, _, _, _, _, _, _, hr, hrefs, hrefs', hcs, hcs', hs, hanc⟩
          · refine .inr ⟨rfl, ?_⟩
            rintro ⟨r₀, l₀, l₀', R₀, R₀', cs₀, cs₀', -, hA, hB, hc, hc', hs, hanc⟩
            obtain ⟨rfl, -⟩ := hA.nf_shape hc h₁
            obtain ⟨rfl, rfl⟩ := hrefs.det hA
            obtain ⟨rfl, rfl⟩ := hrefs'.det hB
            exact hn ⟨hanc, hs, trivial⟩
        · refine .inr ⟨rfl, ?_⟩
          rintro ⟨r₀, l₀, l₀', R₀, R₀', cs₀, cs₀', -, hA, hB, hc, hc', -⟩
          obtain ⟨rfl, -⟩ := hA.nf_shape hc h₁
          obtain ⟨-, hl'⟩ := hB.nf_shape hc' h₂
          exact hr₂.refs_no hne ⟨_, _, hB.level_congr (Setoid.symm hl')⟩
      · refine .inr ⟨rfl, ?_⟩
        rintro ⟨r₀, l₀, l₀', R₀, R₀', cs₀, cs₀', -, hA, -, hc, -⟩
        obtain ⟨rfl, hl⟩ := hA.nf_shape hc h₁
        exact hr₁.refs_no hne ⟨_, _, hA.level_congr (Setoid.symm hl)⟩
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨r₀, l₀, l₀', R₀, R₀', cs₀, cs₀', hr₀, hA, hB, hc, hc', -⟩
      obtain ⟨rfl, -⟩ := hA.nf_shape hc h₁
      obtain ⟨rfl, -⟩ := hB.nf_shape hc' h₂
      exact hnp ⟨rfl, hr₀⟩
  · rename_i hne
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    rintro ⟨r₀, l₀, l₀', R₀, R₀', cs₀, cs₀', -, hA, hB, hc, hc', -⟩
    cases hA with
    | base => exact hc rfl
    | step hn _ _ _ _ =>
      cases hB with
      | base => exact hc' rfl
      | step hn' _ _ _ _ => exact hne _ _ _ _ _ _ _ _ (W.det h₁ hn) (W.det h₂ hn')

omit hS hL in
theorem subKGProg_decides {Γ : Ctx} {A B w₁ w₂ : Term} (h₁ : W.nf A w₁) (h₂ : W.nf B w₂) :
    Prog.Decides W (Answer.Correct E' W U k1) (subKGProg E' k1 Γ A B w₁ w₂)
      (Alg.SubKG E' W U k1 Γ A B w₁ w₂) := by
  cases k1 with
  | true =>
    exact (subClassEntProg_decides.orElse (subClassSubProg_decides.orElse
      (subJoinIProg_decides.orElse (subJoinIProg_decides.orElse
      (subJoinLProg_decides.orElse (subSingProg_decides.orElse
      (subClassSetProg_decides.orElse (subClassVarProg_decides.orElse
      (subRecProg_decides.orElse (subRefProg_decides h₁ h₂)))))))))).congr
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
          rcases ((subStructProg_decides hS hL).orElse (subKGProg_decides hw₁ hw₂)) _ hk with
            ⟨rfl, hP⟩ | ⟨rfl, hnP⟩
          · exact (Alg.sub_iff_nf hw₁ hw₂).mpr (.inr hP)
          · intro hs
            rcases (Alg.sub_iff_nf hw₁ hw₂).mp hs with hd | hP
            · exact hnc hd
            · exact hnP hP

omit hS hL in
/-- The program that reads an iterated refinement answers as `AlgRefs` reads it. -/
theorem checker_correct_refs {r : Name} {l : Level} {A : Term} {ans : Answer}
    (h : Eval W (Answer.Correct E' W U k1) (checker E' U k1 (.refs r l A)) ans) :
    Answer.Correct E' W U k1 (.refs r l A) ans := by
  simp only [checker] at h
  cases h with
  | whnf hn hk =>
    beta_reduce at hk
    split at hk
    · rcases Eval.testThen_inv hk with ⟨⟨rfl, hl'⟩, hk⟩ | ⟨hnp, rfl⟩
      · cases hk with
        | whnf hc hk =>
          beta_reduce at hk
          split at hk
          · rcases Eval.testThen_inv hk with ⟨hin, hk⟩ | ⟨hnin, rfl⟩
            · rcases Eval.inferThen_inv hk with ⟨N, hN, hk⟩ | ⟨r₁, hr₁, hne, rfl⟩
              · cases Eval.ret_inv hk
                obtain ⟨R, cs, rfl, hrefs⟩ := hN
                exact ⟨R, _ :: cs, rfl, .step hn hl' hc hin hrefs⟩
              · rintro ⟨R, cs, hrefs⟩
                cases hrefs with
                | base hn₀ hR => cases W.det hn hn₀; cases hR
                | step hn₀ _ _ _ h₁ =>
                  obtain ⟨-, -, rfl, -⟩ := Term.mkRef_inj (W.det hn hn₀)
                  exact hr₁.refs_no hne ⟨_, _, h₁⟩
            · rintro ⟨R, cs, hrefs⟩
              cases hrefs with
              | base hn₀ hR => cases W.det hn hn₀; cases hR
              | step hn₀ _ hc₀ hin₀ _ =>
                obtain ⟨-, -, -, rfl⟩ := Term.mkRef_inj (W.det hn hn₀)
                cases W.det hc hc₀
                exact hnin hin₀
          · rename_i hne
            cases Eval.ret_inv hk
            rintro ⟨R, cs, hrefs⟩
            cases hrefs with
            | base hn₀ hR => cases W.det hn hn₀; cases hR
            | step hn₀ _ hc₀ _ _ =>
              obtain ⟨-, -, -, rfl⟩ := Term.mkRef_inj (W.det hn hn₀)
              exact hne _ (W.det hc hc₀)
      · rintro ⟨R, cs, hrefs⟩
        cases hrefs with
        | base hn₀ hR => cases W.det hn hn₀; cases hR
        | step hn₀ hl₀ _ _ _ =>
          obtain ⟨rfl, rfl, -, -⟩ := Term.mkRef_inj (W.det hn hn₀)
          exact hnp ⟨rfl, hl₀⟩
    · rename_i hne
      rcases Eval.testThen_inv hk with ⟨⟨v, hR⟩, hk⟩ | ⟨hnp, rfl⟩
      · cases Eval.ret_inv hk
        exact ⟨_, [], rfl, .base hn hR⟩
      · rintro ⟨R, cs, hrefs⟩
        cases hrefs with
        | base hn₀ hR => cases W.det hn hn₀; exact hnp ⟨_, hR⟩
        | step hn₀ _ _ _ _ => exact hne _ _ _ _ (W.det hn hn₀)

omit hS hL in
/-- The program that reads the record type under the singleton layers of a type answers as
`AlgRecOf` reads it. -/
theorem checker_correct_recOf {C : Term} {ans : Answer}
    (h : Eval W (Answer.Correct E' W U k1) (checker E' U k1 (.recOf C)) ans) :
    Answer.Correct E' W U k1 (.recOf C) ans := by
  simp only [checker, recOfProg] at h
  cases h with
  | whnf hn hk =>
    beta_reduce at hk
    split at hk
    · rcases Eval.testThen_inv hk with ⟨hs, hk⟩ | ⟨hns, rfl⟩
      · rcases Eval.inferThen_inv hk with ⟨R, hR, hk⟩ | ⟨r₁, hr₁, hne, rfl⟩
        · cases Eval.ret_inv hk
          exact .step hn hs hR
        · intro R hR
          cases hR with
          | base hn₀ hR₀ => cases W.det hn hn₀; cases hR₀
          | step hn₀ _ h₁ =>
            have he : Term.app (Term.app _ _) _ = Term.app (Term.app _ _) _ := W.det hn hn₀
            injection he with he₁ _
            injection he₁ with _ he₂
            subst he₂
            exact hr₁.recOf_no hne _ h₁
      · intro R hR
        cases hR with
        | base hn₀ hR₀ => cases W.det hn hn₀; cases hR₀
        | step hn₀ hs₀ _ =>
          have he : Term.app (Term.app _ _) _ = Term.app (Term.app _ _) _ := W.det hn hn₀
          injection he with he₁ _
          injection he₁ with he₂ _
          injection he₂ with he₃ _
          subst he₃
          exact hns hs₀
    · rename_i hne
      rcases Eval.testThen_inv hk with ⟨⟨v, hR⟩, hk⟩ | ⟨hnp, rfl⟩
      · cases Eval.ret_inv hk
        exact .base hn hR
      · intro R hR
        cases hR with
        | base hn₀ hR₀ => cases W.det hn hn₀; exact hnp ⟨_, hR₀⟩
        | step hn₀ _ _ => exact hne _ _ _ _ (W.det hn hn₀)

omit hS hL in
/-- The program that reads the principal type of a weak-head neutral answers as `AlgNe` reads
it. -/
theorem checker_correct_ne {Γ : Ctx} {n : Term} {ans : Answer}
    (h : Eval W (Answer.Correct E' W U k1) (checker E' U k1 (.ne Γ n)) ans) :
    Answer.Correct E' W U k1 (.ne Γ n) ans := by
  cases n with
  | bvar i =>
    simp only [checker, neProg] at h
    cases hl : Γ.lookup? i with
    | some A =>
      simp only [hl] at h
      cases Eval.ret_inv h
      exact .bvar (Ctx.lookup?_iff.mp hl)
    | none =>
      simp only [hl] at h
      cases Eval.ret_inv h
      intro C hC
      cases hC with
      | bvar hl' => rw [Ctx.lookup?_iff.mpr hl'] at hl; cases hl
  | const c ls =>
    simp only [checker, neProg] at h
    cases h with
    | testT hp hk =>
      obtain ⟨hk1, rfl, cls, hcls⟩ := hp
      simp only [hcls.clsOf?] at hk
      cases Eval.ret_inv hk
      exact .cls hk1 hcls
    | testF hnp hk =>
      cases hc : E'.type? c with
      | some p =>
        obtain ⟨m, A⟩ := p
        simp only [hc] at hk
        cases Eval.ret_inv hk
        exact .const hc hnp
      | none =>
        simp only [hc] at hk
        cases Eval.ret_inv hk
        intro C hC
        cases hC with
        | const hc' _ => rw [hc] at hc'; cases hc'
        | cls hk1 hcls => exact hnp ⟨hk1, rfl, _, hcls⟩
  | app n a =>
    simp only [checker, neProg] at h
    rcases Eval.inferThen_inv h with ⟨C, hC, hk⟩ | ⟨r₁, hr₁, hne, rfl⟩
    · have hC' : AlgNe E' W k1 Γ n C := hC
      rcases Eval.whPi_inv hk with ⟨A, B, hw, hk⟩ | ⟨w, hw, hno, rfl⟩
      · cases Eval.ret_inv hk
        exact .app hC' hw
      · intro C₁ h₁
        cases h₁ with
        | app h₂ hw₂ => cases hC'.det h₂; exact hno _ _ (W.det hw hw₂)
    · intro C₁ h₁
      cases h₁ with
      | app h₂ _ => exact hr₁.ne_no hne _ h₂
  | fst n =>
    simp only [checker, neProg] at h
    rcases Eval.inferThen_inv h with ⟨C, hC, hk⟩ | ⟨r₁, hr₁, hne, rfl⟩
    · have hC' : AlgNe E' W k1 Γ n C := hC
      rcases Eval.whSigma_inv hk with ⟨A, B, hw, hk⟩ | ⟨w, hw, hno, rfl⟩
      · cases Eval.ret_inv hk
        exact .fst hC' hw
      · intro C₁ h₁
        cases h₁ with
        | fst h₂ hw₂ => cases hC'.det h₂; exact hno _ _ (W.det hw hw₂)
    · intro C₁ h₁
      cases h₁ with
      | fst h₂ _ => exact hr₁.ne_no hne _ h₂
  | snd n =>
    simp only [checker, neProg] at h
    rcases Eval.inferThen_inv h with ⟨C, hC, hk⟩ | ⟨r₁, hr₁, hne, rfl⟩
    · have hC' : AlgNe E' W k1 Γ n C := hC
      rcases Eval.whSigma_inv hk with ⟨A, B, hw, hk⟩ | ⟨w, hw, hno, rfl⟩
      · cases Eval.ret_inv hk
        exact .snd hC' hw
      · intro C₁ h₁
        cases h₁ with
        | snd h₂ hw₂ => cases hC'.det h₂; exact hno _ _ (W.det hw hw₂)
    · intro C₁ h₁
      cases h₁ with
      | snd h₂ _ => exact hr₁.ne_no hne _ h₂
  | proj n l =>
    simp only [checker, neProg] at h
    rcases Eval.inferThen_inv h with ⟨C, hC, hk⟩ | ⟨r₁, hr₁, hne, rfl⟩
    · have hC' : AlgNe E' W k1 Γ n C := hC
      rcases Eval.inferThen_inv hk with ⟨R, hR, hk⟩ | ⟨r₂, hr₂, hne₂, rfl⟩
      · have hR' : AlgRecOf E' W C R := hR
        cases hf : recFieldType? n l R with
        | some A =>
          simp only [hf] at hk
          cases Eval.ret_inv hk
          exact .proj hC' hR' hf
        | none =>
          simp only [hf] at hk
          cases Eval.ret_inv hk
          intro C₁ h₁
          cases h₁ with
          | proj h₂ hR₂ hf₂ =>
            cases hC'.det h₂
            cases hR'.det hR₂
            rw [hf] at hf₂
            cases hf₂
      · intro C₁ h₁
        cases h₁ with
        | proj h₂ hR₂ _ => cases hC'.det h₂; exact hr₂.recOf_no hne₂ _ hR₂
    · intro C₁ h₁
      cases h₁ with
      | proj h₂ _ _ => exact hr₁.ne_no hne _ h₂
  | jelim a C d b p =>
    simp only [checker, neProg] at h
    cases Eval.ret_inv h
    exact .jelim
  | _ =>
    simp only [checker, neProg] at h
    cases Eval.ret_inv h
    intro C hC
    cases hC

omit hS hL in
/-- The program that reads the universe of a type answers as `AlgUniv` reads it. -/
theorem checker_correct_univ {Γ : Ctx} {T : Term} {ans : Answer}
    (h : Eval W (Answer.Correct E' W U k1) (checker E' U k1 (.univ Γ T)) ans) :
    Answer.Correct E' W U k1 (.univ Γ T) ans := by
  simp only [checker, univProg] at h
  cases h with
  | whnf hw hk =>
    rename_i w
    cases w with
    | sort ℓ =>
      cases Eval.ret_inv hk
      exact ⟨_, rfl, .sort hw⟩
    | pi A B =>
      rcases Eval.univThen_inv hk with ⟨u₁, hu₁, hk⟩ | ⟨hno, rfl⟩
      · rcases Eval.univThen_inv hk with ⟨u₂, hu₂, hk⟩ | ⟨hno, rfl⟩
        · cases Eval.ret_inv hk
          exact ⟨_, rfl, .pi hw hu₁ hu₂⟩
        · intro u hu
          obtain ⟨u₁', u₂', -, hB, -⟩ := (AlgUniv.iff_nf hw).mp hu
          exact hno _ hB
      · intro u hu
        obtain ⟨u₁', u₂', hA, -, -⟩ := (AlgUniv.iff_nf hw).mp hu
        exact hno _ hA
    | sigma A B =>
      rcases Eval.univThen_inv hk with ⟨u₁, hu₁, hk⟩ | ⟨hno, rfl⟩
      · rcases Eval.univThen_inv hk with ⟨u₂, hu₂, hk⟩ | ⟨hno, rfl⟩
        · cases Eval.ret_inv hk
          exact ⟨_, rfl, .sigma hw hu₁ hu₂⟩
        · intro u hu
          obtain ⟨u₁', u₂', -, hB, -⟩ := (AlgUniv.iff_nf hw).mp hu
          exact hno _ hB
      · intro u hu
        obtain ⟨u₁', u₂', hA, -, -⟩ := (AlgUniv.iff_nf hw).mp hu
        exact hno _ hA
    | ident A a b =>
      cases Eval.ret_inv hk
      exact ⟨_, rfl, .ident hw⟩
    | recEmpty v =>
      cases Eval.ret_inv hk
      exact ⟨_, rfl, .recTy hw (.empty v)⟩
    | recCons l A R =>
      cases hf : (recCons l A R).recFields? with
      | none =>
        simp only [hf] at hk
        cases Eval.ret_inv hk
        intro u hu
        obtain ⟨v, hR, -⟩ := (AlgUniv.iff_nf hw).mp hu
        obtain ⟨fs, hfs⟩ := hR.recFields?
        rw [hf] at hfs
        cases hfs
      | some p =>
        obtain ⟨v, fs⟩ := p
        simp only [hf] at hk
        rcases Eval.testThen_inv hk with ⟨hR, hk⟩ | ⟨hn, rfl⟩
        · cases Eval.ret_inv hk
          exact ⟨_, rfl, .recTy hw hR⟩
        · intro u hu
          obtain ⟨v', hR, -⟩ := (AlgUniv.iff_nf hw).mp hu
          obtain ⟨fs', hfs⟩ := hR.recFields?
          rw [hf] at hfs
          cases hfs
          exact hn hR
    | _ =>
      rcases Eval.inferThen_inv hk with ⟨C, hC, hk⟩ | ⟨r₁, hr₁, hne, rfl⟩
      · have hC' : AlgNe E' W k1 Γ _ C := hC
        rcases Eval.whUniv_inv hk with ⟨u, hu, hk⟩ | ⟨hno, rfl⟩
        · cases Eval.ret_inv hk
          exact ⟨u, rfl, .ne hw hC' hu⟩
        · intro u hu
          obtain ⟨C₁, hne₁, hs₁⟩ := (AlgUniv.iff_nf hw).mp hu
          cases hC'.det hne₁
          exact hno u hs₁
      · intro u hu
        obtain ⟨C₁, hne₁, -⟩ := (AlgUniv.iff_nf hw).mp hu
        exact hr₁.ne_no hne C₁ hne₁

omit hS hL in
/-- The program that reads a type as graph data decides `AlgJoinTarget`, by the weak-head normal
form of the type. -/
theorem dataProg_decides {B : Term} :
    Prog.Decides W (Answer.Correct E' W U k1) (dataProg E' B) (AlgJoinTarget E' W B) := by
  refine Prog.Decides.whnf fun w hw ↦ ?_
  split
  · refine (Prog.Decides.testThen Prog.Decides.ret_yes).congr ⟨?_, ?_⟩
    · rintro ⟨⟨hc, ht⟩, -⟩
      exact .set hw hc ht
    · intro h
      cases h with
      | set hn hc ht => cases W.det hw hn; exact ⟨⟨hc, ht⟩, trivial⟩
      | join hn _ => cases W.det hw hn
      | ref hn _ => cases W.det hw hn
      | sing hn _ _ => cases W.det hw hn
      | nil hn => cases W.det hw hn
      | cons hn _ _ _ _ => cases W.det hw hn
  · refine ((Prog.Decides.testThen Prog.Decides.ret_yes).orElse (Prog.Decides.testThen
      (Prog.Decides.yesThen_data Prog.Decides.ret_yes))).congr ⟨?_, ?_⟩
    · rintro (⟨hj | hr, -⟩ | ⟨hs, hT, -⟩)
      · exact .join hw hj
      · exact .ref hw hr
      · exact .sing hw hs hT
    · intro h
      cases h with
      | set hn _ _ => cases W.det hw hn
      | join hn hj =>
        obtain ⟨rfl, -⟩ := Term.mkRef_inj (W.det hw hn)
        exact .inl ⟨.inl hj, trivial⟩
      | ref hn hr =>
        obtain ⟨rfl, -⟩ := Term.mkRef_inj (W.det hw hn)
        exact .inl ⟨.inr hr, trivial⟩
      | sing hn hs hT =>
        obtain ⟨rfl, -, rfl, -⟩ := Term.mkRef_inj (W.det hw hn)
        exact .inr ⟨hs, hT, trivial⟩
      | nil hn => cases W.det hw hn
      | cons hn _ _ _ _ => cases W.det hw hn
  · exact Prog.Decides.ret_yes.congr ⟨fun _ ↦ .nil hw, fun _ ↦ trivial⟩
  · refine (Prog.Decides.testThen (Prog.Decides.yesThen_data (Prog.Decides.yesThen_data
      Prog.Decides.ret_yes))).congr ⟨?_, ?_⟩
    · rintro ⟨⟨⟨v, hR⟩, hl⟩, hA, hRd, -⟩
      exact .cons hw hR hl hA hRd
    · intro h
      cases h with
      | set hn _ _ => cases W.det hw hn
      | join hn _ => cases W.det hw hn
      | ref hn _ => cases W.det hw hn
      | sing hn _ _ => cases W.det hw hn
      | nil hn => cases W.det hw hn
      | cons hn hR hl hA hRd =>
        cases W.det hw hn
        exact ⟨⟨⟨_, hR⟩, hl⟩, hA, hRd, trivial⟩
  · rename_i h₁ h₂ h₃ h₄
    refine Prog.Decides.ret_no.congr ⟨False.elim, ?_⟩
    intro h
    cases h with
    | set hn _ _ => exact h₁ _ (W.det hw hn)
    | join hn _ => exact h₂ _ _ _ _ (W.det hw hn)
    | ref hn _ => exact h₂ _ _ _ _ (W.det hw hn)
    | sing hn _ _ => exact h₂ _ _ _ _ (W.det hw hn)
    | nil hn => exact h₃ _ (W.det hw hn)
    | cons hn _ _ _ _ => exact h₄ _ _ _ (W.det hw hn)

omit hS hL in
/-- The program that reads a type as graph data answers as `AlgJoinTarget` reads it. -/
theorem checker_correct_data {B : Term} {ans : Answer}
    (h : Eval W (Answer.Correct E' W U k1) (checker E' U k1 (.data B)) ans) :
    Answer.Correct E' W U k1 (.data B) ans := by
  rcases dataProg_decides _ h with ⟨rfl, hP⟩ | ⟨rfl, hnP⟩
  · exact hP
  · exact hnP

theorem checker_correct {q : Query} {r : Answer}
    (h : Eval W (Answer.Correct E' W U k1) (checker E' U k1 q) r) :
    Answer.Correct E' W U k1 q r := by
  cases q with
  | inf => exact checker_correct_inf hS hL h
  | chk => exact checker_correct_chk h
  | chkForm => exact checker_correct_form hS hL h
  | sub => exact checker_correct_sub hS hL h
  | refs => exact checker_correct_refs h
  | ne => exact checker_correct_ne h
  | univ => exact checker_correct_univ h
  | recOf => exact checker_correct_recOf h
  | data => exact checker_correct_data h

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
    | exact congrArg Answer.type (AlgNe.det hc hc')
    | exact congrArg Answer.type (AlgRecOf.det hc hc')
    | exact (hc' ⟨_, _, hc.choose_spec.choose_spec.2⟩).elim
    | exact (hc ⟨_, _, hc'.choose_spec.choose_spec.2⟩).elim
    | exact (hc' _ hc.choose_spec.2).elim
    | exact (hc _ hc'.choose_spec.2).elim
    | (obtain ⟨R, cs, rfl, h₁⟩ := hc
       obtain ⟨R', cs', rfl, h₂⟩ := hc'
       obtain ⟨rfl, rfl⟩ := h₁.det h₂
       rfl)
    | (obtain ⟨u, rfl, h₁⟩ := hc
       obtain ⟨u', rfl, h₂⟩ := hc'
       rw [h₁.det h₂])

end CheckerCorrect

/-! ### Runs from the readings -/

section OfReading

variable {E' : Env} {P : Query → Prog}

/-- A run of `Prog.whUniv` on a type that `AlgSort` reads continues at the level read. -/
theorem Exec.whUniv_of {C : Term} {u : Level} {k : Level → Prog} {r : Answer}
    (hs : AlgSort E' W k1 C u) (hk : Exec W P (k u) r) : Exec W P (.whUniv E' k1 C k) r := by
  rcases hs with hn | ⟨hk1, rfl, cls, hc, hn⟩
  · exact .whnf hn hk
  · exact .whnf hn (.testT ⟨hk1, hc⟩ hk)

/-- The procedure reads the record type under the singleton layers of a type that `AlgRecOf`
reads: the run terminates with the record type. -/
theorem Run.of_algRecOf {C R : Term} (h : AlgRecOf E' W C R) :
    Run W E' U k1 (.recOf C) (.type R) := by
  induction h with
  | base hn hR =>
    cases hR with
    | empty => exact .whnf hn (.testT ⟨_, .empty _⟩ .ret)
    | cons l A R hR hl => exact .whnf hn (.testT ⟨_, .cons l A R hR hl⟩ .ret)
  | step hn hs _ ih => exact .whnf hn (.testT hs (.call ih .ret))

/-- The procedure reads graph data that `AlgJoinTarget` reads: the run accepts. -/
theorem Run.of_algJoinTarget {B : Term} (h : AlgJoinTarget E' W B) :
    Run W E' U k1 (.data B) .yes := by
  induction h with
  | set hn hc ht => exact .whnf hn (.testT ⟨hc, ht⟩ .ret)
  | join hn hj => exact .whnf hn (.testT (.inl hj) .ret)
  | ref hn hr => exact .whnf hn (.testT (.inr hr) .ret)
  | @sing _ _ _ s _ hn hs _ ih =>
    by_cases hjr : E'.KGJoin E'.rules s ∨ E'.KGRef E'.rules s
    · exact .whnf hn (.testT hjr .ret)
    · exact .whnf hn (.testF hjr (.testT hs (.call ih .ret)))
  | nil hn => exact .whnf hn .ret
  | cons hn hR hl _ _ ihA ihR =>
    exact .whnf hn (.testT ⟨⟨_, hR⟩, hl⟩ (.call ihA (.call ihR .ret)))

/-- The procedure reads the principal type of a weak-head neutral that `AlgNe` reads: the run
terminates with the type. -/
theorem Run.of_algNe {Γ : Ctx} {n C : Term} (h : AlgNe E' W k1 Γ n C) :
    Run W E' U k1 (.ne Γ n) (.type C) := by
  induction h with
  | bvar hl =>
    simp only [Run, checker, neProg, Ctx.lookup?_iff.mpr hl]
    exact .ret
  | const hc hno =>
    refine .testF hno ?_
    simp only [hc]
    exact .ret
  | cls hk hcls =>
    refine .testT ⟨hk, rfl, _, hcls⟩ ?_
    simp only [hcls.clsOf?]
    exact .ret
  | app _ hC ih => exact .call ih (.whnf hC .ret)
  | fst _ hC ih => exact .call ih (.whnf hC .ret)
  | snd _ hC ih => exact .call ih (.whnf hC .ret)
  | proj _ hR hf ih =>
    refine .call ih (.call (Run.of_algRecOf hR) ?_)
    simp only [hf]
    exact .ret
  | jelim => exact .ret

/-- On a term that is not of the form of a weak-head neutral, the reading of a principal type
rejects at once. -/
theorem Run.ne_of_not_isNeForm {Γ : Ctx} {n : Term} (h : ¬ n.IsNeForm) :
    Run W E' U k1 (.ne Γ n) .no := by
  cases n <;> first
    | exact .ret
    | exact absurd (by simp [Term.IsNeForm, Term.formIdx]) h

/-- The procedure reads the universe of a type that `AlgUniv` reads: the run terminates with
the universe at the level. -/
theorem Run.of_algUniv {Γ : Ctx} {T : Term} {u : Level} (h : AlgUniv E' W k1 Γ T u) :
    Run W E' U k1 (.univ Γ T) (.type (Term.sort u)) := by
  induction h with
  | sort hn => exact .whnf hn .ret
  | pi hn _ _ ihA ihB => exact .whnf hn (.call ihA (.call ihB .ret))
  | sigma hn _ _ ihA ihB => exact .whnf hn (.call ihA (.call ihB .ret))
  | ident hn => exact .whnf hn .ret
  | recTy hn hR =>
    cases hR with
    | empty => exact .whnf hn .ret
    | cons l A R hR hl =>
      obtain ⟨fs, hfs⟩ := (Term.IsRecTy.cons l A R hR hl).recFields?
      refine .whnf hn ?_
      simp only [hfs]
      exact .testT (.cons l A R hR hl) .ret
  | ne hn hne hs =>
    have hrun : Run W E' U k1 (.ne _ _) (.type _) := Run.of_algNe hne
    cases hne <;> exact .whnf hn (.call hrun (Exec.whUniv_of hs .ret))

end OfReading

end Eigenius
