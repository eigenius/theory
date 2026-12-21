module

public import EigeniusTheory.TypeTheory.Typing
public import EigeniusTheory.TypeTheory.Telescopes

/-!
# Well-formed environments

Chapter 2, Section 2.7 (`fig:mltt-environment`, Rules `E-Empty`, `E-Ax`, `E-Def`, and `E-Ind`),
with Rule `E-KG` for the class system of a knowledge graph (Chapter 5).

An environment is well formed when each declaration is checked in the environment of the
declarations before it: the type of an axiom is a type in the empty context, and the body of a
definition has its type there, both under the `δ`-rules of the earlier declarations and with the
declaration's own level parameters in scope; an inductive declaration binds fresh and distinct
names and is admissible; and a class system binds fresh and distinct names and types each
resource by one of its classes (`KGDecl.WF`). A judgment has
its free variables in its context (`Derivable.closedMotive`), so the types and bodies of a
well-formed environment are closed, which discharges the hypotheses `Env.ClosedTypes` and
`Env.ClosedBodies` of the metatheory.
-/

@[expose] public section

namespace Eigenius

open Term

/-! ### Free variables of a judgment -/

namespace Ctx

/-- Each entry of a context is closed in the context below it. -/
def Closed : Ctx → Prop
  | [] => True
  | A :: Γ => A.ClosedN Γ.length ∧ Closed Γ

theorem Lookup.lt_length {Γ : Ctx} {i : Nat} {A : Term} (h : Γ.Lookup i A) : i < Γ.length := by
  induction h with
  | zero => exact Nat.succ_pos _
  | succ _ ih => exact Nat.succ_lt_succ ih

/-- The type of a variable of a closed context is closed in that context. -/
theorem Lookup.closedN {Γ : Ctx} {i : Nat} {A : Term} (hΓ : Γ.Closed) (h : Γ.Lookup i A) :
    A.ClosedN Γ.length := by
  induction h with
  | zero => exact hΓ.1.liftN
  | succ _ ih => exact (ih hΓ.2).liftN

end Ctx

/-- The free variables of a derivable judgment lie in its context, and the entries of the
context are closed in the contexts below them: the statement for the induction over
derivations. -/
def Judgment.ClosedMotive : Judgment → Prop
  | .ctx Γ => Γ.Closed
  | .typ Γ a A => Γ.Closed ∧ a.ClosedN Γ.length ∧ A.ClosedN Γ.length
  | .sub Γ A B => Γ.Closed ∧ A.ClosedN Γ.length ∧ B.ClosedN Γ.length

variable {E : Env} {S : RuleSet} {U : Nat}

theorem Derivable.closedMotive (hE : E.ClosedTypes) {j : Judgment} (h : Derivable E S U j) :
    j.ClosedMotive := by
  induction h with
    dsimp only [Judgment.ClosedMotive, Term.ClosedN, Ctx.Closed, List.length_cons] at *
  | ext _ ih => exact ⟨ih.2.1, ih.1⟩
  | var _ hi ih => exact ⟨ih, hi.lt_length, hi.closedN ih⟩
  | conv _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₁.2.1, ih₂.2.1⟩
  | sub _ _ _ ih₁ _ ih₃ => exact ⟨ih₁.1, ih₁.2.1, ih₃.2.1⟩
  | sort _ _ ih => exact ⟨ih, trivial, trivial⟩
  | const _ hc _ _ ih => exact ⟨ih, trivial, (hE _ _ _ hc).instL.mono (Nat.zero_le _)⟩
  | piF _ _ ih₁ ih₂ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1⟩, trivial⟩
  | piI _ ih => exact ⟨ih.1.2, ⟨ih.1.1, ih.2.1⟩, ⟨ih.1.1, ih.2.2⟩⟩
  | piE _ _ ih₁ ih₂ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1⟩, ih₁.2.2.2.inst ih₂.2.1⟩
  | sigmaF _ _ ih₁ ih₂ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1⟩, trivial⟩
  | sigmaI _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1⟩, ⟨ih₁.2.2, ih₃.2.1⟩⟩
  | sigmaE₁ _ ih => exact ⟨ih.1, ih.2.1, ih.2.2.1⟩
  | sigmaE₂ _ ih => exact ⟨ih.1, ih.2.1, ih.2.2.2.inst ih.2.1⟩
  | ann _ _ ih₁ ih₂ => exact ⟨ih₁.1, ⟨ih₂.2.1, ih₁.2.1⟩, ih₁.2.1⟩
  | idF _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1, ih₃.2.1⟩, trivial⟩
  | idI _ ih => exact ⟨ih.1, ih.2.1, ih.2.2, ih.2.1, ih.2.1⟩
  | idE _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact ⟨ih₁.1, ⟨ih₄.2.2.2.1, ih₁.2.1, ih₂.2.1, ih₃.2.1, ih₄.2.1⟩, ⟨ih₁.2.1, ih₃.2.1⟩,
      ih₄.2.1⟩
  | subConv _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₁.2.1, ih₂.2.1⟩
  | subCum _ _ _ _ ih => exact ⟨ih, trivial, trivial⟩
  | subTrans _ _ _ ih₁ _ ih₃ => exact ⟨ih₁.1, ih₁.2.1, ih₃.2.2⟩
  | subPi _ _ _ _ _ ih₂ ih₃ => exact ⟨ih₂.1, ih₂.2.1, ih₃.2.1⟩
  | subClassEnt _ _ ih => exact ⟨ih, trivial, trivial⟩
  | subClassSub _ _ ih => exact ⟨ih, trivial, trivial⟩
  | singI _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₁.2.1, Term.closedN_mkSing ih₂.2.1 ih₁.2.1⟩
  | subJoinI _ _ _ hT ih₁ ih₂ =>
    exact ⟨ih₁.1, Term.of_eq_or (P := fun X ↦ X.ClosedN _) hT ih₁.2.1 ih₂.2.1,
      Term.closedN_mkJoin ih₁.2.1 ih₂.2.1⟩
  | subJoinL _ _ _ _ _ _ ih₁ ih₂ ih₃ _ =>
    exact ⟨ih₁.1, Term.closedN_mkJoin ih₁.2.1 ih₂.2.1, ih₃.2.2⟩
  | subSing _ _ _ _ _ ih₁ ih₂ ih₃ =>
    exact ⟨ih₁.1, Term.closedN_mkSing ih₂.2.1 ih₁.2.1, ih₃.2.2⟩
  | recEmptyF _ _ ih => exact ⟨ih, trivial, trivial⟩
  | recConsF _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1⟩, trivial⟩
  | rvalEmpty _ _ ih => exact ⟨ih, trivial, trivial⟩
  | rvalConsHit _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₂.2.1⟩, ih₃.2.1⟩
  | rvalConsExtra _ _ _ _ _ _ ih₁ _ ih₃ => exact ⟨ih₁.1, ⟨ih₁.2.1, ih₃.2.1⟩, ih₃.2.2⟩
  | @recE Γ r R A l w _ _ hf ih =>
    refine ⟨ih.1, ih.2.1, ?_⟩
    have haux : ∀ (R : Term) (es : List Term) (A : Term),
        R.ClosedN (Γ.length + es.length) → (∀ e ∈ es, e.ClosedN Γ.length) →
        recFieldTypeAux r l es R = some A → A.ClosedN Γ.length := by
      intro R
      induction R with
      | recCons k B R' _ ihR' =>
        intro es A hcl hes h
        simp only [recFieldTypeAux] at h
        split_ifs at h with heq
        · obtain rfl := Option.some.inj h
          have hinst : ∀ (t : Term) (es : List Term),
              t.ClosedN (Γ.length + es.length) → (∀ e ∈ es, e.ClosedN Γ.length) →
              (t.instList es).ClosedN Γ.length := by
            intro t es
            induction es generalizing t with
            | nil => intro ht _; exact ht
            | cons e es ihe =>
              intro ht he
              have ht' : (t.inst e es.length).ClosedN (Γ.length + es.length) :=
                ClosedN.instN ht (he e (List.mem_cons_self ..))
              exact ihe _ ht' fun x hx ↦ he x (List.mem_cons_of_mem _ hx)
          exact hinst B es hcl.1 hes
        · exact ihR' _ A (by simpa [List.length_append, Nat.add_assoc] using hcl.2) (fun e he ↦ by
            rcases List.mem_append.1 he with he | he
            · exact hes e he
            · simp only [List.mem_singleton] at he; subst he; exact ih.2.1) h
      | _ => intro _ _ _ _ h; simp [recFieldTypeAux] at h
    exact haux R [] A ih.2.2 (fun _ h ↦ nomatch h) hf
  | subRec _ _ _ _ _ ih₁ ih₂ _ => exact ⟨ih₁.1, ih₁.2.1, ih₂.2.1⟩
  | classMem _ _ ih => exact ⟨ih, trivial, trivial⟩
  | subClassSet _ _ ih => exact ⟨ih, trivial, trivial⟩
  | subClassVar _ _ ih => exact ⟨ih.1, ih.2.1, trivial⟩
  | subRef _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ _ =>
    exact ⟨ih₁.1, Term.closedN_mkRefs ih₁.2.1, Term.closedN_mkRefs ih₂.2.1⟩

/-- A typed term and its type have their free variables in the context. -/
theorem HasType.closedN (hE : E.ClosedTypes) {Γ : Ctx} {a A : Term} (h : HasType E S U Γ a A) :
    a.ClosedN Γ.length ∧ A.ClosedN Γ.length :=
  (h.closedMotive hE).2

/-- A term typed in the empty context is closed, and so is its type. -/
theorem HasType.closed (hE : E.ClosedTypes) {a A : Term} (h : HasType E S U [] a A) :
    a.Closed ∧ A.Closed :=
  h.closedN hE

theorem WfCtx.closed (hE : E.ClosedTypes) {Γ : Ctx} (h : WfCtx E S U Γ) : Γ.Closed :=
  h.closedMotive hE

/-- A closed context is a closed telescope. -/
theorem Ctx.Closed.teleClosed : ∀ {Γ : Ctx}, Γ.Closed → TeleClosed Γ 0
  | [], _ => trivial
  | _ :: Γ, ⟨hA, hΓ⟩ => ⟨by simpa using hA, Ctx.Closed.teleClosed hΓ⟩

/-- The part of a closed context above a base is a telescope closed over the base. -/
theorem Ctx.Closed.teleClosed_append {Γ : Ctx} : ∀ {Θ : Ctx}, (Θ ++ Γ).Closed →
    TeleClosed Θ Γ.length
  | [], _ => trivial
  | _ :: Θ, ⟨hA, hΘ⟩ => ⟨by simpa using hA, Ctx.Closed.teleClosed_append hΘ⟩

/-- `Π` over a well-formed context is a type in the empty context, by `Π-F`. -/
theorem HasType.pis : ∀ {Θ : Ctx} {T : Term} {ℓ : Level}, WfCtx E S U Θ →
    HasType E S U Θ T (Term.sort ℓ) → ∃ ℓ', HasType E S U [] (Term.pis Θ T) (Term.sort ℓ')
  | [], T, ℓ, _, h => ⟨ℓ, h⟩
  | A :: Θ, T, ℓ, hΓ, h => by
    cases hΓ with
    | ext hA => exact HasType.pis (Θ := Θ) (T := Term.pi A T) (HasType.wfCtx hA) (.piF hA h)

/-! ### Well-formed environments -/

namespace Env

/-- Lookup in an environment extended by one declaration: the earlier declaration of the name
is in force, or the new one when the name is new. -/
theorem find?_append_singleton (E : Env) (d : Decl) (c : Name) :
    (E ++ [d]).find? c = (E.find? c).or (if c ∈ d.names then some d else none) := by
  unfold Env.find?
  rw [List.find?_append]
  by_cases hd : c ∈ d.names
  · rw [List.find?_cons_of_pos (by simp [hd]), ite_eq_left hd]
  · rw [List.find?_cons_of_neg (by simp [hd]), ite_eq_right hd, List.find?_nil]

theorem find?_append_singleton_new {E : Env} {d : Decl} {c : Name} (hf : E.find? c = none)
    (hc : c ∈ d.names) : (E ++ [d]).find? c = some d := by
  rw [find?_append_singleton, hf, Option.none_or, ite_eq_left hc]

theorem type?_append_singleton {E : Env} {d : Decl} {c : Name} {x : Nat × Term}
    (h : (E ++ [d]).type? c = some x) :
    E.type? c = some x ∨ (E.find? c = none ∧ c ∈ d.names ∧ d.typeOf? c = some x) := by
  unfold Env.type? at h ⊢
  rw [find?_append_singleton] at h
  cases hf : E.find? c with
  | some d' =>
    simp only [hf, Option.some_or] at h
    exact Or.inl (by simpa [hf] using h)
  | none =>
    simp only [hf, Option.none_or] at h
    by_cases hd : c ∈ d.names
    · rw [ite_eq_left hd] at h
      exact Or.inr ⟨rfl, hd, h⟩
    · rw [ite_eq_right hd] at h
      cases h

/-- A class of a class system with fresh names is declared at `Set` in the extended
environment. -/
theorem type?_kg_class {E : Env} {k : KGDecl} (hfresh : ∀ c ∈ k.names, E.find? c = none)
    {C : Name} (hC : C ∈ k.classes) :
    (E ++ [Decl.kg k]).type? C = some (0, Term.sort (.succ .zero)) := by
  have hn : C ∈ k.names := by simp [KGDecl.names, hC]
  unfold Env.type?
  rw [find?_append_singleton_new (d := .kg k) (hfresh C hn) hn]
  simp [Decl.typeOf?, hC]

/-- `Entity` of a class system with fresh names is declared at `Set` in the extended
environment. -/
theorem type?_kg_entity {E : Env} {k : KGDecl} (hfresh : ∀ c ∈ k.names, E.find? c = none) :
    (E ++ [Decl.kg k]).type? k.entity = some (0, Term.sort (.succ .zero)) := by
  have hn : k.entity ∈ k.names := by simp [KGDecl.names]
  unfold Env.type?
  rw [find?_append_singleton_new (d := .kg k) (hfresh _ hn) hn]
  simp [Decl.typeOf?]

/-- `Class` of a class system with fresh names is declared at `Sort 2` (`Type₁`) in the extended
environment. -/
theorem type?_kg_cls {E : Env} {k : KGDecl} (hfresh : ∀ c ∈ k.names, E.find? c = none)
    (hk : k.WF) : (E ++ [Decl.kg k]).type? k.cls = some (0, Term.sort (.succ (.succ .zero))) := by
  have hn : k.cls ∈ k.names := by simp [KGDecl.names]
  have hd := hk.distinct
  unfold Env.type?
  rw [find?_append_singleton_new (d := .kg k) (hfresh _ hn) hn]
  simp [Decl.typeOf?, hd.entity_cls.symm, hd.cls_class]

/-- `Class` of a class system with fresh names is in force in the extended environment. -/
theorem kgCls_append {E : Env} {k : KGDecl} (hfresh : ∀ c ∈ k.names, E.find? c = none)
    (hk : k.WF) : (E ++ [Decl.kg k]).KGCls (E ++ [Decl.kg k]).rules k.cls := by
  have hn : k.cls ∈ k.names := by simp [KGDecl.names]
  have hf := find?_append_singleton_new (d := .kg k) (hfresh _ hn) hn
  exact ⟨k, hf, hk, rfl, Env.arity_kg hf⟩

/-- The join of a class system with fresh names is in force in the extended environment. -/
theorem kgJoin_append {E : Env} {k : KGDecl} (hfresh : ∀ c ∈ k.names, E.find? c = none)
    (hk : k.WF) : (E ++ [Decl.kg k]).KGJoin (E ++ [Decl.kg k]).rules k.join := by
  have hn : k.join ∈ k.names := by simp [KGDecl.names]
  have hf := find?_append_singleton_new (d := .kg k) (hfresh _ hn) hn
  exact ⟨k, hf, hk, rfl, Env.arity_kg hf⟩

/-- The singleton former of a class system with fresh names is in force in the extended
environment. -/
theorem kgSing_append {E : Env} {k : KGDecl} (hfresh : ∀ c ∈ k.names, E.find? c = none)
    (hk : k.WF) : (E ++ [Decl.kg k]).KGSing (E ++ [Decl.kg k]).rules k.sing := by
  have hn : k.sing ∈ k.names := by simp [KGDecl.names]
  have hf := find?_append_singleton_new (d := .kg k) (hfresh _ hn) hn
  exact ⟨k, hf, hk, rfl, Env.arity_kg hf⟩

/-- The refinement former of a class system with fresh names is in force in the extended
environment. -/
theorem kgRef_append {E : Env} {k : KGDecl} (hfresh : ∀ c ∈ k.names, E.find? c = none)
    (hk : k.WF) : (E ++ [Decl.kg k]).KGRef (E ++ [Decl.kg k]).rules k.ref := by
  have hn : k.ref ∈ k.names := by simp [KGDecl.names]
  have hf := find?_append_singleton_new (d := .kg k) (hfresh _ hn) hn
  exact ⟨k, hf, hk, rfl, Env.arity_kg hf⟩

/-- The eliminator of the joins of a class system with fresh names has the type of Rule
`Join-E`. -/
theorem type?_kg_jcase {E : Env} {k : KGDecl} (hfresh : ∀ c ∈ k.names, E.find? c = none)
    (hk : k.WF) : (E ++ [Decl.kg k]).type? k.jcase = some (1, k.jcaseType) := by
  have hn : k.jcase ∈ k.names := by simp [KGDecl.names]
  have hd := hk.distinct
  unfold Env.type?
  rw [find?_append_singleton_new (d := .kg k) (hfresh _ hn) hn]
  simp [Decl.typeOf?, hd.entity_jcase.symm, hd.jcase_class, hd.cls_jcase.symm, hd.jcase_res,
    hd.join_jcase.symm, hd.sing_jcase.symm, hd.ref_jcase.symm]

/-- The eliminator of the singletons of a class system with fresh names has the type of Rule
`Sing-E`. -/
theorem type?_kg_singE {E : Env} {k : KGDecl} (hfresh : ∀ c ∈ k.names, E.find? c = none)
    (hk : k.WF) : (E ++ [Decl.kg k]).type? k.singE = some (1, k.singEType) := by
  have hn : k.singE ∈ k.names := by simp [KGDecl.names]
  have hd := hk.distinct
  unfold Env.type?
  rw [find?_append_singleton_new (d := .kg k) (hfresh _ hn) hn]
  simp [Decl.typeOf?, hd.entity_singE.symm, hd.singE_class, hd.cls_singE.symm, hd.singE_res,
    hd.join_singE.symm, hd.sing_singE.symm, hd.ref_singE.symm, hd.jcase_singE.symm]

theorem body?_append_singleton {E : Env} {d : Decl} {c : Name} {t : Term}
    (h : (E ++ [d]).body? c = some t) :
    E.body? c = some t ∨ (E.find? c = none ∧ c ∈ d.names ∧ d.bodyOf? c = some t) := by
  unfold Env.body? at h ⊢
  rw [find?_append_singleton] at h
  cases hf : E.find? c with
  | some d' =>
    simp only [hf, Option.some_or] at h
    exact Or.inl (by simpa [hf] using h)
  | none =>
    simp only [hf, Option.none_or] at h
    by_cases hd : c ∈ d.names
    · rw [ite_eq_left hd] at h
      exact Or.inr ⟨rfl, hd, h⟩
    · rw [ite_eq_right hd] at h
      cases h

end Env

/-- The environment extended by the family alone, over which the types of the constructors are
checked (`def:mltt-admissible` (2)). -/
def IndDecl.withFamily (d : IndDecl) (E : Env) : Env :=
  E ++ [Decl.ax d.name d.nlevels d.familyType]

/-- The universe constraint on the arguments of a constructor (`def:mltt-admissible` (4)),
innermost first: each argument type is a type at a level below the result level, or the family
is a proposition. -/
def IndDecl.ArgsUniverseOk (d : IndDecl) (E : Env) : List CtorArg → Prop
  | [] => True
  | a :: rest =>
      (∃ ℓ, HasType E E.rules d.nlevels (d.argTypes rest ++ d.params) (d.argType rest.length a)
        (Term.sort ℓ) ∧ (ℓ ≤ d.level ∨ d.level ≈ Level.zero)) ∧ d.ArgsUniverseOk E rest

/-- The argument `a` of a constructor with `m` arguments and result indices `idx`, after
`nearlier` earlier ones, is one of the result indices at the type of that index
(`def:mltt-subsingleton`): the `i`-th index erases to the argument's variable, and the
argument's type, read over all the arguments, erases to the `i`-th type of the index telescope
at the indices before it. The indices are read on their erasures: an annotation counts as the
term it annotates. An index that only mentions the argument does not fix it, so membership, not
occurrence, is tested. -/
def IndDecl.IndexAtType (d : IndDecl) (idx : List Term) (m nearlier : Nat) (a : CtorArg) :
    Prop :=
  ∃ i < idx.length, (idx.getD i (sort .zero)).erase = bvar (m - 1 - nearlier) ∧
    ((d.argType nearlier a).liftN (m - nearlier) 0).erase =
      (((d.indices.getD (d.indices.length - 1 - i) (sort .zero)).liftN m i).instRev
        (idx.take i)).erase

/-- Each argument of a constructor with `m` arguments is a proof or is one of the result
indices `idx` at the type of that index (`def:mltt-subsingleton`), innermost first: the
argument after `rest` earlier ones is the variable `m - 1 - rest.length` of the indices'
context. -/
def IndDecl.ArgsProofOrIndex (d : IndDecl) (E : Env) (idx : List Term) (m : Nat) :
    List CtorArg → Prop
  | [] => True
  | a :: rest =>
      (HasType E E.rules d.nlevels (d.argTypes rest ++ d.params) (d.argType rest.length a)
        (Term.sort .zero) ∨ d.IndexAtType idx m rest.length a) ∧
      d.ArgsProofOrIndex E idx m rest

/-- A subsingleton declaration (`def:mltt-subsingleton`): the result level is `0`, there is at
most one constructor, and each of its arguments is a proof or is one of its result indices at
the type of that index. -/
def IndDecl.Subsingleton (d : IndDecl) (E : Env) : Prop :=
  d.level ≈ Level.zero ∧ d.ctors.length ≤ 1 ∧
  ∀ c ∈ d.ctors, d.ArgsProofOrIndex E c.indices c.args.length c.args

/-- The indices of each recursive argument among `as`, innermost first, are typed against the
index telescope at the parameters, over the recursive argument's telescope, the earlier
arguments, and the parameters. -/
def IndDecl.ArgsRecurTyped (d : IndDecl) (E : Env) : List CtorArg → Prop
  | [] => True
  | .plain _ :: rest => d.ArgsRecurTyped E rest
  | .recur Θ idx :: rest =>
      (ArgsTyped E E.rules d.nlevels (Θ ++ d.argTypes rest ++ d.params)
        (Term.liftTele (Θ.length + rest.length) 0 d.indices) idx ∧
        idx.length = d.indices.length) ∧
      d.ArgsRecurTyped E rest

/-- The typing of a constructor (`def:mltt-admissible` (2)), as the kernel checks it: its
argument telescope is well formed over the parameters, its result indices are typed against
the index telescope at the parameters, and so are the indices of each recursive argument.
The condition of the definition, that the constructor's type is a type, follows
(`ctorType_sort`); the converse reads the typing of the indices off a derivation of that
condition and needs the inversion of subsumption at `Π`-types, one of the inversion lemmas of
Chapter 6 (`ch:checking`). -/
structure IndDecl.CtorTyped (d : IndDecl) (E : Env) (c : Ctor) : Prop where
  args : WfCtx E E.rules d.nlevels (d.argTypes c.args ++ d.params)
  indices : ArgsTyped E E.rules d.nlevels (d.argTypes c.args ++ d.params)
    (Term.liftTele c.args.length 0 d.indices) c.indices
  indices_length : c.indices.length = d.indices.length
  recur : d.ArgsRecurTyped E c.args

/-- Admissibility of an inductive declaration (`def:mltt-admissible`): the type of the family
is a type in the empty context; each constructor is typed over the parameters, in the
environment extended by the family alone (`CtorTyped`); the family occurs strictly positively;
the recursive arguments are non-dependent (`Nondep`); the universe constraint holds; and the
recursor eliminates into every universe only if the result level is at least `1` or the
declaration is a subsingleton (the elimination restriction of `def:mltt-recursor`). The type of
the recursor is then a type over the declaration (`IndDecl.recType_sort`). -/
structure IndDecl.Admissible (d : IndDecl) (E : Env) : Prop where
  positive : d.Positive
  nondep : d.Nondep
  family : ∃ ℓ, HasType E E.rules d.nlevels [] d.familyType (Term.sort ℓ)
  ctors : ∀ c ∈ d.ctors, d.CtorTyped (d.withFamily E) c
  universes : ∀ c ∈ d.ctors, d.ArgsUniverseOk (d.withFamily E) c.args
  elim : d.largeElim = true →
    Level.succ Level.zero ≤ d.level ∨ d.Subsingleton (d.withFamily E)

/-- The family at its parameters, seen from under a telescope `Δ` over them, has the type
`Π Δ_I. Sort ℓ` lifted over `Δ`. -/
theorem IndDecl.self_hasType {d : IndDecl} {E : Env}
    (hD : E.type? d.name = some (d.nlevels, d.familyType)) (hF : d.familyType.LevelWF d.nlevels) :
    HasType E E.rules d.nlevels [] d.self d.familyType := by
  have := Derivable.const (E := E) (S := E.rules) (U := d.nlevels) (Γ := []) .empty hD
    (Level.params_length _) (Level.params_wf d.nlevels)
  rwa [Term.instL_params hF] at this

/-- The family typed at its declared type, applied to the parameters seen from under a
telescope `Δ` over them, has the type of the index telescope into the result universe. -/
theorem IndDecl.family_app_params_of {d : IndDecl} {E : Env} (hE : E.ClosedTypes)
    (hDty : HasType E E.rules d.nlevels [] d.self d.familyType)
    {Δ : Ctx} (hΔ : WfCtx E E.rules d.nlevels (Δ ++ d.params)) :
    HasType E E.rules d.nlevels (Δ ++ d.params)
      (Term.mkApp d.self (Term.varsFrom Δ.length d.params.length))
      (Term.pis (Term.liftTele Δ.length 0 d.indices) (Term.sort d.level)) := by
  have hP : WfCtx E E.rules d.nlevels d.params := by
    have := hΔ.wfCtx_drop Δ.length
    rwa [Judgment.ctxOf, List.drop_left] at this
  have h₁ := HasType.app_vars hE (Θ := d.params) (Γ := []) (f := d.self)
    (T := Term.pis d.indices (Term.sort d.level)) (by simpa using hP) hDty
  rw [List.append_nil] at h₁
  have h₂ := h₁.weakenMany hE Δ hΔ
  rw [Term.liftN_mkApp, Term.map_liftN_varsFrom_of_le (Nat.le_refl 0), Nat.zero_add,
    Term.liftN_pis, Nat.zero_add] at h₂
  simpa [IndDecl.self, Term.liftN] using h₂

/-- The family at its parameters, seen from under a telescope `Δ` over them, has the type of
the index telescope into the result universe. -/
theorem IndDecl.family_app_params {d : IndDecl} {E : Env} (hE : E.ClosedTypes)
    (hD : E.type? d.name = some (d.nlevels, d.familyType)) (hF : d.familyType.LevelWF d.nlevels)
    {Δ : Ctx} (hΔ : WfCtx E E.rules d.nlevels (Δ ++ d.params)) :
    HasType E E.rules d.nlevels (Δ ++ d.params)
      (Term.mkApp d.self (Term.varsFrom Δ.length d.params.length))
      (Term.pis (Term.liftTele Δ.length 0 d.indices) (Term.sort d.level)) :=
  IndDecl.family_app_params_of hE (IndDecl.self_hasType hD hF) hΔ

/-- The condition (2) of `def:mltt-admissible` follows from `CtorTyped`, over an environment
typing the family at its declared type: the constructor's type is a type over the
parameters. -/
theorem IndDecl.CtorTyped.ctorType_sort_of {d : IndDecl} {E : Env} {c : Ctor}
    (hE : E.ClosedTypes) (hDty : HasType E E.rules d.nlevels [] d.self d.familyType)
    (h : d.CtorTyped E c) :
    ∃ ℓ, HasType E E.rules d.nlevels d.params
      (Term.pis (d.argTypes c.args)
        (Term.mkApp d.self (Term.varsFrom c.args.length d.params.length ++ c.indices)))
      (Term.sort ℓ) := by
  have hDp := IndDecl.family_app_params_of hE hDty h.args
  rw [IndDecl.argTypes_length] at hDp
  have hDt := HasType.mkApp_of_argsTyped hE c.indices
    (by rw [Term.liftTele_length, h.indices_length]) hDp h.indices
  rw [Term.instRev_sort, ← Term.mkApp_append] at hDt
  exact HasType.pis_sort h.args hDt

/-- The condition (2) of `def:mltt-admissible` follows from `CtorTyped`: the constructor's
type is a type over the parameters. -/
theorem IndDecl.CtorTyped.ctorType_sort {d : IndDecl} {E : Env} {c : Ctor} (hE : E.ClosedTypes)
    (hD : E.type? d.name = some (d.nlevels, d.familyType)) (hF : d.familyType.LevelWF d.nlevels)
    (h : d.CtorTyped E c) :
    ∃ ℓ, HasType E E.rules d.nlevels d.params
      (Term.pis (d.argTypes c.args)
        (Term.mkApp d.self (Term.varsFrom c.args.length d.params.length ++ c.indices)))
      (Term.sort ℓ) :=
  IndDecl.CtorTyped.ctorType_sort_of hE (IndDecl.self_hasType hD hF) h

/-- The declared types of the environment extended by a family are closed when the family's
type is. -/
theorem IndDecl.withFamily_closedTypes {d : IndDecl} {E : Env} (hE : E.ClosedTypes)
    (hF : ClosedN d.familyType 0) : (d.withFamily E).ClosedTypes := by
  intro c n A hc
  rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
  · exact hE _ _ _ hc
  · simp only [Decl.typeOf?] at hx
    split_ifs at hx
    cases hx
    exact hF

/-- A declaration whose family and constructors are typed over an environment with closed
declared types is closed. -/
theorem IndDecl.closed_of_typed {d : IndDecl} {E : Env} (hE : E.ClosedTypes)
    (hfam : ∃ ℓ, HasType E E.rules d.nlevels [] d.familyType (Term.sort ℓ))
    (hctors : ∀ c ∈ d.ctors, d.CtorTyped (d.withFamily E) c) : d.Closed := by
  obtain ⟨ℓ, hF⟩ := hfam
  have hFc : ClosedN d.familyType 0 := (hF.closed hE).1
  obtain ⟨hp, hI⟩ := ClosedN.pis_inv hFc
  obtain ⟨hI, -⟩ := ClosedN.pis_inv hI
  refine ⟨hp, by simpa using hI, fun c hc ↦ ?_⟩
  have hE' := IndDecl.withFamily_closedTypes hE hFc
  have hC := hctors c hc
  have hargs := (hC.args.closed hE').teleClosed_append
  refine ⟨d.argsClosed_of_argTypes hargs, fun t ht ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
  have := ((hC.indices.typed i hi).closedN hE').1
  rwa [List.length_append, IndDecl.argTypes_length] at this

/-- An admissible declaration over an environment with closed declared types is closed. -/
theorem IndDecl.Admissible.closed {d : IndDecl} {E : Env} (hE : E.ClosedTypes)
    (h : d.Admissible E) : d.Closed :=
  IndDecl.closed_of_typed hE h.family h.ctors

namespace Env

/-- A declaration in force in the environment extended by a family alone is in force in the
environment extended by the inductive declaration. -/
theorem find?_ind_of_withFamily {E : Env} {d d' : IndDecl} {c : Name}
    (h : (d.withFamily E).find? c = some (Decl.ind d')) :
    (E ++ [Decl.ind d]).find? c = some (Decl.ind d') := by
  unfold IndDecl.withFamily at h
  rw [Env.find?_append_singleton] at h
  cases hf : E.find? c with
  | some d₀ =>
    rw [hf, Option.some_or] at h
    cases h
    exact Env.find?_append hf
  | none =>
    rw [hf, Option.none_or] at h
    split at h <;> cases h

/-- `E wf` (`fig:mltt-environment`, Rules `E-Empty`, `E-Ax`, `E-Def`, and `E-Ind`, with Rule
`E-KG` for the class system of a knowledge graph of Chapter 5): each declaration binds fresh names
and is checked in the environment of the declarations before it, under that environment's rules,
with its own level parameters in scope. -/
inductive WF : Env → Prop
  /-- Rule `E-Empty`. -/
  | empty : WF []
  /-- Rule `E-Ax`. -/
  | ax {E : Env} {c : Name} {n : Nat} {A : Term} {ℓ : Level} :
      WF E → E.find? c = none → HasType E E.rules n [] A (Term.sort ℓ) → WF (E ++ [.ax c n A])
  /-- Rule `E-Def`, for a transparent or an opaque definition. -/
  | defn {E : Env} {c : Name} {n : Nat} {A t : Term} {ℓ : Level} {tr : Bool} :
      WF E → E.find? c = none → HasType E E.rules n [] A (Term.sort ℓ) →
      HasType E E.rules n [] t A → WF (E ++ [.defn c n A t tr])
  /-- Rule `E-Ind`: the names are fresh and distinct, and the declaration is admissible. -/
  | ind {E : Env} {d : IndDecl} :
      WF E → (∀ c ∈ d.names, E.find? c = none) → d.NamesDistinct → d.Admissible E →
      WF (E ++ [Decl.ind d])
  /-- Rule `E-KG`: the names are fresh, and the class system is well formed. -/
  | kg {E : Env} {k : KGDecl} :
      WF E → (∀ c ∈ k.names, E.find? c = none) → k.WF → WF (E ++ [Decl.kg k])


/-- The declared types of a well-formed environment are closed. -/
theorem WF.closedTypes {E : Env} (h : E.WF) : E.ClosedTypes := by
  induction h with
  | empty => intro c n A hc; simp [Env.type?, Env.find?] at hc
  | ax _ _ hA ih =>
    intro c' n' A' hc
    rcases type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · exact ih _ _ _ hc
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx
      cases hx
      exact (hA.closed ih).1
  | defn _ _ hA _ ih =>
    intro c' n' A' hc
    rcases type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · exact ih _ _ _ hc
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx
      cases hx
      exact (hA.closed ih).1
  | ind _hW _hfresh _hdist hadm ih =>
    rename_i E₀ d
    intro c' n' A' hc
    rcases type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · exact ih _ _ _ hc
    · have hd : d.Closed := hadm.closed ih
      simp only [Decl.typeOf?] at hx
      split_ifs at hx with h₁ h₂
      · cases hx
        exact d.familyType_closed hd
      · cases hx
        exact d.recType_closed hd
      · obtain ⟨k, hk, hkx⟩ := Option.map_eq_some_iff.mp hx
        cases hkx
        exact d.ctorType_closed hd (List.mem_of_find?_eq_some hk)
  | kg _ _ _ ih =>
    intro c' n' A' hc
    rcases type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · exact ih _ _ _ hc
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx <;> cases hx <;>
        first
        | trivial
        | exact KGDecl.singType_closed
        | exact KGDecl.jcaseType_closed _
        | exact KGDecl.singEType_closed _

/-- The bodies of the transparent definitions of a well-formed environment are closed. -/
theorem WF.closedBodies {E : Env} (h : E.WF) : E.ClosedBodies := by
  induction h with
  | empty => intro c t hc; simp [Env.body?, Env.find?] at hc
  | ax _ _ _ ih =>
    intro c' t hc
    rcases body?_append_singleton hc with hc | ⟨-, -, hb⟩
    · exact ih _ _ hc
    · cases hb
  | defn hW hfresh hA ht ih =>
    rename_i E c n A t ℓ tr
    intro c' t' hc
    rcases body?_append_singleton hc with hc | ⟨-, -, hb⟩
    · exact ih _ _ hc
    · cases tr with
      | true =>
        simp only [Decl.bodyOf?] at hb
        split_ifs at hb
        cases hb
        exact (ht.closed hW.closedTypes).1
      | false => simp [Decl.bodyOf?] at hb
  | ind _ _ _ _ ih | kg _ _ _ ih =>
    intro c' t hc
    rcases body?_append_singleton hc with hc | ⟨-, -, hb⟩
    · exact ih _ _ hc
    · simp [Decl.bodyOf?] at hb

end Env

end Eigenius
