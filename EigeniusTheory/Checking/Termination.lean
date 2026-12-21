module

public import EigeniusTheory.Checking.Procedure

/-!
# Termination and decidability

Chapter 6, Sections 6.6 and 6.7 (`thm:checking-terminates`, `cor:checking-decidable`,
`prop:checking-kg`).

Under the normalization hypothesis, in the form that the erasures of the terms that infer types
in well-formed contexts are strongly normalizing, the procedure for 𝒜ᵢ terminates: on the erased
context of a well-formed context and any term in inference mode, with the erasure of a type in
checking mode, and on the erasures of two types of one context in subsumption mode
(`Run.terminates_inf_chk`, `Run.terminates_sub`). Every type that a run reduces or compares is
the erasure of a type or a term of Kᵢ, or a component of a weak-head normal form of one, which is
the erasure of a component of a typed reduct (`Run.nf_typed`): an inferred type by the exact form
of soundness (`Alg.sound_erase`), and a type formed from a term of the input after the premise
that checks the term. So every weak-head normalization and every conversion test is on strongly
normalizing terms. Inference and checking recur on the subterms of the term, checking calls
inference on the same term, and `A-Chk-Sing` and `A-Chk-Join` check the same term against a
component of the weak-head normal form of the type, below it in the order "a reduct or a
component" (`SN.acc_desc`). Subsumption recurs on components of the weak-head normal forms of its
types: of the left type, or, for `A-Join-I`, of the right type with the left one kept, so its
calls decrease lexicographically.

`A-Rec-Sub` compares a field of the left record type over the telescope of the record type, so
its call is on a lifted component of the weak-head normal form. The measure of the left type is
therefore taken up to substitutions that undo liftings (`Term.insts`): reduction and the
component order are stable under substitution (`RuleSet.RedStar.insts`, `Term.insts_sub`), and a
lifted term is unlifted by substituting for the variables it skips (`Term.insts_liftN`). The
right side of the call, a field of the right record type renamed along the embedding of labels,
is a type over the telescope by narrowing along the embedding (`KType.recTel_narrow`), once the
comparisons of the earlier fields are subsumptions of K₁ by soundness
(`Exec.subRecFields_total`). `A-Ref-Sub` reads its two sides layer by layer in runs of their own
(`Run.terminates_refs`), on types that the weak-head normal form of the side has as components,
and compares the record types that the readings reach, which are below the sides in the order up
to the same substitutions (`AlgRefs.desc_insts`, `Run.refs_typed`).

The run of `A-Rec-I` for an extra field asks for the universe of the inferred type, and the run
of `A-Class-Var` for the principal type of the weak-head normal form of the left type. These
runs terminate since the readings exist on the types of K₁ (`Alg.kprincipal`, `Run.of_algUniv`,
`Run.of_algNe`), and the principal type read is the erasure of a type, so that its weak-head
normal form exists; on a weak-head normal form that is not of the form of a neutral the reading
rejects at once (`Run.ne_of_not_isNeForm`). The run of `A-Join-L` reads its right side as graph
data in a run of its own, which terminates on the erasure of a type whether the reading holds or
not (`Run.terminates_data`): the type a singleton is formed over and the components of a record
type are erasures of components of a typed reduct, the record type after a field over the
context extended by the type of the field, and they are below the type in the order "a reduct or
a component".

Termination and completeness for K₁ use the principal-type facts of K₁ (`Alg.KPrincipal`),
which hold under the hypotheses of completeness (`Alg.kprincipal`), so the statements here carry
no hypothesis beyond those; the soundness of 𝒜ᵢ does not use the normalization hypothesis
(`Alg.sound`, `Alg.sound_erase`). The run terminates, its answer decides
derivability in 𝒜ᵢ, a type it returns is the erasure of a type that Kᵢ infers, and a judgment it
accepts holds in Kᵢ (`Run.sound_inf`, `Run.sound_chk`, `Run.sound_sub`). With completeness, the
answer of the terminating run decides the judgments of Kᵢ (`Run.decides_inf`, `Run.decides_chk`,
`Run.decides_sub`, `cor:checking-decidable`).
-/

@[expose] public section

namespace Eigenius

open Term Relation

variable {U : Nat} {k1 : Bool}

/-! ### Substitutions that undo liftings -/

/-- Substitutions at given depths, applied in order. -/
def Term.insts (t : Term) : List (Term × Nat) → Term
  | [] => t
  | (e, k) :: σ => (t.inst e k).insts σ

/-- Substitutions applied in order compose along the concatenation of their lists. -/
theorem Term.insts_append (t : Term) :
    ∀ σ τ : List (Term × Nat), t.insts (σ ++ τ) = (t.insts σ).insts τ
  | [], _ => rfl
  | (e, k) :: σ, τ => Term.insts_append (t.inst e k) σ τ

/-- Substituting for the `n` variables that a lifting by `n` skips undoes the lifting. -/
theorem Term.insts_liftN (c e : Term) :
    ∀ n : Nat, (c.liftN n 0).insts (List.replicate n (e, 0)) = c
  | 0 => by simp [insts]
  | n + 1 => by
    rw [List.replicate_succ, insts, inst_liftN' c e n 0]
    exact Term.insts_liftN c e n

/-- Reduction is stable under substitutions applied in order. -/
theorem RuleSet.RedStar.insts {S : RuleSet} {t t' : Term} (h : S.RedStar t t') :
    ∀ σ : List (Term × Nat), S.RedStar (t.insts σ) (t'.insts σ)
  | [] => h
  | (_, k) :: σ => RuleSet.RedStar.insts (RuleSet.RedStar.inst h .refl k) σ

/-- A component of a term, substituted at the depth of its position, is a component of the
substituted term. -/
theorem Term.inst_mem_comps {c w : Term} (h : c ∈ w.comps) (e : Term) (k : Nat) :
    ∃ k', c.inst e k' ∈ (w.inst e k).comps := by
  cases w with
  | bvar _ | sort _ | const _ _ | recEmpty _ | rvalEmpty => simp [comps] at h
  | pi A B | lam A B | sigma A B | recCons _ A B =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨k, by simp [inst, comps]⟩
    · exact ⟨k + 1, by simp [inst, comps]⟩
  | app A B | pair A B | ann A B | rvalCons _ A B =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨k, by simp [inst, comps]⟩
  | fst p | snd p | refl p | proj p _ =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    exact ⟨k, by simp [inst, comps]⟩
  | ident A a b =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨k, by simp [inst, comps]⟩
  | jelim a C d b p =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨k, by simp [inst, comps]⟩

/-- A component of a term, under substitutions at the depths of its position, is a component of
the term under the substitutions. -/
theorem Term.insts_mem_comps : ∀ (σ : List (Term × Nat)) {c w : Term}, c ∈ w.comps →
    ∃ σ', c.insts σ' ∈ (w.insts σ).comps
  | [], _, _, h => ⟨[], h⟩
  | (e, k) :: σ, c, w, h => by
    obtain ⟨k', hk'⟩ := Term.inst_mem_comps h e k
    obtain ⟨σ', hσ'⟩ := Term.insts_mem_comps σ hk'
    exact ⟨(e, k') :: σ', hσ'⟩

/-- The component order is stable under substitutions applied in order, at the depths of the
position of the component. -/
theorem Term.insts_sub {c w : Term} (h : TransGen (fun s t : Term ↦ s ∈ t.comps) c w) :
    ∀ σ : List (Term × Nat),
      ∃ σ', TransGen (fun s t : Term ↦ s ∈ t.comps) (c.insts σ') (w.insts σ) := by
  induction h with
  | single h =>
    intro σ
    obtain ⟨σ', hσ'⟩ := Term.insts_mem_comps σ h
    exact ⟨σ', .single hσ'⟩
  | tail _ h ih =>
    intro σ
    obtain ⟨σ₁, hσ₁⟩ := Term.insts_mem_comps σ h
    obtain ⟨σ', hσ'⟩ := ih σ₁
    exact ⟨σ', hσ'.tail hσ₁⟩

/-- A term below a reduct in the component order is below the term in the order "a reduct or a
component". -/
theorem RuleSet.transGen_desc_sub {S : RuleSet} {a w s : Term} (hw : S.RedStar a w)
    (hs : TransGen (fun s t : Term ↦ s ∈ t.comps) s w) : TransGen S.Desc s a := by
  induction hw using ReflTransGen.head_induction_on with
  | refl =>
    induction hs with
    | single h => exact .single (Or.inr h)
    | tail _ h ih => exact ih.tail (Or.inr h)
  | head hstep _ ih => exact ih.tail (Or.inl hstep)

/-- The type of a field of a record type is below the record type in the component order. -/
theorem Term.sub_field {w : Level} : ∀ {fs : List (Name × Term)} {i : Nat} {l : Name} {A : Term},
    fs[i]? = some (l, A) → TransGen (fun s t : Term ↦ s ∈ t.comps) A (mkRecTy w fs)
  | (k, B) :: fs, 0, l, A, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .single (by simp [mkRecTy, comps])
  | (k, B) :: fs, i + 1, l, A, h => by
    simp only [List.getElem?_cons_succ] at h
    exact (Term.sub_field (w := w) h).tail (by simp [mkRecTy, comps])

/-- The refined type of an iterated refinement by a nonempty list of classes is below the
refinement in the component order. -/
theorem Term.sub_mkRefs (r : Name) (l : Level) (R : Term) : ∀ {cs : List Name}, cs ≠ [] →
    TransGen (fun s t : Term ↦ s ∈ t.comps) R (mkRefs r l R cs)
  | [C], _ => by
    refine (TransGen.single ?_).tail (b := app (const r [l]) R) ?_ <;>
      simp [mkRefs, mkRef, comps]
  | C :: C' :: cs, _ => by
    have ih := Term.sub_mkRefs r l R (cs := C' :: cs) (by simp)
    refine (ih.tail (b := mkRefs r l R (C' :: cs))
      (c := app (const r [l]) (mkRefs r l R (C' :: cs))) ?_).tail
      (c := mkRefs r l R (C :: C' :: cs)) ?_ <;> simp [mkRefs, mkRef, comps]

/-- A reduct is below the term, or equal to it, in the order "a reduct or a component". -/
theorem RuleSet.reflTransGen_desc_of_redStar {S : RuleSet} {a b : Term} (h : S.RedStar a b) :
    ReflTransGen S.Desc b a := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hstep _ ih => exact ih.tail (Or.inl hstep)

/-- The record type under the refinements that 𝒜₁ reads is below the type in the order "a reduct
or a component", up to substitutions, and strictly below it when there is a refinement. -/
theorem AlgRefs.desc_insts {E' : Env} {S : RuleSet} {W : S.WHStrategy} {r : Name} {l : Level}
    {A R : Term} {cs : List Name} (h : AlgRefs E' W r l A R cs) :
    ∀ σ : List (Term × Nat), ∃ σ', ReflTransGen S.Desc (R.insts σ') (A.insts σ) ∧
      (cs ≠ [] → TransGen S.Desc (R.insts σ') (A.insts σ)) := by
  induction h with
  | base hn _ =>
    intro σ
    exact ⟨σ, RuleSet.reflTransGen_desc_of_redStar (RuleSet.RedStar.insts (W.red hn) σ),
      fun h ↦ absurd rfl h⟩
  | @step A A₁ c R l' C cs hn _ _ _ _ ih =>
    intro σ
    have hsub : TransGen (fun s t : Term ↦ s ∈ t.comps) A₁ (mkRef r l' A₁ c) :=
      .tail (.single (show A₁ ∈ (app (const r [l']) A₁).comps by simp [Term.comps]))
        (show app (const r [l']) A₁ ∈ (mkRef r l' A₁ c).comps by simp [mkRef, Term.comps])
    obtain ⟨σ₁, hσ₁⟩ := Term.insts_sub hsub σ
    have hlt := RuleSet.transGen_desc_sub (RuleSet.RedStar.insts (W.red hn) σ) hσ₁
    obtain ⟨σ', hσ', -⟩ := ih σ₁
    have hlt' := TransGen.trans_right hσ' hlt
    exact ⟨σ', hlt'.to_reflTransGen, fun _ ↦ hlt'⟩

/-! ### Runs of the combinators -/

section Combinators

variable {S : RuleSet} {W : S.WHStrategy} {P : Query → Prog}

/-- A run of `Prog.inferThen`, from a run of the call and runs of the continuation. -/
theorem Exec.inferThen_total {q : Query} {k : Term → Prog} {r' : Answer}
    (h : Exec W P (P q) r') (hk : ∀ T, r' = .type T → ∃ r, Exec W P (k T) r) :
    ∃ r, Exec W P (.inferThen q k) r := by
  cases r' with
  | type T => obtain ⟨r, hr⟩ := hk T rfl; exact ⟨r, .call h hr⟩
  | yes => exact ⟨_, .call h .ret⟩
  | no => exact ⟨_, .call h .ret⟩

/-- A run of `Prog.yesThen`, from a run of the call and a run of the continuation. -/
theorem Exec.yesThen_total {q : Query} {k : Prog} {r' : Answer} (h : Exec W P (P q) r')
    (hk : r' = .yes → ∃ r, Exec W P k r) : ∃ r, Exec W P (.yesThen q k) r := by
  cases r' with
  | yes => obtain ⟨r, hr⟩ := hk rfl; exact ⟨r, .call h hr⟩
  | type T => exact ⟨_, .call h .ret⟩
  | no => exact ⟨_, .call h .ret⟩

/-- A run of `Prog.whSort`, from the weak-head normal form. -/
theorem Exec.whSort_total {t w : Term} {k : Level → Prog} (h : W.nf t w)
    (hk : ∀ ℓ, w = sort ℓ → ∃ r, Exec W P (k ℓ) r) : ∃ r, Exec W P (.whSort t k) r := by
  cases w with
  | sort ℓ => obtain ⟨r, hr⟩ := hk ℓ rfl; exact ⟨r, .whnf h hr⟩
  | _ => exact ⟨_, .whnf h .ret⟩

/-- A run of `Prog.whPi`, from the weak-head normal form. -/
theorem Exec.whPi_total {t w : Term} {k : Term → Term → Prog} (h : W.nf t w)
    (hk : ∀ A B, w = pi A B → ∃ r, Exec W P (k A B) r) : ∃ r, Exec W P (.whPi t k) r := by
  cases w with
  | pi A B => obtain ⟨r, hr⟩ := hk A B rfl; exact ⟨r, .whnf h hr⟩
  | _ => exact ⟨_, .whnf h .ret⟩

/-- A run of `Prog.whSigma`, from the weak-head normal form. -/
theorem Exec.whSigma_total {t w : Term} {k : Term → Term → Prog} (h : W.nf t w)
    (hk : ∀ A B, w = sigma A B → ∃ r, Exec W P (k A B) r) : ∃ r, Exec W P (.whSigma t k) r := by
  cases w with
  | sigma A B => obtain ⟨r, hr⟩ := hk A B rfl; exact ⟨r, .whnf h hr⟩
  | _ => exact ⟨_, .whnf h .ret⟩

/-- A run of `Prog.whIdent`, from the weak-head normal form. -/
theorem Exec.whIdent_total {t w : Term} {k : Term → Term → Term → Prog} (h : W.nf t w)
    (hk : ∀ A a b, w = ident A a b → ∃ r, Exec W P (k A a b) r) :
    ∃ r, Exec W P (.whIdent t k) r := by
  cases w with
  | ident A a b => obtain ⟨r, hr⟩ := hk A a b rfl; exact ⟨r, .whnf h hr⟩
  | _ => exact ⟨_, .whnf h .ret⟩

/-- A run of `Prog.convThen`, from a run of the conversion test. -/
theorem Exec.convThen_total {a b : Term} {c : Bool} {k : Prog} (h : RuleSet.ConvRun W a b c)
    (hk : c = true → ∃ r, Exec W P k r) : ∃ r, Exec W P (.convThen a b k) r := by
  cases c with
  | true => obtain ⟨r, hr⟩ := hk rfl; exact ⟨r, .conv h hr⟩
  | false => exact ⟨_, .conv h .ret⟩

/-- A run of `Prog.testThen` for an arbitrary proposition decided classically (used for the
class-system side conditions of Chapter 5). -/
theorem Exec.testThen_total {p : Prop} {k : Prog} (hk : p → ∃ r, Exec W P k r) :
    ∃ r, Exec W P (.testThen p k) r := by
  by_cases hp : p
  · obtain ⟨r, hr⟩ := hk hp; exact ⟨r, .testT hp hr⟩
  · exact ⟨_, .testF hp .ret⟩

/-- A run of `Prog.testThen` for a decidable side condition (used for the level checks of
`A-Sort`, `A-Const`, and `A-Sub-Cum` via `prop:mltt-levels`). -/
theorem Exec.testThen_decidable {p : Prop} [Decidable p] {k : Prog}
    (hk : p → ∃ r, Exec W P k r) : ∃ r, Exec W P (.testThen p k) r :=
  if hp : p then
    let ⟨r, hr⟩ := hk hp
    ⟨r, .testT hp hr⟩
  else ⟨_, .testF hp .ret⟩

/-- A run of a weak-head normalization, from the normal form and a run of the continuation. -/
theorem Exec.whnf_total {t w : Term} {k : Term → Prog} (h : W.nf t w)
    (hk : ∃ r, Exec W P (k w) r) : ∃ r, Exec W P (.whnf t k) r := by
  obtain ⟨r, hr⟩ := hk
  exact ⟨r, .whnf h hr⟩

/-- A run of `Prog.whUniv`, from the weak-head normal form: the continuation runs on the levels
that `AlgSort` reads. -/
theorem Exec.whUniv_total {E' : Env} {k1 : Bool} {t w : Term} {k : Level → Prog}
    (h : W.nf t w) (hk : ∀ ℓ, AlgSort E' W k1 t ℓ → ∃ r, Exec W P (k ℓ) r) :
    ∃ r, Exec W P (.whUniv E' k1 t k) r := by
  cases w with
  | sort ℓ => obtain ⟨r, hr⟩ := hk ℓ (.inl h); exact ⟨r, .whnf h hr⟩
  | const c ls =>
    cases ls with
    | nil =>
      by_cases hp : k1 = true ∧ E'.KGCls E'.rules c
      · obtain ⟨r, hr⟩ := hk _ (.inr ⟨hp.1, rfl, c, hp.2, h⟩)
        exact ⟨r, .whnf h (.testT hp hr)⟩
      · exact ⟨_, .whnf h (.testF hp .ret)⟩
    | cons _ _ => exact ⟨_, .whnf h .ret⟩
  | _ => exact ⟨_, .whnf h .ret⟩

/-- A run of `Prog.orElse` whose first program does not reject is a run of the first program. -/
theorem Exec.orElse_left {q : Prog} {p : Prog} {r : Answer} (h : Exec W P p r)
    (hr : r ≠ .no) : Exec W P (p.orElse q) r := by
  induction h with
  | ret =>
    rename_i r
    cases r with
    | no => exact (hr rfl).elim
    | type _ => exact .ret
    | yes => exact .ret
  | call hq _ _ ih => exact .call hq (ih hr)
  | whnf hw _ ih => exact .whnf hw (ih hr)
  | conv hc _ ih => exact .conv hc (ih hr)
  | testT hp _ ih => exact .testT hp (ih hr)
  | testF hp _ ih => exact .testF hp (ih hr)

/-- A run of `Prog.orElse` whose first program rejects continues with a run of the second. -/
theorem Exec.orElse_right {q : Prog} {r : Answer} (hq : Exec W P q r) {p : Prog} {r₀ : Answer}
    (h : Exec W P p r₀) (h₀ : r₀ = .no) : Exec W P (p.orElse q) r := by
  induction h with
  | ret => subst h₀; exact hq
  | call hq' _ _ ih => exact .call hq' (ih h₀)
  | whnf hw _ ih => exact .whnf hw (ih h₀)
  | conv hc _ ih => exact .conv hc (ih h₀)
  | testT hp _ ih => exact .testT hp (ih h₀)
  | testF hp _ ih => exact .testF hp (ih h₀)

/-- A run of `Prog.orElse`, from runs of the two programs. -/
theorem Exec.orElse_total {p q : Prog} (hp : ∃ r, Exec W P p r) (hq : ∃ r, Exec W P q r) :
    ∃ r, Exec W P (p.orElse q) r := by
  obtain ⟨r, h⟩ := hp
  by_cases hr : r = .no
  · obtain ⟨r', h'⟩ := hq
    exact ⟨r', Exec.orElse_right h' h hr⟩
  · exact ⟨r, Exec.orElse_left h hr⟩

/-- A run of `subRecFields`: the comparisons of the fields run one after the other, each under an
invariant of the index that the accepted comparisons maintain. -/
theorem Exec.subRecFields_total {Γ : Ctx} {fs fs' : List (Name × Term)} (I : Nat → Prop)
    (step : ∀ (j : Nat) (l : Name) (A' : Term) (i : Nat) (A₀ : Term), I j →
      fs'[j]? = some (l, A') → fs[i]? = some (l, A₀) →
      ∃ r, Exec W P (P (.sub (recTel fs ++ Γ) (A₀.liftN (fs.length - i))
        (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)))) r ∧
        (r = .yes → I (j + 1))) :
    ∀ (rest : List (Name × Term)) (j : Nat),
      (∀ (m : Nat) (p : Name × Term), rest[m]? = some p → fs'[j + m]? = some p) → I j →
      ∃ r, Exec W P (subRecFields Γ fs fs' j rest) r
  | [], _, _, _ => ⟨_, .ret⟩
  | (l, A') :: rest, j, hrest, hI => by
    have hj : fs'[j]? = some (l, A') := hrest 0 (l, A') rfl
    unfold subRecFields
    cases hf : fieldAt? l fs with
    | none => exact ⟨_, .ret⟩
    | some p =>
      obtain ⟨i, A₀⟩ := p
      obtain ⟨r, hr, hI'⟩ := step j l A' i A₀ hI hj (Term.fieldAt?_some hf)
      refine Exec.yesThen_total hr fun hyes ↦ ?_
      refine Exec.subRecFields_total I step rest (j + 1) (fun m p hm ↦ ?_) (hI' hyes)
      have := hrest (m + 1) p (by simpa using hm)
      rwa [show j + (m + 1) = j + 1 + m by omega] at this

end Combinators

section Termination

variable {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
  (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
  (hAF : ∀ {t u : Term}, E.rules.R t u → AnnFree t → AnnFree u)
  (hN : ∀ {Γ : Ctx} {t T : Term}, KWfCtx E' E'.rules U k1 Γ → Inf E' E'.rules U k1 Γ t T →
    E.rules.SN t.erase)
  (W : E.rules.WHStrategy) (hWh : ∀ {t w : Term}, W.nf t w → E.rules.Whnf w)

include hN in
/-- The erasure of a type is strongly normalizing. -/
theorem Run.sn_type {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term}
    (hX : KType E' E'.rules U k1 Γ X) : E.rules.SN X.erase := by
  obtain ⟨D, -, hD, -⟩ := hX
  exact hN hΓ hD

include hN in
/-- The erasure of a term that checks against a type is strongly normalizing. -/
theorem Run.sn_chk {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {a A : Term}
    (h : Chk E' E'.rules U k1 Γ a A) : E.rules.SN a.erase :=
  hN (t := ann a A) hΓ (Chk.inf_ann h)

include hW h₀ hK hB hI hAF in
/-- The record type under the refinements that 𝒜₁ reads off the erasure of a type is the
erasure of a type. -/
theorem Run.refs_typed {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {r : Name}
    (hr : E'.KGRef E'.rules r) {l : Level} {A R : Term} {cs : List Name}
    (h : AlgRefs E' W r l A R cs) :
    ∀ {X : Term}, KType E' E'.rules U k1 Γ X → X.erase = A →
      ∃ R₀, KType E' E'.rules U k1 Γ R₀ ∧ R₀.erase = R := by
  induction h with
  | base hn _ =>
    intro X hX hXA
    subst hXA
    obtain ⟨X', hX'e, hX', -, -⟩ := Run.nf_typed hW h₀ hK hB hI hAF W hΓ hX hn
    exact ⟨X', hX', hX'e⟩
  | step hn _ _ _ _ ih =>
    intro X hX hXA
    subst hXA
    obtain ⟨X', hX'e, hX', -, hna⟩ := Run.nf_typed hW h₀ hK hB hI hAF W hΓ hX hn
    obtain ⟨D, -, hD, -⟩ := hX'
    obtain ⟨A', -, hA'e, -, hA', -, hl'⟩ := Inf.ref_inv h₀.wf.closedTypes (Env.rules_stable E')
      (Env.rules_levelCompat E') hD hna hX'e hr
    exact ih (Chk.ktype_of_sort (Env.rules_stable E') (Env.rules_levelCompat E') hA'
      (RuleSet.DefEq.refl _) hl') hA'e

include hW h₀ hK hB hI hAF hN in
/-- The reading of an iterated refinement terminates on the erasure of a type: every layer is
the erasure of a type, below the layer around it in the order "a reduct or a component". -/
theorem Run.terminates_refs {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {r : Name}
    (hr : E'.KGRef E'.rules r) (l : Level) :
    ∀ t, Acc (TransGen E.rules.Desc) t → ∀ {X : Term}, X.erase = t →
      KType E' E'.rules U k1 Γ X → ∃ a, Run W E' U k1 (.refs r l X.erase) a := by
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have desc₂ : ∀ {t w g b a : Term}, W.nf t w → w = app (app g b) a →
      TransGen E.rules.Desc b t := by
    rintro t w g b a hw rfl
    exact .head (b := app g b) (Or.inr (by simp [Term.comps]))
      (RuleSet.transGen_desc (W.red hw) (by simp [Term.comps]))
  intro t ht
  induction ht with
  | intro t _ ih =>
    intro X hXt hX
    obtain ⟨w, hw⟩ := W.total (Run.sn_type hN hΓ hX)
    simp only [Run, checker]
    refine Exec.whnf_total hw ?_
    split
    · refine Exec.testThen_total fun ⟨hrr, _⟩ ↦ ?_
      subst hrr
      obtain ⟨X', hX'e, hX', -, hna⟩ := Run.nf_typed hW h₀ hK hB hI hAF W hΓ hX hw
      obtain ⟨D, -, hD, -⟩ := hX'
      obtain ⟨A', C', rfl, rfl, hA', hC', hl'⟩ :=
        Inf.ref_inv h₀.wf.closedTypes hS' hL' hD hna hX'e hr
      have hA'K := Chk.ktype_of_sort hS' hL' hA' (RuleSet.DefEq.refl _) hl'
      obtain ⟨wc, hwc⟩ := W.total (Run.sn_type hN hΓ
        (Chk.ktype_of_sort hS' hL' hC' (RuleSet.DefEq.refl _) trivial))
      refine Exec.whnf_total hwc ?_
      split
      · refine Exec.testThen_total fun _ ↦ ?_
        have hlt : TransGen E.rules.Desc A'.erase t := hXt ▸ desc₂ hw rfl
        obtain ⟨a, ha⟩ := ih _ hlt rfl hA'K
        exact Exec.inferThen_total ha fun _ _ ↦ ⟨_, .ret⟩
      · exact ⟨_, .ret⟩
    · exact Exec.testThen_total fun _ ↦ ⟨_, .ret⟩

omit hW h₀ hK hB hI hAF hN W hWh in
/-- A term that is not an annotation and erases to the extension of a record type by a field is
the extension of a record type by the field. -/
theorem Term.eq_recCons_of_erase {X A R : Term} {l : Name} (h : X.erase = recCons l A R)
    (hna : ∀ a V, X ≠ ann a V) : ∃ P Q, X = recCons l P Q ∧ P.erase = A ∧ Q.erase = R := by
  cases X <;> simp only [erase, reduceCtorEq, recCons.injEq] at h
  · exact (hna _ _ rfl).elim
  · obtain ⟨rfl, h₁, h₂⟩ := h
    exact ⟨_, _, rfl, h₁, h₂⟩

include hW h₀ hK hB hI hAF hN in
/-- The reading of graph data terminates on the erasure of a type: the type a singleton is
formed over and the components of a record type are erasures of types, of the context or of the
context extended by the type of the field, below the type in the order "a reduct or a
component". -/
theorem Run.terminates_data :
    ∀ t, Acc (TransGen E.rules.Desc) t → ∀ {Γ : Ctx} {X : Term}, KWfCtx E' E'.rules U k1 Γ →
      X.erase = t → KType E' E'.rules U k1 Γ X → ∃ a, Run W E' U k1 (.data X.erase) a := by
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have desc₁ : ∀ {t w c : Term}, W.nf t w → c ∈ w.comps → TransGen E.rules.Desc c t :=
    fun hw hc ↦ RuleSet.transGen_desc (W.red hw) hc
  have desc₂ : ∀ {t w g b a : Term}, W.nf t w → w = app (app g b) a →
      TransGen E.rules.Desc b t := by
    rintro t w g b a hw rfl
    exact .head (b := app g b) (Or.inr (by simp [Term.comps])) (desc₁ hw (by simp [Term.comps]))
  intro t ht
  induction ht with
  | intro t _ ih =>
    intro Γ X hΓ hXt hX
    obtain ⟨w, hw⟩ := W.total (Run.sn_type hN hΓ hX)
    simp only [Run, checker, dataProg]
    refine Exec.whnf_total hw ?_
    split
    · exact Exec.testThen_total fun _ ↦ ⟨_, .ret⟩
    · refine Exec.orElse_total (Exec.testThen_total fun _ ↦ ⟨_, .ret⟩)
        (Exec.testThen_total fun hs ↦ ?_)
      obtain ⟨X', hX'e, hX', -, hna⟩ := Run.nf_typed hW h₀ hK hB hI hAF W hΓ hX hw
      obtain ⟨D, -, hD, -⟩ := hX'
      obtain ⟨T', b', rfl, rfl, hT', -, hl⟩ :=
        Inf.sing_inv h₀.wf.closedTypes hS' hL' hD hna hX'e hs
      obtain ⟨a, ha⟩ := ih _ (hXt ▸ desc₂ hw rfl) hΓ rfl
        (Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl)
      exact Exec.yesThen_total ha fun _ ↦ ⟨_, .ret⟩
    · exact ⟨_, .ret⟩
    · refine Exec.testThen_total fun _ ↦ ?_
      obtain ⟨X', hX'e, hX', -, hna⟩ := Run.nf_typed hW h₀ hK hB hI hAF W hΓ hX hw
      obtain ⟨A₀, R₀, rfl, rfl, rfl⟩ := Term.eq_recCons_of_erase hX'e hna
      obtain ⟨D, -, hD, -⟩ := hX'
      obtain ⟨_, w₀, -, -, hA₀, -, -, hR₀, -, -⟩ := Inf.recCons_inv hD
      have hΓ₁ := hΓ.cons hA₀
      obtain ⟨a₁, ha₁⟩ := ih _ (hXt ▸ desc₁ hw (by simp [Term.comps])) hΓ rfl hA₀
      refine Exec.yesThen_total ha₁ fun _ ↦ ?_
      obtain ⟨a₂, ha₂⟩ := ih _ (hXt ▸ desc₁ hw (by simp [Term.comps])) hΓ₁ rfl
        (KType.of_inf_sort h₀ hK hΓ₁ hR₀)
      exact Exec.yesThen_total ha₂ fun _ ↦ ⟨_, .ret⟩
    · exact ⟨_, .ret⟩

include hW h₀ hK hB hI hAF hN hWh in
/-- `thm:checking-terminates`, subsumption: the run terminates on the erasures of two types of
a context. The calls of a run descend in the left type, up to substitutions that undo the
liftings of `A-Rec-Sub`, or keep it and descend in the right one (`A-Join-I`); `A-Ref-Sub` reads
the two types as iterated refinements (`Run.terminates_refs`) and descends to the record type
under the refinements of the left one (`AlgRefs.desc_insts`). -/
theorem Run.terminates_sub {Γ : Ctx}
    (hΓ : KWfCtx E' E'.rules U k1 Γ) {X Y : Term} (hX : KType E' E'.rules U k1 Γ X)
    (hY : KType E' E'.rules U k1 Γ Y) :
    ∃ r, Run W E' U k1 (.sub (Γ.map erase) X.erase Y.erase) r := by
  have hP : Alg.KPrincipal E' W U k1 := Alg.kprincipal hW h₀ hK hB hI hAF hN W hWh
  have hE' : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have toK : ∀ {a b : Term}, E.rules.DefEq a b → E'.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mp h
  have er : ∀ t : Term, E.rules.DefEq t t.erase := RuleSet.DefEq.erase
  have nfT := @Run.nf_typed U k1 E' E hW h₀ hK hB hI hAF W
  have ktype : ∀ {Γ : Ctx} {A : Term} {l : Level}, Chk E' E'.rules U k1 Γ A (sort (.succ l)) →
      l.WF U → KType E' E'.rules U k1 Γ A :=
    fun h hl ↦ Chk.ktype_of_sort hS' hL' h (RuleSet.DefEq.refl _) hl
  -- an accepted comparison is a subsumption of Kᵢ
  have subd : ∀ {Γ : Ctx} {X Y : Term}, KWfCtx E' E'.rules U k1 Γ →
      KType E' E'.rules U k1 Γ X → KType E' E'.rules U k1 Γ Y →
      Run W E' U k1 (.sub (Γ.map erase) X.erase Y.erase) .yes → SubK E' E'.rules U k1 Γ X Y :=
    fun hΓ hX hY h ↦ Alg.sound hW h₀ hK hB hI hWh (Run.correct hS hL h) _
      (Alg.CtxRel.of_erase _) hΓ _ _ hX hY (er _) (er _)
  have desc₁ : ∀ {t w f a : Term}, W.nf t w → w = app f a →
      TransGen E.rules.Desc a t ∧ TransGen E.rules.Desc f t := by
    rintro t w f a hw rfl
    exact ⟨RuleSet.transGen_desc (W.red hw) (by simp [Term.comps]),
      RuleSet.transGen_desc (W.red hw) (by simp [Term.comps])⟩
  have desc₂ : ∀ {t w g b a : Term}, W.nf t w → w = app (app g b) a →
      TransGen E.rules.Desc b t := by
    rintro t w g b a hw rfl
    exact .head (Or.inr (by simp [Term.comps])) (desc₁ hw rfl).2
  have sub₁ : ∀ {f a : Term}, TransGen (fun s t : Term ↦ s ∈ t.comps) a (app f a) :=
    fun {f a} ↦ .single (show a ∈ (app f a).comps by simp [Term.comps])
  have sub₂ : ∀ {g b a : Term}, TransGen (fun s t : Term ↦ s ∈ t.comps) b (app (app g b) a) :=
    fun {g b a} ↦ .tail (.single (show b ∈ (app g b).comps by simp [Term.comps]))
      (show app g b ∈ (app (app g b) a).comps by simp [Term.comps])
  suffices key : ∀ t₁, Acc (TransGen E.rules.Desc) t₁ → ∀ t₂, Acc (TransGen E.rules.Desc) t₂ →
      ∀ {Γ : Ctx} {X Y : Term} (σ : List (Term × Nat)), X.erase.insts σ = t₁ → Y.erase = t₂ →
      KWfCtx E' E'.rules U k1 Γ → KType E' E'.rules U k1 Γ X → KType E' E'.rules U k1 Γ Y →
      ∃ r, Run W E' U k1 (.sub (Γ.map erase) X.erase Y.erase) r from
    key _ (Run.sn_type hN hΓ hX).acc_desc.transGen _ (Run.sn_type hN hΓ hY).acc_desc.transGen
      [] rfl rfl hΓ hX hY
  intro t₁ h₁
  induction h₁ with
  | intro t₁ _ ih₁ =>
    intro t₂ h₂
    induction h₂ with
    | intro t₂ _ ih₂ =>
      intro Γ X Y σ hXt hYt hΓ hX hY
      have snX := Run.sn_type hN hΓ hX
      have snY := Run.sn_type hN hΓ hY
      obtain ⟨c, hc⟩ := RuleSet.ConvRun.total (W := W) snX snY
      obtain ⟨w₁, hw₁⟩ := W.total snX
      obtain ⟨w₂, hw₂⟩ := W.total snY
      -- a call on a lifting of a term below the weak-head normal form of the left type
      have left : ∀ {Δ : Ctx} {X₁ Y₁ c₀ : Term} (n : Nat), X₁.erase = c₀.liftN n 0 →
          TransGen (fun s t : Term ↦ s ∈ t.comps) c₀ w₁ → KWfCtx E' E'.rules U k1 Δ →
          KType E' E'.rules U k1 Δ X₁ → KType E' E'.rules U k1 Δ Y₁ →
          ∃ r, Run W E' U k1 (.sub (Δ.map erase) X₁.erase Y₁.erase) r := by
        intro Δ X₁ Y₁ c₀ n he hc₀ hΔ hX₁ hY₁
        obtain ⟨σ', hσ'⟩ := Term.insts_sub hc₀ σ
        have hlt : TransGen E.rules.Desc (c₀.insts σ') t₁ :=
          hXt ▸ RuleSet.transGen_desc_sub (RuleSet.RedStar.insts (W.red hw₁) σ) hσ'
        have heq : X₁.erase.insts (List.replicate n (Term.sort .zero, 0) ++ σ') = c₀.insts σ' :=
          (Term.insts_append _ _ _).trans (congrArg (fun t : Term ↦ t.insts σ')
            ((congrArg (fun t : Term ↦ t.insts (List.replicate n (Term.sort .zero, 0))) he).trans
              (Term.insts_liftN c₀ _ n)))
        exact ih₁ _ hlt _ (Run.sn_type hN hΔ hY₁).acc_desc.transGen _ heq rfl hΔ hX₁ hY₁
      -- a call on the same left type and a smaller right type
      have right : ∀ {Y₁ : Term}, TransGen E.rules.Desc Y₁.erase t₂ →
          KType E' E'.rules U k1 Γ Y₁ →
          ∃ r, Run W E' U k1 (.sub (Γ.map erase) X.erase Y₁.erase) r :=
        fun hlt hY₁ ↦ ih₂ _ hlt σ hXt rfl hΓ hX hY₁
      simp only [Run, checker]
      cases c with
      | true => exact ⟨_, .conv hc .ret⟩
      | false =>
        refine (Exec.orElse_total ?_ ?_).imp fun r hr ↦ .conv hc (.whnf hw₁ (.whnf hw₂ hr))
        · unfold subStructProg
          split
          · exact Exec.testThen_decidable fun _ ↦ ⟨_, .ret⟩
          · rename_i A₁ B₁ A₂ B₂
            obtain ⟨X', hX'e, hX', -, hna₁⟩ := nfT hΓ hX hw₁
            obtain ⟨Y', hY'e, hY', -, hna₂⟩ := nfT hΓ hY hw₂
            obtain ⟨P₁, Q₁, rfl, rfl, rfl⟩ := Term.eq_pi_of_erase hX'e hna₁
            obtain ⟨P₂, Q₂, rfl, rfl, rfl⟩ := Term.eq_pi_of_erase hY'e hna₂
            obtain ⟨hP₁, hQ₁⟩ := hX'.pi_inv
            obtain ⟨hP₂, hQ₂⟩ := hY'.pi_inv
            obtain ⟨c', hc'⟩ := RuleSet.ConvRun.total (W := W) (Run.sn_type hN hΓ hP₁)
              (Run.sn_type hN hΓ hP₂)
            refine Exec.convThen_total hc' fun hct ↦ ?_
            subst hct
            have hPP : E.rules.DefEq P₁ P₂ :=
              ((er P₁).trans hS hL (ConvRun.defEq_of_true hS hL hc')).trans hS hL (er P₂).symm
            obtain ⟨r, hr⟩ := left (Δ := P₂ :: Γ) 0 (liftN_zero _ _).symm
              (.single (show Q₁.erase ∈ (pi P₁.erase Q₁.erase).comps by simp [Term.comps]))
              (hΓ.cons hP₂) (hQ₁.ctxConv₀ hS' hL' (toK hPP)) hQ₂
            exact Exec.yesThen_total hr fun _ ↦ ⟨_, .ret⟩
          · exact ⟨_, .ret⟩
        · cases k1 with
          | false => exact ⟨_, .ret⟩
          | true =>
            refine Exec.orElse_total ?_ (Exec.orElse_total ?_ (Exec.orElse_total ?_
              (Exec.orElse_total ?_ (Exec.orElse_total ?_ (Exec.orElse_total ?_
              (Exec.orElse_total ?_ (Exec.orElse_total ?_ (Exec.orElse_total ?_ ?_))))))))
            · unfold subClassEntProg
              split
              · exact Exec.testThen_total fun _ ↦ ⟨_, .ret⟩
              · exact ⟨_, .ret⟩
            · unfold subClassSubProg
              split
              · exact Exec.testThen_total fun _ ↦ ⟨_, .ret⟩
              · exact ⟨_, .ret⟩
            · unfold subJoinIProg
              split
              · refine Exec.testThen_total fun hj ↦ ?_
                obtain ⟨Y', hY'e, hY', -, hna⟩ := nfT hΓ hY hw₂
                obtain ⟨D, -, hD, -⟩ := hY'
                obtain ⟨A', B', rfl, rfl, hA', -, hl⟩ := Inf.join_inv hE' hS' hL' hD hna hY'e hj
                obtain ⟨r, hr⟩ := right (hYt ▸ desc₂ hw₂ rfl) (ktype hA' hl)
                exact Exec.yesThen_total hr fun _ ↦ ⟨_, .ret⟩
              · exact ⟨_, .ret⟩
            · unfold subJoinIProg
              split
              · refine Exec.testThen_total fun hj ↦ ?_
                obtain ⟨Y', hY'e, hY', -, hna⟩ := nfT hΓ hY hw₂
                obtain ⟨D, -, hD, -⟩ := hY'
                obtain ⟨A', B', rfl, rfl, -, hB', hl⟩ := Inf.join_inv hE' hS' hL' hD hna hY'e hj
                obtain ⟨r, hr⟩ := right (hYt ▸ (desc₁ hw₂ rfl).1) (ktype hB' hl)
                exact Exec.yesThen_total hr fun _ ↦ ⟨_, .ret⟩
              · exact ⟨_, .ret⟩
            · unfold subJoinLProg
              split
              · refine Exec.testThen_total fun hjc ↦ ?_
                obtain ⟨rd, hrd⟩ := Run.terminates_data hW h₀ hK hB hI hAF hN W _
                  (Run.sn_type hN hΓ hY).acc_desc.transGen hΓ rfl hY
                refine Exec.yesThen_total hrd fun _ ↦ ?_
                obtain ⟨X', hX'e, hX', -, hna⟩ := nfT hΓ hX hw₁
                obtain ⟨D, -, hD, -⟩ := hX'
                obtain ⟨A', B', rfl, rfl, hA', hB', hl⟩ :=
                  Inf.join_inv hE' hS' hL' hD hna hX'e hjc
                obtain ⟨r₁, hr₁⟩ := left 0 (liftN_zero _ _).symm sub₂ hΓ (ktype hA' hl) hY
                refine Exec.yesThen_total hr₁ fun _ ↦ ?_
                obtain ⟨r₂, hr₂⟩ := left 0 (liftN_zero _ _).symm sub₁ hΓ (ktype hB' hl) hY
                exact Exec.yesThen_total hr₂ fun _ ↦ ⟨_, .ret⟩
              · exact ⟨_, .ret⟩
            · unfold subSingProg
              split
              · refine Exec.testThen_total fun hsc ↦ ?_
                obtain ⟨X', hX'e, hX', -, hna⟩ := nfT hΓ hX hw₁
                obtain ⟨D, -, hD, -⟩ := hX'
                obtain ⟨T', b', rfl, rfl, hT', -, hl⟩ :=
                  Inf.sing_inv hE' hS' hL' hD hna hX'e hsc.1
                obtain ⟨r, hr⟩ := left 0 (liftN_zero _ _).symm sub₂ hΓ (ktype hT' hl) hY
                exact Exec.yesThen_total hr fun _ ↦ ⟨_, .ret⟩
              · exact ⟨_, .ret⟩
            · unfold subClassSetProg
              split
              · exact Exec.testThen_total fun _ ↦ ⟨_, .ret⟩
              · exact ⟨_, .ret⟩
            · unfold subClassVarProg
              split
              · -- the principal type of the weak-head neutral is the erasure of a type
                by_cases hne : w₁.IsNeForm
                · obtain ⟨t, Ct, ht, -, hnet⟩ := hP.ne rfl hΓ hX hw₁ hne
                  refine Exec.inferThen_total (Run.of_algNe hnet) fun C hC ↦ ?_
                  cases hC
                  obtain ⟨w, hw⟩ := W.total
                    (Run.sn_type hN hΓ (Inf.valid hE' hK hS' hL' hΓ ht))
                  refine Exec.whnf_total hw ?_
                  split
                  · exact Exec.testThen_total fun _ ↦ ⟨_, .ret⟩
                  · exact ⟨_, .ret⟩
                · exact ⟨_, .call (Run.ne_of_not_isNeForm hne) .ret⟩
              · exact ⟨_, .ret⟩
            · unfold subRecProg
              cases h₁ : w₁.recFields? with
              | none => exact ⟨_, .ret⟩
              | some p₁ =>
                obtain ⟨w, fs⟩ := p₁
                cases h₂ : w₂.recFields? with
                | none => exact ⟨_, .ret⟩
                | some p₂ =>
                  obtain ⟨w', fs'⟩ := p₂
                  refine Exec.testThen_total fun ⟨hnd, _, _⟩ ↦ ?_
                  cases Term.eq_mkRecTy_of_recFields? h₁
                  cases Term.eq_mkRecTy_of_recFields? h₂
                  obtain ⟨X', hX'e, hX', -, hna₁⟩ := nfT hΓ hX hw₁
                  obtain ⟨Y', hY'e, hY', -, hna₂⟩ := nfT hΓ hY hw₂
                  obtain ⟨fs₀, rfl, hfs, hinf₁⟩ := KType.mkRecTy_of_erase hX' hna₁ hX'e
                  obtain ⟨fs₀', rfl, hfs', hinf₂⟩ := KType.mkRecTy_of_erase hY' hna₂ hY'e
                  subst hfs hfs'
                  have hlab := Term.map_fst_eraseFields fs₀
                  have hlab' := Term.map_fst_eraseFields fs₀'
                  have hΓ₁ := KWfCtx.append_recTel hΓ hinf₁
                  rw [hlab] at hnd
                  -- the earlier fields of the right record type have labels of the left one,
                  -- and the fields of the left one with these labels lie below them
                  refine Exec.subRecFields_total
                    (fun j ↦
                      (∀ (m : Nat) (k : Name) (B' : Term), m < j → fs₀'[m]? = some (k, B') →
                        k ∈ fs₀.map Prod.fst) ∧
                      ∀ (m : Nat) (k : Name) (B' : Term) (i : Nat) (B : Term), m < j →
                        fs₀'[m]? = some (k, B') → fs₀[i]? = some (k, B) →
                        SubK E' E'.rules U true (recTel fs₀ ++ Γ) (B.liftN (fs₀.length - i))
                          (B'.rename (embedRen (fs₀.map Prod.fst) (fs₀'.map Prod.fst) m)))
                    ?_ _ 0 (fun m p hm ↦ by rwa [Nat.zero_add])
                    ⟨fun m _ _ hm _ ↦ absurd hm (Nat.not_lt_zero m),
                      fun m _ _ _ _ hm _ _ ↦ absurd hm (Nat.not_lt_zero m)⟩
                  rintro j l A' i A₀ ⟨hpre, hinv⟩ hj hi
                  obtain ⟨A't, hj₀, rfl⟩ := Term.getElem?_eraseFields hj
                  obtain ⟨A₀t, hi₀, rfl⟩ := Term.getElem?_eraseFields hi
                  have hX₁ : KType E' E'.rules U true (recTel fs₀ ++ Γ)
                      (A₀t.liftN (fs₀.length - i)) :=
                    Inf.valid hE' hK hS' hL' hΓ₁ (Inf.recTel_var hi₀)
                  obtain ⟨Y₁, hY₁, hY₁e⟩ :=
                    KType.recTel_narrow hE' hS' hL' hinf₂ hj₀ hpre hinv
                  obtain ⟨r, hr⟩ := left (fs₀.length - i) (erase_liftN _ A₀t 0)
                    (Term.sub_field (w := w) hi) hΓ₁ hX₁ hY₁
                  refine ⟨r, ?_, fun hyes ↦ ?_⟩
                  · have hr' := hr
                    rw [hY₁e, List.map_append, ← Term.recTel_eraseFields, erase_liftN,
                      erase_rename] at hr'
                    rw [hlab, hlab', List.length_map]
                    exact hr'
                  · subst hyes
                    have hs := SubK.defEq_right hS' hL' (subd hΓ₁ hX₁ hY₁ hr)
                      (RuleSet.DefEq.of_erase_eq hY₁e)
                    refine ⟨fun m k B' hm hm' ↦ ?_, fun m k B' i' B hm hm' hi' ↦ ?_⟩
                    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
                      · exact hpre m k B' hlt hm'
                      · rw [hj₀] at hm'
                        cases hm'
                        exact List.mem_map.mpr ⟨(l, A₀t), List.mem_of_getElem? hi₀, rfl⟩
                    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
                      · exact hinv m k B' i' B hlt hm' hi'
                      · rw [hj₀] at hm'
                        cases hm'
                        have e₁ := Term.fieldAt?_of_getElem? hnd hi₀
                        have e₂ := Term.fieldAt?_of_getElem? hnd hi'
                        rw [e₁] at e₂
                        cases e₂
                        exact hs
            · unfold subRefProg
              split
              · rename_i rn l a₁ c₁ rn' l' a₂ c₂
                refine Exec.testThen_total fun ⟨hrr, hrn⟩ ↦ ?_
                subst hrr
                obtain ⟨b₁, hb₁⟩ := Run.terminates_refs hW h₀ hK hB hI hAF hN W hΓ hrn l _
                  (Run.sn_type hN hΓ hX).acc_desc.transGen rfl hX
                refine Exec.inferThen_total hb₁ fun N hN ↦ ?_
                subst hN
                obtain ⟨b₂, hb₂⟩ := Run.terminates_refs hW h₀ hK hB hI hAF hN W hΓ hrn l' _
                  (Run.sn_type hN hΓ hY).acc_desc.transGen rfl hY
                refine Exec.inferThen_total hb₂ fun N' hN' ↦ ?_
                subst hN'
                obtain ⟨R, cs, rfl, hrefs⟩ := Run.correct hS hL hb₁
                obtain ⟨R', cs', rfl, hrefs'⟩ := Run.correct hS hL hb₂
                have hcs := hrefs.ne_nil_of_nf hw₁
                have hcs' := hrefs'.ne_nil_of_nf hw₂
                obtain ⟨v, hR⟩ := hrefs.isRecTy
                obtain ⟨v', hR'⟩ := hrefs'.isRecTy
                obtain ⟨fs, hfs⟩ := hR.recFields?
                obtain ⟨fs', hfs'⟩ := hR'.recFields?
                rw [Term.refs?_mkRefs (by rw [hfs]; rfl) hcs,
                  Term.refs?_mkRefs (by rw [hfs']; rfl) hcs']
                refine Exec.testThen_total fun _ ↦ ?_
                obtain ⟨R₀, hR₀, rfl⟩ :=
                  Run.refs_typed hW h₀ hK hB hI hAF W hΓ hrn hrefs hX rfl
                obtain ⟨R₀', hR₀', rfl⟩ :=
                  Run.refs_typed hW h₀ hK hB hI hAF W hΓ hrn hrefs' hY rfl
                obtain ⟨σ', -, hσ'⟩ := hrefs.desc_insts σ
                obtain ⟨r₁, hr₁⟩ := ih₁ _ (hXt ▸ hσ' hcs) _
                  (Run.sn_type hN hΓ hR₀').acc_desc.transGen σ' rfl rfl hΓ hR₀ hR₀'
                exact Exec.yesThen_total hr₁ fun _ ↦ ⟨_, .ret⟩
              · exact ⟨_, .ret⟩

include hW h₀ hK hB hI hAF hN hWh in
/-- `thm:checking-terminates`, inference and checking: the run terminates on the erased context
of a well-formed context and any term in inference mode, and with the erasure of a type in
checking mode. -/
theorem Run.terminates_inf_chk (a : Term) :
    ∀ {Γ : Ctx}, KWfCtx E' E'.rules U k1 Γ →
      (∃ r, Run W E' U k1 (.inf (Γ.map erase) a) r) ∧
      ∀ X, KType E' E'.rules U k1 Γ X → ∃ r, Run W E' U k1 (.chk (Γ.map erase) a X.erase) r := by
  have hP : Alg.KPrincipal E' W U k1 := Alg.kprincipal hW h₀ hK hB hI hAF hN W hWh
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have toK : ∀ {a b : Term}, E.rules.DefEq a b → E'.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mp h
  have tr : ∀ {a b c : Term}, E.rules.DefEq a b → E.rules.DefEq b c → E.rules.DefEq a c :=
    fun h h' ↦ h.trans hS hL h'
  have er : ∀ t : Term, E.rules.DefEq t t.erase := RuleSet.DefEq.erase
  have snT := @Run.sn_type U k1 E' E hN
  have snC := @Run.sn_chk U k1 E' E hN
  have nfT := @Run.nf_typed U k1 E' E hW h₀ hK hB hI hAF W
  have conv : ∀ {a b : Term}, E.rules.SN a → E.rules.SN b → ∃ c, RuleSet.ConvRun W a b c :=
    fun ha hb ↦ RuleSet.ConvRun.total ha hb
  -- the inferred type is the erasure of a type that Kᵢ infers
  have infd : ∀ {Γ : Ctx} {a T : Term}, KWfCtx E' E'.rules U k1 Γ →
      Run W E' U k1 (.inf (Γ.map erase) a) (.type T) →
      ∃ A, Inf E' E'.rules U k1 Γ a A ∧ A.erase = T ∧ KType E' E'.rules U k1 Γ A := by
    intro Γ a T hΓ h
    obtain ⟨A, hA, hAe⟩ :=
      Alg.sound_erase hW h₀ hK hB hI hAF W hWh hΓ (Run.correct hS hL h)
    exact ⟨A, hA, hAe, Inf.valid hE hK hS' hL' hΓ hA⟩
  -- an accepted check is a check of Kᵢ
  have chkd : ∀ {Γ : Ctx} {a X : Term}, KWfCtx E' E'.rules U k1 Γ →
      KType E' E'.rules U k1 Γ X → Run W E' U k1 (.chk (Γ.map erase) a X.erase) .yes →
      Chk E' E'.rules U k1 Γ a X :=
    fun hΓ hX h ↦ Alg.sound hW h₀ hK hB hI hWh (Run.correct hS hL h) _ rfl hΓ _ hX
      (er _)
  -- a term whose inferred type is read as a universe is a type
  have ktype : ∀ {Γ : Ctx} {A D : Term} {ℓ : Level}, KWfCtx E' E'.rules U k1 Γ →
      Inf E' E'.rules U k1 Γ A D → KType E' E'.rules U k1 Γ D → AlgSort E' W k1 D.erase ℓ →
      KType E' E'.rules U k1 Γ A := by
    intro Γ A D ℓ hΓ hA hD hs
    obtain ⟨m, hm, -⟩ := AlgSort.typeSort hW h₀ hK hB hI hΓ hD (er D) hs
    exact ⟨D, m, hA, hm⟩
  have desc₁ : ∀ {t w f a : Term}, W.nf t w → w = app f a →
      TransGen E.rules.Desc a t ∧ TransGen E.rules.Desc f t := by
    rintro t w f a hw rfl
    exact ⟨RuleSet.transGen_desc (W.red hw) (by simp [Term.comps]),
      RuleSet.transGen_desc (W.red hw) (by simp [Term.comps])⟩
  have desc₂ : ∀ {t w g b a : Term}, W.nf t w → w = app (app g b) a →
      TransGen E.rules.Desc b t := by
    rintro t w g b a hw rfl
    exact .head (Or.inr (by simp [Term.comps])) (desc₁ hw rfl).2
  -- checking: the rule for the form of the term, the rules of Chapter 5, then `A-Chk-Sub`; the
  -- rules of Chapter 5 for singletons and joins check the term against components of the
  -- weak-head normal form of the type
  have chkOf : ∀ {Γ : Ctx} {a : Term}, KWfCtx E' E'.rules U k1 Γ →
      (∃ r, Run W E' U k1 (.inf (Γ.map erase) a) r) →
      (∀ X, KType E' E'.rules U k1 Γ X →
        ∃ r, Exec W (checker E' U k1) (checkerIntro E' k1 (Γ.map erase) a X.erase) r) →
      (k1 = true → ∀ X, KType E' E'.rules U k1 Γ X →
        ∃ r, Exec W (checker E' U k1) (chkRecProg E' (Γ.map erase) a X.erase) r) →
      ∀ X, KType E' E'.rules U k1 Γ X → ∃ r, Run W E' U k1 (.chk (Γ.map erase) a X.erase) r := by
    intro Γ a hΓ ⟨r₂, h₂⟩ hintro hrec
    suffices key : ∀ t, Acc (TransGen E.rules.Desc) t → ∀ X, X.erase = t →
        KType E' E'.rules U k1 Γ X → ∃ r, Run W E' U k1 (.chk (Γ.map erase) a X.erase) r from
      fun X hX ↦ key _ (snT hΓ hX).acc_desc.transGen X rfl hX
    intro t ht
    induction ht with
    | intro t _ ih =>
      intro X hXt hX
      have below : ∀ {Y : Term}, TransGen E.rules.Desc Y.erase t →
          KType E' E'.rules U k1 Γ Y → ∃ r, Run W E' U k1 (.chk (Γ.map erase) a Y.erase) r :=
        fun hlt hY ↦ ih _ hlt _ rfl hY
      obtain ⟨w, hw⟩ := W.total (snT hΓ hX)
      have hkg : ∃ r, Exec W (checker E' U k1) (chkKGProg E' k1 (Γ.map erase) a X.erase) r := by
        have hrec' := fun hk1 ↦ hrec hk1 X hX
        cases k1 with
        | false => exact ⟨_, .ret⟩
        | true =>
          refine Exec.orElse_total (hrec' rfl) (Exec.orElse_total ?_ (Exec.orElse_total ?_ ?_))
          · unfold chkSingProg
            refine Exec.whnf_total hw ?_
            split
            · refine Exec.testThen_total fun hs ↦ ?_
              obtain ⟨X', hX'e, hX', -, hna⟩ := nfT hΓ hX hw
              obtain ⟨D, -, hD, -⟩ := hX'
              obtain ⟨T', b', rfl, rfl, hT', hb', hl⟩ := Inf.sing_inv hE hS' hL' hD hna hX'e hs
              have hKT' := Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl
              obtain ⟨r, hr⟩ := below (hXt ▸ desc₂ hw rfl) hKT'
              refine Exec.yesThen_total hr fun hyes ↦ ?_
              subst hyes
              obtain ⟨c, hc⟩ := conv (snC hΓ (chkd hΓ hKT' hr)) (snC hΓ hb')
              exact Exec.convThen_total hc fun _ ↦ ⟨_, .ret⟩
            · exact ⟨_, .ret⟩
          · unfold chkJoinProg
            refine Exec.whnf_total hw ?_
            split
            · refine Exec.testThen_total fun hj ↦ ?_
              obtain ⟨X', hX'e, hX', -, hna⟩ := nfT hΓ hX hw
              obtain ⟨D, -, hD, -⟩ := hX'
              obtain ⟨A', B', rfl, rfl, hA', -, hl⟩ := Inf.join_inv hE hS' hL' hD hna hX'e hj
              obtain ⟨r, hr⟩ := below (hXt ▸ desc₂ hw rfl)
                (Chk.ktype_of_sort hS' hL' hA' (RuleSet.DefEq.refl _) hl)
              exact Exec.yesThen_total hr fun _ ↦ ⟨_, .ret⟩
            · exact ⟨_, .ret⟩
          · unfold chkJoinProg
            refine Exec.whnf_total hw ?_
            split
            · refine Exec.testThen_total fun hj ↦ ?_
              obtain ⟨X', hX'e, hX', -, hna⟩ := nfT hΓ hX hw
              obtain ⟨D, -, hD, -⟩ := hX'
              obtain ⟨A', B', rfl, rfl, -, hB', hl⟩ := Inf.join_inv hE hS' hL' hD hna hX'e hj
              obtain ⟨r, hr⟩ := below (hXt ▸ (desc₁ hw rfl).1)
                (Chk.ktype_of_sort hS' hL' hB' (RuleSet.DefEq.refl _) hl)
              exact Exec.yesThen_total hr fun _ ↦ ⟨_, .ret⟩
            · exact ⟨_, .ret⟩
      have hform : ∃ r, Run W E' U k1 (.chkForm (Γ.map erase) a X.erase) r :=
        Exec.orElse_total (hintro X hX) hkg
      obtain ⟨r₁, h₁⟩ := hform
      have hfall : ∃ r, Exec W (checker E' U k1) (.inferThen (.inf (Γ.map erase) a) fun A ↦
          .yesThen (.sub (Γ.map erase) A X.erase) (.ret .yes)) r := by
        refine Exec.inferThen_total h₂ fun T hT ↦ ?_
        subst hT
        obtain ⟨A, -, rfl, hA⟩ := infd hΓ h₂
        obtain ⟨r, hr⟩ := Run.terminates_sub hW h₀ hK hB hI hAF hN W hWh hΓ hA hX
        exact Exec.yesThen_total hr fun _ ↦ ⟨_, .ret⟩
      obtain ⟨r, hr⟩ := hfall
      simp only [Run, checker]
      cases r₁ with
      | yes => exact ⟨_, .call h₁ .ret⟩
      | type _ => exact ⟨r, .call h₁ hr⟩
      | no => exact ⟨r, .call h₁ hr⟩
  induction a with
  | bvar i =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (bvar i)) r := ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ _ _ ↦ ⟨_, .ret⟩⟩
  | sort ℓ =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (sort ℓ)) r :=
      Exec.testThen_decidable fun _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ _ _ ↦ ⟨_, .ret⟩⟩
  | const c ls =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (const c ls)) r := by
      simp only [Run, checker]
      split
      · exact Exec.testThen_decidable fun _ ↦ ⟨_, .ret⟩
      · exact ⟨_, .ret⟩
    refine ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ X hX ↦ ?_⟩
    cases ls with
    | cons _ _ => exact ⟨_, .ret⟩
    | nil =>
      obtain ⟨w₀, hw₀⟩ := W.total (snT hΓ hX)
      refine Exec.whnf_total hw₀ ?_
      split
      · exact Exec.testThen_total fun _ ↦ ⟨_, .ret⟩
      · exact ⟨_, .ret⟩
  | pi A B ihA ihB =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (pi A B)) r := by
      obtain ⟨r₁, h₁⟩ := (ihA hΓ).1
      refine Exec.inferThen_total h₁ fun C₁ hC₁ ↦ ?_
      subst hC₁
      obtain ⟨D₁, hD₁, rfl, hKD₁⟩ := infd hΓ h₁
      obtain ⟨w₁, hw₁⟩ := W.total (snT hΓ hKD₁)
      refine Exec.whUniv_total hw₁ fun ℓ₁ hℓ₁ ↦ ?_
      have hΓA := hΓ.cons (ktype hΓ hD₁ hKD₁ hℓ₁)
      obtain ⟨r₂, h₂⟩ := (ihB hΓA).1
      refine Exec.inferThen_total h₂ fun C₂ hC₂ ↦ ?_
      subst hC₂
      obtain ⟨D₂, -, rfl, hKD₂⟩ := infd hΓA h₂
      obtain ⟨w₂, hw₂⟩ := W.total (snT hΓA hKD₂)
      exact Exec.whUniv_total hw₂ fun _ _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ _ _ ↦ ⟨_, .ret⟩⟩
  | sigma A B ihA ihB =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (sigma A B)) r := by
      obtain ⟨r₁, h₁⟩ := (ihA hΓ).1
      refine Exec.inferThen_total h₁ fun C₁ hC₁ ↦ ?_
      subst hC₁
      obtain ⟨D₁, hD₁, rfl, hKD₁⟩ := infd hΓ h₁
      obtain ⟨w₁, hw₁⟩ := W.total (snT hΓ hKD₁)
      refine Exec.whUniv_total hw₁ fun ℓ₁ hℓ₁ ↦ ?_
      have hΓA := hΓ.cons (ktype hΓ hD₁ hKD₁ hℓ₁)
      obtain ⟨r₂, h₂⟩ := (ihB hΓA).1
      refine Exec.inferThen_total h₂ fun C₂ hC₂ ↦ ?_
      subst hC₂
      obtain ⟨D₂, -, rfl, hKD₂⟩ := infd hΓA h₂
      obtain ⟨w₂, hw₂⟩ := W.total (snT hΓA hKD₂)
      exact Exec.whUniv_total hw₂ fun _ _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ _ _ ↦ ⟨_, .ret⟩⟩
  | lam A b ihA ihb =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (lam A b)) r := by
      obtain ⟨r₁, h₁⟩ := (ihA hΓ).1
      refine Exec.inferThen_total h₁ fun C hC ↦ ?_
      subst hC
      obtain ⟨D, hD, rfl, hKD⟩ := infd hΓ h₁
      obtain ⟨w, hw⟩ := W.total (snT hΓ hKD)
      refine Exec.whUniv_total hw fun ℓ hℓ ↦ ?_
      obtain ⟨r₂, h₂⟩ := (ihb (hΓ.cons (ktype hΓ hD hKD hℓ))).1
      exact Exec.inferThen_total h₂ fun _ _ ↦ ⟨_, .ret⟩
    refine ⟨hinf, chkOf hΓ hinf (fun X hX ↦ ?_) fun _ _ _ ↦ ⟨_, .ret⟩⟩
    obtain ⟨w₀, hw₀⟩ := W.total (snT hΓ hX)
    refine Exec.whPi_total hw₀ fun A' B' hAB ↦ ?_
    subst hAB
    obtain ⟨X', hX'e, hKX', -, hna⟩ := nfT hΓ hX hw₀
    obtain ⟨P, Q, rfl, rfl, rfl⟩ := Term.eq_pi_of_erase hX'e hna
    obtain ⟨-, hKQ⟩ := hKX'.pi_inv
    obtain ⟨r₁, h₁⟩ := (ihA hΓ).1
    refine Exec.inferThen_total h₁ fun C hC ↦ ?_
    subst hC
    obtain ⟨D, hD, rfl, hKD⟩ := infd hΓ h₁
    obtain ⟨w, hw⟩ := W.total (snT hΓ hKD)
    refine Exec.whUniv_total hw fun ℓ hℓ ↦ ?_
    have hKA := ktype hΓ hD hKD hℓ
    obtain ⟨c, hc⟩ := conv (snT hΓ hKA) (snT hΓ hKX'.pi_inv.1)
    refine Exec.convThen_total hc fun hct ↦ ?_
    subst hct
    have hPA : E.rules.DefEq P A :=
      tr (er P) (tr (ConvRun.defEq_of_true hS hL hc).symm (er A).symm)
    obtain ⟨r₂, h₂⟩ := (ihb (hΓ.cons hKA)).2 Q (hKQ.ctxConv₀ hS' hL' (toK hPA))
    exact Exec.yesThen_total h₂ fun _ ↦ ⟨_, .ret⟩
  | app f a ihf iha =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (app f a)) r := by
      obtain ⟨r₁, h₁⟩ := (ihf hΓ).1
      refine Exec.inferThen_total h₁ fun C hC ↦ ?_
      subst hC
      obtain ⟨F, -, rfl, hKF⟩ := infd hΓ h₁
      obtain ⟨w, hw⟩ := W.total (snT hΓ hKF)
      refine Exec.whPi_total hw fun A B hAB ↦ ?_
      subst hAB
      obtain ⟨X', hX'e, hKX', -, hna⟩ := nfT hΓ hKF hw
      obtain ⟨P, Q, rfl, rfl, rfl⟩ := Term.eq_pi_of_erase hX'e hna
      obtain ⟨r₂, h₂⟩ := (iha hΓ).2 P hKX'.pi_inv.1
      exact Exec.yesThen_total h₂ fun _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ _ _ ↦ ⟨_, .ret⟩⟩
  | pair a b iha ihb =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (pair a b)) r := ⟨_, .ret⟩
    refine ⟨hinf, chkOf hΓ hinf (fun X hX ↦ ?_) fun _ _ _ ↦ ⟨_, .ret⟩⟩
    obtain ⟨w₀, hw₀⟩ := W.total (snT hΓ hX)
    refine Exec.whSigma_total hw₀ fun A' B' hAB ↦ ?_
    subst hAB
    obtain ⟨X', hX'e, hKX', -, hna⟩ := nfT hΓ hX hw₀
    obtain ⟨P, Q, rfl, rfl, rfl⟩ := Term.eq_sigma_of_erase hX'e hna
    obtain ⟨D', -, hD', -⟩ := hKX'
    obtain ⟨hKP, hKQ, -⟩ := Inf.sigma_inv hD'
    obtain ⟨r₁, h₁⟩ := (iha hΓ).2 P hKP
    refine Exec.yesThen_total h₁ fun hr₁ ↦ ?_
    subst hr₁
    have haP := chkd hΓ hKP h₁
    obtain ⟨r₂, h₂⟩ := (ihb hΓ).2 _ (KType.subst₀ hE hKQ (Chk.inf_ann haP))
    have he : (Q.inst (ann a P)).erase = Q.erase.inst a.erase := by rw [erase_inst]; rfl
    rw [he] at h₂
    exact Exec.yesThen_total h₂ fun _ ↦ ⟨_, .ret⟩
  | fst p ihp =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (fst p)) r := by
      obtain ⟨r₁, h₁⟩ := (ihp hΓ).1
      refine Exec.inferThen_total h₁ fun C hC ↦ ?_
      subst hC
      obtain ⟨F, -, rfl, hKF⟩ := infd hΓ h₁
      obtain ⟨w, hw⟩ := W.total (snT hΓ hKF)
      exact Exec.whSigma_total hw fun _ _ _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ _ _ ↦ ⟨_, .ret⟩⟩
  | snd p ihp =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (snd p)) r := by
      obtain ⟨r₁, h₁⟩ := (ihp hΓ).1
      refine Exec.inferThen_total h₁ fun C hC ↦ ?_
      subst hC
      obtain ⟨F, -, rfl, hKF⟩ := infd hΓ h₁
      obtain ⟨w, hw⟩ := W.total (snT hΓ hKF)
      exact Exec.whSigma_total hw fun _ _ _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ _ _ ↦ ⟨_, .ret⟩⟩
  | ident A a b ihA iha ihb =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (ident A a b)) r := by
      obtain ⟨r₁, h₁⟩ := (ihA hΓ).1
      refine Exec.inferThen_total h₁ fun C hC ↦ ?_
      subst hC
      obtain ⟨D, hD, rfl, hKD⟩ := infd hΓ h₁
      obtain ⟨w, hw⟩ := W.total (snT hΓ hKD)
      refine Exec.whUniv_total hw fun ℓ hℓ ↦ ?_
      have hKA := ktype hΓ hD hKD hℓ
      obtain ⟨r₂, h₂⟩ := (iha hΓ).2 A hKA
      refine Exec.yesThen_total h₂ fun _ ↦ ?_
      obtain ⟨r₃, h₃⟩ := (ihb hΓ).2 A hKA
      exact Exec.yesThen_total h₃ fun _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ _ _ ↦ ⟨_, .ret⟩⟩
  | refl a iha =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (.refl a)) r := ⟨_, .ret⟩
    refine ⟨hinf, chkOf hΓ hinf (fun X hX ↦ ?_) fun _ _ _ ↦ ⟨_, .ret⟩⟩
    obtain ⟨w₀, hw₀⟩ := W.total (snT hΓ hX)
    refine Exec.whIdent_total hw₀ fun A' x y hI ↦ ?_
    subst hI
    obtain ⟨X', hX'e, hKX', -, hna⟩ := nfT hΓ hX hw₀
    obtain ⟨R₁, R₂, R₃, rfl, rfl, rfl, rfl⟩ := Term.eq_ident_of_erase hX'e hna
    obtain ⟨hKR₁, hR₂, hR₃, -⟩ := Inf.ident_inv (KType.ident_sort hKX')
    obtain ⟨r₁, h₁⟩ := (iha hΓ).2 R₁ hKR₁
    refine Exec.yesThen_total h₁ fun hr₁ ↦ ?_
    subst hr₁
    have haR := chkd hΓ hKR₁ h₁
    obtain ⟨c₁, hc₁⟩ := conv (snC hΓ hR₂) (snC hΓ haR)
    refine Exec.convThen_total hc₁ fun _ ↦ ?_
    obtain ⟨c₂, hc₂⟩ := conv (snC hΓ haR) (snC hΓ hR₃)
    exact Exec.convThen_total hc₂ fun _ ↦ ⟨_, .ret⟩
  | jelim a C d b p iha ihC ihd ihb ihp =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (jelim a C d b p)) r := by
      obtain ⟨r₁, h₁⟩ := (ihC hΓ).1
      refine Exec.inferThen_total h₁ fun T hT ↦ ?_
      subst hT
      obtain ⟨TK, hTK, rfl, hKTK⟩ := infd hΓ h₁
      obtain ⟨w₁, hw₁⟩ := W.total (snT hΓ hKTK)
      refine Exec.whPi_total hw₁ fun A T₁ hAT ↦ ?_
      subst hAT
      obtain ⟨X₁, hX₁e, hKX₁, hTX₁, hna₁⟩ := nfT hΓ hKTK hw₁
      obtain ⟨P₁, Q₁, rfl, rfl, rfl⟩ := Term.eq_pi_of_erase hX₁e hna₁
      obtain ⟨hKP₁, hKQ₁⟩ := hKX₁.pi_inv
      have hΓ₁ := hΓ.cons hKP₁
      obtain ⟨w₂, hw₂⟩ := W.total (snT hΓ₁ hKQ₁)
      refine Exec.whPi_total hw₂ fun T₂ T₃ hT ↦ ?_
      subst hT
      obtain ⟨X₂, hX₂e, hKX₂, hQX₂, hna₂⟩ := nfT hΓ₁ hKQ₁ hw₂
      obtain ⟨P₂, Q₂, rfl, rfl, rfl⟩ := Term.eq_pi_of_erase hX₂e hna₂
      obtain ⟨hKP₂, hKQ₂⟩ := hKX₂.pi_inv
      have hΓ₂ := hΓ₁.cons hKP₂
      obtain ⟨w₃, hw₃⟩ := W.total (snT hΓ₁ hKP₂)
      refine Exec.whIdent_total hw₃ fun A' a' y' hI ↦ ?_
      subst hI
      obtain ⟨X₃, hX₃e, hKX₃, hPX₃, hna₃⟩ := nfT hΓ₁ hKP₂ hw₃
      obtain ⟨R₁, R₂, R₃, rfl, rfl, rfl, rfl⟩ := Term.eq_ident_of_erase hX₃e hna₃
      obtain ⟨hKR₁, hR₂, hR₃, -⟩ := Inf.ident_inv (KType.ident_sort hKX₃)
      obtain ⟨w₄, hw₄⟩ := W.total (snT hΓ₂ hKQ₂)
      refine Exec.whSort_total hw₄ fun v hv ↦ ?_
      subst hv
      obtain ⟨X₄, hX₄e, hKX₄, hQX₄, hna₄⟩ := nfT hΓ₂ hKQ₂ hw₄
      obtain rfl := Term.eq_sort_of_erase hX₄e hna₄
      obtain ⟨D₄, -, hD₄, -⟩ := hKX₄
      have hvWF : v.WF U := (Inf.sort_inv hD₄).1
      have hKP₁l : KType E' E'.rules U k1 (P₁ :: Γ) P₁.lift := KType.weaken₀ hE hKP₁ _
      have hP₁le : P₁.lift.erase = P₁.erase.lift := erase_liftN 1 P₁ 0
      obtain ⟨c₁, hc₁⟩ := conv (snT hΓ₁ hKR₁) (hP₁le ▸ snT hΓ₁ hKP₁l)
      refine Exec.convThen_total hc₁ fun hc₁t ↦ ?_
      subst hc₁t
      obtain ⟨c₂, hc₂⟩ := conv (snC hΓ₁ hR₃) (hN (t := bvar 0) hΓ₁ (.var .zero))
      refine Exec.convThen_total hc₂ fun hc₂t ↦ ?_
      subst hc₂t
      obtain ⟨ra, ha⟩ := (iha hΓ).2 P₁ hKP₁
      refine Exec.yesThen_total ha fun hra ↦ ?_
      subst hra
      have haK := chkd hΓ hKP₁ ha
      have hal : Chk E' E'.rules U k1 (P₁ :: Γ) a.lift P₁.lift := Bidir.weakenAt hE haK .zero
      have hale : a.lift.erase = a.erase.lift := erase_liftN 1 a 0
      obtain ⟨c₃, hc₃⟩ := conv (snC hΓ₁ hR₂) (hale ▸ snC hΓ₁ hal)
      refine Exec.convThen_total hc₃ fun hc₃t ↦ ?_
      subst hc₃t
      obtain ⟨rb, hb⟩ := (ihb hΓ).2 P₁ hKP₁
      refine Exec.yesThen_total hb fun hrb ↦ ?_
      subst hrb
      have hbK := chkd hΓ hKP₁ hb
      have hvar : Chk E' E'.rules U k1 (P₁ :: Γ) (bvar 0) P₁.lift :=
        Inf.chk_self (.var .zero) hKP₁l
      have hM : KType E' E'.rules U k1 Γ
          (Term.pi P₁ (Term.pi (Term.ident P₁.lift a.lift (bvar 0)) (Term.sort v))) :=
        KType.pi hKP₁ (KType.pi (KType.ident hKP₁l hal hvar) (KType.sort hvWF))
      obtain ⟨ℓM, hMℓ⟩ := KType.pi_sort hM
      have hR₁e : E.rules.DefEq R₁ P₁.lift :=
        tr (er R₁) (tr (ConvRun.defEq_of_true hS hL hc₁) (hP₁le ▸ (er P₁.lift).symm))
      have hR₂e : E.rules.DefEq R₂ a.lift :=
        tr (er R₂) (tr (ConvRun.defEq_of_true hS hL hc₃) (hale ▸ (er a.lift).symm))
      have hR₃e : E.rules.DefEq R₃ (bvar 0) := tr (er R₃) (ConvRun.defEq_of_true hS hL hc₂)
      have hTM : E.rules.DefEq TK
          (Term.pi P₁ (Term.pi (Term.ident P₁.lift a.lift (bvar 0)) (Term.sort v))) :=
        tr hTX₁ (RuleSet.DefEq.pi (RuleSet.DefEq.refl _) (tr hQX₂ (RuleSet.DefEq.pi
          (tr hPX₃ (RuleSet.DefEq.ident hR₁e hR₂e hR₃e)) hQX₄)))
      have hrefl : Chk E' E'.rules U k1 Γ (.refl a) (Term.ident P₁ a a) := by
        obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ⟩ := hKP₁.ident haK haK
        exact .chkRefl hD₀ hD₀ℓ (RuleSet.DefEq.refl _) (hKP₁.ident haK haK).ident_sort haK
          (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
      have hdT := Inf.jMotive_app hS' hL' hTK (toK hTM) hMℓ haK hrefl
      obtain ⟨rd, hd⟩ := (ihd hΓ).2 _ hdT
      refine Exec.yesThen_total hd fun _ ↦ ?_
      obtain ⟨rp, hp⟩ := (ihp hΓ).2 _ (KType.ident hKP₁ haK hbK)
      exact Exec.yesThen_total hp fun _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ _ _ ↦ ⟨_, .ret⟩⟩
  | ann a A iha ihA =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (ann a A)) r := by
      obtain ⟨r₁, h₁⟩ := (ihA hΓ).1
      refine Exec.inferThen_total h₁ fun C hC ↦ ?_
      subst hC
      obtain ⟨D, hD, rfl, hKD⟩ := infd hΓ h₁
      obtain ⟨w, hw⟩ := W.total (snT hΓ hKD)
      refine Exec.whUniv_total hw fun ℓ hℓ ↦ ?_
      obtain ⟨r₂, h₂⟩ := (iha hΓ).2 A (ktype hΓ hD hKD hℓ)
      exact Exec.yesThen_total h₂ fun _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ _ _ ↦ ⟨_, .ret⟩⟩
  | recEmpty w =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (recEmpty w)) r :=
      Exec.testThen_total fun _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ _ _ ↦ ⟨_, .ret⟩⟩
  | recCons l A R ihA ihR =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (recCons l A R)) r := by
      refine Exec.testThen_total fun _ ↦ ?_
      obtain ⟨r₁, h₁⟩ := (ihA hΓ).1
      refine Exec.inferThen_total h₁ fun C₁ hC₁ ↦ ?_
      subst hC₁
      obtain ⟨D₁, hD₁, rfl, hKD₁⟩ := infd hΓ h₁
      obtain ⟨w₁, hw₁⟩ := W.total (snT hΓ hKD₁)
      refine Exec.whUniv_total hw₁ fun u hu ↦ ?_
      obtain ⟨r₂, h₂⟩ := (ihR (hΓ.cons (ktype hΓ hD₁ hKD₁ hu))).1
      refine Exec.inferThen_total h₂ fun T _ ↦ ?_
      split
      · exact Exec.testThen_total fun _ ↦ ⟨_, .ret⟩
      · exact ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ _ _ ↦ ⟨_, .ret⟩⟩
  | rvalEmpty =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) rvalEmpty) r := ⟨_, .ret⟩
    refine ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ X hX ↦ ?_⟩
    obtain ⟨w₀, hw₀⟩ := W.total (snT hΓ hX)
    refine Exec.whnf_total hw₀ ?_
    split <;> exact ⟨_, .ret⟩
  | rvalCons l a r iha ihr =>
    intro Γ hΓ
    have hinf : ∃ r', Run W E' U k1 (.inf (Γ.map erase) (rvalCons l a r)) r' := ⟨_, .ret⟩
    refine ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun hk1 X hX ↦ ?_⟩
    obtain ⟨w₀, hw₀⟩ := W.total (snT hΓ hX)
    refine Exec.whnf_total hw₀ ?_
    obtain ⟨X', hX'e, hKX', -, hna⟩ := nfT hΓ hX hw₀
    refine Exec.orElse_total ?_ ?_
    · -- the field of the type with the label: the typed normal form is a record type
      unfold chkRvalHitProg
      split
      · rename_i k A₀ R₀
        refine Exec.testThen_total fun ⟨hkl, _⟩ ↦ ?_
        subst hkl
        obtain ⟨A₀t, R₀t, hst, rfl, rfl⟩ := Term.stripAnn_eq_recCons_of_erase hX'e
        rw [Term.stripAnn_eq_self hna] at hst
        subst hst
        obtain ⟨D', -, hD', -⟩ := hKX'
        obtain ⟨_, _, -, -, hKA, -, -, hR, -, -⟩ := Inf.recCons_inv hD'
        obtain ⟨r₁, h₁⟩ := (iha hΓ).2 A₀t hKA
        refine Exec.yesThen_total h₁ fun hr₁ ↦ ?_
        subst hr₁
        have haA := chkd hΓ hKA h₁
        have hKR : KType E' E'.rules U k1 (A₀t :: Γ) R₀t :=
          KType.of_inf_sort h₀ hK (hΓ.cons hKA) hR
        obtain ⟨r₂, h₂⟩ := (ihr hΓ).2 _ (KType.subst₀ hE hKR (Chk.inf_ann haA))
        have he : (R₀t.inst (ann a A₀t)).erase = R₀t.erase.inst a.erase := by
          rw [erase_inst]; rfl
        rw [he] at h₂
        exact Exec.yesThen_total h₂ fun _ ↦ ⟨_, .ret⟩
      · exact ⟨_, .ret⟩
    · -- an extra field: its inferred type is a type of K₁, whose universe `AlgUniv` reads
      unfold chkRvalExtraProg
      split
      · refine Exec.testThen_total fun _ ↦ ?_
        obtain ⟨r₁, h₁⟩ := (iha hΓ).1
        refine Exec.inferThen_total h₁ fun T hT ↦ ?_
        subst hT
        obtain ⟨Tk, -, rfl, DT, ℓT, hDT, hDTℓ⟩ := infd hΓ h₁
        obtain ⟨u, hu, -⟩ := hP.univ hk1 hΓ hDT hDTℓ
        refine Exec.inferThen_total (Run.of_algUniv hu) fun N hN ↦ ?_
        cases hN
        refine Exec.testThen_total fun _ ↦ ?_
        obtain ⟨r₂, h₂⟩ := (ihr hΓ).2 X' hKX'
        rw [hX'e] at h₂
        exact Exec.yesThen_total h₂ fun _ ↦ ⟨_, .ret⟩
      · exact ⟨_, .ret⟩
  | proj p l ihp =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (proj p l)) r := by
      refine Exec.testThen_total fun _ ↦ ?_
      obtain ⟨r₁, h₁⟩ := (ihp hΓ).1
      refine Exec.inferThen_total h₁ fun C hC ↦ ?_
      subst hC
      obtain ⟨F, -, rfl, hKF⟩ := infd hΓ h₁
      obtain ⟨w, hw⟩ := W.total (snT hΓ hKF)
      refine Exec.whnf_total hw ?_
      split
      · exact Exec.testThen_total fun _ ↦ ⟨_, .ret⟩
      · exact ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf (fun _ _ ↦ ⟨_, .ret⟩) fun _ _ _ ↦ ⟨_, .ret⟩⟩

end Termination

section SoundRun

variable {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
  (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
  (hAF : ∀ {t u : Term}, E.rules.R t u → AnnFree t → AnnFree u)
  (hN : ∀ {Γ : Ctx} {t T : Term}, KWfCtx E' E'.rules U k1 Γ → Inf E' E'.rules U k1 Γ t T →
    E.rules.SN t.erase)
  (W : E.rules.WHStrategy) (hWh : ∀ {t w : Term}, W.nf t w → E.rules.Whnf w)
include hW h₀ hK hB hI hAF hN hWh

/-- Inference terminates, decides 𝒜ᵢ, and is sound for Kᵢ: the run on a term terminates, it
returns exactly the type that 𝒜ᵢ infers, and a type it returns is the erasure of a type that Kᵢ
infers. -/
theorem Run.sound_inf {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) (a : Term) :
    ∃ r, Run W E' U k1 (.inf (Γ.map erase) a) r ∧
      (∀ T, r = .type T ↔ Alg E' W U k1 (.inf (Γ.map erase) a T)) ∧
      ∀ T, r = .type T → ∃ A, Inf E' E'.rules U k1 Γ a A ∧ A.erase = T := by
  obtain ⟨r, hr⟩ := (Run.terminates_inf_chk hW h₀ hK hB hI hAF hN W hWh a hΓ).1
  have hc := Run.correct (Env.rules_stable E) (Env.rules_levelCompat E) hr
  refine ⟨r, hr, fun T ↦ ⟨?_, fun h ↦ ?_⟩, ?_⟩
  · rintro rfl; exact hc
  · cases r with
    | type T' => rw [Alg.inf_det hc h]
    | yes => exact hc.elim
    | no => exact (hc T h).elim
  · rintro T rfl
    exact Alg.sound_erase hW h₀ hK hB hI hAF W hWh hΓ hc

/-- Checking terminates, decides 𝒜ᵢ, and is sound for Kᵢ: the run on a term and the erasure of
a type terminates, it accepts exactly when 𝒜ᵢ checks the term, and then the term checks against
the type in Kᵢ. -/
theorem Run.sound_chk {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) (a : Term) {A : Term}
    (hA : KType E' E'.rules U k1 Γ A) :
    ∃ r, Run W E' U k1 (.chk (Γ.map erase) a A.erase) r ∧
      (r = .yes ↔ Alg E' W U k1 (.chk (Γ.map erase) a A.erase)) ∧
      (r = .yes → Chk E' E'.rules U k1 Γ a A) := by
  obtain ⟨r, hr⟩ := (Run.terminates_inf_chk hW h₀ hK hB hI hAF hN W hWh a hΓ).2 A hA
  have hc := Run.correct (Env.rules_stable E) (Env.rules_levelCompat E) hr
  refine ⟨r, hr, ⟨?_, fun h ↦ ?_⟩, ?_⟩
  · rintro rfl; exact hc
  · cases r with
    | yes => rfl
    | type _ => exact hc.elim
    | no => exact (hc h).elim
  · rintro rfl
    exact Alg.sound hW h₀ hK hB hI hWh hc Γ rfl hΓ A hA (RuleSet.DefEq.erase A)

/-- Subsumption terminates, decides 𝒜ᵢ, and is sound for Kᵢ: the run on the erasures of two
types of a context terminates, it accepts exactly when 𝒜ᵢ derives the subsumption, and then the
first type is below the second in Kᵢ. -/
theorem Run.sound_sub {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {A B : Term}
    (hA : KType E' E'.rules U k1 Γ A) (hB' : KType E' E'.rules U k1 Γ B) :
    ∃ r, Run W E' U k1 (.sub (Γ.map erase) A.erase B.erase) r ∧
      (r = .yes ↔ Alg E' W U k1 (.sub (Γ.map erase) A.erase B.erase)) ∧
      (r = .yes → SubK E' E'.rules U k1 Γ A B) := by
  obtain ⟨r, hr⟩ := Run.terminates_sub hW h₀ hK hB hI hAF hN W hWh hΓ hA hB'
  have hc := Run.correct (Env.rules_stable E) (Env.rules_levelCompat E) hr
  refine ⟨r, hr, ⟨?_, fun h ↦ ?_⟩, ?_⟩
  · rintro rfl; exact hc
  · cases r with
    | yes => rfl
    | type _ => exact hc.elim
    | no => exact (hc h).elim
  · rintro rfl
    exact Alg.sound hW h₀ hK hB hI hWh hc Γ (Alg.CtxRel.of_erase Γ) hΓ A B hA hB'
      (RuleSet.DefEq.erase A) (RuleSet.DefEq.erase B)

end SoundRun

section Decidability

variable {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
  (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
  (hAF : ∀ {t u : Term}, E.rules.R t u → AnnFree t → AnnFree u)
  (hN : ∀ {Γ : Ctx} {t T : Term}, KWfCtx E' E'.rules U k1 Γ → Inf E' E'.rules U k1 Γ t T →
    E.rules.SN t.erase)
  (W : E.rules.WHStrategy) (hWh : ∀ {t w : Term}, W.nf t w → E.rules.Whnf w)
include hW h₀ hK hB hI hAF hN hWh

/-- `cor:checking-decidable`, inference: the run on a term terminates; it infers a type if and
only if the term infers one in Kᵢ, and the type is the erasure of one that Kᵢ infers. -/
theorem Run.decides_inf {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) (a : Term) :
    ∃ r, Run W E' U k1 (.inf (Γ.map erase) a) r ∧
      ((∃ A, Inf E' E'.rules U k1 Γ a A) ↔ ∃ T, r = .type T) ∧
      ∀ T, r = .type T → ∃ A, Inf E' E'.rules U k1 Γ a A ∧ A.erase = T := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨r, hr⟩ := (Run.terminates_inf_chk hW h₀ hK hB hI hAF hN W hWh a hΓ).1
  have hc := Run.correct hS hL hr
  have sound : ∀ T, r = .type T → ∃ A, Inf E' E'.rules U k1 Γ a A ∧ A.erase = T := by
    rintro T rfl
    exact Alg.sound_erase hW h₀ hK hB hI hAF W hWh hΓ hc
  refine ⟨r, hr, ⟨fun hA ↦ ?_, fun ⟨T, hT⟩ ↦ (sound T hT).imp fun _ h ↦ h.1⟩, sound⟩
  obtain ⟨T, hT⟩ := (Alg.inf_iff hW h₀ hK hB hI hAF hN W hWh hΓ).mp hA
  cases r with
  | type T' => exact ⟨T', rfl⟩
  | yes => exact hc.elim
  | no => exact (hc T hT).elim

/-- `cor:checking-decidable`, checking: the run on a term and the erasure of a type terminates,
and it accepts if and only if the term checks against the type in Kᵢ. -/
theorem Run.decides_chk {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) (a : Term) {A : Term}
    (hA : KType E' E'.rules U k1 Γ A) :
    ∃ r, Run W E' U k1 (.chk (Γ.map erase) a A.erase) r ∧
      (r = .yes ↔ Chk E' E'.rules U k1 Γ a A) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨r, hr⟩ := (Run.terminates_inf_chk hW h₀ hK hB hI hAF hN W hWh a hΓ).2 A hA
  have hc := Run.correct hS hL hr
  have hiff := Alg.chk_iff hW h₀ hK hB hI hAF hN W hWh hΓ (a := a) hA
  refine ⟨r, hr, ⟨?_, fun h ↦ ?_⟩⟩
  · rintro rfl; exact hiff.mpr hc
  · cases r with
    | yes => rfl
    | type _ => exact hc.elim
    | no => exact (hc (hiff.mp h)).elim

/-- `cor:checking-decidable`, subsumption: the run on the erasures of two types of a context
terminates, and it accepts if and only if the first is below the second in Kᵢ. -/
theorem Run.decides_sub {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {A B : Term}
    (hA : KType E' E'.rules U k1 Γ A) (hB' : KType E' E'.rules U k1 Γ B) :
    ∃ r, Run W E' U k1 (.sub (Γ.map erase) A.erase B.erase) r ∧
      (r = .yes ↔ SubK E' E'.rules U k1 Γ A B) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨r, hr⟩ := Run.terminates_sub hW h₀ hK hB hI hAF hN W hWh hΓ hA hB'
  have hc := Run.correct hS hL hr
  have hiff := Alg.sub_iff hW h₀ hK hB hI hAF hN W hWh hΓ hA hB'
  refine ⟨r, hr, ⟨?_, fun h ↦ ?_⟩⟩
  · rintro rfl; exact hiff.mpr hc
  · cases r with
    | yes => rfl
    | type _ => exact hc.elim
    | no => exact (hc (hiff.mp h)).elim

end Decidability

end Eigenius
