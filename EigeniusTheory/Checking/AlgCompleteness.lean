module

public import EigeniusTheory.Checking.Algorithmic
public import EigeniusTheory.Checking.Principal

/-!
# Completeness of the algorithmic systems

Chapter 6, Sections 6.6 and 6.7 (`thm:checking-complete`, `thm:checking-sound` (1),
`prop:checking-kg`).

Completeness is stated for derivability in 𝒜₀ and 𝒜₁ (`Alg.complete`): over the erased context,
a term that infers a type in Kᵢ infers the erasure of a type that it infers in Kᵢ, a term that
checks against a type checks against the erasure of every type of Kᵢ definitionally equal to
it, and a subsumption of Kᵢ holds between the erasures of every two types definitionally equal
to its sides, in contexts that read the context of the judgment entry by entry
(`Alg.CompleteMotive`). `thm:checking-complete` assumes that the run terminates; here
the weak-head normal forms that the premises name exist since the erasures of the terms that
infer types are strongly normalizing, the consequence of `hyp:checking-normalization` stated
after it. The rules over which the strategy reduces keep terms without annotations, as the rules
of the erased environment of Section 6.1 do, so the weak-head normal form of the erasure of a
type is the erasure of a typed reduct with the same outermost former (`Alg.whnf_typed`). The
normal forms of the strategy are weak-head normal forms (`Whnf`), as those of the strategy of
`def:checking-wh` are, so that the normal form of a type definitionally equal to a class constant,
a join, a singleton, or a graph type is a spine of the same constant, whose components are the
erasures of typed components (`Alg.whnf_const`, `Alg.whnf_join`, `Alg.whnf_sing`,
`Alg.whnf_spine`), and the rules of Chapter 5 are complete (`prop:checking-kg`). A universe
premise of Kᵢ, a universe or `Class`, is read by `AlgSort` (`Alg.whnf_typeSort`), and the normal
form of a type definitionally equal to a record type is the erasure of a typed record type
(`Alg.whnf_recTy`), which gives completeness for `Rec-F`, `Rec-E`, `Rec-I` at the fields of the
type, the rule for a declared class, and `Class ⊑ Sort ℓ`.

`Rec-Sub` is complete by narrowing along the embedding of the labels (`KType.recTel_narrow`),
and `Ref-Sub` since 𝒜₁ reads an iterated refinement layer by layer (`Alg.whnf_refs`).

`Rec-I` with an extra field and `Class-Var` are complete by the principal-type facts of K₁
(`Alg.KPrincipal`), which hold under the hypotheses above (`Alg.kprincipal`). The weak-head normal
form of the erasure of a typed term is the erasure of a typed reduct, which has a principal type by
its form unless its type is a join target (`Inf.pform`, in `Checking/Principal.lean`). A type and a
term of type `Class` have principal types, a join target being joinable with neither a universe nor
`Class`; 𝒜ᵢ reads the principal type of a neutral (`PInf.algNe`, `Alg.principal_ne`,
`Alg.principal_cls`) and the least universe of a type (`Alg.principal_univ`). Soundness does not
use these facts (`Alg.sound`, with `AlgNe.sound` and `AlgUniv.sound`). `Rec-I` with an extra field
allows every type definitionally equal to the type of the field: `AlgUniv` reads a universe off
the erasure of the inferred type and off the erasure of the type that the rule names, the latter
below the universe of that type, and the two readings are equivalent since `AlgUniv` is invariant
under conversion (`AlgUniv.conv`). `Class-Var` holds for every term that infers `Class`: the
erasure of the term normalizes to a weak-head neutral whose principal type normalizes to `Class`,
and a subsumption of 𝒜₁ below it gives the subsumption below `Entity` by induction on its
derivation (`Alg.sub_classVar`), with `A-Class-Var` for a type definitionally equal to the term
since `AlgNe` is invariant under conversion (`AlgNe.conv`).

Inference in 𝒜ᵢ is deterministic (`Alg.inf_det`). The type that 𝒜ᵢ infers is the erasure of a
type that Kᵢ infers (`Alg.sound_erase`, `thm:checking-sound` (1) with `|A| = T`), by induction on
the derivation of 𝒜ᵢ and without the normalization hypothesis. Inference, checking at the
erasure of a type, and subsumption between the erasures of types of one context, over its
erasure, agree in Kᵢ and 𝒜ᵢ (`Alg.inf_iff`, `Alg.chk_iff`, `Alg.sub_iff`) under the hypotheses of
completeness.
-/

@[expose] public section

namespace Eigenius

open Term

variable {U : Nat} {k1 : Bool}

theorem Term.AnnFree.erase_eq : ∀ {t : Term}, AnnFree t → t.erase = t
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .recEmpty _, _ | .rvalEmpty, _ => rfl
  | .ann _ _, h => h.elim
  | .pi _ _, h | .lam _ _, h | .app _ _, h | .sigma _ _, h | .pair _ _, h
  | .recCons _ _ _, h | .rvalCons _ _ _, h => by
    simp only [erase, Term.AnnFree.erase_eq h.1, Term.AnnFree.erase_eq h.2]
  | .fst p, h => by simp only [erase, Term.AnnFree.erase_eq (t := p) h]
  | .snd p, h => by simp only [erase, Term.AnnFree.erase_eq (t := p) h]
  | .refl p, h => by simp only [erase, Term.AnnFree.erase_eq (t := p) h]
  | .proj r _, h => by simp only [erase, Term.AnnFree.erase_eq (t := r) h]
  | .ident _ _ _, h => by
    simp only [erase, Term.AnnFree.erase_eq h.1, Term.AnnFree.erase_eq h.2.1,
      Term.AnnFree.erase_eq h.2.2]
  | .jelim _ _ _ _ _, h => by
    simp only [erase, Term.AnnFree.erase_eq h.1, Term.AnnFree.erase_eq h.2.1,
      Term.AnnFree.erase_eq h.2.2.1, Term.AnnFree.erase_eq h.2.2.2.1,
      Term.AnnFree.erase_eq h.2.2.2.2]

theorem Term.AnnFree.redStar {S : RuleSet} (hR : ∀ {t u : Term}, S.R t u → AnnFree t → AnnFree u)
    {a b : Term} (h : S.RedStar a b) (ha : AnnFree a) : AnnFree b := by
  induction h with
  | refl => exact ha
  | tail _ hs ih => exact Term.AnnFree.red hR hs ih

/-- The erasure of a context looks up the erasures of its types. -/
theorem Ctx.Lookup.map_erase : ∀ {Γ : Ctx} {i : Nat} {A : Term},
    Γ.Lookup i A → Ctx.Lookup (Γ.map erase) i A.erase
  | _, _, _, .zero => by rw [erase_liftN]; exact .zero
  | _, _, _, .succ h => by rw [erase_liftN]; exact .succ (Ctx.Lookup.map_erase h)

namespace RuleSet

variable {S : RuleSet}

theorem Rigid.sort (ℓ : Level) : S.Rigid (Term.sort ℓ) := by
  intro u hu
  rw [RedStar.sort_inv hu]
  exact CompRed.refl _

theorem Rigid.pi (A B : Term) : S.Rigid (Term.pi A B) := by
  intro u hu
  obtain ⟨A', B', rfl, hA, hB⟩ := RedStar.pi_inv hu
  exact ⟨rfl, rfl, nofun, .cons hA (.cons hB .nil)⟩

theorem Rigid.sigma (A B : Term) : S.Rigid (Term.sigma A B) := by
  intro u hu
  obtain ⟨A', B', rfl, hA, hB⟩ := RedStar.sigma_inv hu
  exact ⟨rfl, rfl, nofun, .cons hA (.cons hB .nil)⟩

theorem Rigid.ident (A a b : Term) : S.Rigid (Term.ident A a b) := by
  intro u hu
  obtain ⟨A', a', b', rfl, hA, ha, hb⟩ := RedStar.ident_inv hu
  exact ⟨rfl, rfl, nofun, .cons hA (.cons ha (.cons hb .nil))⟩

/-- A record type keeps its outermost former under reduction. -/
theorem Rigid.isRecTy {R : Term} {w : Level} (hR : R.IsRecTy w) : S.Rigid R := by
  intro u hu
  cases hR with
  | empty _ =>
    rw [RedStar.recEmpty_inv hu]
    exact CompRed.refl _
  | cons l A R _ _ =>
    obtain ⟨A', R', rfl, hA, hR'⟩ := RedStar.recCons_inv hu
    exact ⟨rfl, rfl, nofun, .cons hA (.cons hR' .nil)⟩

end RuleSet

/-- A context reads itself. -/
theorem Alg.CtxRel.refl {S : RuleSet} : ∀ Γ : Ctx, Alg.CtxRel S Γ Γ
  | [] => .nil
  | A :: Γ => .cons (RuleSet.DefEq.refl A) (Alg.CtxRel.refl Γ)

/-- The statement of completeness by judgment shape: in a well-formed context, a term that
infers a type infers, in 𝒜ᵢ over the erased context, the erasure of a type it infers in Kᵢ;
checking holds at the erasure of every type definitionally equal to the expected type; and
subsumption holds between the erasures of types definitionally equal to its two sides, in
contexts that read the context of the judgment, over the erasure of the context of the right
side. -/
def Alg.CompleteMotive (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) :
    KJudgment → Prop
  | .inf Γ a _ => KWfCtx E' E'.rules U k1 Γ →
      ∃ X, Inf E' E'.rules U k1 Γ a X ∧ Alg E' W U k1 (.inf (Γ.map erase) a X.erase)
  | .chk Γ a A => KWfCtx E' E'.rules U k1 Γ → ∀ X, KType E' E'.rules U k1 Γ X → S.DefEq X A →
      Alg E' W U k1 (.chk (Γ.map erase) a X.erase)
  | .sub Γ A B => ∀ Δ₁ Δ₂ : Ctx, KWfCtx E' E'.rules U k1 Δ₁ → KWfCtx E' E'.rules U k1 Δ₂ →
      Alg.CtxRel S Γ Δ₁ → Alg.CtxRel S Γ Δ₂ →
      ∀ X Y, KType E' E'.rules U k1 Δ₁ X → KType E' E'.rules U k1 Δ₂ Y → S.DefEq X A →
      S.DefEq Y B → Alg E' W U k1 (.sub (Δ₂.map erase) X.erase Y.erase)

/-- The inferred type of 𝒜ᵢ is determined by the context and the term (`def:checking-alg`:
inference is a partial function). -/
theorem Alg.inf_det {E' : Env} {S : RuleSet} {W : S.WHStrategy} {j : KJudgment}
    (h : Alg E' W U k1 j) :
    match j with | .inf Γ a T => ∀ {T'}, Alg E' W U k1 (.inf Γ a T') → T = T' | _ => True := by
  induction h with
  | var hl => intro _ h'; cases h' with | var hl' => exact Ctx.Lookup.unique hl hl'
  | sort => intro _ h'; cases h'; rfl
  | const hc =>
    intro _ h'
    cases h' with
    | const hc' => rw [hc] at hc'; cases hc'; rfl
  | piF _ hC₁ _ hC₂ ihA ihB =>
    intro _ h'
    cases h' with
    | piF hA' hC₁' hB' hC₂' =>
      cases ihA hA'; cases ihB hB'
      cases AlgSort.det hC₁ hC₁'; cases AlgSort.det hC₂ hC₂'; rfl
  | sigmaF _ hC₁ _ hC₂ ihA ihB =>
    intro _ h'
    cases h' with
    | sigmaF hA' hC₁' hB' hC₂' =>
      cases ihA hA'; cases ihB hB'
      cases AlgSort.det hC₁ hC₁'; cases AlgSort.det hC₂ hC₂'; rfl
  | infLam _ _ _ _ ihb =>
    intro _ h'
    cases h' with
    | infLam _ _ hb' => cases ihb hb'; rfl
  | infApp _ hC _ ihf =>
    intro _ h'
    cases h' with
    | infApp hf' hC' => cases ihf hf'; cases W.det hC hC'; rfl
  | infFst _ hC ihp =>
    intro _ h'
    cases h' with
    | infFst hp' hC' => cases ihp hp'; cases W.det hC hC'; rfl
  | infSnd _ hC ihp =>
    intro _ h'
    cases h' with
    | infSnd hp' hC' => cases ihp hp'; cases W.det hC hC'; rfl
  | idF => intro _ h'; cases h'; rfl
  | infJ => intro _ h'; cases h'; rfl
  | infAnn => intro _ h'; cases h'; rfl
  | recEmptyF => intro _ h'; cases h'; rfl
  | recConsF _ _ _ _ _ hR _ _ _ =>
    intro _ h'
    cases h' with
    | recConsF _ _ _ _ _ hR' _ => cases hR.unique_level hR'; rfl
  | infProj _ _ hC _ hf ihr =>
    intro _ h'
    cases h' with
    | infProj _ hr' hC' _ hf' =>
      cases ihr hr'; cases W.det hC hC'
      rw [hf] at hf'
      cases hf'; rfl
  | _ => trivial

/-- Context conversion below a prefix, entry by entry along definitional equality, for
inference. -/
theorem Inf.ctxConv_rel {E : Env} {S : RuleSet} (hS : S.Stable) (hL : S.LevelCompat)
    {Γ₀ Γ₁ : Ctx} (hΓ : List.Forall₂ S.DefEq Γ₀ Γ₁) : ∀ (Δ : Ctx) {t T : Term},
    Inf E S U k1 (Δ ++ Γ₀) t T → ∃ T', Inf E S U k1 (Δ ++ Γ₁) t T' ∧ S.DefEq T' T := by
  induction hΓ with
  | nil => intro Δ t T h; exact ⟨T, h, RuleSet.DefEq.refl _⟩
  | @cons A₀ A₁ Γ₀ Γ₁ hA _ ih =>
    intro Δ t T h
    obtain ⟨T₁, h₁, hT₁⟩ := Bidir.ctxConv hS hL h (Δ := Δ) rfl hA
    obtain ⟨T₂, h₂, hT₂⟩ := ih (Δ ++ [A₁]) (by simpa [List.append_assoc] using h₁)
    exact ⟨T₂, by simpa [List.append_assoc] using h₂, hT₂.trans hS hL hT₁⟩

/-- Context conversion below a prefix, entry by entry along definitional equality, for
subsumption. -/
theorem SubK.ctxConv_rel {E : Env} {S : RuleSet} (hS : S.Stable) (hL : S.LevelCompat)
    {Γ₀ Γ₁ : Ctx} (hΓ : List.Forall₂ S.DefEq Γ₀ Γ₁) : ∀ (Δ : Ctx) {A B : Term},
    SubK E S U k1 (Δ ++ Γ₀) A B → SubK E S U k1 (Δ ++ Γ₁) A B := by
  induction hΓ with
  | nil => intro Δ A B h; exact h
  | @cons A₀ A₁ Γ₀ Γ₁ hA _ ih =>
    intro Δ A B h
    have h₁ : SubK E S U k1 (Δ ++ A₁ :: Γ₀) A B := Bidir.ctxConv hS hL h (Δ := Δ) rfl hA
    have h₂ := ih (Δ ++ [A₁]) (by simpa [List.append_assoc] using h₁)
    simpa [List.append_assoc] using h₂

/-- A type in a context is a type in every context with definitionally equal entries. -/
theorem KType.ctxConv_rel {E : Env} {S : RuleSet} (hS : S.Stable) (hL : S.LevelCompat)
    {Γ₀ Γ₁ : Ctx} (hΓ : List.Forall₂ S.DefEq Γ₀ Γ₁) {A : Term} (h : KType E S U k1 Γ₀ A) :
    KType E S U k1 Γ₁ A := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := h
  obtain ⟨D', hD', hDD'⟩ := Inf.ctxConv_rel hS hL hΓ [] hD
  exact ⟨_, _, hD', hDℓ.defEq_left hS hL hDD'⟩

/-- Two contexts that read one algorithmic context have definitionally equal entries. -/
theorem Alg.CtxRel.defEq {S : RuleSet} (hS : S.Stable) (hL : S.LevelCompat) :
    ∀ {Γ Δ₁ Δ₂ : Ctx}, Alg.CtxRel S Γ Δ₁ → Alg.CtxRel S Γ Δ₂ → List.Forall₂ S.DefEq Δ₁ Δ₂
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ =>
    .cons (h₁.trans hS hL h₂.symm) (Alg.CtxRel.defEq hS hL t₁ t₂)

/-- The principal-type facts of K₁ that the completeness and the termination of 𝒜₁ use: the
readings of 𝒜₁ exist on the types of K₁. They are the reading of the universe of a type
(`univ`), the reading of the type of a weak-head neutral (`ne`), and the reading of a type that
infers `Class` (`cls`). Every field is about K₁ only. The facts hold under the normalization
hypothesis (`Alg.kprincipal`); soundness does not use them (`Alg.sound`, with `AlgNe.sound` and
`AlgUniv.sound`). -/
structure Alg.KPrincipal (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) :
    Prop where
  /-- The universe of a type of K₁ is read off its erasure, below the universe of the type, and
  above the universe of a type that is definitionally equal to it. -/
  univ : k1 = true → ∀ {Γ : Ctx} {X D : Term} {u : Level}, KWfCtx E' E'.rules U k1 Γ →
    Inf E' E'.rules U k1 Γ X D → E'.TypeSort E'.rules U k1 D u →
    ∃ u', AlgUniv E' W k1 (Γ.map erase) X.erase u' ∧ u' ≤ u ∧
      ∃ T₁ UT u₁, E'.rules.DefEq T₁ X ∧ Inf E' E'.rules U k1 Γ T₁ UT ∧
        E'.TypeSort E'.rules U k1 UT u₁ ∧ u₁ ≤ u'
  /-- A type of K₁ whose erasure has a weak-head normal form of a neutral shape is
  definitionally equal to a term that K₁ types, and the erasure of the type of that term is the
  type that `AlgNe` reads for the normal form. -/
  ne : k1 = true → ∀ {Γ : Ctx} {X n : Term}, KWfCtx E' E'.rules U k1 Γ →
    KType E' E'.rules U k1 Γ X → W.nf X.erase n → n.IsNeForm →
    ∃ t C, Inf E' E'.rules U k1 Γ t C ∧ E'.rules.DefEq t X ∧
      AlgNe E' W k1 (Γ.map erase) n C.erase
  /-- A term of K₁ whose inferred type is definitionally equal to `Class` has an erasure with a
  weak-head normal form for which `AlgNe` reads a type that normalizes to `Class`. -/
  cls : k1 = true → ∀ {Γ : Ctx} {X D : Term} {cls : Name}, KWfCtx E' E'.rules U k1 Γ →
    Inf E' E'.rules U k1 Γ X D → E'.KGCls E'.rules cls →
    E'.rules.DefEq D (Term.const cls []) →
    ∃ n C, W.nf X.erase n ∧ AlgNe E' W k1 (Γ.map erase) n C ∧ W.nf C (Term.const cls [])

section Whnf

variable {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
  (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
  (hAF : ∀ {t u : Term}, E.rules.R t u → AnnFree t → AnnFree u)
  (hN : ∀ {Γ : Ctx} {t T : Term}, KWfCtx E' E'.rules U k1 Γ → Inf E' E'.rules U k1 Γ t T →
    E.rules.SN t.erase)
  (W : E.rules.WHStrategy) (hWh : ∀ {t w : Term}, W.nf t w → E.rules.Whnf w)
include hW h₀ hK hB hI hAF hN

/-- The weak-head normal form of the erasure of a type of Kᵢ definitionally equal to a weak-head
normal form is the erasure of a typed reduct with the outermost former of the latter. -/
theorem Alg.whnf_typed {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X F : Term}
    (hX : KType E' E'.rules U k1 Γ X) (hF : E.rules.Rigid F) (h : E.rules.DefEq X F) :
    ∃ X', W.nf X.erase X'.erase ∧ KType E' E'.rules U k1 Γ X' ∧ E.rules.DefEq X X' ∧
      X'.formIdx = F.formIdx ∧ ∀ a V, X' ≠ ann a V := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨w, hw⟩ := W.total (hN hΓ hX.choose_spec.choose_spec.1)
  have hred := W.red hw
  have haf : AnnFree w := Term.AnnFree.redStar hAF hred (erase_annFree X)
  obtain ⟨X', hX', hXX', hXe, hna⟩ := KType.typedReduct hW h₀ hK hB hI hΓ hX hred
  rw [haf.erase_eq] at hXe
  have hwF : E.rules.DefEq w F :=
    (((RuleSet.DefEq.of_redStar hred).symm).trans hS hL (RuleSet.DefEq.erase X).symm).trans hS hL h
  obtain ⟨hf, -, -⟩ := RuleSet.Rigid.join (W.rigid hw) hF hwF
  refine ⟨X', hXe ▸ hw, hX', ((Env.AnnotatedBy.defEq hW h₀).mpr hXX').symm, ?_, hna⟩
  rw [← formIdx_erase hna, hXe, hf]

theorem Alg.whnf_sort {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term} {ℓ : Level}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X (Term.sort ℓ)) :
    ∃ m : Level, W.nf X.erase (Term.sort m) ∧ m.WF U ∧ m ≈ ℓ ∧ E.rules.DefEq X (Term.sort m) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', hn, hX', hXX', hf, -⟩ :=
    Alg.whnf_typed hW h₀ hK hB hI hAF hN W hΓ hX (RuleSet.Rigid.sort ℓ) h
  obtain ⟨m, rfl⟩ := eq_sort_of_formIdx hf
  obtain ⟨D, -, hD, -⟩ := hX'
  exact ⟨m, hn, (Inf.sort_inv hD).1, RuleSet.DefEq.sort_inj (hXX'.symm.trans hS hL h), hXX'⟩

theorem Alg.whnf_pi {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X A B : Term}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X (Term.pi A B)) :
    ∃ A' B', W.nf X.erase (Term.pi A'.erase B'.erase) ∧ KType E' E'.rules U k1 Γ (Term.pi A' B') ∧
      E.rules.DefEq X (Term.pi A' B') ∧ E.rules.DefEq A' A ∧ E.rules.DefEq B' B := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', hn, hX', hXX', hf, -⟩ :=
    Alg.whnf_typed hW h₀ hK hB hI hAF hN W hΓ hX (RuleSet.Rigid.pi A B) h
  obtain ⟨A', B', rfl⟩ := eq_pi_of_formIdx hf
  obtain ⟨hA, hB'⟩ := RuleSet.DefEq.pi_inj (hXX'.symm.trans hS hL h)
  exact ⟨A', B', hn, hX', hXX', hA, hB'⟩

theorem Alg.whnf_sigma {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X A B : Term}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X (Term.sigma A B)) :
    ∃ A' B', W.nf X.erase (Term.sigma A'.erase B'.erase) ∧
      KType E' E'.rules U k1 Γ (Term.sigma A' B') ∧ E.rules.DefEq X (Term.sigma A' B') ∧
      E.rules.DefEq A' A ∧ E.rules.DefEq B' B := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', hn, hX', hXX', hf, -⟩ :=
    Alg.whnf_typed hW h₀ hK hB hI hAF hN W hΓ hX (RuleSet.Rigid.sigma A B) h
  obtain ⟨A', B', rfl⟩ := eq_sigma_of_formIdx hf
  obtain ⟨hA, hB'⟩ := RuleSet.DefEq.sigma_inj (hXX'.symm.trans hS hL h)
  exact ⟨A', B', hn, hX', hXX', hA, hB'⟩

theorem Alg.whnf_ident {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X A a b : Term}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X (Term.ident A a b)) :
    ∃ A' a' b', W.nf X.erase (Term.ident A'.erase a'.erase b'.erase) ∧
      KType E' E'.rules U k1 Γ (Term.ident A' a' b') ∧ E.rules.DefEq X (Term.ident A' a' b') ∧
      E.rules.DefEq A' A ∧ E.rules.DefEq a' a ∧ E.rules.DefEq b' b := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', hn, hX', hXX', hf, -⟩ :=
    Alg.whnf_typed hW h₀ hK hB hI hAF hN W hΓ hX (RuleSet.Rigid.ident A a b) h
  obtain ⟨A', a', b', rfl⟩ := eq_ident_of_formIdx hf
  obtain ⟨hA, ha, hb⟩ := RuleSet.DefEq.ident_inj (hXX'.symm.trans hS hL h)
  exact ⟨A', a', b', hn, hX', hXX', hA, ha, hb⟩

include hWh in
/-- The weak-head normal form of the erasure of a type definitionally equal to a spine of a
constant without rules is a spine of the constant and the erasure of a typed reduct. -/
theorem Alg.whnf_spine {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term}
    (hX : KType E' E'.rules U k1 Γ X) {c : Name} {ls : List Level} {as : List Term}
    (h : E.rules.DefEq X (Term.mkApp (Term.const c ls) as)) (hc : E.rules.arity c = none) :
    ∃ X' ls' as', W.nf X.erase (Term.mkApp (Term.const c ls') as') ∧
      KType E' E'.rules U k1 Γ X' ∧ (∀ a V, X' ≠ ann a V) ∧
      X'.erase = Term.mkApp (Term.const c ls') as' ∧ Pointwise (· ≈ ·) ls' ls ∧
      List.Forall₂ E.rules.DefEq as' as := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨w, hw⟩ := W.total (hN hΓ hX.choose_spec.choose_spec.1)
  have hred := W.red hw
  have haf : AnnFree w := Term.AnnFree.redStar hAF hred (erase_annFree X)
  obtain ⟨X', hX', -, hXe, hna⟩ := KType.typedReduct hW h₀ hK hB hI hΓ hX hred
  have hwd : E.rules.DefEq w (Term.mkApp (Term.const c ls) as) :=
    ((RuleSet.DefEq.of_redStar hred).symm.trans hS hL (RuleSet.DefEq.erase X).symm).trans hS hL h
  obtain ⟨ls', as', rfl, hls, has⟩ :=
    RuleSet.Whnf.eq_mkApp_const (Env.rules_whShape E) hc (hWh hw) hwd
  exact ⟨X', ls', as', hw, hX', hna, hXe.trans haf.erase_eq, hls, has⟩

include hWh in
/-- The weak-head normal form of the erasure of a type definitionally equal to a constant of a
class system without levels and arguments is the constant. -/
theorem Alg.whnf_const {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term}
    (hX : KType E' E'.rules U k1 Γ X) {c : Name} (h : E.rules.DefEq X (Term.const c []))
    {k : KGDecl} (hc : E'.find? c = some (.kg k)) : W.nf X.erase (Term.const c []) := by
  obtain ⟨-, ls', as', hn, -, -, -, ⟨hlen, -⟩, has⟩ :=
    Alg.whnf_spine hW h₀ hK hB hI hAF hN W hWh hΓ hX (as := []) h (h₀.arity_kg hc)
  cases has
  match ls', hlen with
  | [], _ => exact hn

include hWh in
/-- The weak-head normal form of the erasure of a type definitionally equal to a join is the
erasure of a typed join whose components are types of its universe. -/
theorem Alg.whnf_join {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term}
    (hX : KType E' E'.rules U k1 Γ X) {j : Name} {l : Level} {T₁ T₂ : Term}
    (h : E.rules.DefEq X (mkJoin j l T₁ T₂)) (hj : E'.KGJoin E'.rules j) :
    ∃ l' A' B', W.nf X.erase (mkJoin j l' A'.erase B'.erase) ∧
      Chk E' E'.rules U k1 Γ A' (Term.sort (.succ l')) ∧
      Chk E' E'.rules U k1 Γ B' (Term.sort (.succ l')) ∧
      E.rules.DefEq A' T₁ ∧ E.rules.DefEq B' T₂ ∧ l'.WF U := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', ls', as', hn, hX', hna, hXe, ⟨hlen, -⟩, has⟩ :=
    Alg.whnf_spine hW h₀ hK hB hI hAF hN W hWh hΓ hX (as := [T₁, T₂]) h
      (h₀.arity_kg hj.choose_spec.1)
  match ls', hlen with
  | [l'], _ =>
    cases has with
    | cons h₁ h₂ =>
      cases h₂ with
      | cons h₃ h₄ =>
        cases h₄
        obtain ⟨D, -, hD, -⟩ := hX'
        obtain ⟨A', B', rfl, rfl, hA', hB', hl'⟩ :=
          Inf.join_inv h₀.wf.closedTypes (Env.rules_stable E') (Env.rules_levelCompat E') hD hna
            hXe hj
        exact ⟨l', A', B', hn, hA', hB', (RuleSet.DefEq.erase A').trans hS hL h₁,
          (RuleSet.DefEq.erase B').trans hS hL h₃, hl'⟩

include hWh in
/-- The weak-head normal form of the erasure of a type definitionally equal to a singleton is
the erasure of a typed singleton. -/
theorem Alg.whnf_sing {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term}
    (hX : KType E' E'.rules U k1 Γ X) {s : Name} {l : Level} {T b : Term}
    (h : E.rules.DefEq X (mkSing s l T b)) (hs : E'.KGSing E'.rules s) :
    ∃ l' T' b', W.nf X.erase (mkSing s l' T'.erase b'.erase) ∧
      Chk E' E'.rules U k1 Γ T' (Term.sort (.succ l')) ∧ Chk E' E'.rules U k1 Γ b' T' ∧
      E.rules.DefEq T' T ∧ E.rules.DefEq b' b ∧ l'.WF U := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', ls', as', hn, hX', hna, hXe, ⟨hlen, -⟩, has⟩ :=
    Alg.whnf_spine hW h₀ hK hB hI hAF hN W hWh hΓ hX (as := [T, b]) h
      (h₀.arity_kg hs.choose_spec.1)
  match ls', hlen with
  | [l'], _ =>
    cases has with
    | cons h₁ h₂ =>
      cases h₂ with
      | cons h₃ h₄ =>
        cases h₄
        obtain ⟨D, -, hD, -⟩ := hX'
        obtain ⟨T', b', rfl, rfl, hT', hb', hl'⟩ :=
          Inf.sing_inv h₀.wf.closedTypes (Env.rules_stable E') (Env.rules_levelCompat E') hD hna
            hXe hs
        exact ⟨l', T', b', hn, hT', hb', (RuleSet.DefEq.erase T').trans hS hL h₁,
          (RuleSet.DefEq.erase b').trans hS hL h₃, hl'⟩

include hWh in
/-- The universe premise of a type of Kᵢ is read by 𝒜ᵢ from the erasure of the type, at an
equivalent level at which Kᵢ reads it too. -/
theorem Alg.whnf_typeSort {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term} {ℓ : Level}
    (hX : KType E' E'.rules U k1 Γ X) (h : E'.TypeSort E'.rules U k1 X ℓ) :
    ∃ m, AlgSort E' W k1 X.erase m ∧ m ≈ ℓ ∧ E'.TypeSort E'.rules U k1 X m := by
  rcases h with ⟨hXs, -⟩ | ⟨hk, rfl, cls, hc, hXc⟩
  · obtain ⟨m, hn, hm, hme, hXm⟩ := Alg.whnf_sort hW h₀ hK hB hI hAF hN W hΓ hX
      ((Env.AnnotatedBy.defEq hW h₀).mpr hXs)
    exact ⟨m, .inl hn, hme, .sort ((Env.AnnotatedBy.defEq hW h₀).mp hXm) hm⟩
  · exact ⟨_, .inr ⟨hk, rfl, cls, hc, Alg.whnf_const hW h₀ hK hB hI hAF hN W hWh hΓ hX
      ((Env.AnnotatedBy.defEq hW h₀).mpr hXc) hc.choose_spec.1⟩, Setoid.refl _, .cls hk hc hXc⟩

/-- The weak-head normal form of the erasure of a type definitionally equal to a record type is
the erasure of a typed record type. -/
theorem Alg.whnf_recTy {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X R : Term} {w : Level}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X R) (hR : R.IsRecTy w) :
    ∃ w' fs, W.nf X.erase (mkRecTy w' fs).erase ∧
      Inf E' E'.rules U k1 Γ (mkRecTy w' fs) (Term.sort (.succ (.succ w'))) ∧
      E.rules.DefEq X (mkRecTy w' fs) := by
  obtain ⟨X', hn, hX', hXX', hf, hna⟩ :=
    Alg.whnf_typed hW h₀ hK hB hI hAF hN W hΓ hX (RuleSet.Rigid.isRecTy hR) h
  obtain ⟨D, -, hD, -⟩ := hX'
  have hX'R : ∃ w', X'.IsRecTy w' ∧ D = Term.sort (.succ (.succ w')) := by
    cases hR with
    | empty _ =>
      cases X' <;> simp [formIdx] at hf
      exact ⟨_, .empty _, (Inf.recEmpty_inv hD).2.2⟩
    | cons _ _ _ _ _ =>
      cases X' <;> simp [formIdx] at hf
      obtain ⟨_, w₀, -, hT, -, -, -, -, hRt, hfresh⟩ := Inf.recCons_inv hD
      exact ⟨w₀, .cons _ _ _ hRt hfresh, hT⟩
  obtain ⟨w', hX't, rfl⟩ := hX'R
  obtain ⟨fs, rfl, -⟩ := hX't.exists_mkRecTy
  exact ⟨w', fs, hn, hD, hXX'⟩

include hWh in
/-- The erasure of a type of K₁ definitionally equal to an iterated refinement of a record type
by classes of the class system is read by 𝒜₁, layer by layer (`AlgRefs`), as the refinement by
the same classes of the erasure of a type definitionally equal to the record type. -/
theorem Alg.whnf_refs {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {r : Name}
    (hr : E'.KGRef E'.rules r) {l w : Level} {R : Term} (hR : R.IsRecTy w) :
    ∀ {cs : List Name}, (∀ C ∈ cs, E'.KGClassIn E'.rules C r) → ∀ {X : Term},
      KType E' E'.rules U k1 Γ X → E.rules.DefEq X (Term.mkRefs r l R cs) →
      ∃ R₀, KType E' E'.rules U k1 Γ R₀ ∧ E.rules.DefEq R₀ R ∧
        AlgRefs E' W r l X.erase R₀.erase cs
  | [], _, X, hX, h => by
    obtain ⟨w', fs, hn, hinf, hXR⟩ := Alg.whnf_recTy hW h₀ hK hB hI hAF hN W hΓ hX h hR
    exact ⟨_, KType.of_inf_sort h₀ hK hΓ hinf,
      hXR.symm.trans (Env.rules_stable E) (Env.rules_levelCompat E) h,
      .base hn (Inf.mkRecTy_isRecTy hinf).erase⟩
  | C :: cs, hin, X, hX, h => by
    have hS : E.rules.Stable := Env.rules_stable E
    have hL : E.rules.LevelCompat := Env.rules_levelCompat E
    have hS' : E'.rules.Stable := Env.rules_stable E'
    have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
    obtain ⟨X', ls', as', hn, hX', hna, hXe, ⟨hlen, hpw⟩, has⟩ :=
      Alg.whnf_spine hW h₀ hK hB hI hAF hN W hWh hΓ hX
        (as := [Term.mkRefs r l R cs, Term.const C []]) h (h₀.arity_kg hr.choose_spec.1)
    match ls', hlen, hpw with
    | [l'], _, hpw =>
      cases has with
      | cons h₁ h₂ =>
        cases h₂ with
        | cons h₃ h₄ =>
          cases h₄
          obtain ⟨D, -, hD, -⟩ := hX'
          obtain ⟨T', C', rfl, rfl, hT', hC', hl'⟩ :=
            Inf.ref_inv h₀.wf.closedTypes hS' hL' hD hna hXe hr
          have hC'n := Alg.whnf_const hW h₀ hK hB hI hAF hN W hWh hΓ
            (Chk.ktype_of_sort hS' hL' hC' (RuleSet.DefEq.refl _) trivial)
            ((RuleSet.DefEq.erase C').trans hS hL h₃)
            (hin C List.mem_cons_self).choose_spec.1
          obtain ⟨R₀, hR₀, hR₀R, hrefs⟩ := Alg.whnf_refs hΓ hr hR
            (fun D hD ↦ hin D (List.mem_cons_of_mem _ hD))
            (Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl')
            ((RuleSet.DefEq.erase T').trans hS hL h₁)
          exact ⟨R₀, hR₀, hR₀R,
            .step hn (hpw 0 (by simp)) hC'n (hin C List.mem_cons_self) hrefs⟩

include hWh in
/-- The erasure of a type of K₁ definitionally equal to graph data is read by 𝒜₁ as a target of
`A-Join-L` (`AlgJoinTarget`), by recursion on the data: each layer is the weak-head normal form
of the erasure of a typed reduct with the former of the layer, whose components are types, the
record type after a field over the context extended by the type of the field. -/
theorem Alg.whnf_data {D : Term} (hD : E'.IsData E'.rules D) :
    ∀ {Γ : Ctx}, KWfCtx E' E'.rules U k1 Γ → ∀ {X : Term}, KType E' E'.rules U k1 Γ X →
      E.rules.DefEq X D → AlgJoinTarget E' W X.erase := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  induction hD with
  | set hc ht =>
    intro Γ hΓ X hX h
    exact .set (Alg.whnf_const hW h₀ hK hB hI hAF hN W hWh hΓ hX h hc.choose_spec.1) hc ht
  | join hj =>
    intro Γ hΓ X hX h
    obtain ⟨l', A', B', hn, -⟩ := Alg.whnf_join hW h₀ hK hB hI hAF hN W hWh hΓ hX h hj
    exact .join hn hj
  | @ref r l A C hr =>
    intro Γ hΓ X hX h
    obtain ⟨-, ls', as', hn, -, -, -, ⟨hlen, -⟩, has⟩ :=
      Alg.whnf_spine hW h₀ hK hB hI hAF hN W hWh hΓ hX (as := [A, C]) h
        (h₀.arity_kg hr.choose_spec.1)
    match ls', hlen with
    | [l'], _ =>
      cases has with
      | cons h₁ h₂ =>
        cases h₂ with
        | cons h₃ h₄ =>
          cases h₄
          exact .ref hn hr
  | sing hs _ ih =>
    intro Γ hΓ X hX h
    obtain ⟨l', T', b', hn, hT', -, hT'T, -, hl'⟩ :=
      Alg.whnf_sing hW h₀ hK hB hI hAF hN W hWh hΓ hX h hs
    exact .sing hn hs (ih hΓ (Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl') hT'T)
  | recEmpty w =>
    intro Γ hΓ X hX h
    obtain ⟨X', hn, -, -, hf, -⟩ :=
      Alg.whnf_typed hW h₀ hK hB hI hAF hN W hΓ hX (RuleSet.Rigid.isRecTy (.empty w)) h
    cases X' <;> simp [formIdx] at hf
    exact .nil hn
  | @recCons l A R w _ _ hR hl ihA ihR =>
    intro Γ hΓ X hX h
    obtain ⟨X', hn, hX', hXX', hf, -⟩ :=
      Alg.whnf_typed hW h₀ hK hB hI hAF hN W hΓ hX (RuleSet.Rigid.isRecTy (.cons l A R hR hl)) h
    cases X' <;> simp [formIdx] at hf
    obtain ⟨D, -, hD, -⟩ := hX'
    obtain ⟨_, w₀, -, -, hA', -, -, hR', hRt, hfresh⟩ := Inf.recCons_inv hD
    obtain ⟨rfl, hA'A, hR'R⟩ := RuleSet.DefEq.recCons_inj (hXX'.symm.trans hS hL h)
    exact .cons hn hRt.erase (by rwa [hRt.recLabels_erase]) (ihA hΓ hA' hA'A)
      (ihR (hΓ.cons hA') (KType.of_inf_sort h₀ hK (hΓ.cons hA') hR') hR'R)

/-! ### The principal-type facts of K₁ -/

omit hN in
/-- The weak-head normal form of the erasure of a type is the erasure of a typed reduct. -/
theorem Run.nf_typed {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X w : Term}
    (hX : KType E' E'.rules U k1 Γ X) (hw : W.nf X.erase w) :
    ∃ X', X'.erase = w ∧ KType E' E'.rules U k1 Γ X' ∧ E.rules.DefEq X X' ∧
      ∀ a V, X' ≠ ann a V := by
  have hred := W.red hw
  have haf : AnnFree w := Term.AnnFree.redStar hAF hred (erase_annFree X)
  obtain ⟨X', hX', hXX', hXe, hna⟩ := KType.typedReduct hW h₀ hK hB hI hΓ hX hred
  exact ⟨X', hXe.trans haf.erase_eq, hX', ((Env.AnnotatedBy.defEq hW h₀).mpr hXX').symm, hna⟩

include hWh in
/-- A type of K₁ that is, through a number of singleton layers, over a record type is read by
𝒜₁, layer by layer (`AlgRecOf`), as the erasure of a typed record type definitionally equal to
that record type. -/
theorem SingOver.algRecOf {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {G : Prop} {R C : Term}
    {w : Level} (h : SingOver E' E'.rules U k1 Γ G R C) (hR : R.IsRecTy w) :
    ∀ {X : Term}, KType E' E'.rules U k1 Γ X → E.rules.DefEq X C →
      ∃ w' fs, Inf E' E'.rules U k1 Γ (mkRecTy w' fs) (Term.sort (.succ (.succ w'))) ∧
        E.rules.DefEq (mkRecTy w' fs) R ∧ AlgRecOf E' W X.erase (mkRecTy w' fs).erase := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have toE : ∀ {a b : Term}, E'.rules.DefEq a b → E.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mpr h
  induction h with
  | here hCR =>
    intro X hX hXC
    have hXR := hXC.trans hS hL (toE hCR)
    obtain ⟨w', fs, hn, hinf, hXR'⟩ := Alg.whnf_recTy hW h₀ hK hB hI hAF hN W hΓ hX hXR hR
    exact ⟨w', fs, hinf, hXR'.symm.trans hS hL hXR, .base hn (Inf.mkRecTy_isRecTy hinf).erase⟩
  | layer _ hCs hs _ _ _ _ ih =>
    intro X hX hXC
    obtain ⟨l', T', b', hn, hT', -, hT'T, -, hl'⟩ :=
      Alg.whnf_sing hW h₀ hK hB hI hAF hN W hWh hΓ hX (hXC.trans hS hL (toE hCs)) hs
    obtain ⟨w', fs, hinf, hfsR, hrec⟩ :=
      ih (Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl') hT'T
    exact ⟨w', fs, hinf, hfsR, .step hn hs hrec⟩

include hWh in
/-- Principal inference of K₁ is read by 𝒜₁: the subject infers a type whose erasure is the
principal type that `AlgNe` reads for the erasure of the subject. An application and the
projections read the type the head infers through its typed weak-head normal form, and a record
projection reads the record type under the singleton layers (`SingOver.algRecOf`). -/
theorem PInf.algNe {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {t C : Term}
    (h : PInf E' E'.rules U k1 Γ t C) :
    ∃ X, Inf E' E'.rules U k1 Γ t X ∧ AlgNe E' W k1 (Γ.map erase) t.erase X.erase := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have toK : ∀ {a b : Term}, E.rules.DefEq a b → E'.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mp h
  have toE : ∀ {a b : Term}, E'.rules.DefEq a b → E.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mpr h
  have tr : ∀ {a b c : Term}, E.rules.DefEq a b → E.rules.DefEq b c → E.rules.DefEq a c :=
    fun h h' ↦ h.trans hS hL h'
  have valid : ∀ {a A : Term}, Inf E' E'.rules U k1 Γ a A → KType E' E'.rules U k1 Γ A :=
    fun h ↦ Inf.valid hE hK hS' hL' hΓ h
  have uniq : ∀ {a A A' : Term}, Inf E' E'.rules U k1 Γ a A → PInf E' E'.rules U k1 Γ a A' →
      E.rules.DefEq A A' :=
    fun h h' ↦ toE (Inf.unique hS' hL' h (h'.inf hS' hL'))
  induction h with
  | var hl => exact ⟨_, .var hl, .bvar (Ctx.Lookup.map_erase hl)⟩
  | const hc hlen hls hno =>
    exact ⟨_, .const hc hlen hls, .const hc fun ⟨hk, _, c', hcc⟩ ↦ hno hk c' hcc⟩
  | cls hk hc => exact ⟨_, (PInf.cls hk hc).inf hS' hL', .cls hk hc⟩
  | app hf hC _ ha ih =>
    obtain ⟨Xf, hXf, hAf⟩ := ih
    obtain ⟨A', B', hn, hK', hXf', hA', -⟩ :=
      Alg.whnf_pi hW h₀ hK hB hI hAF hN W hΓ (valid hXf) (tr (uniq hXf hf) (toE hC))
    obtain ⟨hKA', -⟩ := hK'.pi_inv
    obtain ⟨ℓ', hP'⟩ := hK'.pi_sort
    refine ⟨_, .infApp hXf (toK hXf') hP' (Chk.conv' hS' hL' ha (toK hA'.symm) hKA'), ?_⟩
    rw [erase_inst]
    exact .app hAf hn
  | fst hp hC _ ih =>
    obtain ⟨Xp, hXp, hAp⟩ := ih
    obtain ⟨A', B', hn, hK', hXp', -, -⟩ :=
      Alg.whnf_sigma hW h₀ hK hB hI hAF hN W hΓ (valid hXp) (tr (uniq hXp hp) (toE hC))
    obtain ⟨ℓ', hP'⟩ := hK'.sigma_sort
    exact ⟨_, .infFst hXp (toK hXp') hP', .fst hAp hn⟩
  | snd hp hC _ ih =>
    obtain ⟨Xp, hXp, hAp⟩ := ih
    obtain ⟨A', B', hn, hK', hXp', -, -⟩ :=
      Alg.whnf_sigma hW h₀ hK hB hI hAF hN W hΓ (valid hXp) (tr (uniq hXp hp) (toE hC))
    obtain ⟨ℓ', hP'⟩ := hK'.sigma_sort
    refine ⟨_, .infSnd hXp (toK hXp') hP', ?_⟩
    rw [erase_inst]
    exact .snd hAp hn
  | @proj r C R A l w hk hr hover hR hRs hf ih =>
    obtain ⟨Xr, hXr, hAr⟩ := ih
    obtain ⟨w', fs, hinf, hfsR, hrec⟩ :=
      SingOver.algRecOf hW h₀ hK hB hI hAF hN W hWh hΓ hover hRs (valid hXr) (uniq hXr hr)
    have hR' := Inf.mkRecTy_isRecTy hinf
    have hl : l ∈ (mkRecTy w' fs).recLabels := by
      rw [(RuleSet.DefEq.isRecTy_inj hR' hRs hfsR).2,
        ← recFieldType?_isSome_iff (ann r R) l R, hf]
      rfl
    obtain ⟨A', hf'⟩ :=
      Option.isSome_iff_exists.1 ((recFieldType?_isSome_iff (ann r R) l _).2 hl)
    have hrR : Inf E' E'.rules U k1 Γ (ann r R) R :=
      Chk.inf_ann (KType.chkSub
        ⟨_, _, hR, .sort (RuleSet.DefEq.refl _) (Inf.recTy_wf hRs hR : w.WF U)⟩ (hr.inf hS' hL')
        (hover.sub_recTy hS' hL' hk hRs))
    refine ⟨A', .infProj hk hrR (toK hfsR.symm) hinf hR' hf', .proj hAr hrec ?_⟩
    rw [recFieldType?_erase (ann r R) l hR', hf']
    rfl
  | jelim h =>
    cases h with
    | infJ hC hT hpi ha hd hb hp => exact ⟨_, .infJ hC hT hpi ha hd hb hp, .jelim⟩

include hWh in
/-- The reading of the type of a weak-head neutral (`Alg.KPrincipal.ne`): a type whose erasure
has a weak-head normal form of a neutral shape is definitionally equal to a typed term with that
erasure, by the typed reduct, which has a principal type (`Inf.principal_ne_sort`) that 𝒜ᵢ reads
(`PInf.algNe`). -/
theorem Alg.principal_ne {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X n : Term}
    (hX : KType E' E'.rules U k1 Γ X) (hn : W.nf X.erase n) (hne : n.IsNeForm) :
    ∃ t C, Inf E' E'.rules U k1 Γ t C ∧ E'.rules.DefEq t X ∧
      AlgNe E' W k1 (Γ.map erase) n C.erase := by
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  obtain ⟨X', rfl, hX', hXX', -⟩ := Run.nf_typed hW h₀ hK hB hI hAF W hΓ hX hn
  obtain ⟨D, u, hD, hDu⟩ := hX'
  obtain ⟨t', C, u', ht', hPI, -, -⟩ :=
    Inf.principal_ne_sort h₀.wf.closedTypes hS' hL' hD hDu (hWh hn) hne.isNe
  obtain ⟨Y, hY, hAY⟩ := PInf.algNe hW h₀ hK hB hI hAF hN W hWh hΓ hPI
  exact ⟨t', Y, hY, (RuleSet.DefEq.of_erase_eq ht').trans hS' hL'
    ((Env.AnnotatedBy.defEq hW h₀).mp hXX').symm, ht' ▸ hAY⟩

include hWh in
/-- The reading of a term of type `Class` (`Alg.KPrincipal.cls`): the weak-head normal form of
the erasure is the erasure of a typed reduct, which is neutral with principal type `Class`
(`Inf.principal_cls`), and 𝒜ᵢ reads a type that normalizes to `Class`. -/
theorem Alg.principal_cls {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X D : Term} {cls : Name}
    (hX : Inf E' E'.rules U k1 Γ X D) (hc : E'.KGCls E'.rules cls)
    (hD : E'.rules.DefEq D (Term.const cls [])) :
    ∃ n C, W.nf X.erase n ∧ AlgNe E' W k1 (Γ.map erase) n C ∧ W.nf C (Term.const cls []) := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  obtain ⟨n, hn⟩ := W.total (hN hΓ hX)
  have hred := W.red hn
  have haf : AnnFree n := Term.AnnFree.redStar hAF hred (erase_annFree X)
  obtain ⟨X', D', -, hX'e, hX', hD'D⟩ := Inf.typedReduct hW h₀ hK hB hI hΓ hX hred
  rw [haf.erase_eq] at hX'e
  subst hX'e
  obtain ⟨-, t', C, ht', hPI, hC⟩ :=
    Inf.principal_cls hE hS' hL' hX' (hD'D.trans hS' hL' hD) hc (hWh hn)
  obtain ⟨Y, hY, hAY⟩ := PInf.algNe hW h₀ hK hB hI hAF hN W hWh hΓ hPI
  have hYc : E'.rules.DefEq Y (Term.const cls []) :=
    (Inf.unique hS' hL' hY (hPI.inf hS' hL')).trans hS' hL' hC
  exact ⟨_, _, hn, ht' ▸ hAY, Alg.whnf_const hW h₀ hK hB hI hAF hN W hWh hΓ
    (Inf.valid hE hK hS' hL' hΓ hY) ((Env.AnnotatedBy.defEq hW h₀).mpr hYc) hc.choose_spec.1⟩

include hWh in
/-- The reading of the universe of a type (`Alg.KPrincipal.univ`), by induction on the erasure
of the type in the order "a reduct or a component". The weak-head normal form of the erasure is
the erasure of a typed reduct, of the form of a neutral or of a type former
(`Inf.principal_type_form`). A neutral has a principal type that 𝒜ᵢ reads (`PInf.algNe`), a
universe below that of the type; a `Π`-type and a `Σ`-type have typed components, read by
induction; a universe, an identity type and a record type are read off the former. The universe
read is the least one: a type definitionally equal to the given one is formed in it. -/
theorem Alg.principal_univ :
    ∀ t, Acc (Relation.TransGen E.rules.Desc) t → ∀ {Γ : Ctx} {X D : Term} {u : Level},
      KWfCtx E' E'.rules U k1 Γ → X.erase = t → Inf E' E'.rules U k1 Γ X D →
      E'.TypeSort E'.rules U k1 D u →
      ∃ u', AlgUniv E' W k1 (Γ.map erase) X.erase u' ∧ u' ≤ u ∧
        ∃ T₁ UT u₁, E'.rules.DefEq T₁ X ∧ Inf E' E'.rules U k1 Γ T₁ UT ∧
          E'.TypeSort E'.rules U k1 UT u₁ ∧ u₁ ≤ u' := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have toK : ∀ {a b : Term}, E.rules.DefEq a b → E'.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mp h
  intro t ht
  induction ht with
  | intro t _ ih =>
    intro Γ X D u hΓ hXt hX hD
    subst hXt
    obtain ⟨n, hn⟩ := W.total (hN hΓ hX)
    have hred := W.red hn
    have haf : AnnFree n := Term.AnnFree.redStar hAF hred (erase_annFree X)
    obtain ⟨X', D', hXX', hX'e, hX', hD'D⟩ := Inf.typedReduct hW h₀ hK hB hI hΓ hX hred
    rw [haf.erase_eq] at hX'e
    subst hX'e
    have hD' : E'.TypeSort E'.rules U k1 D' u := hD.defEq_left hS' hL' hD'D
    have hXd : E'.rules.DefEq X' X := hXX'.defEq_env.symm
    have hKX : KType E' E'.rules U k1 Γ X := ⟨D, u, hX, hD⟩
    have hXn : E.rules.DefEq X X'.erase :=
      (RuleSet.DefEq.erase X).trans hS hL (RuleSet.DefEq.of_redStar hred)
    have hw : E.rules.Whnf X'.erase := hWh hn
    rcases Inf.principal_type_form hE hS' hL' hX' hD' hw with
      hne | ⟨ℓ, he⟩ | ⟨A₀, B₀, he⟩ | ⟨A₀, B₀, he⟩ | ⟨A₀, a₀, b₀, he⟩ | ⟨w, hR⟩
    · obtain ⟨t', C, u', ht', hPI, hCu', hle⟩ :=
        Inf.principal_ne_sort hE hS' hL' hX' hD' hw hne
      obtain ⟨Y, hY, hAY⟩ := PInf.algNe hW h₀ hK hB hI hAF hN W hWh hΓ hPI
      have hYu' : E'.TypeSort E'.rules U k1 Y u' :=
        hCu'.defEq_left hS' hL' (Inf.unique hS' hL' hY (hPI.inf hS' hL'))
      obtain ⟨m, hm, hmu', hYm⟩ := Alg.whnf_typeSort hW h₀ hK hB hI hAF hN W hWh hΓ
        (Inf.valid hE hK hS' hL' hΓ hY) hYu'
      exact ⟨m, .ne hn (ht' ▸ hAY) hm, le_trans hmu'.le hle.le, t', Y, m,
        (RuleSet.DefEq.of_erase_eq ht').trans hS' hL' hXd, hY, hYm, le_rfl⟩
    · have hle := Inf.principal_sort hE hS' hL' hX' hD' he
      rw [he] at hn hXn
      obtain ⟨m, hn', hm, -, hXm⟩ := Alg.whnf_sort hW h₀ hK hB hI hAF hN W hΓ hKX hXn
      cases W.det hn hn'
      exact ⟨_, .sort hn, hle.le, Term.sort ℓ, _, _, (toK hXm).symm, .sort hm,
        .sort (RuleSet.DefEq.refl _) hm, le_rfl⟩
    · obtain ⟨A, B, C₁, C₂, ℓ₁, ℓ₂, rfl, rfl, hA, hC₁, hB, hC₂, hle⟩ :=
        Inf.principal_pi hE hS' hL' hX' hD' he
      rw [he] at hn hred
      have hΓ₁ := hΓ.cons ⟨C₁, ℓ₁, hA, hC₁⟩
      obtain ⟨u₁, hu₁, hle₁, TA, UA, v₁, hTA, hTAi, hUA, hv₁⟩ :=
        ih _ (RuleSet.transGen_desc hred (by simp [Term.comps])) hΓ rfl hA hC₁
      obtain ⟨u₂, hu₂, hle₂, TB, UB, v₂, hTB, hTBi, hUB, hv₂⟩ :=
        ih _ (RuleSet.transGen_desc hred (by simp [Term.comps])) hΓ₁ rfl hB hC₂
      obtain ⟨UB', hTBi', hUB'⟩ := Inf.ctxConv₀ hS' hL' hTBi hTA.symm
      exact ⟨_, .pi hn hu₁ hu₂, le_trans (Level.imax_le_imax hle₁ hle₂) hle.le,
        Term.pi TA TB, _, _,
        ((RuleSet.DefEq.pi hTA hTB).trans hS' hL'
          (RuleSet.DefEq.of_erase_eq (a := Term.pi A B) he.symm)).trans hS' hL' hXd,
        .piF hTAi hUA hTBi' (hUB.defEq_left hS' hL' hUB'),
        .sort (RuleSet.DefEq.refl _) ⟨hUA.levelWF, hUB.levelWF⟩, Level.imax_le_imax hv₁ hv₂⟩
    · obtain ⟨A, B, C₁, C₂, ℓ₁, ℓ₂, rfl, rfl, hA, hC₁, hB, hC₂, hle⟩ :=
        Inf.principal_sigma hE hS' hL' hX' hD' he
      rw [he] at hn hred
      have hΓ₁ := hΓ.cons ⟨C₁, ℓ₁, hA, hC₁⟩
      obtain ⟨u₁, hu₁, hle₁, TA, UA, v₁, hTA, hTAi, hUA, hv₁⟩ :=
        ih _ (RuleSet.transGen_desc hred (by simp [Term.comps])) hΓ rfl hA hC₁
      obtain ⟨u₂, hu₂, hle₂, TB, UB, v₂, hTB, hTBi, hUB, hv₂⟩ :=
        ih _ (RuleSet.transGen_desc hred (by simp [Term.comps])) hΓ₁ rfl hB hC₂
      obtain ⟨UB', hTBi', hUB'⟩ := Inf.ctxConv₀ hS' hL' hTBi hTA.symm
      exact ⟨_, .sigma hn hu₁ hu₂, le_trans (Level.max_le_max hle₁ hle₂) hle.le,
        Term.sigma TA TB, _, _,
        ((RuleSet.DefEq.sigma hTA hTB).trans hS' hL'
          (RuleSet.DefEq.of_erase_eq (a := Term.sigma A B) he.symm)).trans hS' hL' hXd,
        .sigmaF hTAi hUA hTBi' (hUB.defEq_left hS' hL' hUB'),
        .sort (RuleSet.DefEq.refl _) ⟨hUA.levelWF, hUB.levelWF⟩, Level.max_le_max hv₁ hv₂⟩
    · have hle := Inf.principal_ident hE hS' hL' hX' hD' he
      rw [he] at hXn
      obtain ⟨A', a', b', hn', hK', hXid, -, -, -⟩ :=
        Alg.whnf_ident hW h₀ hK hB hI hAF hN W hΓ hKX hXn
      obtain ⟨D₁, -, hD₁, -⟩ := hK'
      cases hD₁ with
      | idF hA hC ha hb =>
        exact ⟨_, .ident hn', hle.le, Term.ident A' a' b', _, _, (toK hXid).symm,
          .idF hA hC ha hb, .sort (RuleSet.DefEq.refl _) trivial, le_rfl⟩
    · have hle := Inf.principal_recTy hE hS' hL' hX' hD' hR
      obtain ⟨w', fs, hn', hinf, hXR'⟩ :=
        Alg.whnf_recTy hW h₀ hK hB hI hAF hN W hΓ hKX hXn hR
      have hR' := Inf.mkRecTy_isRecTy hinf
      rw [W.det hn hn'] at hR
      cases hR.unique_level hR'.erase
      exact ⟨_, .recTy hn' hR, hle.le, mkRecTy w fs, _, _, (toK hXR').symm, hinf,
        .sort (RuleSet.DefEq.refl _) (Inf.recTy_wf hR' hinf : w.WF U), le_rfl⟩

include hWh in
/-- The principal-type facts of K₁ (`Alg.KPrincipal`) hold over an environment whose rules keep
terms without annotations, with the erasures of the terms that infer types strongly normalizing
and a strategy whose normal forms are weak-head normal forms: they are the corollaries
`Alg.principal_univ`, `Alg.principal_ne` and `Alg.principal_cls` of the main lemma on the
principal types of weak-head normal forms (`Inf.pform`). -/
theorem Alg.kprincipal : Alg.KPrincipal E' W U k1 where
  univ _ _ _ _ _ hΓ hX hD :=
    Alg.principal_univ hW h₀ hK hB hI hAF hN W hWh _ (hN hΓ hX).acc_desc.transGen hΓ rfl hX hD
  ne _ _ _ _ hΓ hX hn hne := Alg.principal_ne hW h₀ hK hB hI hAF hN W hWh hΓ hX hn hne
  cls _ _ _ _ _ hΓ hX hc hD := Alg.principal_cls hW h₀ hK hB hI hAF hN W hWh hΓ hX hc hD

include hWh in
/-- `Class-Var` along a subsumption of 𝒜₁: a type of K₁ whose erasure lies below the erasure of
a term that infers `Class` lies below `Entity`. By induction on the derivation of the
subsumption: its right side normalizes to a weak-head neutral whose type normalizes to `Class`
(`Alg.principal_cls`), which excludes the rules into a universe, a function type, a record
type, a join, and a refinement; a class below a class of type `Class` lies below `Entity` by
`A-Class-Ent`, a join and a singleton by their rules, and a type definitionally equal to the
right side by `A-Class-Var`, since the types that `AlgNe` reads are invariant under conversion
(`AlgNe.conv`). -/
theorem Alg.sub_classVar (hk : k1 = true) {Δ : Ctx}
    (hΔ : KWfCtx E' E'.rules U k1 Δ) {X D B : Term} {cls e : Name}
    (hce : E'.KGClassEnt E'.rules cls e) (hX : Inf E' E'.rules U k1 Δ X D)
    (hD : E'.rules.DefEq D (Term.const cls [])) (hBe : W.nf B (Term.const e []))
    {j : KJudgment} (h : Alg E' W U k1 j) :
    match j with
    | .sub Γₐ A₀ X₀ => Γₐ = Δ.map erase → X₀ = X.erase →
        ∀ A', KType E' E'.rules U k1 Δ A' → A₀ = A'.erase → Alg E' W U k1 (.sub Γₐ A₀ B)
    | _ => True := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have red : ∀ {t w : Term}, W.nf t w → E.rules.DefEq t w :=
    fun h ↦ RuleSet.DefEq.of_redStar (W.red h)
  obtain ⟨n, C, hn, hne, hC⟩ :=
    Alg.principal_cls hW h₀ hK hB hI hAF hN W hWh hΔ hX hce.kgCls hD
  have nosort : ∀ {v : Level}, C = Term.sort v → False := by
    rintro v rfl
    cases RuleSet.RedStar.sort_inv (W.red hC)
  have s1 : ((Term.sort (.succ .zero)).instL []).erase = Term.sort (.succ .zero) := rfl
  induction h with
  | subConv hd =>
    intro hΓe hXe A' hA' hAe
    subst hΓe hXe hAe
    obtain ⟨n', hn'⟩ := W.total (hN hΔ hA'.choose_spec.choose_spec.1)
    have hnn : E.rules.DefEq n' n := ((red hn').symm.trans hS hL hd).trans hS hL (red hn)
    have hf := (RuleSet.Rigid.join (W.rigid hn') (W.rigid hn) hnn).1
    obtain ⟨t, Ct, ht, -, hnet⟩ := Alg.principal_ne hW h₀ hK hB hI hAF hN W hWh hΔ hA' hn'
      (hne.isNeForm.of_formIdx hf.symm)
    have hCC := hnet.conv hS hL (Env.rules_whShape E) hWh
      (List.forall₂_same.mpr fun _ _ ↦ RuleSet.DefEq.refl _) hne (hWh hn') (hWh hn) hnn
    exact .subClassVar hk hce hn' hnet
      (Alg.whnf_const hW h₀ hK hB hI hAF hN W hWh hΔ
        (Inf.valid h₀.wf.closedTypes hK hS' hL' hΔ ht)
        (((RuleSet.DefEq.erase Ct).trans hS hL hCC).trans hS hL (red hC)) hce.choose_spec.1) hBe
  | subCum _ hB' =>
    intro _ hXe
    subst hXe
    cases W.det hB' hn
    cases hne
  | subPi _ _ hB' =>
    intro _ hXe
    subst hXe
    cases W.det hB' hn
    cases hne
  | subClassEnt _ _ hB' hc =>
    intro _ hXe
    subst hXe
    cases W.det hB' hn
    cases hne with
    | const hc' _ =>
      rw [hc.type?_entity] at hc'
      cases hc'
      exact (nosort s1).elim
    | cls _ hcls =>
      obtain ⟨k₁, -, h₂, -, -, rfl, h₅, -⟩ := hc
      obtain ⟨k₂, h₁', -, -, h₄', -⟩ := hcls
      rw [h₂] at h₁'
      cases h₁'
      exact (h₅ h₄').elim
  | @subClassSub Γₐ A₀ X₀ C₁ C₂ _ hA' hB' hanc =>
    intro _ hXe
    subst hXe
    cases W.det hB' hn
    cases hne with
    | const hc' _ =>
      rw [hanc.type?_right] at hc'
      cases hc'
      exact (nosort s1).elim
    | @cls _ cls₂ _ hcls =>
      intro A' _ _
      obtain ⟨k₃, hf₃, hfe, hk₃, hcls₃, he₃, -, hae⟩ := hce
      obtain ⟨as', he, -⟩ := RuleSet.RedStar.mkApp_const_inv (as := [])
        (fun n hn ↦ by rw [h₀.arity_kg hcls.choose_spec.2.1] at hn; cases hn) (W.red hC)
      obtain ⟨rfl, -, -⟩ := Term.mkApp_const_inj (args := []) he
      obtain ⟨k₂, hf₂, hf₂', -⟩ := hcls
      rw [hf₃] at hf₂'
      cases hf₂'
      obtain ⟨k₁, hf₁, hf₁', -, hC₁, -, -, haC, -⟩ := hanc
      rw [hf₂] at hf₁'
      cases hf₁'
      exact .subClassEnt hk hA' hBe
        ⟨k₃, hf₁, hfe, hk₃, hC₁, he₃, he₃ ▸ hk₃.entity_not_class, haC, hae⟩
  | subJoinI _ hB' hj =>
    intro _ hXe
    subst hXe
    cases W.det hB' hn
    exact (nosort (hne.app₂_const hj.type? rfl)).elim
  | subJoinL _ hA' hj _ _ _ ih₁ ih₂ =>
    intro hΓe hXe A' hA'K hAe
    subst hΓe hXe hAe
    obtain ⟨l', A₁, B₁, hn', hA₁, hB₁, -, -, hl'⟩ := Alg.whnf_join hW h₀ hK hB hI hAF hN W hWh
      hΔ hA'K ((RuleSet.DefEq.erase A').trans hS hL (red hA')) hj
    have he : Term.app (Term.app _ _) _ = Term.app (Term.app _ _) _ := W.det hA' hn'
    injection he with he₁ he₂
    injection he₁ with _ he₃
    exact .subJoinL hk hA' hj (.set hBe hce.kgData_entity hce.type?_entity)
      (ih₁ rfl rfl A₁ (Chk.ktype_of_sort hS' hL' hA₁ (RuleSet.DefEq.refl _) hl') he₃)
      (ih₂ rfl rfl B₁ (Chk.ktype_of_sort hS' hL' hB₁ (RuleSet.DefEq.refl _) hl') he₂)
  | subSing _ hA' hs _ _ ih =>
    intro hΓe hXe A' hA'K hAe
    subst hΓe hXe hAe
    obtain ⟨l', T', b', hn', hT', -, -, -, hl'⟩ := Alg.whnf_sing hW h₀ hK hB hI hAF hN W hWh
      hΔ hA'K ((RuleSet.DefEq.erase A').trans hS hL (red hA')) hs
    have he : Term.app (Term.app _ _) _ = Term.app (Term.app _ _) _ := W.det hA' hn'
    injection he with he₁ _
    injection he₁ with _ he₃
    exact .subSing hk hA' hs (.inl ⟨e, [], [], hBe, hce.kgConst_entity⟩)
      (ih rfl rfl T' (Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl') he₃)
  | subClassSet _ _ hB' =>
    intro _ hXe
    subst hXe
    cases W.det hB' hn
    cases hne
  | subClassVar _ hce' _ _ _ hB' =>
    intro _ hXe
    subst hXe
    cases W.det hB' hn
    cases hne with
    | const hc' _ =>
      rw [hce'.type?_entity] at hc'
      cases hc'
      exact (nosort s1).elim
    | cls _ hcls =>
      obtain ⟨k₁, -, h₂, hk₁, -, rfl, -⟩ := hce'
      obtain ⟨k₂, h₁', -, -, h₄', -⟩ := hcls
      rw [h₂] at h₁'
      cases h₁'
      exact (hk₁.entity_not_class h₄').elim
  | subRec _ _ hB' _ hnd' =>
    intro _ hXe
    subst hXe
    cases W.det hB' hn
    exact ((Term.IsRecTy.mkRecTy_iff.2 hnd').not_isNeForm hne.isNeForm).elim
  | subRef _ hr _ hB' _ hcs' =>
    intro _ hXe
    subst hXe
    cases hB' with
    | base => exact absurd rfl hcs'
    | step hB'' =>
      cases W.det hB'' hn
      exact (nosort (hne.app₂_const hr.type? rfl)).elim
  | _ => trivial

include hWh in
/-- `thm:checking-complete` with `prop:checking-kg`, for derivability: over an environment `E'`
annotating an environment `E` whose rules keep terms without annotations, with the erasures of
the terms that infer types strongly normalizing (`hyp:checking-normalization`) and a strategy
whose normal forms are weak-head normal forms, every judgment of Kᵢ over `E'`, the rules of
Chapter 5 included, is derivable in 𝒜ᵢ over the erased context, in the form of
`Alg.CompleteMotive`. `Rec-I` with an extra field and `Class-Var` use the principal-type facts
of K₁ (`Alg.kprincipal`). -/
theorem Alg.complete {j : KJudgment} (h : Bidir E' E'.rules U k1 j) :
    Alg.CompleteMotive E' W U k1 j := by
  have hP : Alg.KPrincipal E' W U k1 := Alg.kprincipal hW h₀ hK hB hI hAF hN W hWh
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have toK : ∀ {a b : Term}, E.rules.DefEq a b → E'.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mp h
  have toE : ∀ {a b : Term}, E'.rules.DefEq a b → E.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mpr h
  have tr : ∀ {a b c : Term}, E.rules.DefEq a b → E.rules.DefEq b c → E.rules.DefEq a c :=
    fun h h' ↦ h.trans hS hL h'
  have er : ∀ t : Term, E.rules.DefEq t t.erase := RuleSet.DefEq.erase
  have valid : ∀ {Γ : Ctx} {a A : Term}, KWfCtx E' E'.rules U k1 Γ →
      Inf E' E'.rules U k1 Γ a A → KType E' E'.rules U k1 Γ A :=
    fun hΓ h ↦ Inf.valid hE hK hS' hL' hΓ h
  have uniq : ∀ {Γ : Ctx} {a A A' : Term}, Inf E' E'.rules U k1 Γ a A →
      Inf E' E'.rules U k1 Γ a A' → E.rules.DefEq A A' :=
    fun h h' ↦ toE (Inf.unique hS' hL' h h')
  have wsort := @Alg.whnf_sort U k1 E' E hW h₀ hK hB hI hAF hN W
  have wpi := @Alg.whnf_pi U k1 E' E hW h₀ hK hB hI hAF hN W
  have wsigma := @Alg.whnf_sigma U k1 E' E hW h₀ hK hB hI hAF hN W
  have wident := @Alg.whnf_ident U k1 E' E hW h₀ hK hB hI hAF hN W
  have wspine := @Alg.whnf_spine U k1 E' E hW h₀ hK hB hI hAF hN W hWh
  have wconst := @Alg.whnf_const U k1 E' E hW h₀ hK hB hI hAF hN W hWh
  have wjoin := @Alg.whnf_join U k1 E' E hW h₀ hK hB hI hAF hN W hWh
  have wsing := @Alg.whnf_sing U k1 E' E hW h₀ hK hB hI hAF hN W hWh
  have wrec := @Alg.whnf_recTy U k1 E' E hW h₀ hK hB hI hAF hN W
  have wts : ∀ {Γ : Ctx} {a X C : Term} {ℓ : Level}, KWfCtx E' E'.rules U k1 Γ →
      Inf E' E'.rules U k1 Γ a X → Inf E' E'.rules U k1 Γ a C →
      E'.TypeSort E'.rules U k1 C ℓ →
      ∃ m, AlgSort E' W k1 X.erase m ∧ m ≈ ℓ ∧ E'.TypeSort E'.rules U k1 X m :=
    fun hΓ hX hC hCℓ ↦ Alg.whnf_typeSort hW h₀ hK hB hI hAF hN W hWh hΓ (valid hΓ hX)
      (hCℓ.defEq_left hS' hL' (Inf.unique hS' hL' hX hC))
  have graph : ∀ {Δ : Ctx} {Y B : Term}, KWfCtx E' E'.rules U k1 Δ →
      KType E' E'.rules U k1 Δ Y → E.rules.DefEq Y B → E'.IsGraphType E'.rules B →
      AlgGraph E' W Y.erase := by
    intro Δ Y B hΔ hY hYB hg
    rcases hg with ⟨hBc, hc⟩ | ⟨hBR, hR⟩
    · obtain ⟨-, ls', as', hnY, -⟩ :=
        wspine hΔ hY (tr hYB (toE hBc)) (h₀.arity_kg hc.choose_spec.1)
      exact .inl ⟨_, ls', as', hnY, hc⟩
    · obtain ⟨w', fs, hn, hinf, -⟩ := wrec hΔ hY (tr hYB (toE hBR)) hR
      exact .inr ⟨_, w', hn, (Inf.mkRecTy_isRecTy hinf).erase⟩
  have wrefs := @Alg.whnf_refs U k1 E' E hW h₀ hK hB hI hAF hN W hWh
  have jt : ∀ {Δ : Ctx} {Y B : Term}, KWfCtx E' E'.rules U k1 Δ →
      KType E' E'.rules U k1 Δ Y → E.rules.DefEq Y B → E'.IsJoinTarget E'.rules B →
      AlgJoinTarget E' W Y.erase := by
    intro Δ Y B hΔ hY hYB hg
    obtain ⟨hBD, hD⟩ := hg
    exact Alg.whnf_data hW h₀ hK hB hI hAF hN W hWh hD hΔ hY (tr hYB (toE hBD))
  induction h with
  | var hl => intro _; exact ⟨_, .var hl, .var (Ctx.Lookup.map_erase hl)⟩
  | sort hℓ => intro _; exact ⟨_, .sort hℓ, .sort hℓ⟩
  | const hc hlen hls => intro _; exact ⟨_, .const hc hlen hls, .const hc hlen hls⟩
  | piF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ
    obtain ⟨X₁, hX₁, hA₁⟩ := ihA hΓ
    obtain ⟨m₁, hn₁, -, hT₁⟩ := wts hΓ hX₁ hA hC₁
    have hΓ₁ := hΓ.cons ⟨X₁, m₁, hX₁, hT₁⟩
    obtain ⟨X₂, hX₂, hB₂⟩ := ihB hΓ₁
    obtain ⟨m₂, hn₂, -, hT₂⟩ := wts hΓ₁ hX₂ hB hC₂
    exact ⟨_, .piF hX₁ hT₁ hX₂ hT₂, .piF hA₁ hn₁ hB₂ hn₂⟩
  | infLam hA hC _ ihA ihb =>
    intro hΓ
    obtain ⟨XA, hXA, hAA⟩ := ihA hΓ
    obtain ⟨m, hn, -, -⟩ := wts hΓ hXA hA hC
    obtain ⟨Xb, hXb, hAb⟩ := ihb (hΓ.cons ⟨_, _, hA, hC⟩)
    exact ⟨_, .infLam hA hC hXb, .infLam hAA hn hAb⟩
  | @infApp Γ f a C A B ℓ hf hC _ ha ihf _ iha =>
    intro hΓ
    obtain ⟨Xf, hXf, hAf⟩ := ihf hΓ
    obtain ⟨A', B', hn, hK', hXf', hA', -⟩ := wpi hΓ (valid hΓ hXf) (tr (uniq hXf hf) (toE hC))
    obtain ⟨hKA', -⟩ := hK'.pi_inv
    obtain ⟨ℓ', hP'⟩ := hK'.pi_sort
    refine ⟨_, .infApp hXf (toK hXf') hP' (Chk.conv' hS' hL' ha (toK hA'.symm) hKA'), ?_⟩
    rw [erase_inst]
    exact .infApp hAf hn (iha hΓ A' hKA' hA')
  | sigmaF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ
    obtain ⟨X₁, hX₁, hA₁⟩ := ihA hΓ
    obtain ⟨m₁, hn₁, -, hT₁⟩ := wts hΓ hX₁ hA hC₁
    have hΓ₁ := hΓ.cons ⟨X₁, m₁, hX₁, hT₁⟩
    obtain ⟨X₂, hX₂, hB₂⟩ := ihB hΓ₁
    obtain ⟨m₂, hn₂, -, hT₂⟩ := wts hΓ₁ hX₂ hB hC₂
    exact ⟨_, .sigmaF hX₁ hT₁ hX₂ hT₂, .sigmaF hA₁ hn₁ hB₂ hn₂⟩
  | infFst hp hC _ ihp _ =>
    intro hΓ
    obtain ⟨Xp, hXp, hAp⟩ := ihp hΓ
    obtain ⟨A', B', hn, hK', hXp', -, -⟩ := wsigma hΓ (valid hΓ hXp) (tr (uniq hXp hp) (toE hC))
    obtain ⟨ℓ', hP'⟩ := hK'.sigma_sort
    exact ⟨_, .infFst hXp (toK hXp') hP', .infFst hAp hn⟩
  | infSnd hp hC _ ihp _ =>
    intro hΓ
    obtain ⟨Xp, hXp, hAp⟩ := ihp hΓ
    obtain ⟨A', B', hn, hK', hXp', -, -⟩ := wsigma hΓ (valid hΓ hXp) (tr (uniq hXp hp) (toE hC))
    obtain ⟨ℓ', hP'⟩ := hK'.sigma_sort
    refine ⟨_, .infSnd hXp (toK hXp') hP', ?_⟩
    rw [erase_inst]
    exact .infSnd hAp hn
  | idF hA hC ha hb ihA iha ihb =>
    intro hΓ
    obtain ⟨XA, hXA, hAA⟩ := ihA hΓ
    obtain ⟨m, hn, -, -⟩ := wts hΓ hXA hA hC
    have hKA : KType E' E'.rules U k1 _ _ := ⟨_, _, hA, hC⟩
    exact ⟨_, .idF hA hC ha hb, .idF hAA hn (iha hΓ _ hKA (RuleSet.DefEq.refl _))
      (ihb hΓ _ hKA (RuleSet.DefEq.refl _))⟩
  | @infJ Γ a C d b p T A v ℓ hC hT hP ha hd hb hp ihC _ iha ihd ihb ihp =>
    intro hΓ
    obtain ⟨XC, hXC, hAC⟩ := ihC hΓ
    obtain ⟨A₁, B₁, hn₁, hK₁, -, hA₁, hB₁⟩ :=
      wpi hΓ (valid hΓ hXC) (tr (uniq hXC hC) (toE hT))
    obtain ⟨hKA₁, hKB₁⟩ := hK₁.pi_inv
    have hΓ₁ := hΓ.cons hKA₁
    obtain ⟨A₂, B₂, hn₂, hK₂, -, hA₂, hB₂⟩ := wpi hΓ₁ hKB₁ hB₁
    obtain ⟨hKA₂, hKB₂⟩ := hK₂.pi_inv
    obtain ⟨A₃, a₃, y₃, hn₃, -, -, hA₃, ha₃, hy₃⟩ := wident hΓ₁ hKA₂ hA₂
    obtain ⟨m, hn₄, -, -, -⟩ := wsort (hΓ₁.cons hKA₂) hKB₂ hB₂
    have hlift : ∀ {t t' : Term}, E.rules.DefEq t t' → E.rules.DefEq t.lift t'.lift :=
      fun h ↦ RuleSet.DefEq.liftN h 1 0
    have hA₃e : E.rules.DefEq A₃.erase A₁.erase.lift :=
      tr (er A₃).symm (tr hA₃ (tr (hlift hA₁.symm) (hlift (er A₁))))
    have ha₃e : E.rules.DefEq a₃.erase a.erase.lift :=
      tr (er a₃).symm (tr ha₃ (hlift (er a)))
    have haA₁ := Chk.conv' hS' hL' ha (toK hA₁.symm) hKA₁
    have hbA₁ := Chk.conv' hS' hL' hb (toK hA₁.symm) hKA₁
    have hId : E.rules.DefEq (ident A₁ a b) (ident A a b) :=
      RuleSet.DefEq.ident hA₁ (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
    exact ⟨_, .infJ hC hT hP ha hd hb hp,
      .infJ hAC hn₁ hn₂ hn₃ hn₄ hA₃e (tr (er y₃).symm hy₃) (iha hΓ A₁ hKA₁ hA₁) ha₃e
        (ihd hΓ _ (Chk.ktype hd) (RuleSet.DefEq.refl _)) (ihb hΓ A₁ hKA₁ hA₁)
        (ihp hΓ _ (KType.ident hKA₁ haA₁ hbA₁) hId)⟩
  | infAnn hA hC ha ihA iha =>
    intro hΓ
    obtain ⟨XA, hXA, hAA⟩ := ihA hΓ
    obtain ⟨m, hn, -, -⟩ := wts hΓ hXA hA hC
    exact ⟨_, .infAnn hA hC ha,
      .infAnn hAA hn (iha hΓ _ ⟨_, _, hA, hC⟩ (RuleSet.DefEq.refl _))⟩
  | chkLam _ _ hCpi _ hA hC' hAA' _ _ _ ihA ihb =>
    intro hΓ X hX hXC
    obtain ⟨P, Q, hn, hKPQ, -, hPA', hQB⟩ := wpi hΓ hX (tr hXC (toE hCpi))
    obtain ⟨XA, hXA, hAA⟩ := ihA hΓ
    obtain ⟨m, hnm, -, -⟩ := wts hΓ hXA hA hC'
    have hKA : KType E' E'.rules U k1 _ _ := ⟨_, _, hA, hC'⟩
    have hKQ := hKPQ.pi_inv.2.ctxConv₀ hS' hL' (toK (tr hPA' (toE hAA').symm))
    exact .chkLam hn hAA hnm (tr (er _).symm (tr (toE hAA') (tr hPA'.symm (er P))))
      (ihb (hΓ.cons hKA) Q hKQ hQB)
  | @chkPair Γ a b C D A B ℓ₀ ℓ _ _ hCs _ ha _ _ _ iha ihb =>
    intro hΓ X hX hXC
    obtain ⟨P, Q, hn, hKPQ, -, hPA, hQB⟩ := wsigma hΓ hX (tr hXC (toE hCs))
    obtain ⟨D', -, hD', -⟩ := hKPQ
    obtain ⟨hKP, hKQ, -⟩ := Inf.sigma_inv hD'
    have haP := Chk.conv' hS' hL' ha (toK hPA.symm) hKP
    have hY : E.rules.DefEq (Q.inst (ann a P)) (B.inst (ann a A)) :=
      RuleSet.DefEq.inst hQB (RuleSet.DefEq.of_erase_eq (a := ann a P) (b := ann a A) rfl) 0
    have hb' := ihb hΓ _ (KType.subst₀ hE hKQ haP.inf_ann) hY
    rw [erase_inst] at hb'
    exact .chkPair hn (iha hΓ P hKP hPA) hb'
  | chkRefl _ _ hCi _ _ hxa hay _ _ iha =>
    intro hΓ X hX hXC
    obtain ⟨P, x', y', hn, hKP', -, hPA, hx', hy'⟩ := wident hΓ hX (tr hXC (toE hCi))
    obtain ⟨hKP, -, -, -⟩ := Inf.ident_inv (KType.ident_sort hKP')
    exact .chkRefl hn (iha hΓ P hKP hPA) (tr (er x').symm (tr hx' (tr (toE hxa) (er _))))
      (tr (er _).symm (tr (toE hay) (tr hy'.symm (er y'))))
  | chkSub _ _ ha _ _ iha ihs =>
    intro hΓ X hX hXB
    obtain ⟨Xa, hXa, hAa⟩ := iha hΓ
    exact .chkSub hAa (ihs _ _ hΓ hΓ (Alg.CtxRel.refl _) (Alg.CtxRel.refl _) _ _ (valid hΓ hXa)
      hX (uniq hXa ha) hXB)
  | subConv hAB =>
    intro _ _ _ _ _ _ X Y _ _ hXA hYB
    exact .subConv (tr (er X).symm (tr hXA (tr (toE hAB) (tr hYB.symm (er Y)))))
  | subCum hA hB hcum _ _ =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ _ _ X Y hX hY hXA hYB
    obtain ⟨m, hnm, -, hm, -⟩ := wsort hΔ₁ hX (tr hXA (toE hA))
    obtain ⟨n, hnn, -, hn, -⟩ := wsort hΔ₂ hY (tr hYB (toE hB))
    exact .subCum hnm hnn ((Level.CumLe.of_equiv hm).trans
      (hcum.trans (Level.CumLe.of_equiv (Setoid.symm hn))))
  | subPi hk hA hB _ _ h12 _ _ _ ihs =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ hr₁ hr₂ X Y hX hY hXA hYB
    obtain ⟨P₁, Q₁, hn₁, hK₁, -, hP₁, hQ₁⟩ := wpi hΔ₁ hX (tr hXA (toE hA))
    obtain ⟨P₂, Q₂, hn₂, hK₂, -, hP₂, hQ₂⟩ := wpi hΔ₂ hY (tr hYB (toE hB))
    exact .subPi hk hn₁ hn₂ (tr (er P₁).symm (tr hP₁ (tr (toE h12) (tr hP₂.symm (er P₂)))))
      (ihs _ _ (hΔ₁.cons hK₁.pi_inv.1) (hΔ₂.cons hK₂.pi_inv.1) (.cons (tr hP₁ (toE h12)) hr₁)
        (.cons hP₂ hr₂) _ _ hK₁.pi_inv.2 hK₂.pi_inv.2 hQ₁ hQ₂)
  | subClassEnt hk hA hB hc =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ _ _ X Y hX hY hXA hYB
    exact .subClassEnt hk (wconst hΔ₁ hX (tr hXA (toE hA)) hc.choose_spec.1)
      (wconst hΔ₂ hY (tr hYB (toE hB)) hc.choose_spec.2.1) hc
  | subClassSub hk hA hB hc =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ _ _ X Y hX hY hXA hYB
    exact .subClassSub hk (wconst hΔ₁ hX (tr hXA (toE hA)) hc.choose_spec.1)
      (wconst hΔ₂ hY (tr hYB (toE hB)) hc.choose_spec.2.1) hc
  | chkSing hk _ _ hCs hs _ _ _ _ _ iha =>
    intro hΓ X hX hXC
    obtain ⟨l', T', b', hn, hT', -, hT'T, hb'a, hl'⟩ := wsing hΓ hX (tr hXC (toE hCs)) hs
    exact .chkSing hk hn hs (iha hΓ T' (Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl')
      hT'T) (tr (er _).symm (tr hb'a.symm (er b')))
  | chkJoin hk _ _ hCj hj _ _ _ hT _ _ _ _ iha =>
    intro hΓ X hX hXC
    obtain ⟨l', A', B', hn, hA', hB', hA'T, hB'T, hl'⟩ := wjoin hΓ hX (tr hXC (toE hCj)) hj
    rcases hT with rfl | rfl
    · exact .chkJoin hk hn hj (.inl rfl)
        (iha hΓ A' (Chk.ktype_of_sort hS' hL' hA' (RuleSet.DefEq.refl _) hl') hA'T)
    · exact .chkJoin hk hn hj (.inr rfl)
        (iha hΓ B' (Chk.ktype_of_sort hS' hL' hB' (RuleSet.DefEq.refl _) hl') hB'T)
  | subJoinI hk hB hj _ _ _ hT _ _ _ ihs =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ hr₁ hr₂ X Y hX hY hXA hYB
    obtain ⟨l', A', B', hn, hA', hB', hA'T, hB'T, hl'⟩ := wjoin hΔ₂ hY (tr hYB (toE hB)) hj
    rcases hT with rfl | rfl
    · exact .subJoinI hk hn hj (.inl rfl) (ihs _ _ hΔ₁ hΔ₂ hr₁ hr₂ X A' hX
        (Chk.ktype_of_sort hS' hL' hA' (RuleSet.DefEq.refl _) hl') hXA hA'T)
    · exact .subJoinI hk hn hj (.inr rfl) (ihs _ _ hΔ₁ hΔ₂ hr₁ hr₂ X B' hX
        (Chk.ktype_of_sort hS' hL' hB' (RuleSet.DefEq.refl _) hl') hXA hB'T)
  | subJoinL hk hA hj _ _ _ hg _ _ _ _ ih₁ ih₂ =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ hr₁ hr₂ X Y hX hY hXA hYB
    obtain ⟨l', A', B', hn, hA', hB', hA'T, hB'T, hl'⟩ := wjoin hΔ₁ hX (tr hXA (toE hA)) hj
    exact .subJoinL hk hn hj (jt hΔ₂ hY hYB hg)
      (ih₁ _ _ hΔ₁ hΔ₂ hr₁ hr₂ A' Y (Chk.ktype_of_sort hS' hL' hA' (RuleSet.DefEq.refl _) hl')
        hY hA'T hYB)
      (ih₂ _ _ hΔ₁ hΔ₂ hr₁ hr₂ B' Y (Chk.ktype_of_sort hS' hL' hB' (RuleSet.DefEq.refl _) hl')
        hY hB'T hYB)
  | subSing hk hA hs _ _ _ hg _ _ _ ih =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ hr₁ hr₂ X Y hX hY hXA hYB
    obtain ⟨l', T', b', hn, hT', -, hT'T, -, hl'⟩ := wsing hΔ₁ hX (tr hXA (toE hA)) hs
    exact .subSing hk hn hs (graph hΔ₂ hY hYB hg)
      (ih _ _ hΔ₁ hΔ₂ hr₁ hr₂ T' Y (Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl')
        hY hT'T hYB)
  | recEmptyF hk hw => intro _; exact ⟨_, .recEmptyF hk hw, .recEmptyF hk hw⟩
  | recConsF hk hA hC₁ hu hR hRt hl ihA ihR =>
    intro hΓ
    obtain ⟨X₁, hX₁, hA₁⟩ := ihA hΓ
    obtain ⟨m, hn, hme, -⟩ := wts hΓ hX₁ hA hC₁
    obtain ⟨X₂, hX₂, hR₂⟩ := ihR (hΓ.cons ⟨_, _, hA, hC₁⟩)
    cases Inf.recTy_eq_sort hRt hX₂
    exact ⟨_, .recConsF hk hA hC₁ hu hR hRt hl,
      .recConsF hk hA₁ hn (le_trans (Level.Equiv.le hme) hu) hR₂ hRt hl⟩
  | @infProj Γ r C R A l w hk hr hCR _ hRt hf ihr _ =>
    intro hΓ
    obtain ⟨Xr, hXr, hAr⟩ := ihr hΓ
    have hXR := tr (uniq hXr hr) (toE hCR)
    obtain ⟨w', fs, hn, hinf, hXR'⟩ := wrec hΓ (valid hΓ hXr) hXR hRt
    have hR' := Inf.mkRecTy_isRecTy hinf
    have hl : l ∈ (mkRecTy w' fs).recLabels := by
      rw [(RuleSet.DefEq.isRecTy_inj hR' hRt (tr hXR'.symm hXR)).2,
        ← recFieldType?_isSome_iff r l R, hf]
      rfl
    obtain ⟨A', hf'⟩ := Option.isSome_iff_exists.1 ((recFieldType?_isSome_iff r l _).2 hl)
    refine ⟨A', .infProj hk hXr (toK hXR') hinf hR' hf', .infProj hk hAr hn hR'.erase ?_⟩
    rw [recFieldType?_erase r l hR', hf']
    rfl
  | chkRvalEmpty hk _ _ hCe _ _ =>
    intro hΓ X hX hXC
    obtain ⟨w', fs, hn, -, hXR⟩ := wrec hΓ hX (tr hXC (toE hCe)) (.empty _)
    have hj : E.rules.DefEq (mkRecTy w' fs) (mkRecTy _ []) := tr hXR.symm (tr hXC (toE hCe))
    have hfs : fs = [] := List.eq_nil_of_length_eq_zero (RuleSet.DefEq.mkRecTy_inj hj).2.1
    subst hfs
    exact .chkRvalEmpty hk hn
  | @chkRvalConsHit Γ l a r C D A R ℓ₀ w hk _ _ hCc hRc ha _ _ _ iha ihr =>
    intro hΓ X hX hXC
    have hRt : (recCons l A R).IsRecTy w := by
      obtain ⟨_, w₀, -, hTeq, -, -, -, -, hRt, hfresh⟩ := Inf.recCons_inv hRc
      cases hTeq
      exact .cons l A R hRt hfresh
    obtain ⟨w', fs, hn, hinf, hXR⟩ := wrec hΓ hX (tr hXC (toE hCc)) hRt
    have hj : E.rules.DefEq (mkRecTy w' fs) (recCons l A R) := tr hXR.symm (tr hXC (toE hCc))
    match fs, hj, hinf, hn with
    | [], hj, _, _ => exact absurd hj (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
    | (l', A') :: fs', hj, hinf, hn =>
      obtain ⟨rfl, hA', hR'⟩ := RuleSet.DefEq.recCons_inj hj
      obtain ⟨_, _, -, -, hA'K, -, -, hTail, -, -⟩ := Inf.recCons_inv hinf
      have haA' := Chk.conv' hS' hL' ha (toK hA'.symm) hA'K
      have hY : E.rules.DefEq ((mkRecTy w' fs').inst (ann a A')) (R.inst (ann a A)) :=
        RuleSet.DefEq.inst hR' (RuleSet.DefEq.of_erase_eq (a := ann a A') (b := ann a A) rfl) 0
      have hr' := ihr hΓ _
        (KType.subst₀ hE (KType.of_inf_sort h₀ hK (hΓ.cons hA'K) hTail) haA'.inf_ann) hY
      rw [erase_inst] at hr'
      exact .chkRvalConsHit hk hn (Inf.mkRecTy_isRecTy hinf).erase (iha hΓ A' hA'K hA') hr'
  | chkRvalConsExtra hk _ _ hCR _ hRt hl ha hTT₀ hT₀ hUT hu _ _ _ iha _ ihr =>
    intro hΓ X hX hXC
    obtain ⟨Xa, hXa, hAa⟩ := iha hΓ
    obtain ⟨DX, ℓX, hDX, hDXℓ⟩ := valid hΓ hXa
    obtain ⟨u', hu', -⟩ := hP.univ hk hΓ hDX hDXℓ
    obtain ⟨u₀, hu₀, hle₀, -⟩ := hP.univ hk hΓ hT₀ hUT
    have hle : u' ≤ _ := le_trans (Level.Equiv.le (AlgUniv.conv hS hL (Env.rules_whShape E) hWh
      hu' (List.forall₂_same.mpr fun _ _ ↦ RuleSet.DefEq.refl _) hu₀
      (tr (er Xa).symm (tr (toE ((Inf.unique hS' hL' hXa ha).trans hS' hL' hTT₀)) (er _)))))
      hle₀
    have hXR := tr hXC (toE hCR)
    obtain ⟨w', fs, hn, hinf, hXR'⟩ := wrec hΓ hX hXR hRt
    have hR' := Inf.mkRecTy_isRecTy hinf
    obtain ⟨hw, hlab⟩ := RuleSet.DefEq.isRecTy_inj hR' hRt (tr hXR'.symm hXR)
    refine .chkRvalConsExtra hk hn hR'.erase ?_ hAa hu'
      (le_trans hle (le_trans hu (Level.succ_le_succ (Level.Equiv.le (Setoid.symm hw)))))
      (ihr hΓ _ (KType.of_inf_sort h₀ hK hΓ hinf) (tr hXR'.symm hXR))
    rw [hR'.recLabels_erase, hlab]
    exact hl
  | chkClassMem hk _ _ hTc hc _ =>
    intro hΓ X hX hXT
    exact .chkClassMem hk (wconst hΓ hX (tr hXT (toE hTc)) hc.choose_spec.2.1) hc
  | subClassSet hk hA hB hc hcum _ =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ _ _ X Y hX hY hXA hYB
    obtain ⟨n, hnn, -, hn, -⟩ := wsort hΔ₂ hY (tr hYB (toE hB))
    exact .subClassSet hk (wconst hΔ₁ hX (tr hXA (toE hA)) hc.choose_spec.1) hnn hc
      (hcum.trans (Level.CumLe.of_equiv (Setoid.symm hn)))
  | @subClassVar Γ A B X D cls e hk hce _ hX hD hBc ihs _ =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ hr₁ hr₂ X₁ Y hX₁ hY hXA hYB
    obtain ⟨D', hX', hD'⟩ := Inf.ctxConv_rel hS' hL'
      ((Alg.CtxRel.defEq hS hL (Alg.CtxRel.refl Γ) hr₂).imp fun _ _ h ↦ toK h) [] hX
    have hXK : KType E' E'.rules U k1 Δ₂ X :=
      ⟨D', _, hX', .cls hk hce.kgCls (hD'.trans hS' hL' hD)⟩
    exact Alg.sub_classVar hW h₀ hK hB hI hAF hN W hWh hk hΔ₂ hce hX'
      (hD'.trans hS' hL' hD) (wconst hΔ₂ hY (tr hYB (toE hBc)) hce.choose_spec.2.1)
      (ihs Δ₁ Δ₂ hΔ₁ hΔ₂ hr₁ hr₂ X₁ X hX₁ hXK hXA (RuleSet.DefEq.refl _)) rfl rfl X₁
      (KType.ctxConv_rel hS' hL'
        ((Alg.CtxRel.defEq hS hL hr₁ hr₂).imp fun _ _ h ↦ toK h) hX₁) rfl
  | @subRec Γ A B w w' fs fs' hk hA hB hR hR' hww hsub hf _ _ ihf =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ hr₁ hr₂ X Y hX hY hXA hYB
    have hXΔ₂ : KType E' E'.rules U k1 Δ₂ X :=
      KType.ctxConv_rel hS' hL' ((Alg.CtxRel.defEq hS hL hr₁ hr₂).imp fun _ _ h ↦ toK h) hX
    have hXR := tr hXA (toE hA)
    have hYR := tr hYB (toE hB)
    obtain ⟨w₁, fs₁, hn₁, hinf₁, hX₁⟩ := wrec hΔ₂ hXΔ₂ hXR (Inf.mkRecTy_isRecTy hR)
    obtain ⟨w₂, fs₂, hn₂, hinf₂, hY₂⟩ := wrec hΔ₂ hY hYR (Inf.mkRecTy_isRecTy hR')
    obtain ⟨hw₁, hlen₁, hlab₁, hf₁⟩ := RuleSet.DefEq.mkRecTy_inj (tr hX₁.symm hXR)
    obtain ⟨hw₂, hlen₂, hlab₂, hf₂⟩ := RuleSet.DefEq.mkRecTy_inj (tr hY₂.symm hYR)
    have hΔ' := KWfCtx.append_recTel hΔ₂ hinf₁
    have hrel : Alg.CtxRel E.rules (recTel fs ++ Γ) (recTel fs₁ ++ Δ₂) :=
      List.rel_append (Alg.CtxRel.recTel hlen₁ hlab₁ hf₁) hr₂
    have hsub₁ : ∀ (j : Nat) (l : Name) (A' : Term), fs₂[j]? = some (l, A') →
        l ∈ fs₁.map Prod.fst := by
      intro j l A' hj
      obtain ⟨A'', hj'⟩ := Term.field_of_labels_eq hlab₂ hj
      exact hlab₁ ▸ hsub j l A'' hj'
    have hren : ∀ {j : Nat} {l : Name} {A' A'ₐ : Term}, fs₂[j]? = some (l, A') →
        fs'[j]? = some (l, A'ₐ) →
        E.rules.DefEq (A'.rename (embedRen (fs₁.map Prod.fst) (fs₂.map Prod.fst) j))
          (A'ₐ.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)) := by
      intro j l A' A'ₐ hj hj'
      have hjlt : j ≤ fs'.length := by
        have := (List.getElem?_eq_some_iff.1 hj').1
        omega
      rw [hlab₁, hlab₂]
      exact RuleSet.DefEq.rename_embedRen (Term.labels_lt_of_sub hsub hjlt)
        (hf₂ j l A' A'ₐ hj hj')
    have hlift : ∀ {i : Nat} {l : Name} {A₁ A₁ₐ : Term}, fs₁[i]? = some (l, A₁) →
        fs[i]? = some (l, A₁ₐ) →
        E.rules.DefEq (A₁.liftN (fs₁.length - i)) (A₁ₐ.liftN (fs.length - i)) := by
      intro i l A₁ A₁ₐ hi hi'
      rw [← hlen₁]
      exact RuleSet.DefEq.liftN (hf₁ i l A₁ A₁ₐ hi hi') _ 0
    have hfK : ∀ (j : Nat) (l : Name) (A' : Term) (i : Nat) (A₁ : Term),
        fs₂[j]? = some (l, A') → fs₁[i]? = some (l, A₁) →
        SubK E' E'.rules U k1 (recTel fs₁ ++ Δ₂) (A₁.liftN (fs₁.length - i))
          (A'.rename (embedRen (fs₁.map Prod.fst) (fs₂.map Prod.fst) j)) := by
      intro j l A' i A₁ hj hi
      obtain ⟨A'ₐ, hj'⟩ := Term.field_of_labels_eq hlab₂ hj
      obtain ⟨A₁ₐ, hi'⟩ := Term.field_of_labels_eq hlab₁ hi
      exact (SubK.ctxConv_rel hS' hL' (hrel.imp fun _ _ h ↦ toK h.symm) []
        (hf j l A'ₐ i A₁ₐ hj' hi')).defEq hS' hL' (toK (hlift hi hi').symm)
        (toK (hren hj hj').symm)
    rw [erase_mkRecTy] at hn₁ hn₂
    refine .subRec hk hn₁ hn₂ ?_ ?_
      (le_trans (Level.Equiv.le hw₁) (le_trans hww (Level.Equiv.le (Setoid.symm hw₂))))
      (fun j l A' hj ↦ ?_) fun j l A' i A₀ hj hi ↦ ?_
    · rw [Term.map_fst_eraseFields]
      exact Term.IsRecTy.mkRecTy_iff.1 (Inf.mkRecTy_isRecTy hinf₁)
    · rw [Term.map_fst_eraseFields]
      exact Term.IsRecTy.mkRecTy_iff.1 (Inf.mkRecTy_isRecTy hinf₂)
    · obtain ⟨A₀, hj₀, -⟩ := Term.getElem?_eraseFields hj
      rw [Term.map_fst_eraseFields]
      exact hsub₁ j l A₀ hj₀
    · obtain ⟨A₂, hj₂, rfl⟩ := Term.getElem?_eraseFields hj
      obtain ⟨A₁, hi₁, rfl⟩ := Term.getElem?_eraseFields hi
      obtain ⟨A'ₐ, hj'⟩ := Term.field_of_labels_eq hlab₂ hj₂
      obtain ⟨A₁ₐ, hi'⟩ := Term.field_of_labels_eq hlab₁ hi₁
      obtain ⟨Y', hY'K, hY'e⟩ := KType.recTel_narrow hE hS' hL' hinf₂ hj₂
        (fun m k B' _ hm ↦ hsub₁ m k B' hm)
        (fun m k B' i' B₀ _ hm hi'' ↦ hfK m k B' i' B₀ hm hi'')
      have hXj : KType E' E'.rules U k1 (recTel fs₁ ++ Δ₂) (A₁.liftN (fs₁.length - i)) :=
        valid hΔ' (Inf.recTel_var hi₁)
      have h := ihf j l A'ₐ i A₁ₐ hj' hi' _ _ hΔ' hΔ' hrel hrel _ Y' hXj hY'K (hlift hi₁ hi')
        (tr (RuleSet.DefEq.of_erase_eq hY'e) (hren hj₂ hj'))
      rw [hY'e, erase_rename, erase_liftN, List.map_append, ← Term.recTel_eraseFields] at h
      simpa only [Term.map_fst_eraseFields, List.length_map] using h
  | subRef hk hr _ _ hA hB hR hR' hcs hcs' hin hin' _ _ _ hanc _ _ ihs =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ hr₁ hr₂ X Y hX hY hXA hYB
    obtain ⟨R₁, hR₁, hR₁R, hrefs₁⟩ := wrefs hΔ₁ hr hR hin hX (tr hXA (toE hA))
    obtain ⟨R₂, hR₂, hR₂R, hrefs₂⟩ := wrefs hΔ₂ hr hR' hin' hY (tr hYB (toE hB))
    exact .subRef hk hr hrefs₁ hrefs₂ hcs hcs'
      (ihs Δ₁ Δ₂ hΔ₁ hΔ₂ hr₁ hr₂ R₁ R₂ hR₁ hR₂ hR₁R hR₂R) hanc

end Whnf

section SoundErase

variable {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
  (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
  (hAF : ∀ {t u : Term}, E.rules.R t u → AnnFree t → AnnFree u)
  (W : E.rules.WHStrategy) (hWh : ∀ {t w : Term}, W.nf t w → E.rules.Whnf w)
include hW h₀ hK hB hI hAF

/-- A universe premise that 𝒜ᵢ reads off the erasure of a type of Kᵢ is a universe premise of
Kᵢ at the same level. -/
theorem AlgSort.typeSort_erase {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {D : Term}
    {ℓ : Level} (hD : KType E' E'.rules U k1 Γ D) (h : AlgSort E' W k1 D.erase ℓ) :
    E'.TypeSort E'.rules U k1 D ℓ := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  rcases h with hn | ⟨hk, rfl, cls, hc, hn⟩
  · obtain ⟨X', hX'e, hX', hDX', hna⟩ := Run.nf_typed hW h₀ hK hB hI hAF W hΓ hD hn
    cases Term.eq_sort_of_erase hX'e hna
    obtain ⟨D', -, hD', -⟩ := hX'
    exact .sort ((Env.AnnotatedBy.defEq hW h₀).mp hDX') (Inf.sort_inv hD').1
  · exact .cls hk hc ((Env.AnnotatedBy.defEq hW h₀).mp
      ((RuleSet.DefEq.erase D).trans hS hL (RuleSet.DefEq.of_redStar (W.red hn))))

include hWh in
/-- Exact soundness of inference, by induction on the derivation of 𝒜ᵢ: over a context whose
erasure is the context of the judgment, the inferred type is the erasure of a type that Kᵢ
infers. Each weak-head normal form that a rule reads is the erasure of a typed reduct
(`Run.nf_typed`), and the premises that check are sound (`Alg.sound`). The normalization
hypothesis is not used. -/
theorem Alg.sound_erase_motive {j : KJudgment} (h : Alg E' W U k1 j) :
    match j with
    | .inf Γₐ a T => ∀ Γ : Ctx, Γₐ = Γ.map erase → KWfCtx E' E'.rules U k1 Γ →
        ∃ A, Inf E' E'.rules U k1 Γ a A ∧ A.erase = T
    | _ => True := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have toK : ∀ {a b : Term}, E.rules.DefEq a b → E'.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mp h
  have valid : ∀ {Γ : Ctx} {a A : Term}, KWfCtx E' E'.rules U k1 Γ →
      Inf E' E'.rules U k1 Γ a A → KType E' E'.rules U k1 Γ A :=
    fun hΓ h ↦ Inf.valid hE hK hS' hL' hΓ h
  have nfT := @Run.nf_typed U k1 E' E hW h₀ hK hB hI hAF W
  have srt := @AlgSort.typeSort_erase U k1 E' E hW h₀ hK hB hI hAF W
  have chk : ∀ {Γ : Ctx} {a X : Term}, KWfCtx E' E'.rules U k1 Γ →
      Alg E' W U k1 (.chk (Γ.map erase) a X.erase) → KType E' E'.rules U k1 Γ X →
      Chk E' E'.rules U k1 Γ a X :=
    fun hΓ h hX ↦ Alg.sound hW h₀ hK hB hI hWh h _ rfl hΓ _ hX
      (RuleSet.DefEq.erase _)
  have whole : ∀ {Γ : Ctx} {a T : Term}, KWfCtx E' E'.rules U k1 Γ →
      Alg E' W U k1 (.inf (Γ.map erase) a T) → ∃ A, Inf E' E'.rules U k1 Γ a A :=
    fun hΓ h ↦ (Alg.sound hW h₀ hK hB hI hWh h _ rfl hΓ).imp fun _ h ↦ h.1
  induction h with
  | var hl =>
    intro Γ hΓe _
    subst hΓe
    obtain ⟨A, hA, rfl⟩ := Ctx.Lookup.of_map_erase hl
    exact ⟨A, .var hA, rfl⟩
  | sort hℓ => intro Γ _ _; exact ⟨_, .sort hℓ, rfl⟩
  | const hc hlen hls => intro Γ _ _; exact ⟨_, .const hc hlen hls, rfl⟩
  | @piF Γₐ A B C₁ C₂ ℓ₁ ℓ₂ _ hC₁ _ hC₂ ihA ihB =>
    intro Γ hΓe hΓ
    obtain ⟨D₁, hD₁, rfl⟩ := ihA Γ hΓe hΓ
    have hT₁ := srt hΓ (valid hΓ hD₁) hC₁
    have hΓ₁ := hΓ.cons ⟨D₁, ℓ₁, hD₁, hT₁⟩
    obtain ⟨D₂, hD₂, rfl⟩ := ihB (A :: Γ) (by simp [hΓe]) hΓ₁
    exact ⟨_, .piF hD₁ hT₁ hD₂ (srt hΓ₁ (valid hΓ₁ hD₂) hC₂), rfl⟩
  | @sigmaF Γₐ A B C₁ C₂ ℓ₁ ℓ₂ _ hC₁ _ hC₂ ihA ihB =>
    intro Γ hΓe hΓ
    obtain ⟨D₁, hD₁, rfl⟩ := ihA Γ hΓe hΓ
    have hT₁ := srt hΓ (valid hΓ hD₁) hC₁
    have hΓ₁ := hΓ.cons ⟨D₁, ℓ₁, hD₁, hT₁⟩
    obtain ⟨D₂, hD₂, rfl⟩ := ihB (A :: Γ) (by simp [hΓe]) hΓ₁
    exact ⟨_, .sigmaF hD₁ hT₁ hD₂ (srt hΓ₁ (valid hΓ₁ hD₂) hC₂), rfl⟩
  | @infLam Γₐ A b B C ℓ _ hC _ ihA ihb =>
    intro Γ hΓe hΓ
    obtain ⟨D, hD, rfl⟩ := ihA Γ hΓe hΓ
    have hT := srt hΓ (valid hΓ hD) hC
    obtain ⟨Bk, hBk, rfl⟩ := ihb (A :: Γ) (by simp [hΓe]) (hΓ.cons ⟨D, ℓ, hD, hT⟩)
    exact ⟨_, .infLam hD hT hBk, rfl⟩
  | @infApp Γₐ f a C A B _ hC ha ihf _ =>
    intro Γ hΓe hΓ
    subst hΓe
    obtain ⟨Ck, hCk, rfl⟩ := ihf Γ rfl hΓ
    obtain ⟨X', hX'e, hX', hCX', hna⟩ := nfT hΓ (valid hΓ hCk) hC
    obtain ⟨P, Q, rfl, rfl, rfl⟩ := Term.eq_pi_of_erase hX'e hna
    obtain ⟨ℓ, hPℓ⟩ := hX'.pi_sort
    refine ⟨_, .infApp hCk (toK hCX') hPℓ (chk hΓ ha hX'.pi_inv.1), ?_⟩
    rw [erase_inst]
    rfl
  | infFst _ hC ihp =>
    intro Γ hΓe hΓ
    obtain ⟨Ck, hCk, rfl⟩ := ihp Γ hΓe hΓ
    obtain ⟨X', hX'e, hX', hCX', hna⟩ := nfT hΓ (valid hΓ hCk) hC
    obtain ⟨P, Q, rfl, rfl, rfl⟩ := Term.eq_sigma_of_erase hX'e hna
    obtain ⟨ℓ, hPℓ⟩ := hX'.sigma_sort
    exact ⟨_, .infFst hCk (toK hCX') hPℓ, rfl⟩
  | infSnd _ hC ihp =>
    intro Γ hΓe hΓ
    obtain ⟨Ck, hCk, rfl⟩ := ihp Γ hΓe hΓ
    obtain ⟨X', hX'e, hX', hCX', hna⟩ := nfT hΓ (valid hΓ hCk) hC
    obtain ⟨P, Q, rfl, rfl, rfl⟩ := Term.eq_sigma_of_erase hX'e hna
    obtain ⟨ℓ, hPℓ⟩ := hX'.sigma_sort
    refine ⟨_, .infSnd hCk (toK hCX') hPℓ, ?_⟩
    rw [erase_inst]
    rfl
  | idF hA hC ha hb _ _ _ =>
    intro Γ hΓe hΓ
    subst hΓe
    obtain ⟨A₀, hA₀⟩ := whole hΓ (.idF hA hC ha hb)
    cases hA₀ with
    | idF h₁ h₂ h₃ h₄ => exact ⟨_, .idF h₁ h₂ h₃ h₄, rfl⟩
  | infJ hC hT hT₁ hT₂ hT₃ hA' hy' ha ha' hd hb hp _ _ _ _ _ =>
    intro Γ hΓe hΓ
    subst hΓe
    obtain ⟨A₀, hA₀⟩ := whole hΓ (.infJ hC hT hT₁ hT₂ hT₃ hA' hy' ha ha' hd hb hp)
    cases hA₀ with
    | infJ h₁ h₂ h₃ h₄ h₅ h₆ h₇ => exact ⟨_, .infJ h₁ h₂ h₃ h₄ h₅ h₆ h₇, rfl⟩
  | infAnn hA hC ha _ _ =>
    intro Γ hΓe hΓ
    subst hΓe
    obtain ⟨A₀, hA₀⟩ := whole hΓ (.infAnn hA hC ha)
    obtain ⟨rfl, -, -⟩ := Inf.ann_inv hA₀
    exact ⟨_, hA₀, rfl⟩
  | recEmptyF hk hw => intro Γ _ _; exact ⟨_, .recEmptyF hk hw, rfl⟩
  | recConsF hk hA hC₁ hu hR hRt hl _ _ =>
    intro Γ hΓe hΓ
    subst hΓe
    obtain ⟨A₀, hA₀⟩ := whole hΓ (.recConsF hk hA hC₁ hu hR hRt hl)
    obtain ⟨_, w', -, rfl, -, -, -, -, hRt', -⟩ := Inf.recCons_inv hA₀
    cases hRt.unique_level hRt'
    exact ⟨_, hA₀, rfl⟩
  | @infProj Γₐ r C R A l w hk _ hC hRt hf ihr =>
    intro Γ hΓe hΓ
    obtain ⟨Ck, hCk, rfl⟩ := ihr Γ hΓe hΓ
    obtain ⟨X', hX'e, hX', hCX', hna⟩ := nfT hΓ (valid hΓ hCk) hC
    obtain ⟨fs, rfl, -⟩ := hRt.exists_mkRecTy
    obtain ⟨fs₀, rfl, rfl, hinf⟩ := KType.mkRecTy_of_erase hX' hna hX'e
    have hR' := Inf.mkRecTy_isRecTy hinf
    rw [← erase_mkRecTy, recFieldType?_erase r l hR'] at hf
    obtain ⟨A', hf', rfl⟩ := Option.map_eq_some_iff.1 hf
    exact ⟨A', .infProj hk hCk (toK hCX') hinf hR' hf', rfl⟩
  | _ => trivial

include hWh in
/-- `thm:checking-sound` (1) in the exact form: the type that 𝒜ᵢ infers is the erasure of a
type that Kᵢ infers. -/
theorem Alg.sound_erase {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {a T : Term}
    (h : Alg E' W U k1 (.inf (Γ.map erase) a T)) :
    ∃ A, Inf E' E'.rules U k1 Γ a A ∧ A.erase = T :=
  Alg.sound_erase_motive hW h₀ hK hB hI hAF W hWh h Γ rfl hΓ

include hWh in
/-- The types that Kᵢ and 𝒜ᵢ infer for a term are joinable. -/
theorem Alg.inf_defEq {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {a A T : Term}
    (hA : Inf E' E'.rules U k1 Γ a A) (h : Alg E' W U k1 (.inf (Γ.map erase) a T)) :
    E'.rules.DefEq A T := by
  obtain ⟨X, hX, rfl⟩ := Alg.sound_erase hW h₀ hK hB hI hAF W hWh hΓ h
  exact (Inf.unique (Env.rules_stable E') (Env.rules_levelCompat E') hA hX).trans
    (Env.rules_stable E') (Env.rules_levelCompat E') (RuleSet.DefEq.erase X)

end SoundErase

section Characterization

variable {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
  (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
  (hAF : ∀ {t u : Term}, E.rules.R t u → AnnFree t → AnnFree u)
  (hN : ∀ {Γ : Ctx} {t T : Term}, KWfCtx E' E'.rules U k1 Γ → Inf E' E'.rules U k1 Γ t T →
    E.rules.SN t.erase)
  (W : E.rules.WHStrategy) (hWh : ∀ {t w : Term}, W.nf t w → E.rules.Whnf w)
include hW h₀ hK hB hI hAF hN hWh

/-- A term infers a type in Kᵢ if and only if it infers one in 𝒜ᵢ over the erased context. -/
theorem Alg.inf_iff {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {a : Term} :
    (∃ A, Inf E' E'.rules U k1 Γ a A) ↔ ∃ T, Alg E' W U k1 (.inf (Γ.map erase) a T) :=
  ⟨fun ⟨_, hA⟩ ↦ (Alg.complete hW h₀ hK hB hI hAF hN W hWh hA hΓ).elim fun _ h ↦ ⟨_, h.2⟩,
    fun ⟨_, h⟩ ↦ (Alg.sound_erase hW h₀ hK hB hI hAF W hWh hΓ h).imp fun _ h ↦ h.1⟩

/-- Checking in Kᵢ and in 𝒜ᵢ agree at the erasure of a type. -/
theorem Alg.chk_iff {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {a A : Term}
    (hA : KType E' E'.rules U k1 Γ A) :
    Chk E' E'.rules U k1 Γ a A ↔ Alg E' W U k1 (.chk (Γ.map erase) a A.erase) :=
  ⟨fun h ↦ Alg.complete hW h₀ hK hB hI hAF hN W hWh h hΓ A hA (RuleSet.DefEq.refl _),
    fun h ↦ Alg.sound hW h₀ hK hB hI hWh h Γ rfl hΓ A hA
      (RuleSet.DefEq.erase A)⟩

/-- Subsumption in Kᵢ and in 𝒜ᵢ agree at the erasures of types, over the erasure of their
context: `A-Class-Var` reads the context. -/
theorem Alg.sub_iff {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {A B : Term}
    (hA : KType E' E'.rules U k1 Γ A) (hB' : KType E' E'.rules U k1 Γ B) :
    SubK E' E'.rules U k1 Γ A B ↔ Alg E' W U k1 (.sub (Γ.map erase) A.erase B.erase) :=
  ⟨fun h ↦ Alg.complete hW h₀ hK hB hI hAF hN W hWh h Γ Γ hΓ hΓ (Alg.CtxRel.refl Γ)
      (Alg.CtxRel.refl Γ) A B hA hB' (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _),
    fun h ↦ Alg.sound hW h₀ hK hB hI hWh h Γ (Alg.CtxRel.of_erase Γ) hΓ A B
      hA hB'
      (RuleSet.DefEq.erase A) (RuleSet.DefEq.erase B)⟩

end Characterization

end Eigenius
