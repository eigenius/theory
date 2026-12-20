module

public import EigeniusTheory.Checking.Algorithmic

/-!
# Completeness of the algorithmic systems

Chapter 6, Sections 6.6 and 6.7 (`thm:checking-complete`, `thm:checking-sound` (1),
`prop:checking-kg`).

Completeness is stated for derivability in 𝒜₀ and 𝒜₁ (`Alg.complete`): over the erased context,
a term that infers a type in Kᵢ infers the erasure of a type that it infers in Kᵢ, a term that
checks against a type checks against the erasure of every type of Kᵢ definitionally equal to
it, and a subsumption of Kᵢ holds between the erasures of every two types, in any contexts,
definitionally equal to its sides. `thm:checking-complete` assumes that the run terminates; here
the weak-head normal forms that the premises name exist since the erasures of the terms that
infer types are strongly normalizing, the consequence of `hyp:checking-normalization` stated
after it. The rules over which the strategy reduces keep terms without annotations, as the rules
of the erased environment of Section 6.1 do, so the weak-head normal form of the erasure of a
type is the erasure of a typed reduct with the same outermost former (`Alg.whnf_typed`). The
normal forms of the strategy are weak-head normal forms (`Whnf`), as those of the strategy of
`def:checking-wh` are, so that the normal form of a type definitionally equal to a class constant,
a join, a singleton, or a graph type is a spine of the same constant, whose components are the
erasures of typed components (`Alg.whnf_const`, `Alg.whnf_join`, `Alg.whnf_sing`,
`Alg.whnf_spine`), and the rules of Chapter 5 are complete (`prop:checking-kg`).

Inference in 𝒜ᵢ is deterministic (`Alg.inf_det`), so the type that 𝒜ᵢ infers is the erasure of
a type that Kᵢ infers (`Alg.sound_erase`, `thm:checking-sound` (1) with `|A| = T`), and inference,
checking at the erasure of a type, and subsumption between the erasures of types agree in Kᵢ and
𝒜ᵢ (`Alg.inf_iff`, `Alg.chk_iff`, `Alg.sub_iff`).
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

end RuleSet

/-- The statement of completeness by judgment shape: in a well-formed context, a term that
infers a type infers, in 𝒜ᵢ over the erased context, the erasure of a type it infers in Kᵢ;
checking holds at the erasure of every type definitionally equal to the expected type; and
subsumption holds between the erasures of types, in any contexts, definitionally equal to its two
sides. -/
def Alg.CompleteMotive (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) :
    KJudgment → Prop
  | .inf Γ a _ => KWfCtx E' E'.rules U k1 Γ →
      ∃ X, Inf E' E'.rules U k1 Γ a X ∧ Alg E' W U k1 (.inf (Γ.map erase) a X.erase)
  | .chk Γ a A => KWfCtx E' E'.rules U k1 Γ → ∀ X, KType E' E'.rules U k1 Γ X → S.DefEq X A →
      Alg E' W U k1 (.chk (Γ.map erase) a X.erase)
  | .sub _ A B => ∀ Δ₁ Δ₂ : Ctx, KWfCtx E' E'.rules U k1 Δ₁ → KWfCtx E' E'.rules U k1 Δ₂ →
      ∀ X Y, KType E' E'.rules U k1 Δ₁ X → KType E' E'.rules U k1 Δ₂ Y → S.DefEq X A →
      S.DefEq Y B → ∀ Γₐ : Ctx, Alg E' W U k1 (.sub Γₐ X.erase Y.erase)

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
      cases W.det hC₁ hC₁'; cases W.det hC₂ hC₂'; rfl
  | sigmaF _ hC₁ _ hC₂ ihA ihB =>
    intro _ h'
    cases h' with
    | sigmaF hA' hC₁' hB' hC₂' =>
      cases ihA hA'; cases ihB hB'
      cases W.det hC₁ hC₁'; cases W.det hC₂ hC₂'; rfl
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
  | _ => trivial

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
  obtain ⟨D, -, hD, -, -⟩ := hX'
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
        obtain ⟨D, -, hD, -, -⟩ := hX'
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
        obtain ⟨D, -, hD, -, -⟩ := hX'
        obtain ⟨T', b', rfl, rfl, hT', hb', hl'⟩ :=
          Inf.sing_inv h₀.wf.closedTypes (Env.rules_stable E') (Env.rules_levelCompat E') hD hna
            hXe hs
        exact ⟨l', T', b', hn, hT', hb', (RuleSet.DefEq.erase T').trans hS hL h₁,
          (RuleSet.DefEq.erase b').trans hS hL h₃, hl'⟩

include hWh in
/-- `thm:checking-complete` with `prop:checking-kg`, for derivability: over an environment `E'`
annotating an environment `E` whose rules keep terms without annotations, with the erasures of
the terms that infer types strongly normalizing (`hyp:checking-normalization`) and a strategy
whose normal forms are weak-head normal forms, every judgment of Kᵢ over `E'`, the rules of
Chapter 5 included, is derivable in 𝒜ᵢ over the erased context, in the form of
`Alg.CompleteMotive`. -/
theorem Alg.complete {j : KJudgment}
    (h : Bidir E' E'.rules U k1 j) : Alg.CompleteMotive E' W U k1 j := by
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
  induction h with
  | var hl => intro _; exact ⟨_, .var hl, .var (Ctx.Lookup.map_erase hl)⟩
  | sort hℓ => intro _; exact ⟨_, .sort hℓ, .sort hℓ⟩
  | const hc hlen hls => intro _; exact ⟨_, .const hc hlen hls, .const hc hlen hls⟩
  | piF hA hC₁ _ hB hC₂ _ ihA ihB =>
    intro hΓ
    obtain ⟨X₁, hX₁, hA₁⟩ := ihA hΓ
    obtain ⟨m₁, hn₁, hm₁, -, hX₁m⟩ := wsort hΓ (valid hΓ hX₁) (tr (uniq hX₁ hA) (toE hC₁))
    have hΓ₁ := hΓ.cons ⟨X₁, m₁, hX₁, toK hX₁m, hm₁⟩
    obtain ⟨X₂, hX₂, hB₂⟩ := ihB hΓ₁
    obtain ⟨m₂, hn₂, hm₂, -, hX₂m⟩ := wsort hΓ₁ (valid hΓ₁ hX₂) (tr (uniq hX₂ hB) (toE hC₂))
    exact ⟨_, .piF hX₁ (toK hX₁m) hm₁ hX₂ (toK hX₂m) hm₂, .piF hA₁ hn₁ hB₂ hn₂⟩
  | infLam hA hC hℓ _ ihA ihb =>
    intro hΓ
    obtain ⟨XA, hXA, hAA⟩ := ihA hΓ
    obtain ⟨m, hn, -, -, -⟩ := wsort hΓ (valid hΓ hXA) (tr (uniq hXA hA) (toE hC))
    obtain ⟨Xb, hXb, hAb⟩ := ihb (hΓ.cons ⟨_, _, hA, hC, hℓ⟩)
    exact ⟨_, .infLam hA hC hℓ hXb, .infLam hAA hn hAb⟩
  | @infApp Γ f a C A B ℓ hf hC _ ha ihf _ iha =>
    intro hΓ
    obtain ⟨Xf, hXf, hAf⟩ := ihf hΓ
    obtain ⟨A', B', hn, hK', hXf', hA', -⟩ := wpi hΓ (valid hΓ hXf) (tr (uniq hXf hf) (toE hC))
    obtain ⟨hKA', -⟩ := hK'.pi_inv
    obtain ⟨ℓ', hP'⟩ := hK'.pi_sort
    refine ⟨_, .infApp hXf (toK hXf') hP' (Chk.conv' hS' hL' ha (toK hA'.symm) hKA'), ?_⟩
    rw [erase_inst]
    exact .infApp hAf hn (iha hΓ A' hKA' hA')
  | sigmaF hA hC₁ _ hB hC₂ _ ihA ihB =>
    intro hΓ
    obtain ⟨X₁, hX₁, hA₁⟩ := ihA hΓ
    obtain ⟨m₁, hn₁, hm₁, -, hX₁m⟩ := wsort hΓ (valid hΓ hX₁) (tr (uniq hX₁ hA) (toE hC₁))
    have hΓ₁ := hΓ.cons ⟨X₁, m₁, hX₁, toK hX₁m, hm₁⟩
    obtain ⟨X₂, hX₂, hB₂⟩ := ihB hΓ₁
    obtain ⟨m₂, hn₂, hm₂, -, hX₂m⟩ := wsort hΓ₁ (valid hΓ₁ hX₂) (tr (uniq hX₂ hB) (toE hC₂))
    exact ⟨_, .sigmaF hX₁ (toK hX₁m) hm₁ hX₂ (toK hX₂m) hm₂, .sigmaF hA₁ hn₁ hB₂ hn₂⟩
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
  | idF hA hC hℓ ha hb ihA iha ihb =>
    intro hΓ
    obtain ⟨XA, hXA, hAA⟩ := ihA hΓ
    obtain ⟨m, hn, -, -, -⟩ := wsort hΓ (valid hΓ hXA) (tr (uniq hXA hA) (toE hC))
    have hKA : KType E' E'.rules U k1 _ _ := ⟨_, _, hA, hC, hℓ⟩
    exact ⟨_, .idF hA hC hℓ ha hb, .idF hAA hn (iha hΓ _ hKA (RuleSet.DefEq.refl _))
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
  | infAnn hA hC hℓ ha ihA iha =>
    intro hΓ
    obtain ⟨XA, hXA, hAA⟩ := ihA hΓ
    obtain ⟨m, hn, -, -, -⟩ := wsort hΓ (valid hΓ hXA) (tr (uniq hXA hA) (toE hC))
    exact ⟨_, .infAnn hA hC hℓ ha,
      .infAnn hAA hn (iha hΓ _ ⟨_, _, hA, hC, hℓ⟩ (RuleSet.DefEq.refl _))⟩
  | chkLam _ _ _ hCpi _ hA hC' hℓ' hAA' _ _ _ ihA ihb =>
    intro hΓ X hX hXC
    obtain ⟨P, Q, hn, hKPQ, -, hPA', hQB⟩ := wpi hΓ hX (tr hXC (toE hCpi))
    obtain ⟨XA, hXA, hAA⟩ := ihA hΓ
    obtain ⟨m, hnm, -, -, -⟩ := wsort hΓ (valid hΓ hXA) (tr (uniq hXA hA) (toE hC'))
    have hKA : KType E' E'.rules U k1 _ _ := ⟨_, _, hA, hC', hℓ'⟩
    have hKQ := hKPQ.pi_inv.2.ctxConv₀ hS' hL' (toK (tr hPA' (toE hAA').symm))
    exact .chkLam hn hAA hnm (tr (er _).symm (tr (toE hAA') (tr hPA'.symm (er P))))
      (ihb (hΓ.cons hKA) Q hKQ hQB)
  | @chkPair Γ a b C D A B ℓ₀ ℓ _ _ _ hCs _ ha _ _ _ iha ihb =>
    intro hΓ X hX hXC
    obtain ⟨P, Q, hn, hKPQ, -, hPA, hQB⟩ := wsigma hΓ hX (tr hXC (toE hCs))
    obtain ⟨D', -, hD', -, -⟩ := hKPQ
    obtain ⟨hKP, hKQ, -⟩ := Inf.sigma_inv hD'
    have haP := Chk.conv' hS' hL' ha (toK hPA.symm) hKP
    have hY : E.rules.DefEq (Q.inst (ann a P)) (B.inst (ann a A)) :=
      RuleSet.DefEq.inst hQB (RuleSet.DefEq.of_erase_eq (a := ann a P) (b := ann a A) rfl) 0
    have hb' := ihb hΓ _ (KType.subst₀ hE hKQ haP.inf_ann) hY
    rw [erase_inst] at hb'
    exact .chkPair hn (iha hΓ P hKP hPA) hb'
  | chkRefl _ _ _ hCi _ _ hxa hay _ _ iha =>
    intro hΓ X hX hXC
    obtain ⟨P, x', y', hn, hKP', -, hPA, hx', hy'⟩ := wident hΓ hX (tr hXC (toE hCi))
    obtain ⟨hKP, -, -, -⟩ := Inf.ident_inv (KType.ident_sort hKP')
    exact .chkRefl hn (iha hΓ P hKP hPA) (tr (er x').symm (tr hx' (tr (toE hxa) (er _))))
      (tr (er _).symm (tr (toE hay) (tr hy'.symm (er y'))))
  | chkSub _ _ _ ha _ _ iha ihs =>
    intro hΓ X hX hXB
    obtain ⟨Xa, hXa, hAa⟩ := iha hΓ
    exact .chkSub hAa (ihs _ _ hΓ hΓ _ _ (valid hΓ hXa) hX (uniq hXa ha) hXB _)
  | subConv hAB =>
    intro _ _ _ _ X Y _ _ hXA hYB _
    exact .subConv (tr (er X).symm (tr hXA (tr (toE hAB) (tr hYB.symm (er Y)))))
  | subCum hA hB hcum _ _ =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ X Y hX hY hXA hYB _
    obtain ⟨m, hnm, -, hm, -⟩ := wsort hΔ₁ hX (tr hXA (toE hA))
    obtain ⟨n, hnn, -, hn, -⟩ := wsort hΔ₂ hY (tr hYB (toE hB))
    exact .subCum hnm hnn ((Level.CumLe.of_equiv hm).trans
      (hcum.trans (Level.CumLe.of_equiv (Setoid.symm hn))))
  | subPi hk hA hB _ _ h12 _ _ _ ihs =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ X Y hX hY hXA hYB Γₐ
    obtain ⟨P₁, Q₁, hn₁, hK₁, -, hP₁, hQ₁⟩ := wpi hΔ₁ hX (tr hXA (toE hA))
    obtain ⟨P₂, Q₂, hn₂, hK₂, -, hP₂, hQ₂⟩ := wpi hΔ₂ hY (tr hYB (toE hB))
    exact .subPi hk hn₁ hn₂ (tr (er P₁).symm (tr hP₁ (tr (toE h12) (tr hP₂.symm (er P₂)))))
      (ihs _ _ (hΔ₁.cons hK₁.pi_inv.1) (hΔ₂.cons hK₂.pi_inv.1) _ _ hK₁.pi_inv.2 hK₂.pi_inv.2
        hQ₁ hQ₂ _)
  | subClassEnt hk hA hB hc =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ X Y hX hY hXA hYB _
    exact .subClassEnt hk (wconst hΔ₁ hX (tr hXA (toE hA)) hc.choose_spec.1)
      (wconst hΔ₂ hY (tr hYB (toE hB)) hc.choose_spec.2.1) hc
  | subClassSub hk hA hB hc =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ X Y hX hY hXA hYB _
    exact .subClassSub hk (wconst hΔ₁ hX (tr hXA (toE hA)) hc.choose_spec.1)
      (wconst hΔ₂ hY (tr hYB (toE hB)) hc.choose_spec.2.1) hc
  | chkSing hk _ _ _ hCs hs _ _ _ _ _ iha =>
    intro hΓ X hX hXC
    obtain ⟨l', T', b', hn, hT', -, hT'T, hb'a, hl'⟩ := wsing hΓ hX (tr hXC (toE hCs)) hs
    exact .chkSing hk hn hs (iha hΓ T' (Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl')
      hT'T) (tr (er _).symm (tr hb'a.symm (er b')))
  | chkJoin hk _ _ _ hCj hj _ _ _ hT _ _ _ _ iha =>
    intro hΓ X hX hXC
    obtain ⟨l', A', B', hn, hA', hB', hA'T, hB'T, hl'⟩ := wjoin hΓ hX (tr hXC (toE hCj)) hj
    rcases hT with rfl | rfl
    · exact .chkJoin hk hn hj (.inl rfl)
        (iha hΓ A' (Chk.ktype_of_sort hS' hL' hA' (RuleSet.DefEq.refl _) hl') hA'T)
    · exact .chkJoin hk hn hj (.inr rfl)
        (iha hΓ B' (Chk.ktype_of_sort hS' hL' hB' (RuleSet.DefEq.refl _) hl') hB'T)
  | subJoinI hk hB hj _ _ _ hT _ _ _ ihs =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ X Y hX hY hXA hYB Γₐ
    obtain ⟨l', A', B', hn, hA', hB', hA'T, hB'T, hl'⟩ := wjoin hΔ₂ hY (tr hYB (toE hB)) hj
    rcases hT with rfl | rfl
    · exact .subJoinI hk hn hj (.inl rfl) (ihs _ _ hΔ₁ hΔ₂ X A' hX
        (Chk.ktype_of_sort hS' hL' hA' (RuleSet.DefEq.refl _) hl') hXA hA'T Γₐ)
    · exact .subJoinI hk hn hj (.inr rfl) (ihs _ _ hΔ₁ hΔ₂ X B' hX
        (Chk.ktype_of_sort hS' hL' hB' (RuleSet.DefEq.refl _) hl') hXA hB'T Γₐ)
  | subJoinL hk hA hj _ _ _ hB hc _ _ _ _ ih₁ ih₂ =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ X Y hX hY hXA hYB Γₐ
    obtain ⟨l', A', B', hn, hA', hB', hA'T, hB'T, hl'⟩ := wjoin hΔ₁ hX (tr hXA (toE hA)) hj
    obtain ⟨-, ls', as', hnY, -⟩ :=
      wspine hΔ₂ hY (tr hYB (toE hB)) (h₀.arity_kg hc.choose_spec.1)
    exact .subJoinL hk hn hj hnY hc
      (ih₁ _ _ hΔ₁ hΔ₂ A' Y (Chk.ktype_of_sort hS' hL' hA' (RuleSet.DefEq.refl _) hl') hY hA'T
        hYB Γₐ)
      (ih₂ _ _ hΔ₁ hΔ₂ B' Y (Chk.ktype_of_sort hS' hL' hB' (RuleSet.DefEq.refl _) hl') hY hB'T
        hYB Γₐ)
  | subSing hk hA hs _ _ _ hB hc _ _ _ ih =>
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ X Y hX hY hXA hYB Γₐ
    obtain ⟨l', T', b', hn, hT', -, hT'T, -, hl'⟩ := wsing hΔ₁ hX (tr hXA (toE hA)) hs
    obtain ⟨-, ls', as', hnY, -⟩ :=
      wspine hΔ₂ hY (tr hYB (toE hB)) (h₀.arity_kg hc.choose_spec.1)
    exact .subSing hk hn hs hnY hc
      (ih _ _ hΔ₁ hΔ₂ T' Y (Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl') hY hT'T
        hYB Γₐ)

end Whnf

section Characterization

variable {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
  (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
  (hAF : ∀ {t u : Term}, E.rules.R t u → AnnFree t → AnnFree u)
  (hN : ∀ {Γ : Ctx} {t T : Term}, KWfCtx E' E'.rules U k1 Γ → Inf E' E'.rules U k1 Γ t T →
    E.rules.SN t.erase)
  (W : E.rules.WHStrategy) (hWh : ∀ {t w : Term}, W.nf t w → E.rules.Whnf w)
include hW h₀ hK hB hI hAF hN hWh

/-- `thm:checking-sound` (1) in the exact form: the type that 𝒜ᵢ infers is the erasure of a
type that Kᵢ infers. -/
theorem Alg.sound_erase {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {a T : Term}
    (h : Alg E' W U k1 (.inf (Γ.map erase) a T)) :
    ∃ A, Inf E' E'.rules U k1 Γ a A ∧ A.erase = T := by
  obtain ⟨A, hA, -⟩ := Alg.sound hW h₀ hK hB hI h Γ rfl hΓ
  obtain ⟨X, hX, hXa⟩ := Alg.complete hW h₀ hK hB hI hAF hN W hWh hA hΓ
  exact ⟨X, hX, Alg.inf_det hXa h⟩

/-- A term infers a type in Kᵢ if and only if it infers one in 𝒜ᵢ over the erased context. -/
theorem Alg.inf_iff {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {a : Term} :
    (∃ A, Inf E' E'.rules U k1 Γ a A) ↔ ∃ T, Alg E' W U k1 (.inf (Γ.map erase) a T) :=
  ⟨fun ⟨_, hA⟩ ↦ (Alg.complete hW h₀ hK hB hI hAF hN W hWh hA hΓ).elim fun _ h ↦ ⟨_, h.2⟩,
    fun ⟨_, h⟩ ↦ (Alg.sound_erase hW h₀ hK hB hI hAF hN W hWh hΓ h).imp fun _ h ↦ h.1⟩

/-- The types that Kᵢ and 𝒜ᵢ infer for a term are joinable. -/
theorem Alg.inf_defEq {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {a A T : Term}
    (hA : Inf E' E'.rules U k1 Γ a A) (h : Alg E' W U k1 (.inf (Γ.map erase) a T)) :
    E'.rules.DefEq A T := by
  obtain ⟨X, hX, rfl⟩ := Alg.sound_erase hW h₀ hK hB hI hAF hN W hWh hΓ h
  exact (Inf.unique (Env.rules_stable E') (Env.rules_levelCompat E') hA hX).trans
    (Env.rules_stable E') (Env.rules_levelCompat E') (RuleSet.DefEq.erase X)

/-- Checking in Kᵢ and in 𝒜ᵢ agree at the erasure of a type. -/
theorem Alg.chk_iff {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {a A : Term}
    (hA : KType E' E'.rules U k1 Γ A) :
    Chk E' E'.rules U k1 Γ a A ↔ Alg E' W U k1 (.chk (Γ.map erase) a A.erase) :=
  ⟨fun h ↦ Alg.complete hW h₀ hK hB hI hAF hN W hWh h hΓ A hA (RuleSet.DefEq.refl _),
    fun h ↦ Alg.sound hW h₀ hK hB hI h Γ rfl hΓ A hA (RuleSet.DefEq.erase A)⟩

/-- Subsumption in Kᵢ and in 𝒜ᵢ agree at the erasures of types. -/
theorem Alg.sub_iff {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {A B : Term}
    (hA : KType E' E'.rules U k1 Γ A) (hB' : KType E' E'.rules U k1 Γ B) (Γₐ : Ctx) :
    SubK E' E'.rules U k1 Γ A B ↔ Alg E' W U k1 (.sub Γₐ A.erase B.erase) :=
  ⟨fun h ↦ Alg.complete hW h₀ hK hB hI hAF hN W hWh h Γ Γ hΓ hΓ A B hA hB'
      (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) Γₐ,
    fun h ↦ Alg.sound hW h₀ hK hB hI h Γ hΓ A B hA hB' (RuleSet.DefEq.erase A)
      (RuleSet.DefEq.erase B)⟩

end Characterization

end Eigenius
