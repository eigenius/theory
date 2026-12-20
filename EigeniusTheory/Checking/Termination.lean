module

public import EigeniusTheory.Checking.Procedure

/-!
# Termination and decidability

Chapter 6, Sections 6.6 and 6.7 (`thm:checking-terminates`, `cor:checking-decidable`,
`prop:checking-kg`).

Under the normalization hypothesis, in the form that the erasures of the terms that infer types
in well-formed contexts are strongly normalizing, the procedure for 𝒜ᵢ terminates: on the erased
context of a well-formed context and any term in inference mode, with the erasure of a type in
checking mode, and on the erasures of two types in subsumption mode (`Run.terminates_inf_chk`,
`Run.terminates_sub`). Every type that a run reduces or compares is the
erasure of a type or a term of Kᵢ, or a component of a weak-head normal form of one, which is
the erasure of a component of a typed reduct (`Run.nf_typed`): an inferred type by the exact form
of soundness (`Alg.sound_erase`), and a type formed from a term of the input after the premise
that checks the term. So every weak-head normalization and every conversion test is on strongly
normalizing terms. Inference and checking recur on the subterms of the term, checking calls
inference on the same term, and `A-Chk-Sing` and `A-Chk-Join` check the same term against a
component of the weak-head normal form of the type, below it in the order "a reduct or a
component" (`SN.acc_desc`). Subsumption recurs on components of the weak-head normal forms of its
types: of the left type, or, for `A-Join-I`, of the right type with the left one kept, so its
calls decrease lexicographically.

With soundness and completeness, the answer of the terminating run decides the judgments of Kᵢ
(`Run.decides_inf`, `Run.decides_chk`, `Run.decides_sub`, `cor:checking-decidable`).
-/

@[expose] public section

namespace Eigenius

open Term Relation

variable {U : Nat} {k1 : Bool}

/-! ### Runs of the combinators -/

section Combinators

variable {S : RuleSet} {W : S.WHStrategy} {P : Query → Prog}

theorem Exec.inferThen_total {q : Query} {k : Term → Prog} {r' : Answer}
    (h : Exec W P (P q) r') (hk : ∀ T, r' = .type T → ∃ r, Exec W P (k T) r) :
    ∃ r, Exec W P (.inferThen q k) r := by
  cases r' with
  | type T => obtain ⟨r, hr⟩ := hk T rfl; exact ⟨r, .call h hr⟩
  | yes => exact ⟨_, .call h .ret⟩
  | no => exact ⟨_, .call h .ret⟩

theorem Exec.yesThen_total {q : Query} {k : Prog} {r' : Answer} (h : Exec W P (P q) r')
    (hk : r' = .yes → ∃ r, Exec W P k r) : ∃ r, Exec W P (.yesThen q k) r := by
  cases r' with
  | yes => obtain ⟨r, hr⟩ := hk rfl; exact ⟨r, .call h hr⟩
  | type T => exact ⟨_, .call h .ret⟩
  | no => exact ⟨_, .call h .ret⟩

theorem Exec.whSort_total {t w : Term} {k : Level → Prog} (h : W.nf t w)
    (hk : ∀ ℓ, w = sort ℓ → ∃ r, Exec W P (k ℓ) r) : ∃ r, Exec W P (.whSort t k) r := by
  cases w with
  | sort ℓ => obtain ⟨r, hr⟩ := hk ℓ rfl; exact ⟨r, .whnf h hr⟩
  | _ => exact ⟨_, .whnf h .ret⟩

theorem Exec.whPi_total {t w : Term} {k : Term → Term → Prog} (h : W.nf t w)
    (hk : ∀ A B, w = pi A B → ∃ r, Exec W P (k A B) r) : ∃ r, Exec W P (.whPi t k) r := by
  cases w with
  | pi A B => obtain ⟨r, hr⟩ := hk A B rfl; exact ⟨r, .whnf h hr⟩
  | _ => exact ⟨_, .whnf h .ret⟩

theorem Exec.whSigma_total {t w : Term} {k : Term → Term → Prog} (h : W.nf t w)
    (hk : ∀ A B, w = sigma A B → ∃ r, Exec W P (k A B) r) : ∃ r, Exec W P (.whSigma t k) r := by
  cases w with
  | sigma A B => obtain ⟨r, hr⟩ := hk A B rfl; exact ⟨r, .whnf h hr⟩
  | _ => exact ⟨_, .whnf h .ret⟩

theorem Exec.whIdent_total {t w : Term} {k : Term → Term → Term → Prog} (h : W.nf t w)
    (hk : ∀ A a b, w = ident A a b → ∃ r, Exec W P (k A a b) r) :
    ∃ r, Exec W P (.whIdent t k) r := by
  cases w with
  | ident A a b => obtain ⟨r, hr⟩ := hk A a b rfl; exact ⟨r, .whnf h hr⟩
  | _ => exact ⟨_, .whnf h .ret⟩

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

theorem Exec.whnf_total {t w : Term} {k : Term → Prog} (h : W.nf t w)
    (hk : ∃ r, Exec W P (k w) r) : ∃ r, Exec W P (.whnf t k) r := by
  obtain ⟨r, hr⟩ := hk
  exact ⟨r, .whnf h hr⟩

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

theorem Exec.orElse_right {q : Prog} {r : Answer} (hq : Exec W P q r) {p : Prog} {r₀ : Answer}
    (h : Exec W P p r₀) (h₀ : r₀ = .no) : Exec W P (p.orElse q) r := by
  induction h with
  | ret => subst h₀; exact hq
  | call hq' _ _ ih => exact .call hq' (ih h₀)
  | whnf hw _ ih => exact .whnf hw (ih h₀)
  | conv hc _ ih => exact .conv hc (ih h₀)
  | testT hp _ ih => exact .testT hp (ih h₀)
  | testF hp _ ih => exact .testF hp (ih h₀)

theorem Exec.orElse_total {p q : Prog} (hp : ∃ r, Exec W P p r) (hq : ∃ r, Exec W P q r) :
    ∃ r, Exec W P (p.orElse q) r := by
  obtain ⟨r, h⟩ := hp
  by_cases hr : r = .no
  · obtain ⟨r', h'⟩ := hq
    exact ⟨r', Exec.orElse_right h' h hr⟩
  · exact ⟨r, Exec.orElse_left h hr⟩

end Combinators

/-! ### Erasures of typed terms -/

theorem Term.eq_sort_of_erase {X : Term} {ℓ : Level} (h : X.erase = sort ℓ)
    (hna : ∀ a V, X ≠ ann a V) : X = sort ℓ := by
  cases X <;> simp only [erase, reduceCtorEq] at h
  · exact h ▸ rfl
  · exact (hna _ _ rfl).elim

theorem Term.eq_pi_of_erase {X A B : Term} (h : X.erase = pi A B) (hna : ∀ a V, X ≠ ann a V) :
    ∃ P Q, X = pi P Q ∧ P.erase = A ∧ Q.erase = B := by
  cases X <;> simp only [erase, reduceCtorEq, pi.injEq] at h
  · exact ⟨_, _, rfl, h.1, h.2⟩
  · exact (hna _ _ rfl).elim

theorem Term.eq_sigma_of_erase {X A B : Term} (h : X.erase = sigma A B)
    (hna : ∀ a V, X ≠ ann a V) : ∃ P Q, X = sigma P Q ∧ P.erase = A ∧ Q.erase = B := by
  cases X <;> simp only [erase, reduceCtorEq, sigma.injEq] at h
  · exact ⟨_, _, rfl, h.1, h.2⟩
  · exact (hna _ _ rfl).elim

theorem Term.eq_ident_of_erase {X A a b : Term} (h : X.erase = ident A a b)
    (hna : ∀ a V, X ≠ ann a V) :
    ∃ A' a' b', X = ident A' a' b' ∧ A'.erase = A ∧ a'.erase = a ∧ b'.erase = b := by
  cases X <;> simp only [erase, reduceCtorEq, ident.injEq] at h
  · exact ⟨_, _, _, rfl, h.1, h.2.1, h.2.2⟩
  · exact (hna _ _ rfl).elim

section Termination

variable {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
  (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
  (hAF : ∀ {t u : Term}, E.rules.R t u → AnnFree t → AnnFree u)
  (hN : ∀ {Γ : Ctx} {t T : Term}, KWfCtx E' E'.rules U k1 Γ → Inf E' E'.rules U k1 Γ t T →
    E.rules.SN t.erase)
  (W : E.rules.WHStrategy)

include hN in
theorem Run.sn_type {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term}
    (hX : KType E' E'.rules U k1 Γ X) : E.rules.SN X.erase := by
  obtain ⟨D, -, hD, -, -⟩ := hX
  exact hN hΓ hD

include hN in
theorem Run.sn_chk {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {a A : Term}
    (h : Chk E' E'.rules U k1 Γ a A) : E.rules.SN a.erase :=
  hN (t := ann a A) hΓ (Chk.inf_ann h)

include hW h₀ hK hB hI hAF in
/-- The weak-head normal form of the erasure of a type is the erasure of a typed reduct. -/
theorem Run.nf_typed {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X w : Term}
    (hX : KType E' E'.rules U k1 Γ X) (hw : W.nf X.erase w) :
    ∃ X', X'.erase = w ∧ KType E' E'.rules U k1 Γ X' ∧ E.rules.DefEq X X' ∧
      ∀ a V, X' ≠ ann a V := by
  have hred := W.red hw
  have haf : AnnFree w := Term.AnnFree.redStar hAF hred (erase_annFree X)
  obtain ⟨X', hX', hXX', hXe, hna⟩ := KType.typedReduct hW h₀ hK hB hI hΓ hX hred
  exact ⟨X', hXe.trans haf.erase_eq, hX', ((Env.AnnotatedBy.defEq hW h₀).mpr hXX').symm, hna⟩

include hW h₀ hK hB hI hAF hN in
/-- `thm:checking-terminates`, subsumption: the run terminates on the erasures of two types. The
calls of a run descend in the left type, or keep it and descend in the right one (`A-Join-I`). -/
theorem Run.terminates_sub {Δ₁ Δ₂ : Ctx} (hΔ₁ : KWfCtx E' E'.rules U k1 Δ₁)
    (hΔ₂ : KWfCtx E' E'.rules U k1 Δ₂) {X Y : Term} (hX : KType E' E'.rules U k1 Δ₁ X)
    (hY : KType E' E'.rules U k1 Δ₂ Y) (Γₐ : Ctx) :
    ∃ r, Run W E' U k1 (.sub Γₐ X.erase Y.erase) r := by
  have hE' : E'.ClosedTypes := h₀.wf.closedTypes
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have nfT := @Run.nf_typed U k1 E' E hW h₀ hK hB hI hAF W
  have ktype : ∀ {Γ : Ctx} {A : Term} {l : Level}, Chk E' E'.rules U k1 Γ A (sort (.succ l)) →
      l.WF U → KType E' E'.rules U k1 Γ A :=
    fun h hl ↦ Chk.ktype_of_sort hS' hL' h (RuleSet.DefEq.refl _) hl
  have desc₁ : ∀ {t w f a : Term}, W.nf t w → w = app f a →
      TransGen E.rules.Desc a t ∧ TransGen E.rules.Desc f t := by
    rintro t w f a hw rfl
    exact ⟨RuleSet.transGen_desc (W.red hw) (by simp [Term.comps]),
      RuleSet.transGen_desc (W.red hw) (by simp [Term.comps])⟩
  have desc₂ : ∀ {t w g b a : Term}, W.nf t w → w = app (app g b) a →
      TransGen E.rules.Desc b t := by
    rintro t w g b a hw rfl
    exact .head (Or.inr (by simp [Term.comps])) (desc₁ hw rfl).2
  suffices key : ∀ t₁, Acc (TransGen E.rules.Desc) t₁ → ∀ t₂, Acc (TransGen E.rules.Desc) t₂ →
      ∀ {Δ₁ Δ₂ : Ctx} {X Y : Term}, X.erase = t₁ → Y.erase = t₂ →
      KWfCtx E' E'.rules U k1 Δ₁ → KWfCtx E' E'.rules U k1 Δ₂ →
      KType E' E'.rules U k1 Δ₁ X → KType E' E'.rules U k1 Δ₂ Y → ∀ Γₐ : Ctx,
      ∃ r, Run W E' U k1 (.sub Γₐ X.erase Y.erase) r from
    key _ (Run.sn_type hN hΔ₁ hX).acc_desc.transGen _ (Run.sn_type hN hΔ₂ hY).acc_desc.transGen
      rfl rfl hΔ₁ hΔ₂ hX hY Γₐ
  intro t₁ h₁
  induction h₁ with
  | intro t₁ _ ih₁ =>
    intro t₂ h₂
    induction h₂ with
    | intro t₂ _ ih₂ =>
      intro Δ₁ Δ₂ X Y hXt hYt hΔ₁ hΔ₂ hX hY Γₐ
      have snX := Run.sn_type hN hΔ₁ hX
      have snY := Run.sn_type hN hΔ₂ hY
      -- a call on a smaller left type
      have left : ∀ {Δ : Ctx} {X₁ : Term}, TransGen E.rules.Desc X₁.erase t₁ →
          KWfCtx E' E'.rules U k1 Δ → KType E' E'.rules U k1 Δ X₁ → ∀ Γ₁ : Ctx,
          ∃ r, Run W E' U k1 (.sub Γ₁ X₁.erase Y.erase) r :=
        fun hlt hΔ hX₁ Γ₁ ↦ ih₁ _ hlt _ snY.acc_desc.transGen rfl rfl hΔ hΔ₂ hX₁ hY Γ₁
      -- a call on the same left type and a smaller right type
      have right : ∀ {Δ : Ctx} {Y₁ : Term}, TransGen E.rules.Desc Y₁.erase t₂ →
          KWfCtx E' E'.rules U k1 Δ → KType E' E'.rules U k1 Δ Y₁ → ∀ Γ₁ : Ctx,
          ∃ r, Run W E' U k1 (.sub Γ₁ X.erase Y₁.erase) r :=
        fun hlt hΔ hY₁ Γ₁ ↦ ih₂ _ hlt hXt rfl hΔ₁ hΔ hX hY₁ Γ₁
      obtain ⟨c, hc⟩ := RuleSet.ConvRun.total (W := W) snX snY
      obtain ⟨w₁, hw₁⟩ := W.total snX
      obtain ⟨w₂, hw₂⟩ := W.total snY
      simp only [Run, checker]
      cases c with
      | true => exact ⟨_, .conv hc .ret⟩
      | false =>
        refine (Exec.orElse_total ?_ ?_).imp fun r hr ↦ .conv hc (.whnf hw₁ (.whnf hw₂ hr))
        · unfold subStructProg
          split
          · exact Exec.testThen_decidable fun _ ↦ ⟨_, .ret⟩
          · rename_i A₁ B₁ A₂ B₂
            obtain ⟨X', hX'e, hX', -, hna₁⟩ := nfT hΔ₁ hX hw₁
            obtain ⟨Y', hY'e, hY', -, hna₂⟩ := nfT hΔ₂ hY hw₂
            obtain ⟨P₁, Q₁, rfl, rfl, rfl⟩ := Term.eq_pi_of_erase hX'e hna₁
            obtain ⟨P₂, Q₂, rfl, rfl, rfl⟩ := Term.eq_pi_of_erase hY'e hna₂
            obtain ⟨hP₁, hQ₁⟩ := hX'.pi_inv
            obtain ⟨hP₂, hQ₂⟩ := hY'.pi_inv
            obtain ⟨c', hc'⟩ := RuleSet.ConvRun.total (W := W) (Run.sn_type hN hΔ₁ hP₁)
              (Run.sn_type hN hΔ₂ hP₂)
            refine Exec.convThen_total hc' fun _ ↦ ?_
            have hlt : TransGen E.rules.Desc Q₁.erase t₁ :=
              hXt ▸ RuleSet.transGen_desc (W.red hw₁) (by simp [Term.comps])
            obtain ⟨r, hr⟩ := ih₁ _ hlt _ (Run.sn_type hN (hΔ₂.cons hP₂) hQ₂).acc_desc.transGen
              rfl rfl (hΔ₁.cons hP₁) (hΔ₂.cons hP₂) hQ₁ hQ₂ (P₂.erase :: Γₐ)
            exact Exec.yesThen_total hr fun _ ↦ ⟨_, .ret⟩
          · exact ⟨_, .ret⟩
        · cases k1 with
          | false => exact ⟨_, .ret⟩
          | true =>
            refine Exec.orElse_total ?_ (Exec.orElse_total ?_ (Exec.orElse_total ?_
              (Exec.orElse_total ?_ (Exec.orElse_total ?_ ?_))))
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
                obtain ⟨Y', hY'e, hY', -, hna⟩ := nfT hΔ₂ hY hw₂
                obtain ⟨D, -, hD, -, -⟩ := hY'
                obtain ⟨A', B', rfl, rfl, hA', -, hl⟩ := Inf.join_inv hE' hS' hL' hD hna hY'e hj
                obtain ⟨r, hr⟩ := right (hYt ▸ desc₂ hw₂ rfl) hΔ₂ (ktype hA' hl) Γₐ
                exact Exec.yesThen_total hr fun _ ↦ ⟨_, .ret⟩
              · exact ⟨_, .ret⟩
            · unfold subJoinIProg
              split
              · refine Exec.testThen_total fun hj ↦ ?_
                obtain ⟨Y', hY'e, hY', -, hna⟩ := nfT hΔ₂ hY hw₂
                obtain ⟨D, -, hD, -, -⟩ := hY'
                obtain ⟨A', B', rfl, rfl, -, hB', hl⟩ := Inf.join_inv hE' hS' hL' hD hna hY'e hj
                obtain ⟨r, hr⟩ := right (hYt ▸ (desc₁ hw₂ rfl).1) hΔ₂ (ktype hB' hl) Γₐ
                exact Exec.yesThen_total hr fun _ ↦ ⟨_, .ret⟩
              · exact ⟨_, .ret⟩
            · unfold subJoinLProg
              split
              · refine Exec.testThen_total fun hjc ↦ ?_
                obtain ⟨X', hX'e, hX', -, hna⟩ := nfT hΔ₁ hX hw₁
                obtain ⟨D, -, hD, -, -⟩ := hX'
                obtain ⟨A', B', rfl, rfl, hA', hB', hl⟩ :=
                  Inf.join_inv hE' hS' hL' hD hna hX'e hjc.1
                obtain ⟨r₁, hr₁⟩ := left (hXt ▸ desc₂ hw₁ rfl) hΔ₁ (ktype hA' hl) Γₐ
                refine Exec.yesThen_total hr₁ fun _ ↦ ?_
                obtain ⟨r₂, hr₂⟩ := left (hXt ▸ (desc₁ hw₁ rfl).1) hΔ₁ (ktype hB' hl) Γₐ
                exact Exec.yesThen_total hr₂ fun _ ↦ ⟨_, .ret⟩
              · exact ⟨_, .ret⟩
            · unfold subSingProg
              split
              · refine Exec.testThen_total fun hsc ↦ ?_
                obtain ⟨X', hX'e, hX', -, hna⟩ := nfT hΔ₁ hX hw₁
                obtain ⟨D, -, hD, -, -⟩ := hX'
                obtain ⟨T', b', rfl, rfl, hT', -, hl⟩ :=
                  Inf.sing_inv hE' hS' hL' hD hna hX'e hsc.1
                obtain ⟨r, hr⟩ := left (hXt ▸ desc₂ hw₁ rfl) hΔ₁ (ktype hT' hl) Γₐ
                exact Exec.yesThen_total hr fun _ ↦ ⟨_, .ret⟩
              · exact ⟨_, .ret⟩


include hW h₀ hK hB hI hAF hN in
/-- `thm:checking-terminates`, inference and checking: the run terminates on the erased context
of a well-formed context and any term in inference mode, and with the erasure of a type in
checking mode. -/
theorem Run.terminates_inf_chk (hWh : ∀ {t w : Term}, W.nf t w → E.rules.Whnf w) (a : Term) :
    ∀ {Γ : Ctx}, KWfCtx E' E'.rules U k1 Γ →
      (∃ r, Run W E' U k1 (.inf (Γ.map erase) a) r) ∧
      ∀ X, KType E' E'.rules U k1 Γ X → ∃ r, Run W E' U k1 (.chk (Γ.map erase) a X.erase) r := by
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
      Alg.sound_erase hW h₀ hK hB hI hAF hN W hWh hΓ (Run.correct hS hL h)
    exact ⟨A, hA, hAe, Inf.valid hE hK hS' hL' hΓ hA⟩
  -- an accepted check is a check of Kᵢ
  have chkd : ∀ {Γ : Ctx} {a X : Term}, KWfCtx E' E'.rules U k1 Γ →
      KType E' E'.rules U k1 Γ X → Run W E' U k1 (.chk (Γ.map erase) a X.erase) .yes →
      Chk E' E'.rules U k1 Γ a X :=
    fun hΓ hX h ↦ Alg.sound hW h₀ hK hB hI (Run.correct hS hL h) _ rfl hΓ _ hX (er _)
  -- a term whose inferred type has a universe as weak-head normal form is a type
  have ktype : ∀ {Γ : Ctx} {A D : Term} {ℓ : Level}, KWfCtx E' E'.rules U k1 Γ →
      Inf E' E'.rules U k1 Γ A D → KType E' E'.rules U k1 Γ D → W.nf D.erase (sort ℓ) →
      KType E' E'.rules U k1 Γ A := by
    intro Γ A D ℓ hΓ hA hD hw
    obtain ⟨m, hm, -, hDm⟩ := KType.sort_of_defEq hW h₀ hK hB hI hΓ hD
      (tr (er D) (RuleSet.DefEq.of_redStar (W.red hw)))
    exact ⟨D, m, hA, toK hDm, hm⟩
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
  -- rules of Chapter 5 check the term against components of the weak-head normal form of the type
  have chkOf : ∀ {Γ : Ctx} {a : Term}, KWfCtx E' E'.rules U k1 Γ →
      (∃ r, Run W E' U k1 (.inf (Γ.map erase) a) r) →
      (∀ X, KType E' E'.rules U k1 Γ X →
        ∃ r, Exec W (checker E' U k1) (checkerIntro (Γ.map erase) a X.erase) r) →
      ∀ X, KType E' E'.rules U k1 Γ X → ∃ r, Run W E' U k1 (.chk (Γ.map erase) a X.erase) r := by
    intro Γ a hΓ ⟨r₂, h₂⟩ hintro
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
        cases k1 with
        | false => exact ⟨_, .ret⟩
        | true =>
          refine Exec.orElse_total ?_ (Exec.orElse_total ?_ ?_)
          · unfold chkSingProg
            refine Exec.whnf_total hw ?_
            split
            · refine Exec.testThen_total fun hs ↦ ?_
              obtain ⟨X', hX'e, hX', -, hna⟩ := nfT hΓ hX hw
              obtain ⟨D, -, hD, -, -⟩ := hX'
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
              obtain ⟨D, -, hD, -, -⟩ := hX'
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
              obtain ⟨D, -, hD, -, -⟩ := hX'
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
        obtain ⟨r, hr⟩ := Run.terminates_sub hW h₀ hK hB hI hAF hN W hΓ hΓ hA hX (Γ.map erase)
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
    exact ⟨hinf, chkOf hΓ hinf fun _ _ ↦ ⟨_, .ret⟩⟩
  | sort ℓ =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (sort ℓ)) r :=
      Exec.testThen_decidable fun _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf fun _ _ ↦ ⟨_, .ret⟩⟩
  | const c ls =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (const c ls)) r := by
      simp only [Run, checker]
      split
      · exact Exec.testThen_decidable fun _ ↦ ⟨_, .ret⟩
      · exact ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf fun _ _ ↦ ⟨_, .ret⟩⟩
  | pi A B ihA ihB =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (pi A B)) r := by
      obtain ⟨r₁, h₁⟩ := (ihA hΓ).1
      refine Exec.inferThen_total h₁ fun C₁ hC₁ ↦ ?_
      subst hC₁
      obtain ⟨D₁, hD₁, rfl, hKD₁⟩ := infd hΓ h₁
      obtain ⟨w₁, hw₁⟩ := W.total (snT hΓ hKD₁)
      refine Exec.whSort_total hw₁ fun ℓ₁ hℓ₁ ↦ ?_
      subst hℓ₁
      have hΓA := hΓ.cons (ktype hΓ hD₁ hKD₁ hw₁)
      obtain ⟨r₂, h₂⟩ := (ihB hΓA).1
      refine Exec.inferThen_total h₂ fun C₂ hC₂ ↦ ?_
      subst hC₂
      obtain ⟨D₂, -, rfl, hKD₂⟩ := infd hΓA h₂
      obtain ⟨w₂, hw₂⟩ := W.total (snT hΓA hKD₂)
      exact Exec.whSort_total hw₂ fun _ _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf fun _ _ ↦ ⟨_, .ret⟩⟩
  | sigma A B ihA ihB =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (sigma A B)) r := by
      obtain ⟨r₁, h₁⟩ := (ihA hΓ).1
      refine Exec.inferThen_total h₁ fun C₁ hC₁ ↦ ?_
      subst hC₁
      obtain ⟨D₁, hD₁, rfl, hKD₁⟩ := infd hΓ h₁
      obtain ⟨w₁, hw₁⟩ := W.total (snT hΓ hKD₁)
      refine Exec.whSort_total hw₁ fun ℓ₁ hℓ₁ ↦ ?_
      subst hℓ₁
      have hΓA := hΓ.cons (ktype hΓ hD₁ hKD₁ hw₁)
      obtain ⟨r₂, h₂⟩ := (ihB hΓA).1
      refine Exec.inferThen_total h₂ fun C₂ hC₂ ↦ ?_
      subst hC₂
      obtain ⟨D₂, -, rfl, hKD₂⟩ := infd hΓA h₂
      obtain ⟨w₂, hw₂⟩ := W.total (snT hΓA hKD₂)
      exact Exec.whSort_total hw₂ fun _ _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf fun _ _ ↦ ⟨_, .ret⟩⟩
  | lam A b ihA ihb =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (lam A b)) r := by
      obtain ⟨r₁, h₁⟩ := (ihA hΓ).1
      refine Exec.inferThen_total h₁ fun C hC ↦ ?_
      subst hC
      obtain ⟨D, hD, rfl, hKD⟩ := infd hΓ h₁
      obtain ⟨w, hw⟩ := W.total (snT hΓ hKD)
      refine Exec.whSort_total hw fun ℓ hℓ ↦ ?_
      subst hℓ
      obtain ⟨r₂, h₂⟩ := (ihb (hΓ.cons (ktype hΓ hD hKD hw))).1
      exact Exec.inferThen_total h₂ fun _ _ ↦ ⟨_, .ret⟩
    refine ⟨hinf, chkOf hΓ hinf fun X hX ↦ ?_⟩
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
    refine Exec.whSort_total hw fun ℓ hℓ ↦ ?_
    subst hℓ
    have hKA := ktype hΓ hD hKD hw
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
    exact ⟨hinf, chkOf hΓ hinf fun _ _ ↦ ⟨_, .ret⟩⟩
  | pair a b iha ihb =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (pair a b)) r := ⟨_, .ret⟩
    refine ⟨hinf, chkOf hΓ hinf fun X hX ↦ ?_⟩
    obtain ⟨w₀, hw₀⟩ := W.total (snT hΓ hX)
    refine Exec.whSigma_total hw₀ fun A' B' hAB ↦ ?_
    subst hAB
    obtain ⟨X', hX'e, hKX', -, hna⟩ := nfT hΓ hX hw₀
    obtain ⟨P, Q, rfl, rfl, rfl⟩ := Term.eq_sigma_of_erase hX'e hna
    obtain ⟨D', -, hD', -, -⟩ := hKX'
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
    exact ⟨hinf, chkOf hΓ hinf fun _ _ ↦ ⟨_, .ret⟩⟩
  | snd p ihp =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (snd p)) r := by
      obtain ⟨r₁, h₁⟩ := (ihp hΓ).1
      refine Exec.inferThen_total h₁ fun C hC ↦ ?_
      subst hC
      obtain ⟨F, -, rfl, hKF⟩ := infd hΓ h₁
      obtain ⟨w, hw⟩ := W.total (snT hΓ hKF)
      exact Exec.whSigma_total hw fun _ _ _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf fun _ _ ↦ ⟨_, .ret⟩⟩
  | ident A a b ihA iha ihb =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (ident A a b)) r := by
      obtain ⟨r₁, h₁⟩ := (ihA hΓ).1
      refine Exec.inferThen_total h₁ fun C hC ↦ ?_
      subst hC
      obtain ⟨D, hD, rfl, hKD⟩ := infd hΓ h₁
      obtain ⟨w, hw⟩ := W.total (snT hΓ hKD)
      refine Exec.whSort_total hw fun ℓ hℓ ↦ ?_
      subst hℓ
      have hKA := ktype hΓ hD hKD hw
      obtain ⟨r₂, h₂⟩ := (iha hΓ).2 A hKA
      refine Exec.yesThen_total h₂ fun _ ↦ ?_
      obtain ⟨r₃, h₃⟩ := (ihb hΓ).2 A hKA
      exact Exec.yesThen_total h₃ fun _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf fun _ _ ↦ ⟨_, .ret⟩⟩
  | refl a iha =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (.refl a)) r := ⟨_, .ret⟩
    refine ⟨hinf, chkOf hΓ hinf fun X hX ↦ ?_⟩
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
      obtain ⟨D₄, -, hD₄, -, -⟩ := hKX₄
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
        obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ, hℓ₀⟩ := hKP₁.ident haK haK
        exact .chkRefl hD₀ hD₀ℓ hℓ₀ (RuleSet.DefEq.refl _) (hKP₁.ident haK haK).ident_sort haK
          (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
      have hdT := Inf.jMotive_app hS' hL' hTK (toK hTM) hMℓ haK hrefl
      obtain ⟨rd, hd⟩ := (ihd hΓ).2 _ hdT
      refine Exec.yesThen_total hd fun _ ↦ ?_
      obtain ⟨rp, hp⟩ := (ihp hΓ).2 _ (KType.ident hKP₁ haK hbK)
      exact Exec.yesThen_total hp fun _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf fun _ _ ↦ ⟨_, .ret⟩⟩
  | ann a A iha ihA =>
    intro Γ hΓ
    have hinf : ∃ r, Run W E' U k1 (.inf (Γ.map erase) (ann a A)) r := by
      obtain ⟨r₁, h₁⟩ := (ihA hΓ).1
      refine Exec.inferThen_total h₁ fun C hC ↦ ?_
      subst hC
      obtain ⟨D, hD, rfl, hKD⟩ := infd hΓ h₁
      obtain ⟨w, hw⟩ := W.total (snT hΓ hKD)
      refine Exec.whSort_total hw fun ℓ hℓ ↦ ?_
      subst hℓ
      obtain ⟨r₂, h₂⟩ := (iha hΓ).2 A (ktype hΓ hD hKD hw)
      exact Exec.yesThen_total h₂ fun _ ↦ ⟨_, .ret⟩
    exact ⟨hinf, chkOf hΓ hinf fun _ _ ↦ ⟨_, .ret⟩⟩
  | recEmpty _ | recCons _ _ _ | rvalEmpty | rvalCons _ _ _ | proj _ _ =>
    intro Γ hΓ
    exact ⟨⟨_, .ret⟩, chkOf hΓ ⟨_, .ret⟩ fun _ _ ↦ ⟨_, .ret⟩⟩

end Termination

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
    exact Alg.sound_erase hW h₀ hK hB hI hAF hN W hWh hΓ hc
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

/-- `cor:checking-decidable`, subsumption: the run on the erasures of two types terminates, and
it accepts if and only if the first is below the second in Kᵢ. -/
theorem Run.decides_sub {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {A B : Term}
    (hA : KType E' E'.rules U k1 Γ A) (hB' : KType E' E'.rules U k1 Γ B) (Γₐ : Ctx) :
    ∃ r, Run W E' U k1 (.sub Γₐ A.erase B.erase) r ∧
      (r = .yes ↔ SubK E' E'.rules U k1 Γ A B) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨r, hr⟩ := Run.terminates_sub hW h₀ hK hB hI hAF hN W hΓ hΓ hA hB' Γₐ
  have hc := Run.correct hS hL hr
  have hiff := Alg.sub_iff hW h₀ hK hB hI hAF hN W hWh hΓ hA hB' Γₐ
  refine ⟨r, hr, ⟨?_, fun h ↦ ?_⟩⟩
  · rintro rfl; exact hiff.mpr hc
  · cases r with
    | yes => rfl
    | type _ => exact hc.elim
    | no => exact (hc (hiff.mp h)).elim

end Decidability

end Eigenius
