module

public import EigeniusTheory.TypeTheory.Substitution

/-!
# Narrowing

Chapter 2, Section 2.9.3 (narrowing of declarative judgments, by which the soundness of the
`Π`-case of `⊑_K` reads the codomain of the left side under the domain of the right).

A judgment in the context `Γ, x:A, Δ` holds in `Γ, x:A', Δ` when `Γ ⊢ A' ⊑ A` and `A'` is a
type: the variable `x` is typed at `A'` and subsumed to `A`, and nothing else changes. The proof
is an induction over derivations; the variable case weakens the subsumption and the typing of
`A` into the context `Γ, x:A', Δ`. The lemma assumes the declared types of the environment
closed, as weakening does.
-/

@[expose] public section

namespace Eigenius

open Term

namespace Ctx

/-- Lookup away from the narrowed entry is unchanged. -/
theorem Lookup.narrow_ne {Γ : Ctx} {A A' : Term} : ∀ {Δ : Ctx} {i : Nat} {T : Term},
    Lookup (Δ ++ A :: Γ) i T → i ≠ Δ.length → Lookup (Δ ++ A' :: Γ) i T := by
  intro Δ
  induction Δ with
  | nil =>
    intro i T h hne
    rw [List.nil_append] at h ⊢
    cases h with
    | zero => exact absurd rfl hne
    | succ h => exact .succ h
  | cons C Δ ih =>
    intro i T h hne
    rw [List.cons_append] at h ⊢
    cases h with
    | zero => exact .zero
    | succ h => exact .succ (ih h fun h' ↦ hne (by rw [h']; rfl))

/-- The type looked up at the narrowed entry. -/
theorem Lookup.narrow_eq {Γ : Ctx} {A : Term} : ∀ {Δ : Ctx} {T : Term},
    Lookup (Δ ++ A :: Γ) Δ.length T → T = A.liftN (Δ.length + 1) := by
  intro Δ
  induction Δ with
  | nil =>
    intro T h
    rw [List.nil_append] at h
    cases h with
    | zero => rfl
  | cons C Δ ih =>
    intro T h
    rw [List.cons_append] at h
    cases h with
    | succ h => rw [ih h]; exact (liftN_succ ..).symm

/-- The narrowed entry looks up to its own type. -/
theorem Lookup.narrow_self {Γ : Ctx} {A' : Term} : ∀ (Δ : Ctx),
    Lookup (Δ ++ A' :: Γ) Δ.length (A'.liftN (Δ.length + 1)) := by
  intro Δ
  induction Δ with
  | nil => exact .zero
  | cons C Δ ih =>
    rw [List.cons_append, List.length_cons, liftN_succ]
    exact .succ ih

end Ctx

variable {E : Env} {S : RuleSet} {U : Nat}

/-- An entry of a well-formed context is a type in the context below it. -/
theorem WfCtx.entry : ∀ {Δ Γ : Ctx} {A : Term}, WfCtx E S U (Δ ++ A :: Γ) →
    ∃ ℓ, HasType E S U Γ A (Term.sort ℓ) := by
  intro Δ
  induction Δ with
  | nil =>
    intro Γ A h
    rw [List.nil_append] at h
    cases h with
    | ext hA => exact ⟨_, hA⟩
  | cons C Δ ih =>
    intro Γ A h
    rw [List.cons_append] at h
    exact ih h.tail

/-- The judgment `j` in the context `Γ'`. -/
def Judgment.withCtx (Γ' : Ctx) : Judgment → Judgment
  | .ctx _ => .ctx Γ'
  | .typ _ a A => .typ Γ' a A
  | .sub _ A B => .sub Γ' A B

/-- Narrowing: a judgment in the context `Γ, x:A, Δ` holds in `Γ, x:A', Δ` when `Γ ⊢ A' ⊑ A`
and `A'` is a type. -/
theorem Derivable.narrow (hE : E.ClosedTypes) {j : Judgment} (h : Derivable E S U j) :
    ∀ {Δ Γ : Ctx} {A A' : Term} {ℓ : Level}, j.ctxOf = Δ ++ A :: Γ → Sub E S U Γ A' A →
    HasType E S U Γ A' (Term.sort ℓ) → Derivable E S U (j.withCtx (Δ ++ A' :: Γ)) := by
  induction h with
  | empty =>
    intro Δ Γ A A' ℓ hΔ _ _
    simp only [Judgment.ctxOf] at hΔ
    cases Δ <;> cases hΔ
  | ext _ ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    cases Δ with
    | nil =>
      rw [List.nil_append] at hΔ
      cases hΔ
      exact .ext hA'
    | cons A₀ Δ =>
      rw [List.cons_append] at hΔ
      cases hΔ
      exact .ext (ih rfl hsub hA')
  | var hΓ hi ih =>
    rename_i Γ₀ i T
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    have hΓ' := ih rfl hsub hA'
    dsimp only [Judgment.withCtx] at hΓ' ⊢
    by_cases hieq : i = Δ.length
    · subst hieq
      rw [hi.narrow_eq]
      obtain ⟨ℓA, hA⟩ := WfCtx.entry hΓ
      have hsub' := hsub.weakenMany hE (Δ ++ [A']) (by simpa using hΓ')
      have hA'' := hA.weakenMany hE (Δ ++ [A']) (by simpa using hΓ')
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton] at hsub' hA''
      exact (Derivable.var hΓ' (Ctx.Lookup.narrow_self Δ)).sub hsub' hA''
    · exact .var hΓ' (hi.narrow_ne hieq)
  | conv _ hAB _ ih₁ ih₂ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .conv (ih₁ rfl hsub hA') hAB (ih₂ rfl hsub hA')
  | sub _ _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .sub (ih₁ rfl hsub hA') (ih₂ rfl hsub hA') (ih₃ rfl hsub hA')
  | sort _ hℓ ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .sort (ih rfl hsub hA') hℓ
  | const _ hc hlen hls ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .const (ih rfl hsub hA') hc hlen hls
  | piF _ _ ih₁ ih₂ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .piF (ih₁ rfl hsub hA') (ih₂ (Δ := _ :: Δ) rfl hsub hA')
  | piI _ ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .piI (ih (Δ := _ :: Δ) rfl hsub hA')
  | piE _ _ ih₁ ih₂ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .piE (ih₁ rfl hsub hA') (ih₂ rfl hsub hA')
  | sigmaF _ _ ih₁ ih₂ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .sigmaF (ih₁ rfl hsub hA') (ih₂ (Δ := _ :: Δ) rfl hsub hA')
  | sigmaI _ _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .sigmaI (ih₁ rfl hsub hA') (ih₂ rfl hsub hA') (ih₃ (Δ := _ :: Δ) rfl hsub hA')
  | sigmaE₁ _ ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .sigmaE₁ (ih rfl hsub hA')
  | sigmaE₂ _ ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .sigmaE₂ (ih rfl hsub hA')
  | ann _ _ ih₁ ih₂ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .ann (ih₁ rfl hsub hA') (ih₂ rfl hsub hA')
  | idF _ _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .idF (ih₁ rfl hsub hA') (ih₂ rfl hsub hA') (ih₃ rfl hsub hA')
  | idI _ ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .idI (ih rfl hsub hA')
  | idE _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .idE (ih₁ rfl hsub hA') (ih₂ rfl hsub hA') (ih₃ rfl hsub hA') (ih₄ rfl hsub hA')
  | subConv hAB _ _ ih₁ ih₂ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .subConv hAB (ih₁ rfl hsub hA') (ih₂ rfl hsub hA')
  | subCum _ hmn hm hn ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .subCum (ih rfl hsub hA') hmn hm hn
  | subTrans _ _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .subTrans (ih₁ rfl hsub hA') (ih₂ rfl hsub hA') (ih₃ rfl hsub hA')
  | subPi hAA _ _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .subPi hAA (ih₁ (Δ := _ :: Δ) rfl hsub hA') (ih₂ rfl hsub hA') (ih₃ rfl hsub hA')
  | subClassEnt _ hC ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .subClassEnt (ih rfl hsub hA') hC
  | subClassSub _ hC ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .subClassSub (ih rfl hsub hA') hC
  | singI hs _ _ ih₁ ih₂ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .singI hs (ih₁ rfl hsub hA') (ih₂ rfl hsub hA')
  | subJoinI hj _ _ hT ih₁ ih₂ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .subJoinI hj (ih₁ rfl hsub hA') (ih₂ rfl hsub hA') hT
  | subJoinL hj _ _ hB _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .subJoinL hj (ih₁ rfl hsub hA') (ih₂ rfl hsub hA') hB (ih₃ rfl hsub hA')
      (ih₄ rfl hsub hA')
  | subSing hs _ _ hB _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .subSing hs (ih₁ rfl hsub hA') (ih₂ rfl hsub hA') hB (ih₃ rfl hsub hA')
  | recEmptyF _ hw ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .recEmptyF (ih rfl hsub hA') hw
  | recConsF _ hu _ hR hmem ih₁ ih₂ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .recConsF (ih₁ rfl hsub hA') hu (ih₂ (Δ := _ :: Δ) rfl hsub hA') hR hmem
  | rvalEmpty _ hw ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .rvalEmpty (ih rfl hsub hA') hw
  | rvalConsHit _ _ _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .rvalConsHit (ih₁ rfl hsub hA') (ih₂ rfl hsub hA') (ih₃ rfl hsub hA')
  | rvalConsExtra _ _ hu _ hR hmem ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .rvalConsExtra (ih₁ rfl hsub hA') (ih₂ rfl hsub hA') hu (ih₃ rfl hsub hA') hR hmem
  | recE _ hR hf ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .recE (ih rfl hsub hA') hR hf
  | @subRec Γ₀ w w' fs fs' _ _ hw hsub' _ ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    refine .subRec (ih₁ rfl hsub hA') (ih₂ rfl hsub hA') hw hsub' fun j l A₁ i A₂ hj hi ↦ ?_
    have hih := ih₃ j l A₁ i A₂ hj hi (Δ := recTel fs ++ Δ)
      (by simp only [Judgment.ctxOf, List.append_assoc]) hsub hA'
    simpa [Judgment.withCtx, List.append_assoc] using hih
  | classMem _ hc ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .classMem (ih rfl hsub hA') hc
  | subClassSet _ hc ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .subClassSet (ih rfl hsub hA') hc
  | subClassVar hc _ ih =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .subClassVar hc (ih rfl hsub hA')
  | subRef hr hl hl' hR hR' hcs hcs' hC hC' _ _ _ hanc ih₁ ih₂ ih₃ =>
    intro Δ Γ A A' ℓ hΔ hsub hA'
    simp only [Judgment.ctxOf] at hΔ
    subst hΔ
    exact .subRef hr hl hl' hR hR' hcs hcs' hC hC' (ih₁ rfl hsub hA') (ih₂ rfl hsub hA')
      (ih₃ rfl hsub hA') hanc

/-- Narrowing of the innermost entry: from `Γ, x:A ⊢ b : B`, `Γ ⊢ A' ⊑ A`, and `A'` a type
follows `Γ, x:A' ⊢ b : B`. -/
theorem HasType.narrow₀ (hE : E.ClosedTypes) {Γ : Ctx} {A A' b B : Term} {ℓ : Level}
    (h : HasType E S U (A :: Γ) b B) (hsub : Sub E S U Γ A' A)
    (hA' : HasType E S U Γ A' (Term.sort ℓ)) : HasType E S U (A' :: Γ) b B :=
  h.narrow hE (Δ := []) rfl hsub hA'

theorem Sub.narrow₀ (hE : E.ClosedTypes) {Γ : Ctx} {A A' B B' : Term} {ℓ : Level}
    (h : Sub E S U (A :: Γ) B B') (hsub : Sub E S U Γ A' A)
    (hA' : HasType E S U Γ A' (Term.sort ℓ)) : Sub E S U (A' :: Γ) B B' :=
  h.narrow hE (Δ := []) rfl hsub hA'

end Eigenius
