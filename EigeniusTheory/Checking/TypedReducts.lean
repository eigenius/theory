module

public import EigeniusTheory.TypeTheory.KSorts
public import EigeniusTheory.TypeTheory.EnvAnnotation

/-!
# Typed reducts

Chapter 6, Section 6.5 (`lem:checking-typed-reducts`).

The type checker of `def:checking-alg` reads a premise `C ≡ Π x:A. B` of K₀ or K₁ through the
weak-head normal form of the erasure of `C`, computed by reduction over the environment the
kernel annotates. The rules of K₀ and K₁ name reducts that are types. A reduction of the
erasure of a typed term lifts to annotated reduction of the term (`lem:mltt-k0-annotated` (4),
`Inf.lift_env`), step by step through erased reduction (`RedStar.ered`), and annotated reduction
keeps the term typed at a joinable type (clause (3), `RedAStar.inf_env`): so a typed term whose
erasure reduces to `w` reduces by annotated steps to a typed term whose erasure is that of `w`
(`Inf.typedReduct`). For a type, the annotations at its root are removed, since the term under an
annotation by a universe is itself a type (`KType.stripAnn`), which gives a type of K₀ or K₁,
joinable with the original and not an annotation, with the erasure of `w` (`KType.typedReduct`).
The typing of its components is then the inversion of the inference rule for its form
(`Inf.pi_inv` and the like).
-/

@[expose] public section

namespace Eigenius

open Term

variable {U : Nat} {k1 : Bool}

/-- The term under the annotations at the root of a type is a type. -/
theorem KType.stripAnn {E : Env} {S : RuleSet} (hS : S.Stable) (hL : S.LevelCompat)
    {Γ : Ctx} : ∀ {A : Term}, KType E S U k1 Γ A → KType E S U k1 Γ A.stripAnn
  | .ann u V, ⟨D, ℓ, hD, hDℓ, hℓ⟩ => by
    obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv hD
    rw [stripAnn_ann]
    exact KType.stripAnn hS hL (Chk.ktype_of_sort hS hL hchk hDℓ hℓ)
  | .bvar _, h | .sort _, h | .const _ _, h | .pi _ _, h | .lam _ _, h | .app _ _, h
  | .sigma _ _, h | .pair _ _, h | .fst _, h | .snd _, h | .ident _ _ _, h | .refl _, h
  | .jelim _ _ _ _ _, h => h

/-- Annotated steps over an environment are definitional equalities. -/
theorem RedAStar.defEq_env {E : Env} {Γ : Ctx} {m : Bool} {t t' : Term}
    (h : RedAStar E E.rules U k1 E.RulesA Γ m t t') : E.rules.DefEq t t' := by
  induction h with
  | refl => exact RuleSet.DefEq.refl _
  | tail _ hst ih => exact ih.trans (Env.rules_stable E) (Env.rules_levelCompat E) hst.defEq_env

/-- `lem:checking-typed-reducts`, the reduct: a term that infers a type, whose erasure reduces to
`w`, reduces by annotated steps to a term with the erasure of `w` that infers a joinable type. -/
theorem Inf.typedReduct {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {t T w : Term}
    (h : Inf E' E'.rules U k1 Γ t T) (hred : E.rules.RedStar t.erase w) :
    ∃ t' T', RedAStar E' E'.rules U k1 E'.RulesA Γ true t t' ∧ t'.erase = w.erase ∧
      Inf E' E'.rules U k1 Γ t' T' ∧ E'.rules.DefEq T' T := by
  have hE := h₀.wf.closedTypes
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have he := RuleSet.RedStar.ered (Env.rules_eraseCompat E) hred
  rw [erase_erase] at he
  generalize w.erase = v at he ⊢
  induction he with
  | refl => exact ⟨t, T, .refl, rfl, h, RuleSet.DefEq.refl _⟩
  | tail _ hv ih =>
    obtain ⟨t₁, T₁, ht₁, he₁, hinf₁, hT₁⟩ := ih
    obtain ⟨x, hx, rfl⟩ := hv
    rw [← he₁] at hx
    obtain ⟨t₂, ht₂, he₂⟩ := Inf.lift_env hW h₀ hK hB hI hΓ hinf₁ hx
    obtain ⟨T₂, hinf₂, hT₂⟩ := RedAStar.inf_env hE hK hB hI hΓ hinf₁ ht₂
    exact ⟨t₂, T₂, ht₁.trans ht₂, he₂, hinf₂, hT₂.trans hS hL hT₁⟩

/-- `lem:checking-typed-reducts`: a type of K₀ or K₁ whose erasure reduces to `w` is joinable
with a type that is not an annotation and has the erasure of `w`. -/
theorem KType.typedReduct {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {A w : Term}
    (hA : KType E' E'.rules U k1 Γ A) (hred : E.rules.RedStar A.erase w) :
    ∃ A', KType E' E'.rules U k1 Γ A' ∧ E'.rules.DefEq A' A ∧ A'.erase = w.erase ∧
      ∀ a V, A' ≠ ann a V := by
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  obtain ⟨D, ℓ, hD, hDℓ, hℓ⟩ := hA
  obtain ⟨t', T', ht', he', hinf, hT'⟩ := Inf.typedReduct hW h₀ hK hB hI hΓ hD hred
  have hK' : KType E' E'.rules U k1 Γ t' := ⟨T', ℓ, hinf, hT'.trans hS hL hDℓ, hℓ⟩
  refine ⟨t'.stripAnn, KType.stripAnn hS hL hK', ?_, by rw [erase_stripAnn, he'],
    stripAnn_not_ann t'⟩
  exact (RuleSet.DefEq.stripAnn t').symm.trans hS hL (RedAStar.defEq_env ht').symm

end Eigenius
