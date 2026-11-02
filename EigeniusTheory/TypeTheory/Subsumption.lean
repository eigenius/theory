module

public import EigeniusTheory.TypeTheory.Validity

/-!
# Subsumption at `Π`-types and `η`-expansion

Chapter 2, Section 2.4 (`prop:mltt-spi-eta`).

Rule `S-Π` compares the domains by joinability. A function of type `Π x:A. B` is, as the
abstraction `λ x:A'. f x`, typed at `Π x:A'. B'` for every type `A'` below `A` and every `B'`
above `B`, without `S-Π` at the outermost `Π`: the variable is subsumed into `A` and the
application into `B'`. Subsumption contravariant in the domain is thus realized by
`η`-expansion.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat}

/-- `prop:mltt-spi-eta`: `η`-expansion realizes subsumption of `Π`-types contravariant in the
domain. -/
theorem HasType.eta_of_sub (hE : E.ClosedTypes) (hT : E.TypedDecls S) {Γ : Ctx}
    {f A B A' B' : Term} {ℓ : Level} (hf : HasType E S U Γ f (pi A B))
    (hA : Sub E S U Γ A' A) (hB : Sub E S U (A' :: Γ) B B')
    (hB' : HasType E S U (A' :: Γ) B' (sort ℓ)) :
    HasType E S U Γ (lam A' (app f.lift (bvar 0))) (pi A' B') := by
  obtain ⟨ℓ₁, ℓ₂, hA', hAty⟩ := hA.valid hE hT
  have hΓ' : WfCtx E S U (A' :: Γ) := .ext hA'
  have hx : HasType E S U (A' :: Γ) (bvar 0) A.lift :=
    .sub (.var hΓ' .zero) (hA.weaken₀ hE hA') (hAty.weaken₀ hE hA')
  have hfx : HasType E S U (A' :: Γ) (app f.lift (bvar 0)) B := by
    have h := Derivable.piE (hf.weaken₀ hE hA') hx
    rwa [instN_bvar0] at h
  exact .piI (.sub hfx hB hB')

end Eigenius
