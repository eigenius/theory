module

public import EigeniusTheory.TypeTheory.Completeness

/-!
# Validity in K₀ and K₁

Chapter 2, Section 2.9.3 (the convention of `def:mltt-k0` that every type entering a derivation
is accompanied by its well-formedness derivation, applied to inferred types).

In a well-formed context, over an environment whose declared types are types, the type inferred
for a term is a type (`Inf.valid`): the rules whose conclusion names a new type, `Inf-Lam`,
`Inf-App`, the projections, and `Id-E`, form it from types that their premises carry, by
`Π-F`, substitution of the argument, or application of the motive. Subject reduction, sort
agreement, and the stratified model use it for the types they infer. The module also weakens
subsumptions and types by whole contexts.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-- Inversion of Rule `Sort`. -/
theorem Inf.sort_inv {Γ : Ctx} {ℓ : Level} {D : Term} (h : Inf E S U k1 Γ (Term.sort ℓ) D) :
    ℓ.WF U ∧ D = Term.sort (.succ ℓ) := by
  cases h with
  | sort hℓ => exact ⟨hℓ, rfl⟩

/-- Inversion of `Π-F` at the level: the universe a `Π`-type infers is well formed. -/
theorem Inf.pi_sort_wf {Γ : Ctx} {A B : Term} {ℓ : Level}
    (h : Inf E S U k1 Γ (Term.pi A B) (Term.sort ℓ)) : ℓ.WF U := by
  cases h with
  | piF _ hC₁ _ hC₂ => exact ⟨Env.TypeSort.levelWF hC₁, Env.TypeSort.levelWF hC₂⟩

theorem Inf.sigma_sort_wf {Γ : Ctx} {A B : Term} {ℓ : Level}
    (h : Inf E S U k1 Γ (Term.sigma A B) (Term.sort ℓ)) : ℓ.WF U := by
  cases h with
  | sigmaF _ hC₁ _ hC₂ => exact ⟨Env.TypeSort.levelWF hC₁, Env.TypeSort.levelWF hC₂⟩

/-- The motive of `Id-E` applied to an endpoint and a proof is a type: the motive infers a type
that reduces to `Π y:A. Id A a y → Sort v`, and the two applications infer `Sort v`. -/
theorem Inf.jMotive_app (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {C T A a b p : Term}
    {v ℓ : Level} (hC : Inf E S U k1 Γ C T)
    (hT : S.DefEq T (Term.pi A (Term.pi (Term.ident A.lift a.lift (Term.bvar 0)) (Term.sort v))))
    (hM : Inf E S U k1 Γ (Term.pi A (Term.pi (Term.ident A.lift a.lift (Term.bvar 0))
      (Term.sort v))) (Term.sort ℓ))
    (hb : Chk E S U k1 Γ b A) (hp : Chk E S U k1 Γ p (Term.ident A a b)) :
    KType E S U k1 Γ (Term.app (Term.app C b) p) := by
  obtain ⟨hA, hInner, -⟩ := Inf.pi_inv hM
  obtain ⟨ℓ', hInner'⟩ := KType.pi_sort hInner
  obtain ⟨-, hSort, -⟩ := Inf.pi_inv hInner'
  obtain ⟨D, -, hD, -⟩ := hSort
  obtain ⟨hv, -⟩ := Inf.sort_inv hD
  obtain ⟨-, ha, -, -⟩ := Inf.ident_inv (KType.ident_sort (Chk.ktype hp))
  have hCb : Inf E S U k1 Γ (Term.app C b)
      ((Term.pi (Term.ident A.lift a.lift (Term.bvar 0)) (Term.sort v)).inst (Term.ann b A)) :=
    .infApp hC hT hM hb
  have hN : (Term.pi (Term.ident A.lift a.lift (Term.bvar 0)) (Term.sort v)).inst
      (Term.ann b A) = Term.pi (Term.ident A a (Term.ann b A)) (Term.sort v) := by
    simp [inst, Term.lift, inst_liftN]
  rw [hN] at hCb
  have hannb : Inf E S U k1 Γ (Term.ann b A) A := Chk.inf_ann hb
  have hIdb : KType E S U k1 Γ (Term.ident A a (Term.ann b A)) :=
    KType.ident hA ha (Inf.chk_self hannb hA)
  obtain ⟨ℓN, hNℓ⟩ := KType.pi_sort (KType.pi hIdb (KType.sort hv))
  have hp' : Chk E S U k1 Γ p (Term.ident A a (Term.ann b A)) := Chk.conv' hS hL hp
    (RuleSet.DefEq.ident (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
      (RuleSet.DefEq.of_erase_eq rfl)) hIdb
  exact ⟨_, v, .infApp hCb (RuleSet.DefEq.refl _) hNℓ hp', .sort (RuleSet.DefEq.refl _) hv⟩

/-! ### Weakening by a whole context -/

theorem SubK.weakenMany (hE : E.ClosedTypes) {Γ₁ : Ctx} {A B : Term} (Γ₂ : Ctx)
    (h : SubK E S U k1 Γ₁ A B) :
    SubK E S U k1 (Γ₂ ++ Γ₁) (A.liftN Γ₂.length) (B.liftN Γ₂.length) := by
  induction Γ₂ with
  | nil => simpa using h
  | cons C Γ₂ ih =>
    have := Bidir.weakenAt hE ih (Ctx.InsertAt.zero (B := C))
    dsimp only [KJudgment.weakenTo] at this
    rw [List.cons_append, List.length_cons, liftN_succ, liftN_succ]
    exact this

theorem Chk.weakenMany (hE : E.ClosedTypes) {Γ₁ : Ctx} {a A : Term} (Γ₂ : Ctx)
    (h : Chk E S U k1 Γ₁ a A) :
    Chk E S U k1 (Γ₂ ++ Γ₁) (a.liftN Γ₂.length) (A.liftN Γ₂.length) := by
  induction Γ₂ with
  | nil => simpa using h
  | cons C Γ₂ ih =>
    have := Bidir.weakenAt hE ih (Ctx.InsertAt.zero (B := C))
    dsimp only [KJudgment.weakenTo] at this
    rw [List.cons_append, List.length_cons, liftN_succ, liftN_succ]
    exact this

theorem KType.weakenMany (hE : E.ClosedTypes) {Γ₁ : Ctx} {A : Term} (Γ₂ : Ctx)
    (h : KType E S U k1 Γ₁ A) : KType E S U k1 (Γ₂ ++ Γ₁) (A.liftN Γ₂.length) := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := h
  exact ⟨_, _, Inf.weakenMany hE Γ₂ hD, hDℓ.liftN Γ₂.length 0⟩

/-! ### Validity -/

/-- The statement of validity by judgment shape: in a well-formed context, an inferred type is
a type. -/
def KJudgment.ValidMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .inf Γ _ A => KWfCtx E S U k1 Γ → KType E S U k1 Γ A
  | _ => True

theorem Bidir.validMotive (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) {j : KJudgment} (h : Bidir E S U k1 j) : j.ValidMotive E S U k1 := by
  induction h with
  | var hi => intro hΓ; exact hΓ.lookup hE hi
  | sort hℓ => intro _; exact KType.sort hℓ
  | const hc _ hls => intro _; exact KType.const hE hK hc hls
  | piF _ hC₁ _ hC₂ _ _ =>
    intro _; exact KType.sort ⟨Env.TypeSort.levelWF hC₁, Env.TypeSort.levelWF hC₂⟩
  | infLam hA hC _ _ ihb =>
    intro hΓ
    exact KType.pi ⟨_, _, hA, hC⟩ (ihb (hΓ.cons ⟨_, _, hA, hC⟩))
  | infApp _ _ hPi ha _ _ _ =>
    intro _
    exact KType.subst₀ hE (Inf.pi_inv hPi).2.1 (Chk.inf_ann ha)
  | sigmaF _ hC₁ _ hC₂ _ _ =>
    intro _; exact KType.sort ⟨Env.TypeSort.levelWF hC₁, Env.TypeSort.levelWF hC₂⟩
  | infFst _ _ hSig _ _ => intro _; exact (Inf.sigma_inv hSig).1
  | infSnd hp hC hSig _ _ =>
    intro _
    exact KType.subst₀ hE (Inf.sigma_inv hSig).2.1 (.infFst hp hC hSig)
  | idF _ _ _ _ _ _ _ => intro _; exact KType.sort trivial
  | infJ hC hT hM _ _ hb hp _ _ _ _ _ _ => intro _; exact Inf.jMotive_app hS hL hC hT hM hb hp
  | infAnn hA hC _ _ _ => intro _; exact ⟨_, _, hA, hC⟩
  | recEmptyF _ hw => intro _; exact KType.sort hw
  | recConsF _ hA hC₁ _ _ _ _ _ ihR =>
    intro hΓ
    obtain ⟨_, _, hD, -⟩ := ihR (hΓ.cons ⟨_, _, hA, hC₁⟩)
    exact KType.sort (Inf.sort_inv hD).1
  | infProj hk hr hCR hRs hR hf _ _ =>
    intro _
    obtain ⟨fs, rfl, hnd⟩ := Term.IsRecTy.exists_mkRecTy hR
    exact Inf.recFieldType?_ktype hE hnd hRs (fun k B hk' ↦ .infProj hk hr hCR hRs hR hk') hf
  | _ => trivial

/-- Validity: in a well-formed context, the type inferred for a term is a type. -/
theorem Inf.valid (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable) (hL : S.LevelCompat)
    {Γ : Ctx} {a A : Term} (hΓ : KWfCtx E S U k1 Γ) (h : Inf E S U k1 Γ a A) :
    KType E S U k1 Γ A :=
  h.validMotive hE hK hS hL hΓ

end Eigenius
