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
annotation by a universe, or by `Class` in K₁ (`Chk.ktype_of_cls`), is itself a type
(`KType.stripAnn`), which gives a type of K₀ or K₁, joinable with the original and not an
annotation, with the erasure of `w` (`KType.typedReduct`).
The typing of its components is then the inversion of the inference rule for its form
(`Inf.pi_inv` and the like).
-/

@[expose] public section

namespace Eigenius

open Term

variable {U : Nat} {k1 : Bool}

/-- Inversion of `⊑_K` at `Class`: only `Class` lies below `Class` (`def:kg-class-type`). -/
theorem SubK.cls_inv {E : Env} {S : RuleSet} (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {A B : Term} {cls : Name} (h : SubK E S U k1 Γ A B) (hc : E.KGCls S cls)
    (hB : S.DefEq B (const cls [])) : S.DefEq A (const cls []) := by
  have hne : ∀ {T : Term} (hd : Head), head? T = some hd → hd ≠ .const cls →
      (∀ c', hd = .const c' → S.arity c' = none) → S.DefEq B T → False :=
    fun _ hT hd hno hBT ↦ RuleSet.DefEq.const_ne_former hc.arity hT hd hno (hB.symm.trans hS hL hBT)
  cases h with
  | subConv hAB => exact hAB.trans hS hL hB
  | subCum _ hBn _ _ _ => exact (hne .sort rfl nofun nofun hBn).elim
  | subPi _ _ hBp _ _ _ _ => exact (hne .pi rfl nofun nofun hBp).elim
  | subClassEnt _ _ hBe hC =>
    exact (hC.kgConst_entity.ne_cls hc
      (RuleSet.DefEq.const_name_eq (hBe.symm.trans hS hL hB) hC.arity_entity hc.arity)).elim
  | subClassSub _ _ hBD hC =>
    exact (hC.kgConst_right.ne_cls hc
      (RuleSet.DefEq.const_name_eq (hBD.symm.trans hS hL hB) hC.arity_right hc.arity)).elim
  | subJoinI _ hBj hj _ _ _ _ _ =>
    exact absurd (hBj.symm.trans hS hL hB) (RuleSet.DefEq.mkApp_two_ne_const hj.arity hc.arity)
  | subJoinL _ _ _ _ _ _ hG _ _ => exact absurd hB (hG.ne_cls hS hL hc)
  | subSing _ _ _ _ _ _ hG _ => exact absurd hB (hG.ne_cls hS hL hc)
  | subRec _ _ hBR _ hR' _ _ _ =>
    exact absurd (hBR.symm.trans hS hL hB)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const cls) (Inf.mkRecTy_isRecTy hR') rfl nofun
        (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hc.arity))
  | subClassSet _ _ hBℓ _ _ _ => exact (hne .sort rfl nofun nofun hBℓ).elim
  | subClassVar _ hC _ _ _ hBe =>
    exact (hC.kgConst_entity.ne_cls hc
      (RuleSet.DefEq.const_name_eq (hBe.symm.trans hS hL hB) hC.arity_entity hc.arity)).elim
  | subRef _ hr _ _ _ hBr _ _ _ hcs' _ _ _ _ _ _ =>
    exact absurd (hBr.symm.trans hS hL hB)
      (RuleSet.DefEq.mkRefs_ne_const hr.arity hc.arity hcs')

/-- A term checked against `Class` is a type: it is a declared class, a type in `Set`, or it
infers `Class` (`def:kg-class-type`). -/
theorem Chk.ktype_of_cls {E : Env} {S : RuleSet} (hS : S.Stable) (hL : S.LevelCompat)
    {Γ : Ctx} {A T : Term} {cls : Name} (h : Chk E S U k1 Γ A T) (hk : k1 = true)
    (hc : E.KGCls S cls) (hT : S.DefEq T (const cls [])) : KType E S U k1 Γ A := by
  have hne : ∀ {X : Term} (hd : Head), head? X = some hd → hd ≠ .const cls →
      (∀ c', hd = .const c' → S.arity c' = none) → S.DefEq T X → False :=
    fun _ hX hd hno hTX ↦ RuleSet.DefEq.const_ne_former hc.arity hX hd hno (hT.symm.trans hS hL hTX)
  cases h with
  | chkSub _ _ hA hsub => exact ⟨_, _, hA, .cls hk hc (SubK.cls_inv hS hL hsub hc hT)⟩
  | chkLam _ _ hC _ _ _ _ _ => exact (hne .pi rfl nofun nofun hC).elim
  | chkPair _ _ hC _ _ _ => exact (hne .sigma rfl nofun nofun hC).elim
  | chkRefl _ _ hC _ _ _ _ => exact (hne .ident rfl nofun nofun hC).elim
  | chkSing _ _ _ hC hs _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.mkApp_two_ne_const hs.arity hc.arity)
  | chkJoin _ _ _ hC hj _ _ _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.mkApp_two_ne_const hj.arity hc.arity)
  | chkRvalEmpty _ _ _ hC _ => exact (hne .recEmpty rfl nofun nofun hC).elim
  | chkRvalConsHit _ _ _ hC _ _ _ => exact (hne (.recCons _) rfl nofun nofun hC).elim
  | chkRvalConsExtra _ _ _ hC _ hR _ _ _ _ _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const cls) hR rfl nofun (fun _ ↦ nofun)
        (fun _ he ↦ by cases he; exact hc.arity))
  | chkClassMem _ _ _ _ hC => exact KType.const_set hC.type?_class

/-- The term under the annotations at the root of a type is a type: the term under an annotation
by a universe, or by `Class` in `K₁`, is itself a type. -/
theorem KType.stripAnn {E : Env} {S : RuleSet} (hS : S.Stable) (hL : S.LevelCompat)
    {Γ : Ctx} : ∀ {A : Term}, KType E S U k1 Γ A → KType E S U k1 Γ A.stripAnn
  | .ann u V, ⟨D, ℓ, hD, hDS⟩ => by
    obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv hD
    rw [stripAnn_ann]
    rcases hDS with ⟨hDℓ, hℓ⟩ | ⟨hk, -, cls, hc, hDc⟩
    · exact KType.stripAnn hS hL (Chk.ktype_of_sort hS hL hchk hDℓ hℓ)
    · exact KType.stripAnn hS hL (Chk.ktype_of_cls hS hL hchk hk hc hDc)
  | .bvar _, h | .sort _, h | .const _ _, h | .pi _ _, h | .lam _ _, h | .app _ _, h
  | .sigma _ _, h | .pair _ _, h | .fst _, h | .snd _, h | .ident _ _ _, h | .refl _, h
  | .jelim _ _ _ _ _, h | .recEmpty _, h | .recCons _ _ _, h | .rvalEmpty, h
  | .rvalCons _ _ _, h | .proj _ _, h => h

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
  obtain ⟨D, ℓ, hD, hDS⟩ := hA
  obtain ⟨t', T', ht', he', hinf, hT'⟩ := Inf.typedReduct hW h₀ hK hB hI hΓ hD hred
  have hK' : KType E' E'.rules U k1 Γ t' := ⟨T', ℓ, hinf, hDS.defEq_left hS hL hT'⟩
  refine ⟨t'.stripAnn, KType.stripAnn hS hL hK', ?_, by rw [erase_stripAnn, he'],
    stripAnn_not_ann t'⟩
  exact (RuleSet.DefEq.stripAnn t').symm.trans hS hL (RedAStar.defEq_env ht').symm

end Eigenius
