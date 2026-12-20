module

public import EigeniusTheory.Checking.Conversion
public import EigeniusTheory.Checking.TypedReducts
public import EigeniusTheory.Checking.GraphTypes

/-!
# Deciding inference, checking, and subsumption

Chapter 6, Sections 6.6 and 6.7 (`def:checking-alg`, `thm:checking-sound`, `fig:checking-alg-kg`,
`prop:checking-kg`).

The algorithmic systems 𝒜₀ and 𝒜₁ (`Alg`, with `k1` selecting the fragment) read every premise
`C ≡ Π x:A. B` of K₀ and K₁ through the weak-head normal form that a weak-head normalization
strategy computes for `C`, and they keep the types of their judgments without annotations: a
type taken from the term is erased, and a term substituted into a type is erased. Their contexts
are the erasures of the contexts of K₀ and K₁. The conversion premises are definitional
equalities of the rule set over which the strategy reduces, which the conversion test decides
(`ConvRun.correct`).

Soundness (`Alg.sound`, `thm:checking-sound`): over an environment `E'` annotating a well-formed
environment `E`, and with the strategy reducing over `E`, an inferred type of 𝒜ᵢ is
definitionally equal to a type that Kᵢ infers, a term that 𝒜ᵢ checks against a type checks in Kᵢ
against every type of Kᵢ definitionally equal to it, and an algorithmic subsumption between types
gives `⊑_K` between every two types of Kᵢ definitionally equal to them. Each rule of Kᵢ names a
reduct that is a type; it is the typed reduct of `lem:checking-typed-reducts` with the outermost
former of the weak-head normal form (`KType.former_of_defEq`).

𝒜₁ has the rules of Chapter 5 that K₁ has (`fig:checking-alg-kg`): `A-Chk-Sing`, `A-Chk-Join`,
`A-Class-Ent`, `A-Class-Sub`, `A-Join-I`, `A-Join-L`, and `A-Sing-Sub`. Their soundness reads a
join or a singleton through a typed reduct whose components are typed as Chapter 5 types them
(`KType.join_of_defEq`, `KType.sing_of_defEq`).
-/

@[expose] public section

namespace Eigenius

open Term

namespace Term

theorem formIdx_erase : ∀ {t : Term}, (∀ a A, t ≠ ann a A) → t.erase.formIdx = t.formIdx
  | .ann a A, h => absurd rfl (h a A)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .pi _ _, _ | .lam _ _, _ | .app _ _, _
  | .sigma _ _, _ | .pair _ _, _ | .fst _, _ | .snd _, _ | .ident _ _ _, _ | .refl _, _
  | .jelim _ _ _ _ _, _ | .recEmpty _, _ | .recCons _ _ _, _ | .rvalEmpty, _
  | .rvalCons _ _ _, _ | .proj _ _, _ => rfl

theorem not_ann_of_formIdx {t : Term} (h : t.formIdx ≠ 13) : ∀ a A, t ≠ ann a A := by
  rintro a A rfl
  exact h rfl

theorem eq_sort_of_formIdx {t : Term} (h : t.formIdx = 1) : ∃ ℓ, t = sort ℓ := by
  cases t <;> simp_all [formIdx]

theorem eq_pi_of_formIdx {t : Term} (h : t.formIdx = 3) : ∃ A B, t = pi A B := by
  cases t <;> simp_all [formIdx]

theorem eq_sigma_of_formIdx {t : Term} (h : t.formIdx = 6) : ∃ A B, t = sigma A B := by
  cases t <;> simp_all [formIdx]

theorem eq_ident_of_formIdx {t : Term} (h : t.formIdx = 10) : ∃ A a b, t = ident A a b := by
  cases t <;> simp_all [formIdx]

end Term

/-- A variable of the erasure of a context has the erasure of its type in the context. -/
theorem Ctx.Lookup.of_map_erase : ∀ {Γ : Ctx} {i : Nat} {T : Term},
    Ctx.Lookup (Γ.map erase) i T → ∃ A, Γ.Lookup i A ∧ T = A.erase
  | A :: Γ, 0, _, .zero => ⟨A.lift, .zero, (erase_liftN 1 A 0).symm⟩
  | _ :: Γ, _ + 1, _, .succ h => by
    obtain ⟨A, hA, rfl⟩ := Ctx.Lookup.of_map_erase (Γ := Γ) h
    exact ⟨A.lift, .succ hA, (erase_liftN 1 A 0).symm⟩

variable {U : Nat} {k1 : Bool}

/-- A type of K₀ or K₁ definitionally equal to a term whose reducts keep its outermost former,
which is not an annotation, is definitionally equal to a type with that outermost former
(`lem:checking-typed-reducts`, read with confluence). -/
theorem KType.former_of_defEq {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X w : Term}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X w)
    (hw : ∀ v, E.rules.RedStar w v → v.formIdx = w.formIdx) (hna : w.formIdx ≠ 13) :
    ∃ X', KType E' E'.rules U k1 Γ X' ∧ E.rules.DefEq X' w ∧ X'.formIdx = w.formIdx := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨u, v, hu, hv, huv⟩ := (RuleSet.DefEq.erase X).symm.trans hS hL h
  have hfv := hw v hv
  have hfu : u.formIdx = w.formIdx := (huv.comps).1.trans hfv
  obtain ⟨X', hX', hXX', hXe, hXna⟩ := KType.typedReduct hW h₀ hK hB hI hΓ hX hu
  refine ⟨X', hX', ((Env.AnnotatedBy.defEq hW h₀).mpr hXX').trans hS hL h, ?_⟩
  rw [← formIdx_erase hXna, hXe, formIdx_erase (not_ann_of_formIdx (hfu ▸ hna)), hfu]

theorem RuleSet.formIdx_redStar_pi {S : RuleSet} {A B v : Term} (h : S.RedStar (pi A B) v) :
    v.formIdx = (pi A B).formIdx := by
  obtain ⟨_, _, rfl, -, -⟩ := RuleSet.RedStar.pi_inv h; rfl

theorem RuleSet.formIdx_redStar_sigma {S : RuleSet} {A B v : Term} (h : S.RedStar (sigma A B) v) :
    v.formIdx = (sigma A B).formIdx := by
  obtain ⟨_, _, rfl, -, -⟩ := RuleSet.RedStar.sigma_inv h; rfl

theorem RuleSet.formIdx_redStar_ident {S : RuleSet} {A a b v : Term}
    (h : S.RedStar (ident A a b) v) : v.formIdx = (ident A a b).formIdx := by
  obtain ⟨_, _, _, rfl, -, -, -⟩ := RuleSet.RedStar.ident_inv h; rfl

/-- A type definitionally equal to a `Π`-type is definitionally equal to a typed `Π`-type with
definitionally equal components. -/
theorem KType.pi_of_defEq {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X A B : Term}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X (Term.pi A B)) :
    ∃ A' B', KType E' E'.rules U k1 Γ (Term.pi A' B') ∧ E.rules.DefEq X (Term.pi A' B') ∧
      E.rules.DefEq A' A ∧ E.rules.DefEq B' B := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', hX', hXw, hf⟩ := KType.former_of_defEq hW h₀ hK hB hI hΓ hX h
    (fun _ ↦ RuleSet.formIdx_redStar_pi) (by simp [formIdx])
  obtain ⟨A', B', rfl⟩ := eq_pi_of_formIdx hf
  obtain ⟨hA, hB'⟩ := RuleSet.DefEq.pi_inj hXw
  exact ⟨A', B', hX', h.trans hS hL hXw.symm, hA, hB'⟩

theorem KType.sigma_of_defEq {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X A B : Term}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X (Term.sigma A B)) :
    ∃ A' B', KType E' E'.rules U k1 Γ (Term.sigma A' B') ∧ E.rules.DefEq X (Term.sigma A' B') ∧
      E.rules.DefEq A' A ∧ E.rules.DefEq B' B := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', hX', hXw, hf⟩ := KType.former_of_defEq hW h₀ hK hB hI hΓ hX h
    (fun _ ↦ RuleSet.formIdx_redStar_sigma) (by simp [formIdx])
  obtain ⟨A', B', rfl⟩ := eq_sigma_of_formIdx hf
  obtain ⟨hA, hB'⟩ := RuleSet.DefEq.sigma_inj hXw
  exact ⟨A', B', hX', h.trans hS hL hXw.symm, hA, hB'⟩

theorem KType.ident_of_defEq {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X A a b : Term}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X (Term.ident A a b)) :
    ∃ A' a' b', KType E' E'.rules U k1 Γ (Term.ident A' a' b') ∧
      E.rules.DefEq X (Term.ident A' a' b') ∧
      E.rules.DefEq A' A ∧ E.rules.DefEq a' a ∧ E.rules.DefEq b' b := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', hX', hXw, hf⟩ := KType.former_of_defEq hW h₀ hK hB hI hΓ hX h
    (fun _ ↦ RuleSet.formIdx_redStar_ident) (by simp [formIdx])
  obtain ⟨A', a', b', rfl⟩ := eq_ident_of_formIdx hf
  obtain ⟨hA, ha, hb⟩ := RuleSet.DefEq.ident_inj hXw
  exact ⟨A', a', b', hX', h.trans hS hL hXw.symm, hA, ha, hb⟩

theorem RuleSet.formIdx_redStar_sort {S : RuleSet} {ℓ : Level} {v : Term}
    (h : S.RedStar (sort ℓ) v) : v.formIdx = (sort ℓ).formIdx := by
  rw [RuleSet.RedStar.sort_inv h]

/-- A type definitionally equal to a universe is definitionally equal to a universe at a
well-formed equivalent level. -/
theorem KType.sort_of_defEq {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term} {ℓ : Level}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X (Term.sort ℓ)) :
    ∃ m : Level, m.WF U ∧ m ≈ ℓ ∧ E.rules.DefEq X (Term.sort m) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', hX', hXw, hf⟩ := KType.former_of_defEq hW h₀ hK hB hI hΓ hX h
    (fun _ ↦ RuleSet.formIdx_redStar_sort) (by simp [formIdx])
  obtain ⟨m, rfl⟩ := eq_sort_of_formIdx hf
  obtain ⟨D, -, hD, -, -⟩ := hX'
  have hm : m ≈ ℓ := RuleSet.DefEq.sort_inj hXw
  exact ⟨m, (Inf.sort_inv hD).1, hm, h.trans hS hL (RuleSet.DefEq.sort (Setoid.symm hm))⟩

/-! ### The algorithmic systems -/

/-- The algorithmic systems 𝒜₀ (`k1 = false`) and 𝒜₁ (`k1 = true`) of `def:checking-alg`, over a
weak-head normalization strategy `W` and the declared types of `E'`: inference, checking, and
subsumption, with annotation-free types and premises `C ↘ w` read as `W.nf C w`. -/
inductive Alg (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) :
    KJudgment → Prop
  /-- Rule `A-Var`. -/
  | var {Γ : Ctx} {i : Nat} {A : Term} : Γ.Lookup i A → Alg E' W U k1 (.inf Γ (bvar i) A)
  /-- Rule `A-Sort`. -/
  | sort {Γ : Ctx} {ℓ : Level} : ℓ.WF U → Alg E' W U k1 (.inf Γ (sort ℓ) (sort (.succ ℓ)))
  /-- Rule `A-Const`. -/
  | const {Γ : Ctx} {c : Name} {ls : List Level} {m : Nat} {A : Term} :
      E'.type? c = some (m, A) → ls.length = m → (∀ l ∈ ls, l.WF U) →
      Alg E' W U k1 (.inf Γ (const c ls) (A.instL ls).erase)
  /-- Rule `A-Π`. -/
  | piF {Γ : Ctx} {A B C₁ C₂ : Term} {ℓ₁ ℓ₂ : Level} :
      Alg E' W U k1 (.inf Γ A C₁) → W.nf C₁ (sort ℓ₁) →
      Alg E' W U k1 (.inf (A.erase :: Γ) B C₂) → W.nf C₂ (sort ℓ₂) →
      Alg E' W U k1 (.inf Γ (pi A B) (sort (.imax ℓ₁ ℓ₂)))
  /-- Rule `A-Lam`. -/
  | infLam {Γ : Ctx} {A b B C : Term} {ℓ : Level} :
      Alg E' W U k1 (.inf Γ A C) → W.nf C (sort ℓ) →
      Alg E' W U k1 (.inf (A.erase :: Γ) b B) → Alg E' W U k1 (.inf Γ (lam A b) (pi A.erase B))
  /-- Rule `A-App`. -/
  | infApp {Γ : Ctx} {f a C A B : Term} :
      Alg E' W U k1 (.inf Γ f C) → W.nf C (pi A B) → Alg E' W U k1 (.chk Γ a A) →
      Alg E' W U k1 (.inf Γ (app f a) (B.inst a.erase))
  /-- Rule `A-Σ`. -/
  | sigmaF {Γ : Ctx} {A B C₁ C₂ : Term} {ℓ₁ ℓ₂ : Level} :
      Alg E' W U k1 (.inf Γ A C₁) → W.nf C₁ (sort ℓ₁) →
      Alg E' W U k1 (.inf (A.erase :: Γ) B C₂) → W.nf C₂ (sort ℓ₂) →
      Alg E' W U k1 (.inf Γ (sigma A B) (sort (.max ℓ₁ ℓ₂)))
  /-- Rule `A-Fst`. -/
  | infFst {Γ : Ctx} {p C A B : Term} :
      Alg E' W U k1 (.inf Γ p C) → W.nf C (sigma A B) → Alg E' W U k1 (.inf Γ (fst p) A)
  /-- Rule `A-Snd`. -/
  | infSnd {Γ : Ctx} {p C A B : Term} :
      Alg E' W U k1 (.inf Γ p C) → W.nf C (sigma A B) →
      Alg E' W U k1 (.inf Γ (snd p) (B.inst (fst p.erase)))
  /-- Rule `A-Id`. -/
  | idF {Γ : Ctx} {A a b C : Term} {ℓ : Level} :
      Alg E' W U k1 (.inf Γ A C) → W.nf C (sort ℓ) →
      Alg E' W U k1 (.chk Γ a A.erase) → Alg E' W U k1 (.chk Γ b A.erase) →
      Alg E' W U k1 (.inf Γ (ident A a b) (sort .zero))
  /-- Rule `A-J`: the type of the motive reduces to `Π y:A. Π z:Id A' a' y'. Sort v` with
  `A' ≡ A`, `a'` the base point of the term, and `y'` the bound variable. -/
  | infJ {Γ : Ctx} {a C d b p T A T₁ T₂ T₃ A' a' y' : Term} {v : Level} :
      Alg E' W U k1 (.inf Γ C T) → W.nf T (pi A T₁) → W.nf T₁ (pi T₂ T₃) →
      W.nf T₂ (ident A' a' y') → W.nf T₃ (sort v) → S.DefEq A' A.lift →
      S.DefEq y' (bvar 0) → Alg E' W U k1 (.chk Γ a A) → S.DefEq a' a.erase.lift →
      Alg E' W U k1 (.chk Γ d (app (app C.erase a.erase) (refl a.erase))) →
      Alg E' W U k1 (.chk Γ b A) → Alg E' W U k1 (.chk Γ p (ident A a.erase b.erase)) →
      Alg E' W U k1 (.inf Γ (jelim a C d b p) (app (app C.erase b.erase) p.erase))
  /-- Rule `A-Ann`. -/
  | infAnn {Γ : Ctx} {a A C : Term} {ℓ : Level} :
      Alg E' W U k1 (.inf Γ A C) → W.nf C (sort ℓ) → Alg E' W U k1 (.chk Γ a A.erase) →
      Alg E' W U k1 (.inf Γ (ann a A) A.erase)
  /-- Rule `A-Chk-Lam`. -/
  | chkLam {Γ : Ctx} {A b C A' B D : Term} {ℓ : Level} :
      W.nf C (pi A' B) → Alg E' W U k1 (.inf Γ A D) → W.nf D (sort ℓ) →
      S.DefEq A.erase A' → Alg E' W U k1 (.chk (A.erase :: Γ) b B) →
      Alg E' W U k1 (.chk Γ (lam A b) C)
  /-- Rule `A-Chk-Pair`. -/
  | chkPair {Γ : Ctx} {a b C A B : Term} :
      W.nf C (sigma A B) → Alg E' W U k1 (.chk Γ a A) →
      Alg E' W U k1 (.chk Γ b (B.inst a.erase)) → Alg E' W U k1 (.chk Γ (pair a b) C)
  /-- Rule `A-Chk-Refl`. -/
  | chkRefl {Γ : Ctx} {a C A x y : Term} :
      W.nf C (ident A x y) → Alg E' W U k1 (.chk Γ a A) → S.DefEq x a.erase → S.DefEq a.erase y →
      Alg E' W U k1 (.chk Γ (refl a) C)
  /-- Rule `A-Chk-Sub`. -/
  | chkSub {Γ : Ctx} {a A B : Term} :
      Alg E' W U k1 (.inf Γ a A) → Alg E' W U k1 (.sub Γ A B) → Alg E' W U k1 (.chk Γ a B)
  /-- Rule `A-Sub-Conv`. -/
  | subConv {Γ : Ctx} {A B : Term} : S.DefEq A B → Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Sub-Cum`. -/
  | subCum {Γ : Ctx} {A B : Term} {m n : Level} :
      W.nf A (sort m) → W.nf B (sort n) → m.CumLe n → Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Sub-Π`, in 𝒜₁. -/
  | subPi {Γ : Ctx} {A B A₁ B₁ A₂ B₂ : Term} :
      k1 = true → W.nf A (pi A₁ B₁) → W.nf B (pi A₂ B₂) → S.DefEq A₁ A₂ →
      Alg E' W U k1 (.sub (A₂ :: Γ) B₁ B₂) → Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Chk-Sing` (`fig:checking-alg-kg`). -/
  | chkSing {Γ : Ctx} {a C T b : Term} {s : Name} {l : Level} :
      k1 = true → W.nf C (mkSing s l T b) → E'.KGSing E'.rules s →
      Alg E' W U k1 (.chk Γ a T) → S.DefEq a.erase b → Alg E' W U k1 (.chk Γ a C)
  /-- Rule `A-Chk-Join`. -/
  | chkJoin {Γ : Ctx} {a C T T₁ T₂ : Term} {j : Name} {l : Level} :
      k1 = true → W.nf C (mkJoin j l T₁ T₂) → E'.KGJoin E'.rules j → (T = T₁ ∨ T = T₂) →
      Alg E' W U k1 (.chk Γ a T) → Alg E' W U k1 (.chk Γ a C)
  /-- Rule `A-Class-Ent`. -/
  | subClassEnt {Γ : Ctx} {A B : Term} {C e : Name} :
      k1 = true → W.nf A (const C []) → W.nf B (const e []) → E'.KGClass E'.rules C e →
      Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Class-Sub`. -/
  | subClassSub {Γ : Ctx} {A B : Term} {C D : Name} :
      k1 = true → W.nf A (const C []) → W.nf B (const D []) → E'.KGAnc E'.rules C D →
      Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Join-I`. -/
  | subJoinI {Γ : Ctx} {A B T T₁ T₂ : Term} {j : Name} {l : Level} :
      k1 = true → W.nf B (mkJoin j l T₁ T₂) → E'.KGJoin E'.rules j → (T = T₁ ∨ T = T₂) →
      Alg E' W U k1 (.sub Γ A T) → Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Join-L`, into a graph type. -/
  | subJoinL {Γ : Ctx} {A B T₁ T₂ : Term} {j c : Name} {l : Level} {ls : List Level}
      {as : List Term} :
      k1 = true → W.nf A (mkJoin j l T₁ T₂) → E'.KGJoin E'.rules j →
      W.nf B (mkApp (const c ls) as) → E'.KGConst E'.rules c →
      Alg E' W U k1 (.sub Γ T₁ B) → Alg E' W U k1 (.sub Γ T₂ B) → Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Sing-Sub`, into a graph type. -/
  | subSing {Γ : Ctx} {A B T b : Term} {s c : Name} {l : Level} {ls : List Level}
      {as : List Term} :
      k1 = true → W.nf A (mkSing s l T b) → E'.KGSing E'.rules s →
      W.nf B (mkApp (const c ls) as) → E'.KGConst E'.rules c →
      Alg E' W U k1 (.sub Γ T B) → Alg E' W U k1 (.sub Γ A B)

/-- The statement of soundness, by judgment shape, for contexts whose erasure is the context of
the algorithmic judgment. -/
def Alg.SoundMotive (E' : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .inf Γₐ a T => ∀ Γ : Ctx, Γₐ = Γ.map erase → KWfCtx E' E'.rules U k1 Γ →
      ∃ A, Inf E' E'.rules U k1 Γ a A ∧ S.DefEq A T
  | .chk Γₐ a T => ∀ Γ : Ctx, Γₐ = Γ.map erase → KWfCtx E' E'.rules U k1 Γ →
      ∀ A, KType E' E'.rules U k1 Γ A → S.DefEq A T → Chk E' E'.rules U k1 Γ a A
  | .sub _ T T' => ∀ Γ : Ctx, KWfCtx E' E'.rules U k1 Γ → ∀ A B,
      KType E' E'.rules U k1 Γ A → KType E' E'.rules U k1 Γ B → S.DefEq A T → S.DefEq B T' →
      SubK E' E'.rules U k1 Γ A B

/-- `thm:checking-sound`: over an environment `E'` annotating a well-formed environment `E`, with
a strategy reducing over `E`, the judgments of 𝒜ᵢ are sound for Kᵢ. -/
theorem Alg.sound {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {W : E.rules.WHStrategy} {j : KJudgment} (h : Alg E' W U k1 j) :
    Alg.SoundMotive E' E.rules U k1 j := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have toK : ∀ {a b : Term}, E.rules.DefEq a b → E'.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mp h
  have red : ∀ {t w : Term}, W.nf t w → E.rules.DefEq t w :=
    fun h ↦ RuleSet.DefEq.of_redStar (W.red h)
  have er : ∀ t : Term, E.rules.DefEq t t.erase := RuleSet.DefEq.erase
  induction h with
  | var hl =>
    intro Γ hΓe _
    subst hΓe
    obtain ⟨A, hA, rfl⟩ := Ctx.Lookup.of_map_erase hl
    exact ⟨A, .var hA, er A⟩
  | sort hℓ => intro Γ _ _; exact ⟨_, .sort hℓ, RuleSet.DefEq.refl _⟩
  | const hc hlen hls => intro Γ _ _; exact ⟨_, .const hc hlen hls, er _⟩
  | @piF Γₐ A B C₁ C₂ ℓ₁ ℓ₂ _ hC₁ _ hC₂ ihA ihB =>
    intro Γ hΓe hΓ
    obtain ⟨D₁, hD₁, hD₁e⟩ := ihA Γ hΓe hΓ
    obtain ⟨m₁, hm₁, hm₁e, hD₁m⟩ := KType.sort_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hD₁) (hD₁e.trans hS hL (red hC₁))
    have hAK : KType E' E'.rules U k1 Γ A := ⟨D₁, m₁, hD₁, toK hD₁m, hm₁⟩
    obtain ⟨D₂, hD₂, hD₂e⟩ := ihB (A :: Γ) (by simp [hΓe]) (hΓ.cons hAK)
    obtain ⟨m₂, hm₂, hm₂e, hD₂m⟩ := KType.sort_of_defEq hW h₀ hK hB hI (hΓ.cons hAK)
      (Inf.valid hE hK hS' hL' (hΓ.cons hAK) hD₂) (hD₂e.trans hS hL (red hC₂))
    exact ⟨_, .piF hD₁ (toK hD₁m) hm₁ hD₂ (toK hD₂m) hm₂,
      RuleSet.DefEq.sort (Level.imax_congr hm₁e hm₂e)⟩
  | @sigmaF Γₐ A B C₁ C₂ ℓ₁ ℓ₂ _ hC₁ _ hC₂ ihA ihB =>
    intro Γ hΓe hΓ
    obtain ⟨D₁, hD₁, hD₁e⟩ := ihA Γ hΓe hΓ
    obtain ⟨m₁, hm₁, hm₁e, hD₁m⟩ := KType.sort_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hD₁) (hD₁e.trans hS hL (red hC₁))
    have hAK : KType E' E'.rules U k1 Γ A := ⟨D₁, m₁, hD₁, toK hD₁m, hm₁⟩
    obtain ⟨D₂, hD₂, hD₂e⟩ := ihB (A :: Γ) (by simp [hΓe]) (hΓ.cons hAK)
    obtain ⟨m₂, hm₂, hm₂e, hD₂m⟩ := KType.sort_of_defEq hW h₀ hK hB hI (hΓ.cons hAK)
      (Inf.valid hE hK hS' hL' (hΓ.cons hAK) hD₂) (hD₂e.trans hS hL (red hC₂))
    exact ⟨_, .sigmaF hD₁ (toK hD₁m) hm₁ hD₂ (toK hD₂m) hm₂,
      RuleSet.DefEq.sort (Level.max_congr hm₁e hm₂e)⟩
  | @infLam Γₐ A b B C ℓ _ hC _ ihA ihb =>
    intro Γ hΓe hΓ
    obtain ⟨D, hD, hDe⟩ := ihA Γ hΓe hΓ
    obtain ⟨m, hm, -, hDm⟩ := KType.sort_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hD) (hDe.trans hS hL (red hC))
    obtain ⟨Bk, hBk, hBke⟩ := ihb (A :: Γ) (by simp [hΓe]) (hΓ.cons ⟨D, m, hD, toK hDm, hm⟩)
    exact ⟨_, .infLam hD (toK hDm) hm hBk, RuleSet.DefEq.pi (er A) hBke⟩
  | @infApp Γₐ f a C A B _ hC _ ihf iha =>
    intro Γ hΓe hΓ
    obtain ⟨Ck, hCk, hCke⟩ := ihf Γ hΓe hΓ
    obtain ⟨A₁, B₁, hP, hCP, hA₁, hB₁⟩ := KType.pi_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hCk) (hCke.trans hS hL (red hC))
    obtain ⟨ℓ, hPℓ⟩ := KType.pi_sort hP
    obtain ⟨hA₁K, -, -⟩ := Inf.pi_inv hPℓ
    have ha := iha Γ hΓe hΓ A₁ hA₁K hA₁
    exact ⟨_, .infApp hCk (toK hCP) hPℓ ha,
      RuleSet.DefEq.inst hB₁ (er (ann a A₁) : E.rules.DefEq (ann a A₁) a.erase) 0⟩
  | @infFst Γₐ p C A B _ hC ihp =>
    intro Γ hΓe hΓ
    obtain ⟨Ck, hCk, hCke⟩ := ihp Γ hΓe hΓ
    obtain ⟨A₁, B₁, hP, hCP, hA₁, -⟩ := KType.sigma_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hCk) (hCke.trans hS hL (red hC))
    obtain ⟨ℓ, hPℓ⟩ := KType.sigma_sort hP
    exact ⟨_, .infFst hCk (toK hCP) hPℓ, hA₁⟩
  | @infSnd Γₐ p C A B _ hC ihp =>
    intro Γ hΓe hΓ
    obtain ⟨Ck, hCk, hCke⟩ := ihp Γ hΓe hΓ
    obtain ⟨A₁, B₁, hP, hCP, -, hB₁⟩ := KType.sigma_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hCk) (hCke.trans hS hL (red hC))
    obtain ⟨ℓ, hPℓ⟩ := KType.sigma_sort hP
    exact ⟨_, .infSnd hCk (toK hCP) hPℓ,
      RuleSet.DefEq.inst hB₁ (er (fst p) : E.rules.DefEq (fst p) (fst p.erase)) 0⟩
  | @idF Γₐ A a b C ℓ _ hC _ _ ihA iha ihb =>
    intro Γ hΓe hΓ
    obtain ⟨D, hD, hDe⟩ := ihA Γ hΓe hΓ
    obtain ⟨m, hm, -, hDm⟩ := KType.sort_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hD) (hDe.trans hS hL (red hC))
    have hAK : KType E' E'.rules U k1 Γ A := ⟨D, m, hD, toK hDm, hm⟩
    exact ⟨_, .idF hD (toK hDm) hm (iha Γ hΓe hΓ A hAK (er A)) (ihb Γ hΓe hΓ A hAK (er A)),
      RuleSet.DefEq.refl _⟩
  | @infJ Γₐ a C d b p T A T₁ T₂ T₃ A' a' y' v _ hT hT₁ hT₂ hT₃ hA'A hy' _ ha' _ _ _
      ihC iha ihd ihb ihp =>
    intro Γ hΓe hΓ
    obtain ⟨Tk, hTk, hTke⟩ := ihC Γ hΓe hΓ
    obtain ⟨Ak, Bk, hP, -, hAk, hBk⟩ := KType.pi_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hTk) (hTke.trans hS hL (red hT))
    obtain ⟨ℓP, hPℓ⟩ := KType.pi_sort hP
    obtain ⟨hAkK, hBkK, -⟩ := Inf.pi_inv hPℓ
    have hΓA := hΓ.cons hAkK
    obtain ⟨Ik, Sk, hQ, -, -, hSk⟩ := KType.pi_of_defEq hW h₀ hK hB hI hΓA hBkK
      (hBk.trans hS hL (red hT₁))
    obtain ⟨ℓQ, hQℓ⟩ := KType.pi_sort hQ
    obtain ⟨hIkK, hSkK, -⟩ := Inf.pi_inv hQℓ
    obtain ⟨v', hv, hv'e, -⟩ := KType.sort_of_defEq hW h₀ hK hB hI (hΓA.cons hIkK) hSkK
      (hSk.trans hS hL (red hT₃))
    have haK := iha Γ hΓe hΓ Ak hAkK hAk
    have hAl : KType E' E'.rules U k1 (Ak :: Γ) Ak.lift := KType.weaken₀ hE hAkK _
    have hal : Chk E' E'.rules U k1 (Ak :: Γ) a.lift Ak.lift := Bidir.weakenAt hE haK .zero
    have hvar : Chk E' E'.rules U k1 (Ak :: Γ) (bvar 0) Ak.lift := Inf.chk_self (.var .zero) hAl
    have hM : KType E' E'.rules U k1 Γ
        (Term.pi Ak (Term.pi (Term.ident Ak.lift a.lift (bvar 0)) (Term.sort v'))) :=
      KType.pi hAkK (KType.pi (KType.ident hAl hal hvar) (KType.sort hv))
    obtain ⟨ℓM, hMℓ⟩ := KType.pi_sort hM
    have hTM : E.rules.DefEq Tk
        (Term.pi Ak (Term.pi (Term.ident Ak.lift a.lift (bvar 0)) (Term.sort v'))) := by
      refine (hTke.trans hS hL (red hT)).trans hS hL (RuleSet.DefEq.pi hAk.symm ?_)
      refine (red hT₁).trans hS hL (RuleSet.DefEq.pi ((red hT₂).trans hS hL
        (RuleSet.DefEq.ident ?_ ?_ hy'))
        ((red hT₃).trans hS hL (RuleSet.DefEq.sort (Setoid.symm hv'e))))
      · exact hA'A.trans hS hL (RuleSet.DefEq.liftN hAk.symm 1 0)
      · exact ha'.trans hS hL (RuleSet.DefEq.liftN (er a).symm 1 0)
    have hrefl : Chk E' E'.rules U k1 Γ (refl a) (Term.ident Ak a a) := by
      obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ, hℓ₀⟩ := hAkK.ident haK haK
      exact .chkRefl hD₀ hD₀ℓ hℓ₀ (RuleSet.DefEq.refl _) (hAkK.ident haK haK).ident_sort haK
        (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
    have hdT := Inf.jMotive_app hS' hL' hTk (toK hTM) hMℓ haK hrefl
    have hdK := ihd Γ hΓe hΓ _ hdT (er _)
    have hbK := ihb Γ hΓe hΓ Ak hAkK hAk
    have hpK := ihp Γ hΓe hΓ (Term.ident Ak a b) (hAkK.ident haK hbK)
      (RuleSet.DefEq.ident hAk (er a) (er b))
    exact ⟨_, .infJ hTk (toK hTM) hMℓ haK hdK hbK hpK, er _⟩
  | @infAnn Γₐ a A C ℓ _ hC _ ihA iha =>
    intro Γ hΓe hΓ
    obtain ⟨D, hD, hDe⟩ := ihA Γ hΓe hΓ
    obtain ⟨m, hm, -, hDm⟩ := KType.sort_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hD) (hDe.trans hS hL (red hC))
    have ha := iha Γ hΓe hΓ A ⟨D, m, hD, toK hDm, hm⟩ (er A)
    exact ⟨A, .infAnn hD (toK hDm) hm ha, er A⟩
  | @chkLam Γₐ A b C A' B D ℓ hC _ hD hAA' _ ihA ihb =>
    intro Γ hΓe hΓ X hX hXC
    obtain ⟨Dk, hDk, hDke⟩ := ihA Γ hΓe hΓ
    obtain ⟨m, hm, -, hDm⟩ := KType.sort_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hDk) (hDke.trans hS hL (red hD))
    have hDℓ := toK hDm
    obtain ⟨A₁, B₁, hP, hXP, hA₁, hB₁⟩ := KType.pi_of_defEq hW h₀ hK hB hI hΓ hX
      (hXC.trans hS hL (red hC))
    obtain ⟨ℓP, hPℓ⟩ := KType.pi_sort hP
    obtain ⟨-, hB₁K, -⟩ := Inf.pi_inv hPℓ
    obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ, hℓ₀⟩ := hX
    have hAA₁ : E.rules.DefEq A A₁ := ((er A).trans hS hL hAA').trans hS hL hA₁.symm
    have hB₁' : KType E' E'.rules U k1 (A :: Γ) B₁ := KType.ctxConv₀ hS' hL' hB₁K (toK hAA₁.symm)
    have hb := ihb (A :: Γ) (by simp [hΓe]) (hΓ.cons ⟨Dk, m, hDk, hDℓ, hm⟩) B₁ hB₁' hB₁
    exact .chkLam hD₀ hD₀ℓ hℓ₀ (toK hXP) hPℓ hDk hDℓ hm (toK hAA₁) hb
  | @chkPair Γₐ a b C A B hC _ _ iha ihb =>
    intro Γ hΓe hΓ X hX hXC
    obtain ⟨A₁, B₁, hP, hXP, hA₁, hB₁⟩ := KType.sigma_of_defEq hW h₀ hK hB hI hΓ hX
      (hXC.trans hS hL (red hC))
    obtain ⟨ℓP, hPℓ⟩ := KType.sigma_sort hP
    obtain ⟨hA₁K, hB₁K, -⟩ := Inf.sigma_inv hPℓ
    obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ, hℓ₀⟩ := hX
    have ha := iha Γ hΓe hΓ A₁ hA₁K hA₁
    have hBa : KType E' E'.rules U k1 Γ (B₁.inst (ann a A₁)) :=
      KType.subst₀ hE hB₁K (Chk.inf_ann ha)
    have hb := ihb Γ hΓe hΓ _ hBa
      (RuleSet.DefEq.inst hB₁ (er (ann a A₁) : E.rules.DefEq (ann a A₁) a.erase) 0)
    exact .chkPair hD₀ hD₀ℓ hℓ₀ (toK hXP) hPℓ ha hb
  | @chkRefl Γₐ a C A x y hC _ hxa hay iha =>
    intro Γ hΓe hΓ X hX hXC
    obtain ⟨A₁, x₁, y₁, hP, hXP, hA₁, hx₁, hy₁⟩ := KType.ident_of_defEq hW h₀ hK hB hI hΓ hX
      (hXC.trans hS hL (red hC))
    have hPℓ := KType.ident_sort hP
    obtain ⟨hA₁K, -, -, -⟩ := Inf.ident_inv hPℓ
    obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ, hℓ₀⟩ := hX
    have ha := iha Γ hΓe hΓ A₁ hA₁K hA₁
    have hx : E.rules.DefEq x₁ a := (hx₁.trans hS hL hxa).trans hS hL (er a).symm
    have hy : E.rules.DefEq a y₁ := ((er a).trans hS hL hay).trans hS hL hy₁.symm
    exact .chkRefl hD₀ hD₀ℓ hℓ₀ (toK hXP) hPℓ ha (toK hx) (toK hy)
  | @chkSub Γₐ a A B _ _ iha ihs =>
    intro Γ hΓe hΓ X hX hXB
    obtain ⟨Ak, hAk, hAke⟩ := iha Γ hΓe hΓ
    have hsub := ihs Γ hΓ Ak X (Inf.valid hE hK hS' hL' hΓ hAk) hX hAke hXB
    obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ, hℓ₀⟩ := hX
    exact .chkSub hD₀ hD₀ℓ hℓ₀ hAk hsub
  | subConv hAB =>
    intro Γ _ X Y _ _ hXA hYB
    exact .subConv (toK ((hXA.trans hS hL hAB).trans hS hL hYB.symm))
  | subCum hA₀ hB₀ hmn =>
    intro Γ hΓ X Y hX hY hXA hYB
    obtain ⟨m', hm', hm'e, hXm⟩ := KType.sort_of_defEq hW h₀ hK hB hI hΓ hX
      (hXA.trans hS hL (red hA₀))
    obtain ⟨n', hn', hn'e, hYn⟩ := KType.sort_of_defEq hW h₀ hK hB hI hΓ hY
      (hYB.trans hS hL (red hB₀))
    exact .subCum (toK hXm) (toK hYn) (((Level.CumLe.of_equiv hm'e).trans hmn).trans
      (Level.CumLe.of_equiv (Setoid.symm hn'e))) hm' hn'
  | @subPi Γₐ A B A₁ B₁ A₂ B₂ hk hA₀ hB₀ h12 _ ih =>
    intro Γ hΓ X Y hX hY hXA hYB
    obtain ⟨P₁, Q₁, hP, hXP, hP₁, hQ₁⟩ := KType.pi_of_defEq hW h₀ hK hB hI hΓ hX
      (hXA.trans hS hL (red hA₀))
    obtain ⟨P₂, Q₂, hP', hYP, hP₂, hQ₂⟩ := KType.pi_of_defEq hW h₀ hK hB hI hΓ hY
      (hYB.trans hS hL (red hB₀))
    obtain ⟨ℓ, hPℓ⟩ := KType.pi_sort hP
    obtain ⟨ℓ', hPℓ'⟩ := KType.pi_sort hP'
    obtain ⟨-, hQ₁K, -⟩ := Inf.pi_inv hPℓ
    obtain ⟨hP₂K, hQ₂K, -⟩ := Inf.pi_inv hPℓ'
    have h12' : E.rules.DefEq P₁ P₂ := (hP₁.trans hS hL h12).trans hS hL hP₂.symm
    have hQ₁' : KType E' E'.rules U k1 (P₂ :: Γ) Q₁ := KType.ctxConv₀ hS' hL' hQ₁K (toK h12')
    have hs := ih (P₂ :: Γ) (hΓ.cons hP₂K) Q₁ Q₂ hQ₁' hQ₂K hQ₁ hQ₂
    exact .subPi hk (toK hXP) (toK hYP) hPℓ hPℓ' (toK h12') hs

  | @chkSing Γₐ a C T b s l hk hn hs _ hab ih =>
    intro Γ hΓe hΓ X hX hXC
    obtain ⟨l', T', b', hXs, hT'T, hb'b, hT', hb', hl'⟩ :=
      KType.sing_of_defEq hW h₀ hK hB hI hΓ hX (hXC.trans hS hL (red hn)) hs
    have ha := ih Γ hΓe hΓ T' (Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl') hT'T
    obtain ⟨D, ℓ, hD, hDℓ, hℓ⟩ := hX
    have hb'a : E.rules.DefEq b' a := (hb'b.trans hS hL hab.symm).trans hS hL (er a).symm
    exact .chkSing hk hD hDℓ hℓ (toK (hXs.trans hS hL (RuleSet.DefEq.app (RuleSet.DefEq.refl _)
      hb'a))) hs hl' hT' ha
  | chkJoin hk hn hj hT _ ih =>
    intro Γ hΓe hΓ X hX hXC
    obtain ⟨l', A', B', hXj, hA', hB', hA'K, hB'K, hl'⟩ :=
      KType.join_of_defEq hW h₀ hK hB hI hΓ hX (hXC.trans hS hL (red hn)) hj
    obtain ⟨D, ℓ, hD, hDℓ, hℓ⟩ := hX
    rcases hT with rfl | rfl
    · exact .chkJoin hk hD hDℓ hℓ (toK hXj) hj hl' hA'K hB'K (.inl rfl)
        (ih Γ hΓe hΓ A' (Chk.ktype_of_sort hS' hL' hA'K (RuleSet.DefEq.refl _) hl') hA')
    · exact .chkJoin hk hD hDℓ hℓ (toK hXj) hj hl' hA'K hB'K (.inr rfl)
        (ih Γ hΓe hΓ B' (Chk.ktype_of_sort hS' hL' hB'K (RuleSet.DefEq.refl _) hl') hB')
  | subClassEnt hk hA₀ hB₀ hc =>
    intro Γ _ X Y _ _ hXA hYB
    exact .subClassEnt hk (toK (hXA.trans hS hL (red hA₀))) (toK (hYB.trans hS hL (red hB₀))) hc
  | subClassSub hk hA₀ hB₀ hc =>
    intro Γ _ X Y _ _ hXA hYB
    exact .subClassSub hk (toK (hXA.trans hS hL (red hA₀))) (toK (hYB.trans hS hL (red hB₀))) hc
  | subJoinI hk hn hj hT _ ih =>
    intro Γ hΓ X Y hX hY hXA hYB
    obtain ⟨l', A', B', hYj, hA', hB', hA'K, hB'K, hl'⟩ :=
      KType.join_of_defEq hW h₀ hK hB hI hΓ hY (hYB.trans hS hL (red hn)) hj
    rcases hT with rfl | rfl
    · exact .subJoinI hk (toK hYj) hj hl' hA'K hB'K (.inl rfl)
        (ih Γ hΓ X A' hX (Chk.ktype_of_sort hS' hL' hA'K (RuleSet.DefEq.refl _) hl') hXA hA')
    · exact .subJoinI hk (toK hYj) hj hl' hA'K hB'K (.inr rfl)
        (ih Γ hΓ X B' hX (Chk.ktype_of_sort hS' hL' hB'K (RuleSet.DefEq.refl _) hl') hXA hB')
  | subJoinL hk hnA hj hnB hc _ _ ih₁ ih₂ =>
    intro Γ hΓ X Y hX hY hXA hYB
    obtain ⟨l', A', B', hXj, hA', hB', hA'K, hB'K, hl'⟩ :=
      KType.join_of_defEq hW h₀ hK hB hI hΓ hX (hXA.trans hS hL (red hnA)) hj
    exact .subJoinL hk (toK hXj) hj hl' hA'K hB'K (toK (hYB.trans hS hL (red hnB))) hc
      (ih₁ Γ hΓ A' Y (Chk.ktype_of_sort hS' hL' hA'K (RuleSet.DefEq.refl _) hl') hY hA' hYB)
      (ih₂ Γ hΓ B' Y (Chk.ktype_of_sort hS' hL' hB'K (RuleSet.DefEq.refl _) hl') hY hB' hYB)
  | subSing hk hnA hs hnB hc _ ih =>
    intro Γ hΓ X Y hX hY hXA hYB
    obtain ⟨l', T', b', hXs, hT'T, -, hT', hb', hl'⟩ :=
      KType.sing_of_defEq hW h₀ hK hB hI hΓ hX (hXA.trans hS hL (red hnA)) hs
    exact .subSing hk (toK hXs) hs hl' hT' hb' (toK (hYB.trans hS hL (red hnB))) hc
      (ih Γ hΓ T' Y (Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl') hY hT'T hYB)

end Eigenius
