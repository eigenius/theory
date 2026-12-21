module

public import EigeniusTheory.TypeTheory.BidirConv
public import EigeniusTheory.TypeTheory.Validity
public import EigeniusTheory.TypeTheory.Renaming

/-!
# Types and contexts of K₀ and K₁

Chapter 2, Section 2.9.3 (the conventions of `def:mltt-k0`, and the ingredients of
`prop:mltt-k1-complete`).

A type of K₀ or K₁ is a term that infers a universe, `KType`; the conventions of `def:mltt-k0`
require every type that enters a derivation to be one. A well-formed context of K₀ or K₁,
`KWfCtx`, has every entry a type under the entries before it; the systems have no context
judgment, so the predicate is external, and the type of a variable of such a context is a type
(`KWfCtx.lookup`). Level instantiation holds for the bidirectional systems as it does for the
declarative one (`Bidir.instL`), which is how Rule `Const` reads a declaration whose type is a
type of K₀ in the empty context (`Env.KTyped`, `KType.const`). The remaining lemmas invert
`⊑_K` at a universe (`SubK.sort_inv`), compose `⊑_K` (`SubK.trans`, `lem:mltt-k1-trans`, a
lemma because the `Π`-case compares the domains by joinability; Rule `Join-I` on the right is
an inner induction on the second subsumption, and above a graph type lie only graph types,
`SubK.data_right`), read the well-formedness of a type from a checking judgment against a
universe (`Chk.ktype_of_sort`), find a type inferred by a checked term that is not an
introduction form (`Chk.inf_of_not_intro`), find the reduct named by a type whose erasure is a
`Π`-, `Σ`-, or `Id`-type under its outermost annotations (`Inf.pi_of_stripAnn` and its
companions), type the joins and singletons of Chapter 5 and the types of their formers and
eliminators (`KType.join`, `KType.sing`, `KGDecl.jcaseType_inf`, `KGDecl.singEType_inf`), and
convert every entry of a context to a definitionally equal one (`Inf.ctxConv_all`).
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-! ### Types -/

/-- `A` is a type of K₀ or K₁ in `Γ`: it infers a universe (or `Class` in K₁, `def:kg-class-type`)
(the convention of `def:mltt-k0` on the types that enter a derivation). -/
def KType (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (A : Term) : Prop :=
  ∃ D ℓ, Inf E S U k1 Γ A D ∧ E.TypeSort S U k1 D ℓ

/-- The expected type of a checking judgment is a type. -/
theorem Chk.ktype {Γ : Ctx} {a A : Term} (h : Chk E S U k1 Γ a A) : KType E S U k1 Γ A :=
  h.expected_wf

theorem KType.sort {Γ : Ctx} {ℓ : Level} (hℓ : ℓ.WF U) : KType E S U k1 Γ (Term.sort ℓ) :=
  ⟨_, _, .sort hℓ, .sort (RuleSet.DefEq.refl _) hℓ⟩

/-- Rule `Chk-Sub` with the expected type a type. -/
theorem KType.chkSub {Γ : Ctx} {a A B : Term} (hB : KType E S U k1 Γ B)
    (ha : Inf E S U k1 Γ a A) (hsub : SubK E S U k1 Γ A B) : Chk E S U k1 Γ a B := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := hB
  exact .chkSub hD hDℓ ha hsub

/-- A term that infers a type checks against it. -/
theorem Inf.chk_self {Γ : Ctx} {a A : Term} (h : Inf E S U k1 Γ a A)
    (hA : KType E S U k1 Γ A) : Chk E S U k1 Γ a A :=
  hA.chkSub h (.subConv (RuleSet.DefEq.refl _))

/-- `lem:mltt-k0-annotated` (1) with the new expected type a type. -/
theorem Chk.conv' (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {a A A' : Term}
    (h : Chk E S U k1 Γ a A) (hAA' : S.DefEq A A') (hA' : KType E S U k1 Γ A') :
    Chk E S U k1 Γ a A' := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := hA'
  exact h.conv hS hL hAA' hD hDℓ

/-- Closure of checking under `⊑_K` up to annotation, with the new expected type a type. -/
theorem Chk.sub_ann' {Γ : Ctx} {a A B : Term} (h : Chk E S U k1 Γ a A)
    (hsub : SubK E S U k1 Γ A B) (hB : KType E S U k1 Γ B) :
    Chk E S U k1 Γ (ann a A) B := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := hB
  exact h.sub_ann hsub hD hDℓ

theorem KType.weakenAt (hE : E.ClosedTypes) {Γ : Ctx} {A : Term} (h : KType E S U k1 Γ A)
    {B : Term} {Γ₁ : Ctx} {k : Nat} {Γ' : Ctx} (hW : Ctx.InsertAt B Γ₁ k Γ Γ') :
    KType E S U k1 Γ' (A.liftN 1 k) := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := h
  exact ⟨_, _, hD.weakenAt hE hW, hDℓ.liftN 1 k⟩

theorem KType.weaken₀ (hE : E.ClosedTypes) {Γ : Ctx} {A : Term} (h : KType E S U k1 Γ A)
    (B : Term) : KType E S U k1 (B :: Γ) A.lift :=
  h.weakenAt hE .zero

theorem KType.ctxConv (hS : S.Stable) (hL : S.LevelCompat) {Δ Γ : Ctx} {A A' T : Term}
    (h : KType E S U k1 (Δ ++ A :: Γ) T) (hAA' : S.DefEq A A') :
    KType E S U k1 (Δ ++ A' :: Γ) T := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := h
  obtain ⟨D', hD', hDD'⟩ := hD.ctxConv hS hL (Δ := Δ) rfl hAA'
  exact ⟨_, _, hD', hDℓ.defEq_left hS hL hDD'⟩

theorem KType.ctxConv₀ (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A A' T : Term}
    (h : KType E S U k1 (A :: Γ) T) (hAA' : S.DefEq A A') : KType E S U k1 (A' :: Γ) T :=
  h.ctxConv hS hL (Δ := []) hAA'

/-- The type of a substitution instance, by `Inf.subst₀`. -/
theorem KType.subst₀ (hE : E.ClosedTypes) {Γ : Ctx} {A B t : Term}
    (h : KType E S U k1 (A :: Γ) B) (ht : Inf E S U k1 Γ t A) :
    KType E S U k1 Γ (B.inst t) := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := h
  exact ⟨_, _, hD.subst₀ hE ht, hDℓ.inst t 0⟩

/-- `Π-F`: a `Π`-type over types is a type. -/
theorem KType.pi {Γ : Ctx} {A B : Term} (hA : KType E S U k1 Γ A)
    (hB : KType E S U k1 (A :: Γ) B) : KType E S U k1 Γ (Term.pi A B) := by
  obtain ⟨C₁, ℓ₁, h₁, hC₁⟩ := hA
  obtain ⟨C₂, ℓ₂, h₂, hC₂⟩ := hB
  exact ⟨_, _, .piF h₁ hC₁ h₂ hC₂, .sort (RuleSet.DefEq.refl _) ⟨hC₁.levelWF, hC₂.levelWF⟩⟩

theorem KType.sigma {Γ : Ctx} {A B : Term} (hA : KType E S U k1 Γ A)
    (hB : KType E S U k1 (A :: Γ) B) : KType E S U k1 Γ (Term.sigma A B) := by
  obtain ⟨C₁, ℓ₁, h₁, hC₁⟩ := hA
  obtain ⟨C₂, ℓ₂, h₂, hC₂⟩ := hB
  exact ⟨_, _, .sigmaF h₁ hC₁ h₂ hC₂, .sort (RuleSet.DefEq.refl _) ⟨hC₁.levelWF, hC₂.levelWF⟩⟩

theorem KType.ident {Γ : Ctx} {A a b : Term} (hA : KType E S U k1 Γ A)
    (ha : Chk E S U k1 Γ a A) (hb : Chk E S U k1 Γ b A) :
    KType E S U k1 Γ (Term.ident A a b) := by
  obtain ⟨C, ℓ, h, hC⟩ := hA
  exact ⟨_, _, .idF h hC ha hb, .sort (RuleSet.DefEq.refl _) trivial⟩

/-- The universe a `Π`-type infers, as the reduct premises of the rules name it. -/
theorem KType.pi_sort {Γ : Ctx} {A B : Term} (h : KType E S U k1 Γ (Term.pi A B)) :
    ∃ ℓ, Inf E S U k1 Γ (Term.pi A B) (Term.sort ℓ) := by
  obtain ⟨D, -, hD, -⟩ := h
  obtain ⟨ℓ, rfl⟩ := hD.pi_sort
  exact ⟨ℓ, hD⟩

theorem KType.sigma_sort {Γ : Ctx} {A B : Term} (h : KType E S U k1 Γ (Term.sigma A B)) :
    ∃ ℓ, Inf E S U k1 Γ (Term.sigma A B) (Term.sort ℓ) := by
  obtain ⟨D, -, hD, -⟩ := h
  obtain ⟨ℓ, rfl⟩ := hD.sigma_sort
  exact ⟨ℓ, hD⟩

theorem KType.ident_sort {Γ : Ctx} {A a b : Term} (h : KType E S U k1 Γ (Term.ident A a b)) :
    Inf E S U k1 Γ (Term.ident A a b) (Term.sort .zero) := by
  obtain ⟨D, -, hD, -⟩ := h
  obtain rfl := hD.ident_sort
  exact hD

theorem KType.recTy_sort {Γ : Ctx} {R : Term} {w : Level} (hR : R.IsRecTy w)
    (h : KType E S U k1 Γ R) : Inf E S U k1 Γ R (Term.sort (.succ (.succ w))) := by
  obtain ⟨D, -, hD, -⟩ := h
  obtain rfl := hD.recTy_sort hR
  exact hD

/-- Inversion of `Π-F`. -/
theorem Inf.pi_inv {Γ : Ctx} {A B T : Term} (h : Inf E S U k1 Γ (Term.pi A B) T) :
    KType E S U k1 Γ A ∧ KType E S U k1 (A :: Γ) B ∧ KType E S U k1 Γ (Term.pi A B) := by
  cases h with
  | piF hA hC₁ hB hC₂ =>
    exact ⟨⟨_, _, hA, hC₁⟩, ⟨_, _, hB, hC₂⟩,
      ⟨_, _, .piF hA hC₁ hB hC₂, .sort (RuleSet.DefEq.refl _) ⟨hC₁.levelWF, hC₂.levelWF⟩⟩⟩

theorem Inf.sigma_inv {Γ : Ctx} {A B T : Term} (h : Inf E S U k1 Γ (Term.sigma A B) T) :
    KType E S U k1 Γ A ∧ KType E S U k1 (A :: Γ) B ∧ KType E S U k1 Γ (Term.sigma A B) := by
  cases h with
  | sigmaF hA hC₁ hB hC₂ =>
    exact ⟨⟨_, _, hA, hC₁⟩, ⟨_, _, hB, hC₂⟩,
      ⟨_, _, .sigmaF hA hC₁ hB hC₂, .sort (RuleSet.DefEq.refl _) ⟨hC₁.levelWF, hC₂.levelWF⟩⟩⟩

theorem Inf.ident_inv {Γ : Ctx} {A a b T : Term} (h : Inf E S U k1 Γ (Term.ident A a b) T) :
    KType E S U k1 Γ A ∧ Chk E S U k1 Γ a A ∧ Chk E S U k1 Γ b A ∧
    KType E S U k1 Γ (Term.ident A a b) := by
  cases h with
  | idF hA hC ha hb =>
    exact ⟨⟨_, _, hA, hC⟩, ha, hb, ⟨_, _, .idF hA hC ha hb, .sort (RuleSet.DefEq.refl _) trivial⟩⟩

/-- Inversion of `Rec-F` for empty records. -/
theorem Inf.recEmpty_inv {Γ : Ctx} {w : Level} {T : Term}
    (h : Inf E S U k1 Γ (Term.recEmpty w) T) :
    k1 = true ∧ w.WF U ∧ T = Term.sort (.succ (.succ w)) := by
  cases h with
  | recEmptyF hk hw => exact ⟨hk, hw, rfl⟩

/-- Inversion of `Rec-F` for field extension. -/
theorem Inf.recCons_inv {Γ : Ctx} {l : Name} {A R T : Term}
    (h : Inf E S U k1 Γ (Term.recCons l A R) T) :
    ∃ u w, k1 = true ∧ T = Term.sort (.succ (.succ w)) ∧ KType E S U k1 Γ A ∧ u ≤ .succ w ∧
      (∃ C₁, Inf E S U k1 Γ A C₁ ∧ E.TypeSort S U k1 C₁ u) ∧
      Inf E S U k1 (A :: Γ) R (Term.sort (.succ (.succ w))) ∧ R.IsRecTy w ∧ l ∉ R.recLabels := by
  cases h with
  | recConsF hk hA hC₁ hu hR hRt hfresh =>
    exact ⟨_, _, hk, rfl, ⟨_, _, hA, hC₁⟩, hu, ⟨_, hA, hC₁⟩, hR, hRt, hfresh⟩

/-- Inversion of `Inf-Ann`. -/
theorem Inf.ann_inv {Γ : Ctx} {a A T : Term} (h : Inf E S U k1 Γ (ann a A) T) :
    T = A ∧ Chk E S U k1 Γ a A ∧ KType E S U k1 Γ A := by
  cases h with
  | infAnn hA hC ha => exact ⟨rfl, ha, ⟨_, _, hA, hC⟩⟩

/-! ### Well-formed contexts -/

/-- A context of K₀ or K₁ whose entries are types under the entries before them. -/
inductive KWfCtx (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : Ctx → Prop
  | nil : KWfCtx E S U k1 []
  | cons {Γ : Ctx} {A : Term} : KWfCtx E S U k1 Γ → KType E S U k1 Γ A → KWfCtx E S U k1 (A :: Γ)

theorem KWfCtx.tail {Γ : Ctx} {A : Term} (h : KWfCtx E S U k1 (A :: Γ)) : KWfCtx E S U k1 Γ := by
  cases h with
  | cons hΓ _ => exact hΓ

/-- The type of a variable of a well-formed context is a type. -/
theorem KWfCtx.lookup (hE : E.ClosedTypes) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {i : Nat}
    {A : Term} (hi : Γ.Lookup i A) : KType E S U k1 Γ A := by
  induction hi with
  | zero =>
    cases hΓ with
    | cons _ hA => exact hA.weaken₀ hE _
  | succ _ ih =>
    cases hΓ with
    | cons hΓ _ => exact (ih hΓ).weaken₀ hE _

/-! ### Level instantiation -/

/-- The judgment `j` under the level substitution `ls`. -/
def KJudgment.instL (ls : List Level) : KJudgment → KJudgment
  | .inf Γ a A => .inf (Γ.instL ls) (a.instL ls) (A.instL ls)
  | .chk Γ a A => .chk (Γ.instL ls) (a.instL ls) (A.instL ls)
  | .sub Γ A B => .sub (Γ.instL ls) (A.instL ls) (B.instL ls)

/-- Level instantiation for K₀ and K₁, as for the declarative system (`Derivable.instL`). -/
theorem Bidir.instL {U' : Nat} {ls : List Level} (hls : ∀ l ∈ ls, l.WF U') {j : KJudgment}
    (h : Bidir E S U k1 j) : Bidir E S U' k1 (j.instL ls) := by
  induction h with
  | var hi => exact .var (hi.instL ls)
  | sort _ => exact .sort (Level.WF.inst hls)
  | const hc hlen _ =>
    dsimp only [KJudgment.instL]
    simp only [Term.instL, instL_instL]
    refine .const hc (by simp [hlen]) fun l hl ↦ ?_
    obtain ⟨l₀, -, rfl⟩ := List.mem_map.mp hl
    exact Level.WF.inst hls
  | piF _ hC₁ _ hC₂ ih₁ ih₂ =>
    exact .piF ih₁ (hC₁.instL hls) ih₂ (hC₂.instL hls)
  | infLam _ hC _ ih₁ ih₂ =>
    exact .infLam ih₁ (hC.instL hls) ih₂
  | infApp _ hC _ _ ih₁ ih₂ ih₃ =>
    dsimp only [KJudgment.instL]
    rw [instL_instN]
    exact .infApp ih₁ (RuleSet.DefEq.instL hC ls) ih₂ ih₃
  | sigmaF _ hC₁ _ hC₂ ih₁ ih₂ =>
    exact .sigmaF ih₁ (hC₁.instL hls) ih₂ (hC₂.instL hls)
  | infFst _ hC _ ih₁ ih₂ => exact .infFst ih₁ (RuleSet.DefEq.instL hC ls) ih₂
  | infSnd _ hC _ ih₁ ih₂ =>
    dsimp only [KJudgment.instL]
    rw [instL_instN]
    exact .infSnd ih₁ (RuleSet.DefEq.instL hC ls) ih₂
  | idF _ hC _ _ ih₁ ih₂ ih₃ =>
    exact .idF ih₁ (hC.instL hls) ih₂ ih₃
  | infJ _ hT _ _ _ _ _ ih₁ ih₂ ihA ih₃ ih₄ ih₅ =>
    have hT' := RuleSet.DefEq.instL hT ls
    have hPi := ih₂
    dsimp only [KJudgment.instL] at hPi
    simp only [Term.instL, instL_liftN] at hT' hPi
    exact .infJ ih₁ hT' hPi ihA ih₃ ih₄ ih₅
  | infAnn _ hC _ ih₁ ih₂ =>
    exact .infAnn ih₁ (hC.instL hls) ih₂
  | chkLam _ hD hC _ _ hC' hAA' _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkLam ih₁ (hD.instL hls) (RuleSet.DefEq.instL hC ls) ih₂ ih₃ (hC'.instL hls)
      (RuleSet.DefEq.instL hAA' ls) ih₄
  | chkPair _ hD hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    have hb := ih₄
    dsimp only [KJudgment.instL] at hb
    rw [instL_instN] at hb
    exact .chkPair ih₁ (hD.instL hls) (RuleSet.DefEq.instL hC ls) ih₂ ih₃ hb
  | chkRefl _ hD hC _ _ hxa hay ih₁ ih₂ ih₃ =>
    exact .chkRefl ih₁ (hD.instL hls) (RuleSet.DefEq.instL hC ls) ih₂ ih₃
      (RuleSet.DefEq.instL hxa ls) (RuleSet.DefEq.instL hay ls)
  | chkSub _ hD _ _ ih₁ ih₂ ih₃ =>
    exact .chkSub ih₁ (hD.instL hls) ih₂ ih₃
  | subConv hAB => exact .subConv (RuleSet.DefEq.instL hAB ls)
  | subCum hAm hBn hmn _ _ =>
    exact .subCum (RuleSet.DefEq.instL hAm ls) (RuleSet.DefEq.instL hBn ls)
      (hmn.inst ls) (Level.WF.inst hls) (Level.WF.inst hls)
  | subPi hk hA hB _ _ hAA _ ih₁ ih₂ ih₃ =>
    exact .subPi hk (RuleSet.DefEq.instL hA ls) (RuleSet.DefEq.instL hB ls) ih₁ ih₂
      (RuleSet.DefEq.instL hAA ls) ih₃
  | subClassEnt hk hA hB hC =>
    exact .subClassEnt hk (RuleSet.DefEq.instL hA ls) (RuleSet.DefEq.instL hB ls) hC
  | subClassSub hk hA hB hC =>
    exact .subClassSub hk (RuleSet.DefEq.instL hA ls) (RuleSet.DefEq.instL hB ls) hC
  | chkSing hk _ hD hC hs _ _ _ ih₁ ih₂ ih₃ =>
    exact .chkSing hk ih₁ (hD.instL hls) (RuleSet.DefEq.instL hC ls) hs (Level.WF.inst hls)
      ih₂ ih₃
  | chkJoin hk _ hD hC hj _ _ _ hT _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkJoin hk ih₁ (hD.instL hls) (RuleSet.DefEq.instL hC ls) hj (Level.WF.inst hls)
      ih₂ ih₃ (hT.imp (congrArg fun x : Term ↦ x.instL ls) (congrArg fun x : Term ↦ x.instL ls))
      ih₄
  | subJoinI hk hB hj _ _ _ hT _ ih₁ ih₂ ih₃ =>
    exact .subJoinI hk (RuleSet.DefEq.instL hB ls) hj (Level.WF.inst hls) ih₁ ih₂
      (hT.imp (congrArg fun x : Term ↦ x.instL ls) (congrArg fun x : Term ↦ x.instL ls)) ih₃
  | subJoinL hk hA hj _ _ _ hB _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact .subJoinL hk (RuleSet.DefEq.instL hA ls) hj (Level.WF.inst hls) ih₁ ih₂ (hB.instL ls)
      ih₃ ih₄
  | subSing hk hA hs _ _ _ hB _ ih₁ ih₂ ih₃ =>
    exact .subSing hk (RuleSet.DefEq.instL hA ls) hs (Level.WF.inst hls) ih₁ ih₂ (hB.instL ls) ih₃
  | recEmptyF hk _ => exact .recEmptyF hk (Level.WF.inst hls)
  | recConsF hk _ hC₁ hu _ hR hfresh ih₁ ih₂ =>
    exact .recConsF hk ih₁ (hC₁.instL hls) (hu.inst ls) ih₂ (hR.instL ls)
      (by rwa [recLabels_instL])
  | @infProj Γ r C R A l w hk _ hCR _ hR hf ih₁ ih₂ =>
    have hf' : recFieldType? (r.instL ls) l (R.instL ls) = some (A.instL ls) := by
      rw [recFieldType?_instL, hf]; rfl
    exact .infProj hk ih₁ (RuleSet.DefEq.instL hCR ls) ih₂ (hR.instL ls) hf'
  | chkRvalEmpty hk _ hD hC _ ih₁ =>
    exact .chkRvalEmpty hk ih₁ (hD.instL hls) (RuleSet.DefEq.instL hC ls) (Level.WF.inst hls)
  | chkRvalConsHit hk _ hD hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    have hr := ih₄
    dsimp only [KJudgment.instL] at hr
    rw [instL_instN] at hr
    exact .chkRvalConsHit hk ih₁ (hD.instL hls) (RuleSet.DefEq.instL hC ls) ih₂ ih₃ hr
  | chkRvalConsExtra hk _ hD hC _ hR hfresh _ hTT₀ _ hUT hu _ ih₁ ih₂ ih₃ ih₄ ih₅ =>
    exact .chkRvalConsExtra hk ih₁ (hD.instL hls) (RuleSet.DefEq.instL hC ls) ih₂ (hR.instL ls)
      (by rwa [recLabels_instL]) ih₃ (RuleSet.DefEq.instL hTT₀ ls) ih₄ (hUT.instL hls)
      (hu.inst ls) ih₅
  | @subRec Γ A B w w' fs fs' hk hA hB _ _ hw hsub _ ih₁ ih₂ ih₃ =>
    have hA' := RuleSet.DefEq.instL hA ls
    have hB' := RuleSet.DefEq.instL hB ls
    dsimp only [KJudgment.instL] at ih₁ ih₂ ⊢
    simp only [instL_mkRecTy] at ih₁ ih₂ hA' hB'
    refine .subRec hk hA' hB' ih₁ ih₂ (hw.inst ls) ?_ ?_
    · intro j l A' hj
      rw [instLRec_getElem?, Option.map_eq_some_iff] at hj
      obtain ⟨⟨l₀, A'₀⟩, hj₀, heq⟩ := hj
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [instLRec_labels]
      exact hsub j l₀ A'₀ hj₀
    · intro j l A' i A₁ hj hi
      rw [instLRec_getElem?, Option.map_eq_some_iff] at hj hi
      obtain ⟨⟨l', A'₀⟩, hj₀, heq'⟩ := hj
      obtain ⟨⟨l₀, A₀⟩, hi₀, heq⟩ := hi
      simp only [Prod.mk.injEq] at heq' heq
      obtain ⟨rfl, rfl⟩ := heq'
      obtain ⟨rfl, rfl⟩ := heq
      have hih := ih₃ j l₀ A'₀ i A₀ hj₀ hi₀
      dsimp only [KJudgment.instL] at hih
      rw [Ctx.instL, List.map_append] at hih
      change SubK E S U' k1 (Ctx.instL ls (recTel fs) ++ Ctx.instL ls Γ) _ _ at hih
      rw [recTel_instL, instL_liftN, ← rename_instL, ← instLRec_length ls fs,
        ← instLRec_labels ls fs, ← instLRec_labels ls fs'] at hih
      exact hih
  | chkClassMem hk _ hD hT hc ih₁ =>
    exact .chkClassMem hk ih₁ (hD.instL hls) (RuleSet.DefEq.instL hT ls) hc
  | subClassSet hk hA hB hc hcum _ =>
    exact .subClassSet hk (RuleSet.DefEq.instL hA ls) (RuleSet.DefEq.instL hB ls) hc
      (hcum.inst ls) (Level.WF.inst hls)
  | subClassVar hk hc _ _ hDc hBe ih₁ ih₂ =>
    exact .subClassVar hk hc ih₁ ih₂ (RuleSet.DefEq.instL hDc ls) (RuleSet.DefEq.instL hBe ls)
  | subRef hk hr _ _ hA hB hR hR' hcs hcs' hin hin' _ _ _ hanc ih₁ ih₂ ih₃ =>
    have hA' := RuleSet.DefEq.instL hA ls
    have hB' := RuleSet.DefEq.instL hB ls
    simp only [instL_mkRefs] at hA' hB'
    exact .subRef hk hr (Level.WF.inst hls) (Level.WF.inst hls) hA' hB' (hR.instL ls)
      (hR'.instL ls) hcs hcs' hin hin' ih₁ ih₂ ih₃ hanc

/-- An environment whose declared types are types of K₀ or K₁ in the empty context, with the
declaration's own level parameters in scope: what the kernel checks when it accepts a
declaration. -/
def Env.KTyped (E : Env) (S : RuleSet) (k1 : Bool) : Prop :=
  ∀ c n A, E.type? c = some (n, A) → KType E S n k1 [] A

/-- The type of a constant is a type in every context, by level instantiation and weakening
(Rule `Const`). -/
theorem KType.const (hE : E.ClosedTypes) (hK : E.KTyped S k1) {Γ : Ctx} {c : Name}
    {n : Nat} {A : Term} {ls : List Level} (hc : E.type? c = some (n, A))
    (hls : ∀ l ∈ ls, l.WF U) : KType E S U k1 Γ (A.instL ls) := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := hK c n A hc
  have h₁ := Bidir.instL hls hD
  dsimp only [KJudgment.instL] at h₁
  simp only [Ctx.instL_nil] at h₁
  have h₂ := Inf.weakenMany hE Γ h₁
  rw [List.append_nil, (hE _ _ _ hc).instL.liftN_eq (Nat.zero_le _)] at h₂
  exact ⟨_, _, h₂, (hDℓ.instL hls).liftN _ 0⟩

/-- A constant declared at the type `Set` with no level parameters, as a class and `Entity`
are, is a type. -/
theorem KType.const_set {Γ : Ctx} {C : Name} (h : E.type? C = some (0, Term.sort (.succ .zero))) :
    KType E S U k1 Γ (Term.const C []) :=
  ⟨_, _, .const h rfl (by simp), .sort (RuleSet.DefEq.refl _) trivial⟩

/-- `Class` is a type in `K₁` (and in `K₀`, since `Class : Sort 2`). -/
theorem KType.const_cls {Γ : Ctx} {cls : Name} (h : E.KGCls S cls) :
    KType E S U k1 Γ (Term.const cls []) :=
  ⟨_, _, .const h.type? rfl (by simp), .sort (RuleSet.DefEq.refl _) trivial⟩

/-! ### Applied constants without rules -/

/-- A constant without rules applied to arguments is not definitionally equal to a term with
another head former without rules. -/
theorem RuleSet.DefEq.mkApp_const_ne_former {c : Name} {ls : List Level} {as : List Term}
    {T : Term} {hd : Head} (hc : S.arity c = none) (hT : head? T = some hd)
    (hne : hd ≠ .const c) (hno : ∀ c', hd = .const c' → S.arity c' = none) :
    ¬ S.DefEq (Term.mkApp (Term.const c ls) as) T :=
  RuleSet.DefEq.ne_of_head_ne (head?_mkApp_const _ _ _) hT (fun h ↦ hne h.symm)
    (fun _ h ↦ by cases h; exact hc) hno

theorem RuleSet.DefEq.mkJoin_ne_former {j : Name} {l : Level} {A B T : Term} {hd : Head}
    (hj : S.arity j = none) (hT : head? T = some hd) (hne : hd ≠ .const j)
    (hno : ∀ c', hd = .const c' → S.arity c' = none) : ¬ S.DefEq (Term.mkJoin j l A B) T :=
  RuleSet.DefEq.mkApp_const_ne_former (as := [A, B]) hj hT hne hno

theorem RuleSet.DefEq.mkSing_ne_former {s : Name} {l : Level} {A a T : Term} {hd : Head}
    (hs : S.arity s = none) (hT : head? T = some hd) (hne : hd ≠ .const s)
    (hno : ∀ c', hd = .const c' → S.arity c' = none) : ¬ S.DefEq (Term.mkSing s l A a) T :=
  RuleSet.DefEq.mkApp_const_ne_former (as := [A, a]) hs hT hne hno

/-- Two joins are definitionally equal only at definitionally equal types. -/
theorem RuleSet.DefEq.mkJoin_inj {j j' : Name} {l l' : Level} {A A' B B' : Term}
    (hj : S.arity j = none) (hj' : S.arity j' = none)
    (h : S.DefEq (Term.mkJoin j l A B) (Term.mkJoin j' l' A' B')) :
    S.DefEq A A' ∧ S.DefEq B B' := by
  obtain ⟨-, -, hlen, hpw⟩ :=
    RuleSet.DefEq.mkApp_const_inj (as := [A, B]) (as' := [A', B']) hj hj' h
  exact ⟨hpw 0 (by simp), hpw 1 (by simp)⟩

/-- Two singletons are definitionally equal only at definitionally equal types and elements. -/
theorem RuleSet.DefEq.mkSing_inj {s s' : Name} {l l' : Level} {A A' a a' : Term}
    (hs : S.arity s = none) (hs' : S.arity s' = none)
    (h : S.DefEq (Term.mkSing s l A a) (Term.mkSing s' l' A' a')) :
    S.DefEq A A' ∧ S.DefEq a a' := by
  obtain ⟨-, -, hlen, hpw⟩ :=
    RuleSet.DefEq.mkApp_const_inj (as := [A, a]) (as' := [A', a']) hs hs' h
  exact ⟨hpw 0 (by simp), hpw 1 (by simp)⟩

/-- A join is not a singleton. -/
theorem RuleSet.DefEq.mkJoin_ne_mkSing {j s : Name} {l l' : Level} {A B T b : Term}
    {S' S'' : RuleSet} (hj : E.KGJoin S' j) (hs : E.KGSing S'' s) (hj₀ : S.arity j = none)
    (hs₀ : S.arity s = none) : ¬ S.DefEq (Term.mkJoin j l A B) (Term.mkSing s l' T b) := by
  intro h
  obtain ⟨rfl, -⟩ := RuleSet.DefEq.mkApp_const_inj (as := [A, B]) (as' := [T, b]) hj₀ hs₀ h
  exact hj.ne_sing hs rfl

/-- An applied constant with two arguments is not a constant without arguments. -/
theorem RuleSet.DefEq.mkApp_two_ne_const {c c' : Name} {ls ls' : List Level} {A B : Term}
    (hc : S.arity c = none) (hc' : S.arity c' = none) :
    ¬ S.DefEq (Term.mkApp (Term.const c ls) [A, B]) (Term.const c' ls') := by
  intro h
  obtain ⟨-, -, hlen, -⟩ := RuleSet.DefEq.mkApp_const_inj (as' := []) hc hc' h
  simp at hlen

/-- A refinement is not a former of another head. -/
theorem RuleSet.DefEq.mkRefs_ne_former {r : Name} {l : Level} {R T : Term} {cs : List Name}
    {hd : Head} (hr : S.arity r = none) (hcs : cs ≠ []) (hT : head? T = some hd)
    (hne : hd ≠ .const r) (hno : ∀ c', hd = .const c' → S.arity c' = none) :
    ¬ S.DefEq (Term.mkRefs r l R cs) T := by
  cases cs with
  | nil => exact absurd rfl hcs
  | cons C cs =>
    rw [Term.mkRefs, Term.mkRef_eq_mkApp]
    exact RuleSet.DefEq.mkApp_const_ne_former hr hT hne hno

/-- A refinement is not a constant without arguments. -/
theorem RuleSet.DefEq.mkRefs_ne_const {r c : Name} {l : Level} {ls : List Level} {R : Term}
    {cs : List Name} (hr : S.arity r = none) (hc : S.arity c = none) (hcs : cs ≠ []) :
    ¬ S.DefEq (Term.mkRefs r l R cs) (Term.const c ls) := by
  cases cs with
  | nil => exact absurd rfl hcs
  | cons C cs =>
    rw [Term.mkRefs, Term.mkRef_eq_mkApp]
    exact RuleSet.DefEq.mkApp_two_ne_const hr hc

/-- Two refinements over record types are definitionally equal only at the same refinement
constant, definitionally equal base record types, and equal class lists. -/
theorem RuleSet.DefEq.mkRefs_inj {r r' : Name} {l l' w w' : Level} {R R' : Term}
    (hr : S.arity r = none) (hr' : S.arity r' = none) (hR : R.IsRecTy w) (hR' : R'.IsRecTy w') :
    ∀ {cs cs' : List Name},
      (∀ C ∈ cs, S.arity C = none) → (∀ C ∈ cs', S.arity C = none) →
      S.DefEq (Term.mkRefs r l R cs) (Term.mkRefs r' l' R' cs') →
      S.DefEq R R' ∧ cs = cs'
  | [], [], _, _, h => ⟨h, rfl⟩
  | [], C :: cs', _, _, h => by
    simp only [Term.mkRefs] at h
    rw [Term.mkRef_eq_mkApp] at h
    exact absurd h (RuleSet.DefEq.isRecTy_ne_former (hd := .const r') hR
      (head?_mkApp_const _ _ _) nofun (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hr'))
  | C :: cs, [], _, _, h => by
    simp only [Term.mkRefs] at h
    rw [Term.mkRef_eq_mkApp] at h
    exact absurd h.symm (RuleSet.DefEq.isRecTy_ne_former (hd := .const r) hR'
      (head?_mkApp_const _ _ _) nofun (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hr))
  | C :: cs, C' :: cs', hC, hC', h => by
    simp only [Term.mkRefs] at h
    rw [Term.mkRef_eq_mkApp, Term.mkRef_eq_mkApp] at h
    obtain ⟨rfl, _, _, hpw⟩ := RuleSet.DefEq.mkApp_const_inj hr hr' h
    have hrest : S.DefEq (Term.mkRefs r l R cs) (Term.mkRefs r l' R' cs') := hpw 0 (by simp)
    have hCC' : S.DefEq (Term.const C []) (Term.const C' []) := hpw 1 (by simp)
    have hCeq : C = C' := by
      have := RuleSet.DefEq.head_eq hCC' rfl rfl
        (fun _ he ↦ by cases he; exact hC C (List.mem_cons_self ..))
        (fun _ he ↦ by cases he; exact hC' C' (List.mem_cons_self ..))
      cases this; rfl
    obtain ⟨hRR', hcs⟩ := RuleSet.DefEq.mkRefs_inj hr hr' hR hR'
      (fun D hD ↦ hC D (List.mem_cons_of_mem _ hD))
      (fun D hD ↦ hC' D (List.mem_cons_of_mem _ hD)) hrest
    exact ⟨hRR', by rw [hCeq, hcs]⟩

/-- A graph type is never definitionally equal to `Class`. -/
theorem Env.IsGraphType.ne_cls (hS : S.Stable) (hL : S.LevelCompat) {B : Term} {cls : Name}
    (hB : E.IsGraphType S B) (hc : E.KGCls S cls) : ¬ S.DefEq B (Term.const cls []) := by
  intro h
  cases hB with
  | kgConst hB' hkg =>
    exact RuleSet.DefEq.mkApp_const_ne_former hkg.arity rfl
      (fun he ↦ hkg.ne_cls hc (by cases he; rfl)) (fun _ he ↦ by cases he; exact hc.arity)
      (hB'.symm.trans hS hL h)
  | recTy hB' hR =>
    exact RuleSet.DefEq.isRecTy_ne_former (hd := .const cls) hR rfl nofun (fun _ ↦ nofun)
      (fun _ he ↦ by cases he; exact hc.arity) (hB'.symm.trans hS hL h)

/-- A join target is never definitionally equal to `Class`. -/
theorem Env.IsJoinTarget.ne_cls (hS : S.Stable) (hL : S.LevelCompat) {B : Term} {cls : Name}
    (hB : E.IsJoinTarget S B) (hc : E.KGCls S cls) : ¬ S.DefEq B (Term.const cls []) :=
  hB.isGraphType.ne_cls hS hL hc

/-! ### Subsumption at a universe -/

/-- The statement of the inversion of `⊑_K` at a universe, by judgment shape. -/
def KJudgment.SortInvMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .sub _ A B => ∀ {ℓ : Level}, ℓ.WF U → S.DefEq B (Term.sort ℓ) →
      ∃ m, E.TypeSort S U k1 A m ∧ m.CumLe ℓ
  | _ => True

theorem Bidir.sortInvMotive (hS : S.Stable) (hL : S.LevelCompat) {j : KJudgment}
    (h : Bidir E S U k1 j) : j.SortInvMotive E S U k1 := by
  induction h with
  | subConv hAB =>
    intro ℓ hℓ hB
    exact ⟨ℓ, .sort (hAB.trans hS hL hB) hℓ, Level.CumLe.refl _⟩
  | subCum hAm hBn hmn hm _ =>
    intro ℓ _ hB
    have hle := Level.CumLe.of_equiv (RuleSet.DefEq.sort_inj (hBn.symm.trans hS hL hB))
    exact ⟨_, .sort hAm hm, hmn.trans hle⟩
  | subPi _ _ hB _ _ _ _ _ _ _ =>
    intro ℓ _ hB'
    exact absurd (hB.symm.trans hS hL hB')
      (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | subClassEnt _ _ hB hC =>
    intro ℓ _ hB'
    exact absurd (hB.symm.trans hS hL hB') (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun
      (fun _ h ↦ by cases h; exact hC.arity_entity) nofun)
  | subClassSub _ _ hB hC =>
    intro ℓ _ hB'
    exact absurd (hB.symm.trans hS hL hB') (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun
      (fun _ h ↦ by cases h; exact hC.arity_right) nofun)
  | subJoinI _ hBj hj _ _ _ _ _ _ _ _ =>
    intro ℓ _ hB'
    exact absurd (hBj.symm.trans hS hL hB')
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | subJoinL _ _ _ _ _ _ hB _ _ _ _ _ _ =>
    intro ℓ _ hB'
    exact absurd hB' (hB.ne_sort hS hL)
  | subSing _ _ _ _ _ _ hB _ _ _ _ =>
    intro ℓ _ hB'
    exact absurd hB' (hB.ne_sort hS hL)
  | subRec _ _ hB _ hR' _ _ _ _ _ _ =>
    intro ℓ _ hB'
    exact absurd (hB.symm.trans hS hL hB')
      (RuleSet.DefEq.isRecTy_ne_former (hd := .sort) (Inf.mkRecTy_isRecTy hR') rfl nofun nofun
        nofun)
  | subClassSet hk hA hB hc hcum _ =>
    intro ℓ _ hB'
    have hle := Level.CumLe.of_equiv (RuleSet.DefEq.sort_inj (hB.symm.trans hS hL hB'))
    exact ⟨.succ .zero, .cls hk hc hA, hcum.trans hle⟩
  | subClassVar _ hc _ _ _ hBe _ _ =>
    intro ℓ _ hB'
    exact absurd (hBe.symm.trans hS hL hB') (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun
      (fun _ h ↦ by cases h; exact hc.arity_entity) nofun)
  | subRef _ hr _ _ _ hB _ _ _ hcs' _ _ _ _ _ _ _ _ _ =>
    intro ℓ _ hB'
    exact absurd (hB.symm.trans hS hL hB')
      (RuleSet.DefEq.mkRefs_ne_former hr.arity hcs' rfl nofun nofun)
  | _ => trivial

/-- Inversion of `⊑_K` at a universe: the left side is a universe (or `Class` in `K₁`) at a level
below in the order of cumulativity. -/
theorem SubK.sort_inv (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B : Term} {ℓ : Level}
    (h : SubK E S U k1 Γ A B) (hℓ : ℓ.WF U) (hB : S.DefEq B (Term.sort ℓ)) :
    ∃ m, E.TypeSort S U k1 A m ∧ m.CumLe ℓ :=
  h.sortInvMotive hS hL hℓ hB

/-- A term checked against a universe infers a universe (or `Class` in `K₁`) at a level below in
the order of cumulativity. -/
theorem Chk.inf_sort_le (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A T : Term}
    {ℓ : Level} (h : Chk E S U k1 Γ A T) (hT : S.DefEq T (Term.sort ℓ)) (hℓ : ℓ.WF U) :
    ∃ D m, Inf E S U k1 Γ A D ∧ E.TypeSort S U k1 D m ∧ m.CumLe ℓ := by
  cases h with
  | chkSub _ _ hA hsub =>
    obtain ⟨m, hDm, hmℓ⟩ := SubK.sort_inv hS hL hsub hℓ hT
    exact ⟨_, m, hA, hDm, hmℓ⟩
  | chkLam _ _ hC _ _ _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | chkPair _ _ hC _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | chkRefl _ _ hC _ _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | chkSing _ _ _ hC hs _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | chkJoin _ _ _ hC hj _ _ _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | chkRvalEmpty _ _ _ hC _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | chkRvalConsHit _ _ _ hC _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | chkRvalConsExtra _ _ _ hC _ hR _ _ _ _ _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .sort) hR rfl nofun nofun nofun)
  | chkClassMem _ _ _ hC hc =>
    exact absurd (hC.symm.trans hS hL hT)
      (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun (fun _ h ↦ by cases h; exact hc.kgCls.arity) nofun)

/-- A term checked against a universe is a type. -/
theorem Chk.ktype_of_sort (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A T : Term}
    {ℓ : Level} (h : Chk E S U k1 Γ A T) (hT : S.DefEq T (Term.sort ℓ)) (hℓ : ℓ.WF U) :
    KType E S U k1 Γ A := by
  obtain ⟨D, m, hD, hDm, -⟩ := h.inf_sort_le hS hL hT hℓ
  exact ⟨D, m, hD, hDm⟩

/-! ### Transitivity of subsumption -/

/-- Two constants without rules that are definitionally equal are one constant. -/
theorem RuleSet.DefEq.const_name_eq {c c' : Name} {ls ls' : List Level}
    (h : S.DefEq (Term.const c ls) (Term.const c' ls')) (hc : S.arity c = none)
    (hc' : S.arity c' = none) : c = c' := by
  have := RuleSet.DefEq.head_eq h rfl rfl (fun _ h ↦ by cases h; exact hc)
    (fun _ h ↦ by cases h; exact hc')
  cases this
  rfl

/-- A constant without rules is not definitionally equal to a term with another head former
without rules. -/
theorem RuleSet.DefEq.const_ne_former {c : Name} {ls : List Level} {T : Term} {hd : Head}
    (hc : S.arity c = none) (hT : head? T = some hd) (hne : hd ≠ .const c)
    (hno : ∀ c', hd = .const c' → S.arity c' = none) : ¬ S.DefEq (Term.const c ls) T :=
  RuleSet.DefEq.ne_of_head_ne rfl hT (fun h ↦ hne h.symm) (fun _ h ↦ by cases h; exact hc) hno

/-- Above a graph type lie only graph types: the rules into a universe or a `Π`-type do not start
from one. -/
theorem SubK.data_right (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {B C : Term}
    (hB : E.IsGraphType S B) (h : SubK E S U k1 Γ B C) : E.IsGraphType S C := by
  cases h with
  | subConv hBC => exact hB.defEq_left hS hL hBC.symm
  | subCum hBm _ _ _ _ => exact absurd hBm (hB.ne_sort hS hL)
  | subPi _ hB₁ _ _ _ _ _ => exact absurd hB₁ (hB.ne_pi hS hL)
  | subClassEnt _ _ hCe hC => exact .kgConst (as := []) hCe hC.kgConst_entity
  | subClassSub _ _ hCD hC => exact .kgConst (as := []) hCD hC.kgConst_right
  | subJoinI _ hCj hj _ _ _ _ _ => exact .kgConst (as := [_, _]) hCj hj.kgConst
  | subJoinL _ _ _ _ _ _ hC' _ _ => exact hC'.isGraphType
  | subSing _ _ _ _ _ _ hC' _ => exact hC'
  | subRec _ _ hC' _ hR' _ _ _ => exact .recTy hC' (Inf.mkRecTy_isRecTy hR')
  | subClassSet _ hAc _ hc _ _ => exact absurd hAc (hB.ne_cls hS hL hc)
  | subClassVar _ hc _ _ _ hBe => exact .kgConst (as := []) hBe hc.kgConst_entity
  | @subRef _ _ _ _ _ _ _ _ _ _ _ cs' _ hr _ _ _ hC' _ _ _ hcs' _ _ _ _ _ _ =>
    cases cs' with
    | nil => exact absurd rfl hcs'
    | cons D ds =>
      rw [Term.mkRefs, Term.mkRef_eq_mkApp] at hC'
      exact .kgConst hC' hr.kgConst

/-! ### Join targets: graph data up to joinability -/

/-- Graph data joinable with a record type is a record type. -/
theorem Env.IsData.isRecTy_of_defEq {D R : Term} {w : Level} (hD : E.IsData S D)
    (hR : R.IsRecTy w) (h : S.DefEq D R) : ∃ w', D.IsRecTy w' := by
  cases hD with
  | set hc _ =>
    exact absurd h.symm (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun
      (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hc.arity))
  | join hj =>
    exact absurd h.symm (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun
      (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hj.arity))
  | ref hr =>
    exact absurd h.symm (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun
      (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hr.arity))
  | sing hs _ =>
    exact absurd h.symm (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun
      (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hs.arity))
  | recEmpty w' => exact ⟨w', .empty w'⟩
  | recCons _ _ hR' hl => exact ⟨_, .cons _ _ _ hR' hl⟩

/-- The field types of a record type of graph data are graph data. -/
theorem Env.IsData.of_mkRecTy {w : Level} : ∀ {fs : List (Name × Term)},
    E.IsData S (Term.mkRecTy w fs) → ∀ p ∈ fs, E.IsData S p.2
  | [], _, _, hp => absurd hp List.not_mem_nil
  | (l, A) :: fs, h, p, hp => by
    have h' : E.IsData S (Term.recCons l A (Term.mkRecTy w fs)) := h
    cases h' with
    | recCons hA hR _ _ =>
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact hA
      · exact Env.IsData.of_mkRecTy hR p hp'

/-- A record type with distinct labels whose field types are graph data is graph data. -/
theorem Env.IsData.mkRecTy {w : Level} : ∀ {fs : List (Name × Term)},
    (fs.map Prod.fst).Nodup → (∀ p ∈ fs, E.IsData S p.2) → E.IsData S (Term.mkRecTy w fs)
  | [], _, _ => .recEmpty w
  | (l, A) :: fs, hnd, h => by
    obtain ⟨hl, hnd'⟩ := List.nodup_cons.1 hnd
    exact .recCons (h (l, A) List.mem_cons_self)
      (Env.IsData.mkRecTy hnd' fun p hp ↦ h p (List.mem_cons_of_mem _ hp))
      (Term.IsRecTy.mkRecTy_iff.2 hnd') (by rwa [Term.recLabels_mkRecTy])

/-- A record type with distinct labels whose field types are join targets is a join target. -/
theorem Env.IsJoinTarget.mkRecTy {w : Level} {fs : List (Name × Term)}
    (hnd : (fs.map Prod.fst).Nodup) (h : ∀ p ∈ fs, E.IsJoinTarget S p.2) :
    E.IsJoinTarget S (Term.mkRecTy w fs) := by
  have key : ∀ fs : List (Name × Term), (∀ p ∈ fs, E.IsJoinTarget S p.2) →
      ∃ ds : List (Name × Term), ds.map Prod.fst = fs.map Prod.fst ∧
        S.DefEq (Term.mkRecTy w fs) (Term.mkRecTy w ds) ∧ ∀ p ∈ ds, E.IsData S p.2 := by
    intro fs
    induction fs with
    | nil => intro _; exact ⟨[], rfl, RuleSet.DefEq.refl _, nofun⟩
    | cons q fs ih =>
      intro h
      obtain ⟨l, A⟩ := q
      obtain ⟨ds, hlab, hdef, hds⟩ := ih fun p hp ↦ h p (List.mem_cons_of_mem _ hp)
      obtain ⟨hAD, hD⟩ := h (l, A) List.mem_cons_self
      rename_i D
      refine ⟨(l, D) :: ds, by simp [hlab], RuleSet.DefEq.recCons l hAD hdef, ?_⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact hD
      · exact hds p hp'
  obtain ⟨ds, hlab, hdef, hds⟩ := key fs h
  exact .mk hdef (Env.IsData.mkRecTy (hlab ▸ hnd) hds)

/-- The field types of a record type that is a join target are join targets. -/
theorem Env.IsJoinTarget.of_mkRecTy {w : Level} {fs : List (Name × Term)}
    (h : E.IsJoinTarget S (Term.mkRecTy w fs))
    (hR : (Term.mkRecTy w fs).IsRecTy w) {i : Nat} {l : Name} {A : Term}
    (hi : fs[i]? = some (l, A)) : E.IsJoinTarget S A := by
  obtain ⟨hB, hD⟩ := h
  obtain ⟨w₀, hD₀⟩ := hD.isRecTy_of_defEq hR hB.symm
  obtain ⟨ds, rfl, -⟩ := hD₀.exists_mkRecTy
  obtain ⟨-, hlen, hlab, hfields⟩ := RuleSet.DefEq.mkRecTy_inj hB
  have hilt : i < ds.length := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.1 hi).1
  have hlab_i : (ds[i]).1 = l := by
    have h₁ : (fs.map Prod.fst)[i]? = some l := by simp [hi]
    rw [hlab] at h₁
    simpa [List.getElem?_eq_getElem hilt] using h₁
  have hdi : ds[i]? = some (l, (ds[i]).2) := by
    rw [List.getElem?_eq_getElem hilt, ← hlab_i]
  exact .mk (hfields i l A _ hi hdi)
    (Env.IsData.of_mkRecTy hD (l, (ds[i]).2) (List.mem_of_getElem? hdi))

/-- The type a singleton that is a join target is formed over is a join target. -/
theorem Env.IsJoinTarget.sing_inv (hS : S.Stable) (hL : S.LevelCompat) {B T b : Term}
    {s : Name} {l : Level} (h : E.IsJoinTarget S B) (hs : E.KGSing S s)
    (hB : S.DefEq B (Term.mkSing s l T b)) : E.IsJoinTarget S T := by
  obtain ⟨hBD, hD⟩ := h
  have hDs := hBD.symm.trans hS hL hB
  cases hD with
  | set hc _ => exact absurd hDs.symm (RuleSet.DefEq.mkApp_two_ne_const hs.arity hc.arity)
  | join hj => exact absurd hDs (RuleSet.DefEq.mkJoin_ne_mkSing hj hs hj.arity hs.arity)
  | @ref r l' A C hr =>
    obtain ⟨rfl, -⟩ := RuleSet.DefEq.mkApp_const_inj (as := [A, C]) (as' := [T, b]) hr.arity
      hs.arity hDs
    exact absurd rfl (hr.kgData.ne_sing hs)
  | sing hs' hT =>
    exact .mk (RuleSet.DefEq.mkSing_inj hs'.arity hs.arity hDs).1.symm hT
  | recEmpty w =>
    exact absurd hDs (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) (.empty w) rfl nofun
      (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hs.arity))
  | recCons _ _ hR hl =>
    exact absurd hDs (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) (.cons _ _ _ hR hl) rfl
      nofun (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hs.arity))

/-- A type whose renaming along an embedding of record labels is a join target is a join
target: the embedding of distinct labels has a left inverse that shifts from a depth on. -/
theorem Env.IsJoinTarget.of_rename_embedRen {ls ls' : List Name} {j : Nat} (hnd : ls'.Nodup)
    (hsub : ∀ m < j, ∃ l, ls'[m]? = some l ∧ l ∈ ls) {A : Term}
    (h : E.IsJoinTarget S (A.rename (embedRen ls ls' j))) : E.IsJoinTarget S A := by
  classical
  let ρi : Nat → Nat := fun n ↦
    if h : ∃ v, v < j ∧ embedRen ls ls' j v = n then Classical.choose h
    else j + (n - ls.length)
  have hshift : ∀ k, ρi (ls.length + k) = j + k := by
    intro k
    have hno : ¬ ∃ v, v < j ∧ embedRen ls ls' j v = ls.length + k := by
      rintro ⟨v, hv, hev⟩
      have := embedRen_lt_bound hv hsub
      omega
    simp only [ρi, hno, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hinj : ∀ v v', v < j → v' < j → embedRen ls ls' j v = embedRen ls ls' j v' → v = v' := by
    intro v v' hv hv' he
    obtain ⟨l, hl, hmem⟩ := hsub (j - 1 - v) (by omega)
    obtain ⟨l', hl', hmem'⟩ := hsub (j - 1 - v') (by omega)
    obtain ⟨i, hi, hilt, hget⟩ := listIdxOf?_of_mem hmem
    obtain ⟨i', hi', hilt', hget'⟩ := listIdxOf?_of_mem hmem'
    rw [embedRen_lt hv hl hi, embedRen_lt hv' hl' hi'] at he
    have hii : i = i' := by omega
    subst hii
    obtain rfl : l = l' := Option.some.inj (hget.symm.trans hget')
    obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.1 hl
    obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.1 hl'
    have := (List.Nodup.getElem_inj_iff hnd).1 (e₁.trans e₂.symm)
    omega
  have hleft : ∀ v, ρi (embedRen ls ls' j v) = v := by
    intro v
    by_cases hv : v < j
    · have hex : ∃ v', v' < j ∧ embedRen ls ls' j v' = embedRen ls ls' j v := ⟨v, hv, rfl⟩
      simp only [ρi, hex, ↓reduceDIte]
      exact hinj _ _ (Classical.choose_spec hex).1 hv (Classical.choose_spec hex).2
    · rw [embedRen_ge (Nat.le_of_not_lt hv), hshift]
      omega
  obtain ⟨hB, hD⟩ := h
  have h₁ := RuleSet.DefEq.rename_bounded (n := ls.length) (p := j) hshift hB
  rw [Term.rename_rename, show ρi ∘ embedRen ls ls' j = id from funext hleft, Term.rename_id] at h₁
  exact .mk h₁ (hD.rename ρi)

private theorem Bidir.joinTargetRightMotive (hS : S.Stable) (hL : S.LevelCompat)
    {j : KJudgment} (h : Bidir E S U k1 j) :
    match j with
    | .sub _ B C => E.IsJoinTarget S B → E.IsJoinTarget S C
    | _ => True := by
  induction h with
  | subConv hBC => intro hB; exact hB.defEq_left hS hL hBC.symm
  | subCum hBm _ _ _ _ => intro hB; exact absurd hBm (hB.ne_sort hS hL)
  | subPi _ hB₁ _ _ _ _ _ _ _ _ => intro hB; exact absurd hB₁ (hB.ne_pi hS hL)
  | subClassEnt _ _ hCe hC => intro _; exact .ofSet hCe hC.kgData_entity hC.type?_entity
  | subClassSub _ _ hCD hC => intro _; exact .ofSet hCD hC.kgData_right hC.type?_right
  | subJoinI _ hCj hj _ _ _ _ _ _ _ _ => intro _; exact .ofJoin hCj hj
  | subJoinL _ _ _ _ _ _ hC' _ _ _ _ _ _ => intro _; exact hC'
  | subSing _ hBs hs _ _ _ _ _ _ _ ih => intro hB; exact ih (hB.sing_inv hS hL hs hBs)
  | @subRec Γ B C w w' fs fs' _ hB₁ hC₁ hR₁ hR₂ _ hlbl _ _ _ ihf =>
    intro hB
    have hRs₁ := Inf.mkRecTy_isRecTy hR₁
    have hRs₂ := Inf.mkRecTy_isRecTy hR₂
    have hB' := hB.defEq_left hS hL hB₁.symm
    have hnd' : (fs'.map Prod.fst).Nodup := Term.IsRecTy.mkRecTy_iff.1 hRs₂
    refine (Env.IsJoinTarget.mkRecTy hnd' fun p hp ↦ ?_).defEq_left hS hL hC₁
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
    obtain ⟨l, A'⟩ := p
    obtain ⟨q, hq, hql⟩ := List.mem_map.1 (hlbl j l A' hj)
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    obtain ⟨l₀, A⟩ := q
    obtain rfl : l₀ = l := hql
    have hjlt : j < fs'.length := (List.getElem?_eq_some_iff.1 hj).1
    refine Env.IsJoinTarget.of_rename_embedRen hnd' (fun m hm ↦ ?_)
      (ihf j l₀ A' i A hj hi ((hB'.of_mkRecTy hRs₁ hi).liftN _ 0))
    have hmlt : m < fs'.length := Nat.lt_trans hm hjlt
    refine ⟨(fs'[m]).1, by simp [List.getElem?_eq_getElem hmlt], ?_⟩
    exact hlbl m (fs'[m]).1 (fs'[m]).2 (by rw [List.getElem?_eq_getElem hmlt])
  | subClassSet _ hAc _ hc _ _ => intro hB; exact absurd hAc (hB.ne_cls hS hL hc)
  | subClassVar _ hc _ _ _ hBe _ _ => intro _; exact .ofSet hBe hc.kgData_entity hc.type?_entity
  | @subRef _ _ _ _ _ _ _ _ _ _ _ cs' _ hr _ _ _ hC' _ _ _ hcs' _ _ _ _ _ _ _ _ _ =>
    intro _
    cases cs' with
    | nil => exact absurd rfl hcs'
    | cons D ds =>
      rw [Term.mkRefs] at hC'
      exact .ofRef hC' hr
  | _ => trivial

/-- Above a join target lie only join targets: graph data lies below graph data only, field by
field at `Rec-Sub`, and no rule leads from it into a universe or a `Π`-type. -/
theorem SubK.joinTarget_right (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {B C : Term}
    (hB : E.IsJoinTarget S B) (h : SubK E S U k1 Γ B C) : E.IsJoinTarget S C :=
  Bidir.joinTargetRightMotive hS hL h hB

/-- Lifting a bidirectional judgment across a context inserted below a record telescope. -/
theorem Bidir.weakenRecTel (hE : E.ClosedTypes) {Γ : Ctx} (Δ : Ctx) {fs : List (Name × Term)}
    {j : KJudgment} (hctx : j.ctxOf = recTel fs ++ Γ) (h : Bidir E S U k1 j) :
    Bidir E S U k1 (match j with
      | .inf _ t T => .inf (recTel (Term.liftRec Δ.length fs 0) ++ (Δ ++ Γ))
          (t.liftN Δ.length fs.length) (T.liftN Δ.length fs.length)
      | .chk _ t T => .chk (recTel (Term.liftRec Δ.length fs 0) ++ (Δ ++ Γ))
          (t.liftN Δ.length fs.length) (T.liftN Δ.length fs.length)
      | .sub _ A B => .sub (recTel (Term.liftRec Δ.length fs 0) ++ (Δ ++ Γ))
          (A.liftN Δ.length fs.length) (B.liftN Δ.length fs.length)) := by
  induction Δ with
  | nil =>
    have hlr0 : ∀ (xs : List (Name × Term)) (k : Nat), Term.liftRec 0 xs k = xs := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons p xs ihxs => intro k; simp only [Term.liftRec, Term.liftN_zero, ihxs (k + 1)]
    cases j <;> simp only [KJudgment.ctxOf] at hctx <;> subst hctx <;>
      simpa only [List.length_nil, hlr0, List.nil_append, Term.liftN_zero] using h
  | cons D Δ ihΔ =>
    have hIns := Ctx.InsertAt.recTel (Term.liftRec Δ.length fs 0)
      (Ctx.InsertAt.zero (B := D) (Γ₁ := Δ ++ Γ))
    simp only [Nat.zero_add, Term.liftRec_length] at hIns
    have hlr : ∀ (xs : List (Name × Term)) (k : Nat),
        Term.liftRec 1 (Term.liftRec Δ.length xs k) k = Term.liftRec (Δ.length + 1) xs k := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons p xs ihxs =>
        intro k
        simp only [Term.liftRec, List.cons.injEq, Prod.mk.injEq, true_and]
        exact ⟨Term.liftN'_liftN_hi p.2 Δ.length 1 k, ihxs (k + 1)⟩
    cases j with
    | inf _ t T =>
      have h1 := ihΔ.weakenAt hE hIns
      dsimp only [KJudgment.weakenTo] at h1
      rw [hlr, Term.liftN'_liftN_hi, Term.liftN'_liftN_hi] at h1
      simpa only [List.length_cons, List.cons_append] using h1
    | chk _ t T =>
      have h1 := ihΔ.weakenAt hE hIns
      dsimp only [KJudgment.weakenTo] at h1
      rw [hlr, Term.liftN'_liftN_hi, Term.liftN'_liftN_hi] at h1
      simpa only [List.length_cons, List.cons_append] using h1
    | sub _ A B =>
      have h1 := ihΔ.weakenAt hE hIns
      dsimp only [KJudgment.weakenTo] at h1
      rw [hlr, Term.liftN'_liftN_hi, Term.liftN'_liftN_hi] at h1
      simpa only [List.length_cons, List.cons_append] using h1

/-- Iterative bidirectional substitution of inferring terms into a telescope `recTel fs ++ Γ`. -/
theorem Bidir.substRecTel (hE : E.ClosedTypes) {Γ : Ctx} :
    ∀ {fs : List (Name × Term)} {j : KJudgment} {es : List Term},
      es.length = fs.length → j.ctxOf = recTel fs ++ Γ →
      Bidir E S U k1 j →
      (∀ (m : Nat) (l : Name) (A : Term) (e : Term),
        fs[m]? = some (l, A) → es[m]? = some e →
        Inf E S U k1 Γ e (A.instList (es.take m))) →
      Bidir E S U k1 (match j with
        | .inf _ t T => .inf Γ (t.instList es) (T.instList es)
        | .chk _ t T => .chk Γ (t.instList es) (T.instList es)
        | .sub _ A B => .sub Γ (A.instList es) (B.instList es))
  | [], j, [], _, hctx, hj, _ => by
    cases j <;> simp only [KJudgment.ctxOf, Term.recTel, List.nil_append] at hctx <;>
      subst hctx <;> exact hj
  | (l₀, A₀) :: fs, j, e :: es, hlen, hctx, hj, hes => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have he₀ : Inf E S U k1 Γ e A₀ := hes 0 l₀ A₀ e rfl rfl
    have hS := Ctx.SubstAt.recTel fs (Ctx.SubstAt.zero (A := A₀) (a := e) (Γ₁ := Γ))
    simp only [Nat.zero_add] at hS
    have hj' : Bidir E S U k1 (j.substTo e fs.length (recTel (Term.instRec e fs 0) ++ Γ)) := by
      have hctx' : j.ctxOf = recTel fs ++ A₀ :: Γ := by
        simpa only [Term.recTel, List.append_assoc, List.singleton_append] using hctx
      rw [← hctx'] at hS
      exact hj.substAt hE hS he₀
    have hes' : ∀ (m : Nat) (l : Name) (A' : Term) (e' : Term),
        (Term.instRec e fs 0)[m]? = some (l, A') → es[m]? = some e' →
        Inf E S U k1 Γ e' (A'.instList (es.take m)) := by
      intro m l A' e' hm he'
      rw [Term.instRec_getElem?, Option.map_eq_some_iff] at hm
      obtain ⟨⟨l₁, A₁⟩, hm₁, heq⟩ := hm
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hmlt : m < es.length := (List.getElem?_eq_some_iff.1 he').1
      have hstep := hes (m + 1) l₁ A₁ e' hm₁ he'
      have htake : (e :: es).take (m + 1) = e :: es.take m := rfl
      have htake_len : (es.take m).length = m := by simp [Nat.min_eq_left (Nat.le_of_lt hmlt)]
      rw [htake, Term.instList, htake_len] at hstep
      simpa only [Nat.zero_add] using hstep
    have hrec := Bidir.substRecTel hE (fs := Term.instRec e fs 0) (es := es)
      (by rw [Term.instRec_length]; exact hlen) (by cases j <;> rfl) hj' hes'
    cases j <;> simpa only [KJudgment.substTo, Term.instList, hlen] using hrec

/-- Prefix field type of a typed record type is a `KType` in `recTel (fs.take j) ++ Γ`. -/
theorem Inf.recTel_prefix {Γ : Ctx} :
    ∀ {fs : List (Name × Term)} {w : Level} {j : Nat},
      Inf E S U k1 Γ (mkRecTy w fs) (Term.sort (.succ (.succ w))) →
      ∀ {l : Name} {A : Term}, fs[j]? = some (l, A) →
      KType E S U k1 (recTel (fs.take j) ++ Γ) A
  | [], _, _, _, _, _, hj => by cases hj
  | (k, B) :: fs, w, 0, h, l, A, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    obtain ⟨_, _, _, _, hBK, _, _, _, _, _⟩ := h.recCons_inv
    exact hBK
  | (k, B) :: fs, w, j + 1, h, l, A, hj => by
    simp only [List.getElem?_cons_succ] at hj
    obtain ⟨_, w₀, _, hweq, _, _, _, hTail, _, _⟩ := h.recCons_inv
    have hweq' : w = w₀ := by
      cases hweq; rfl
    subst hweq'
    simpa only [List.take_succ_cons, recTel, List.append_assoc, List.singleton_append] using
      Inf.recTel_prefix hTail hj

/-- In `recTel fs ++ Γ`, field variable `fs.length - 1 - i` infers `A.liftN (fs.length - i)`. -/
theorem Inf.recTel_var {Γ : Ctx} {fs : List (Name × Term)} {i : Nat} {l : Name} {A : Term}
    (hi : fs[i]? = some (l, A)) :
    Inf E S U k1 (recTel fs ++ Γ) (bvar (fs.length - 1 - i)) (A.liftN (fs.length - i)) := by
  have haux : ∀ (fs : List (Name × Term)) (Γ₀ : Ctx) (i : Nat) (l : Name) (A : Term),
      fs[i]? = some (l, A) →
      Ctx.Lookup (recTel fs ++ Γ₀) (fs.length - 1 - i) (A.liftN (fs.length - i)) := by
    intro fs
    induction fs with
    | nil => intro _ _ _ _ h; cases h
    | cons p fs ih =>
      rcases p with ⟨k, B⟩
      intro Γ₀ i l A hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        have h0 : Ctx.Lookup (recTel fs ++ B :: Γ₀) fs.length (B.liftN (fs.length + 1)) := by
          have hgen : ∀ (Δ : Ctx),
              Ctx.Lookup (Δ ++ B :: Γ₀) Δ.length (B.liftN (Δ.length + 1)) := by
            intro Δ
            induction Δ with
            | nil => simpa [Term.lift] using Ctx.Lookup.zero
            | cons D Δ ihD => simpa [Term.liftN_succ] using Ctx.Lookup.succ ihD
          simpa [recTel_length] using hgen (recTel fs)
        simpa [recTel, List.append_assoc, List.singleton_append] using h0
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi
        simp only [recTel, List.append_assoc, List.singleton_append, List.length_cons,
          Nat.succ_sub_succ_eq_sub]
        rw [show fs.length - 0 - (i + 1) = fs.length - 1 - i by omega]
        exact ih (B :: Γ₀) i l A hi
  exact .var (haux fs Γ i l A hi)

/-- Renaming a field type lifted to the full telescope length by `embedRen` at the full length
equals renaming the unlifted field type by `embedRen` at its own prefix length. -/
theorem Term.liftN_rename_embedRen_full {ls₁ ls₂ : List Name} {j : Nat} (hj : j ≤ ls₂.length)
    (hsub : ∀ m < j, ∃ l, ls₂[m]? = some l ∧ l ∈ ls₁) (t : Term) :
    (t.liftN (ls₂.length - j) 0).rename (embedRen ls₁ ls₂ ls₂.length) =
      t.rename (embedRen ls₁ ls₂ j) := by
  rw [liftN_eq_rename, rename_rename]
  apply rename_ext
  intro v
  simp only [Function.comp_apply, liftVar, Nat.not_lt_zero, ↓reduceIte]
  by_cases hv : v < j
  · have hv' : ls₂.length - j + v < ls₂.length := by omega
    have hidx : ls₂.length - 1 - (ls₂.length - j + v) = j - 1 - v := by omega
    obtain ⟨l, hl, hmem⟩ := hsub (j - 1 - v) (by omega)
    obtain ⟨i, hi, -, -⟩ := listIdxOf?_of_mem hmem
    rw [embedRen_lt hv' (by rw [hidx]; exact hl) hi, embedRen_lt hv hl hi]
  · have hge1 : ¬ (ls₂.length - j + v < ls₂.length) := by omega
    simp only [embedRen, hv, hge1, ↓reduceIte]
    omega

/-- Cumulativity composed with a subsumption from its right side, by induction on the latter:
`Join-I` and `subClassVar` pass to their premises. -/
theorem SubK.trans_cum (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B : Term}
    {l₁ l₂ : Level} (hAm : S.DefEq A (Term.sort l₁)) (hBn : S.DefEq B (Term.sort l₂))
    (hmn : l₁.CumLe l₂) (hm : l₁.WF U) (hn : l₂.WF U) {C : Term}
    (h₂ : SubK E S U k1 Γ B C) : SubK E S U k1 Γ A C := by
  unfold SubK at h₂
  generalize he : KJudgment.sub Γ B C = J at h₂
  induction h₂ generalizing C with
  | subConv hBC =>
    cases he
    exact .subCum hAm (hBC.symm.trans hS hL hBn) hmn hm hn
  | subCum hBm hCm hle _ hm' =>
    cases he
    have hle₀ := Level.CumLe.of_equiv (RuleSet.DefEq.sort_inj (hBn.symm.trans hS hL hBm))
    exact .subCum hAm hCm (hmn.trans (hle₀.trans hle)) hm hm'
  | subPi _ hB₁ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBn.symm.trans hS hL hB₁)
      (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | subClassEnt _ hBC _ hC =>
    cases he
    exact absurd (hBC.symm.trans hS hL hBn) (RuleSet.DefEq.const_ne_former hC.arity_class rfl
      nofun nofun)
  | subClassSub _ hBC _ hC =>
    cases he
    exact absurd (hBC.symm.trans hS hL hBn) (RuleSet.DefEq.const_ne_former hC.arity_left rfl
      nofun nofun)
  | subJoinI hk hCj hj hl hT₁ hT₂ hT _ _ _ ih =>
    cases he
    exact .subJoinI hk hCj hj hl hT₁ hT₂ hT (ih rfl)
  | subJoinL _ hBj hj _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBn)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | subSing _ hBs hs _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBs.symm.trans hS hL hBn)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | subRec _ hBR _ hR _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBR.symm.trans hS hL hBn)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .sort) (Inf.mkRecTy_isRecTy hR) rfl nofun nofun nofun)
  | subClassSet _ hBc _ hc _ _ =>
    cases he
    exact absurd (hBc.symm.trans hS hL hBn) (RuleSet.DefEq.const_ne_former hc.arity rfl nofun nofun)
  | subClassVar hk' hc' _ hX hDc hBe ih' _ =>
    cases he
    exact .subClassVar hk' hc' (ih' rfl) hX hDc hBe
  | subRef _ hr _ _ hBr _ _ _ hcs _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBr.symm.trans hS hL hBn)
      (RuleSet.DefEq.mkRefs_ne_former hr.arity hcs rfl nofun nofun)
  | _ => cases he

/-- The `Π`-case composed with a subsumption from its right side: with the `Π`-case through the
joinable domains, the codomains compared under the domain in the middle. -/
theorem SubK.trans_pi (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {A B A₁ B₁ A₂ B₂ : Term} {ℓ ℓ' : Level} (hk : k1 = true)
    (hA₁ : S.DefEq A (Term.pi A₁ B₁)) (hB₂ : S.DefEq B (Term.pi A₂ B₂))
    (hP₁ : Inf E S U k1 Γ (Term.pi A₁ B₁) (Term.sort ℓ))
    (hP₂ : Inf E S U k1 Γ (Term.pi A₂ B₂) (Term.sort ℓ')) (hdom : S.DefEq A₁ A₂)
    (hcod : SubK E S U k1 (A₂ :: Γ) B₁ B₂)
    (ih : ∀ {C : Term}, SubK E S U k1 (A₂ :: Γ) B₂ C → SubK E S U k1 (A₂ :: Γ) B₁ C)
    {C : Term} (h₂ : SubK E S U k1 Γ B C) : SubK E S U k1 Γ A C := by
  unfold SubK at h₂
  generalize he : KJudgment.sub Γ B C = J at h₂
  induction h₂ generalizing C with
  | subConv hBC =>
    cases he
    exact .subPi hk hA₁ (hBC.symm.trans hS hL hB₂) hP₁ hP₂ hdom hcod
  | subCum hBm _ _ _ _ =>
    cases he
    exact absurd (hB₂.symm.trans hS hL hBm)
      (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | subPi _ hB₃ hC₄ _ hP₄ hdom' hcod' _ _ _ =>
    cases he
    obtain ⟨h₂₃, hB₂₃⟩ := RuleSet.DefEq.pi_inj (hB₂.symm.trans hS hL hB₃)
    have h₂₄ := h₂₃.trans hS hL hdom'
    have hcod'' := SubK.defEq_left hS hL (SubK.ctxConv₀ hS hL hcod' h₂₄.symm) hB₂₃.symm
    exact .subPi hk hA₁ hC₄ hP₁ hP₄ (hdom.trans hS hL h₂₄) (SubK.ctxConv₀ hS hL (ih hcod'') h₂₄)
  | subClassEnt _ hBC _ hC =>
    cases he
    exact absurd (hBC.symm.trans hS hL hB₂) (RuleSet.DefEq.const_ne_former hC.arity_class rfl
      nofun nofun)
  | subClassSub _ hBC _ hC =>
    cases he
    exact absurd (hBC.symm.trans hS hL hB₂) (RuleSet.DefEq.const_ne_former hC.arity_left rfl
      nofun nofun)
  | subJoinI hk' hCj hj hl hT₁ hT₂ hT _ _ _ ih' =>
    cases he
    exact .subJoinI hk' hCj hj hl hT₁ hT₂ hT (ih' rfl)
  | subJoinL _ hBj hj _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hB₂)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | subSing _ hBs hs _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBs.symm.trans hS hL hB₂)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | subRec _ hBR _ hR _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBR.symm.trans hS hL hB₂)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .pi) (Inf.mkRecTy_isRecTy hR) rfl nofun nofun nofun)
  | subClassSet _ hBc _ hc _ _ =>
    cases he
    exact absurd (hBc.symm.trans hS hL hB₂) (RuleSet.DefEq.const_ne_former hc.arity rfl nofun nofun)
  | subClassVar hk' hc' _ hX hDc hBe ih' _ =>
    cases he
    exact .subClassVar hk' hc' (ih' rfl) hX hDc hBe
  | subRef _ hr _ _ hBr _ _ _ hcs _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBr.symm.trans hS hL hB₂)
      (RuleSet.DefEq.mkRefs_ne_former hr.arity hcs rfl nofun nofun)
  | _ => cases he

/-- `Class-Ent` composed with a subsumption from its right side: `Entity` is not a class. -/
theorem SubK.trans_classEnt (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B : Term}
    {C e : Name} (hk : k1 = true) (hAC : S.DefEq A (Term.const C []))
    (hBe : S.DefEq B (Term.const e [])) (hC : E.KGClass S C e) {X : Term}
    (h₂ : SubK E S U k1 Γ B X) : SubK E S U k1 Γ A X := by
  unfold SubK at h₂
  generalize he : KJudgment.sub Γ B X = J at h₂
  induction h₂ generalizing X with
  | subConv hBX =>
    cases he
    exact .subClassEnt hk hAC (hBX.symm.trans hS hL hBe) hC
  | subCum hBm _ _ _ _ =>
    cases he
    exact absurd (hBe.symm.trans hS hL hBm) (RuleSet.DefEq.const_ne_former hC.arity_entity rfl
      nofun nofun)
  | subPi _ hB₃ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBe.symm.trans hS hL hB₃) (RuleSet.DefEq.const_ne_former hC.arity_entity rfl
      nofun nofun)
  | subClassEnt _ hBC' _ hC' =>
    cases he
    obtain rfl := RuleSet.DefEq.const_name_eq (hBe.symm.trans hS hL hBC')
      hC.arity_entity hC'.arity_class
    exact (hC.not_class_entity hC').elim
  | subClassSub _ hBC' _ hC' =>
    cases he
    obtain rfl := RuleSet.DefEq.const_name_eq (hBe.symm.trans hS hL hBC')
      hC.arity_entity hC'.arity_left
    exact (hC.not_anc_entity hC').elim
  | subJoinI hk' hXj hj hl hT₁ hT₂ hT _ _ _ ih =>
    cases he
    exact .subJoinI hk' hXj hj hl hT₁ hT₂ hT (ih rfl)
  | subJoinL _ hBj hj _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBe)
      (RuleSet.DefEq.mkApp_two_ne_const hj.arity hC.arity_entity)
  | subSing _ hBs hs _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBs.symm.trans hS hL hBe)
      (RuleSet.DefEq.mkApp_two_ne_const hs.arity hC.arity_entity)
  | subRec _ hBR _ hR _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBR.symm.trans hS hL hBe)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const e) (Inf.mkRecTy_isRecTy hR) rfl nofun
        (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hC.arity_entity))
  | subClassSet _ hBc _ hc _ _ =>
    cases he
    obtain rfl := RuleSet.DefEq.const_name_eq (hBe.symm.trans hS hL hBc)
      hC.arity_entity hc.arity
    exact (hC.kgConst_entity.ne_cls hc rfl).elim
  | subClassVar hk' hc' _ hX hDc hBe' ih' _ =>
    cases he
    exact .subClassVar hk' hc' (ih' rfl) hX hDc hBe'
  | subRef _ hr _ _ hBr _ _ _ hcs _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBr.symm.trans hS hL hBe)
      (RuleSet.DefEq.mkRefs_ne_const hr.arity hC.arity_entity hcs)
  | _ => cases he

/-- `Class-Sub` composed with a subsumption from its right side: `⊑*` is transitive, and a class
below a class lies below its `Entity`. -/
theorem SubK.trans_classSub (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B : Term}
    {C D : Name} (hk : k1 = true) (hAC : S.DefEq A (Term.const C []))
    (hBD : S.DefEq B (Term.const D [])) (hC : E.KGAnc S C D) {X : Term}
    (h₂ : SubK E S U k1 Γ B X) : SubK E S U k1 Γ A X := by
  unfold SubK at h₂
  generalize he : KJudgment.sub Γ B X = J at h₂
  induction h₂ generalizing X with
  | subConv hBX =>
    cases he
    exact .subClassSub hk hAC (hBX.symm.trans hS hL hBD) hC
  | subCum hBm _ _ _ _ =>
    cases he
    exact absurd (hBD.symm.trans hS hL hBm) (RuleSet.DefEq.const_ne_former hC.arity_right rfl
      nofun nofun)
  | subPi _ hB₃ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBD.symm.trans hS hL hB₃) (RuleSet.DefEq.const_ne_former hC.arity_right rfl
      nofun nofun)
  | subClassEnt _ hBC' hCe hC' =>
    cases he
    obtain rfl := RuleSet.DefEq.const_name_eq (hBD.symm.trans hS hL hBC')
      hC.arity_right hC'.arity_class
    exact .subClassEnt hk hAC hCe (hC.class_left hC')
  | subClassSub _ hBC' hCD hC' =>
    cases he
    obtain rfl := RuleSet.DefEq.const_name_eq (hBD.symm.trans hS hL hBC')
      hC.arity_right hC'.arity_left
    exact .subClassSub hk hAC hCD (hC.trans hC')
  | subJoinI hk' hXj hj hl hT₁ hT₂ hT _ _ _ ih =>
    cases he
    exact .subJoinI hk' hXj hj hl hT₁ hT₂ hT (ih rfl)
  | subJoinL _ hBj hj _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBD)
      (RuleSet.DefEq.mkApp_two_ne_const hj.arity hC.arity_right)
  | subSing _ hBs hs _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBs.symm.trans hS hL hBD)
      (RuleSet.DefEq.mkApp_two_ne_const hs.arity hC.arity_right)
  | subRec _ hBR _ hR _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBR.symm.trans hS hL hBD)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const D) (Inf.mkRecTy_isRecTy hR) rfl nofun
        (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hC.arity_right))
  | subClassSet _ hBc _ hc _ _ =>
    cases he
    obtain rfl := RuleSet.DefEq.const_name_eq (hBD.symm.trans hS hL hBc)
      hC.arity_right hc.arity
    exact (hC.kgConst_right.ne_cls hc rfl).elim
  | subClassVar hk' hc' _ hX hDc hBe' ih' _ =>
    cases he
    exact .subClassVar hk' hc' (ih' rfl) hX hDc hBe'
  | subRef _ hr _ _ hBr _ _ _ hcs _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBr.symm.trans hS hL hBD)
      (RuleSet.DefEq.mkRefs_ne_const hr.arity hC.arity_right hcs)
  | _ => cases he

/-- `Join-I` composed with a subsumption from its right side: `Join-L` cuts on the premises,
the types of the two joins being joinable, and `Join-I` passes to its premise. -/
theorem SubK.trans_joinI (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B T T₁ T₂ : Term}
    {j : Name} {l : Level} (hk : k1 = true) (hBj : S.DefEq B (Term.mkJoin j l T₁ T₂))
    (hj : E.KGJoin S j) (hl : l.WF U) (hT₁ : Chk E S U k1 Γ T₁ (Term.sort (.succ l)))
    (hT₂ : Chk E S U k1 Γ T₂ (Term.sort (.succ l))) (hT : T = T₁ ∨ T = T₂)
    (hsub : SubK E S U k1 Γ A T) (ih : ∀ {C : Term}, SubK E S U k1 Γ T C → SubK E S U k1 Γ A C)
    {C : Term} (h₂ : SubK E S U k1 Γ B C) : SubK E S U k1 Γ A C := by
  unfold SubK at h₂
  generalize he : KJudgment.sub Γ B C = J at h₂
  induction h₂ generalizing C with
  | subConv hBC =>
    cases he
    exact .subJoinI hk (hBC.symm.trans hS hL hBj) hj hl hT₁ hT₂ hT hsub
  | subCum hBm _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBm)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | subPi _ hB₃ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hB₃)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | subClassEnt _ hBC _ hC =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBC)
      (RuleSet.DefEq.mkApp_two_ne_const hj.arity hC.arity_class)
  | subClassSub _ hBC _ hC =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBC)
      (RuleSet.DefEq.mkApp_two_ne_const hj.arity hC.arity_left)
  | subJoinI hk' hCj hj' hl' hT₁' hT₂' hT' _ _ _ ih' =>
    cases he
    exact .subJoinI hk' hCj hj' hl' hT₁' hT₂' hT' (ih' rfl)
  | subJoinL _ hBj' hj' _ _ _ _ h₁ h₂ _ _ _ _ =>
    cases he
    obtain ⟨h₁₁, h₂₂⟩ := RuleSet.DefEq.mkJoin_inj hj.arity hj'.arity (hBj.symm.trans hS hL hBj')
    rcases hT with rfl | rfl
    · exact ih (SubK.defEq_left hS hL h₁ h₁₁.symm)
    · exact ih (SubK.defEq_left hS hL h₂ h₂₂.symm)
  | subSing _ hBs hs _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBs)
      (RuleSet.DefEq.mkJoin_ne_mkSing hj hs hj.arity hs.arity)
  | subRec _ hBR _ hR _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBR.symm.trans hS hL hBj)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const j) (Inf.mkRecTy_isRecTy hR) rfl nofun
        (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hj.arity))
  | subClassSet _ hBc _ hc _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBc)
      (RuleSet.DefEq.mkApp_two_ne_const hj.arity hc.arity)
  | subClassVar hk' hc' _ hX hDc hBe' ih' _ =>
    cases he
    exact .subClassVar hk' hc' (ih' rfl) hX hDc hBe'
  | @subRef _ _ _ _ _ _ _ _ _ _ cs _ _ hr _ _ hBr _ _ _ hcs _ _ _ _ _ _ _ _ _ _ =>
    cases he
    cases cs with
    | nil => exact absurd rfl hcs
    | cons D ds =>
      rw [Term.mkRefs, Term.mkRef_eq_mkApp] at hBr
      obtain ⟨rfl, -⟩ := RuleSet.DefEq.mkApp_const_inj (as := [T₁, T₂])
        hj.arity hr.arity (hBj.symm.trans hS hL hBr)
      exact absurd rfl (hj.ne_ref hr)
  | _ => cases he

/-- `Rec-Sub` composed with a subsumption from its right side: composes dependent width, depth,
and reordering record subsumptions by instantiating the middle telescope with annotated variables
in `recTel fs₁ ++ Γ`. -/
theorem SubK.trans_rec (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {A B : Term} {w₁ w₂ : Level} {fs₁ fs₂ : List (Name × Term)} (hk : k1 = true)
    (hA₁ : S.DefEq A (mkRecTy w₁ fs₁)) (hB₂ : S.DefEq B (mkRecTy w₂ fs₂))
    (hR₁ : Inf E S U k1 Γ (mkRecTy w₁ fs₁) (Term.sort (.succ (.succ w₁))))
    (hR₂ : Inf E S U k1 Γ (mkRecTy w₂ fs₂) (Term.sort (.succ (.succ w₂))))
    (hw₁ : w₁ ≤ w₂)
    (hsub₁ : ∀ (j : Nat) (l : Name) (A' : Term), fs₂[j]? = some (l, A') → l ∈ fs₁.map Prod.fst)
    (hf₁ : ∀ (j : Nat) (l : Name) (A' : Term) (i : Nat) (A : Term),
      fs₂[j]? = some (l, A') → fs₁[i]? = some (l, A) →
      SubK E S U k1 (recTel fs₁ ++ Γ) (A.liftN (fs₁.length - i))
        (A'.rename (embedRen (fs₁.map Prod.fst) (fs₂.map Prod.fst) j)))
    (ih₁ : ∀ (j : Nat) (l : Name) (A' : Term) (i : Nat) (A : Term),
      fs₂[j]? = some (l, A') → fs₁[i]? = some (l, A) →
      ∀ {C' : Term},
        SubK E S U k1 (recTel fs₁ ++ Γ)
          (A'.rename (embedRen (fs₁.map Prod.fst) (fs₂.map Prod.fst) j)) C' →
        SubK E S U k1 (recTel fs₁ ++ Γ) (A.liftN (fs₁.length - i)) C')
    {C : Term} (h₂ : SubK E S U k1 Γ B C) : SubK E S U k1 Γ A C := by
  have hR₂_ty : (mkRecTy w₂ fs₂).IsRecTy w₂ := Inf.mkRecTy_isRecTy hR₂
  unfold SubK at h₂
  generalize he : KJudgment.sub Γ B C = J at h₂
  induction h₂ generalizing C with
  | subConv hBC =>
    cases he
    exact .subRec hk hA₁ (hBC.symm.trans hS hL hB₂) hR₁ hR₂ hw₁ hsub₁ hf₁
  | subCum hBm _ _ _ _ =>
    cases he
    exact absurd (hB₂.symm.trans hS hL hBm)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .sort) hR₂_ty rfl nofun nofun nofun)
  | subPi _ hB₃ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hB₂.symm.trans hS hL hB₃)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .pi) hR₂_ty rfl nofun nofun nofun)
  | subClassEnt _ hBC _ hC =>
    cases he
    exact absurd (hB₂.symm.trans hS hL hBC)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR₂_ty rfl nofun (fun _ ↦ nofun)
        (fun _ he ↦ by cases he; exact hC.arity_class))
  | subClassSub _ hBC _ hC =>
    cases he
    exact absurd (hB₂.symm.trans hS hL hBC)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR₂_ty rfl nofun (fun _ ↦ nofun)
        (fun _ he ↦ by cases he; exact hC.arity_left))
  | subJoinI hk' hCj hj hl hT₁ hT₂ hT _ _ _ ih' =>
    cases he
    exact .subJoinI hk' hCj hj hl hT₁ hT₂ hT (ih' rfl)
  | subJoinL _ hBj hj _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hB₂.symm.trans hS hL hBj)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR₂_ty rfl nofun (fun _ ↦ nofun)
        (fun _ he ↦ by cases he; exact hj.arity))
  | subSing _ hBs hs _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hB₂.symm.trans hS hL hBs)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR₂_ty rfl nofun (fun _ ↦ nofun)
        (fun _ he ↦ by cases he; exact hs.arity))
  | @subRec _ _ _ w₂' w₃ fs₂' fs₃ _ hB₂' hC₃ hR₂' hR₃ hw₂ hsub₂ hf₂ _ _ _ =>
    cases he
    obtain ⟨hw₂₂', hlen₂, hlab₂, hfields₂⟩ := RuleSet.DefEq.mkRecTy_inj (hB₂.symm.trans hS hL hB₂')
    have hsub₂₁ : ∀ m < fs₂'.length,
        ∃ l, (fs₂'.map Prod.fst)[m]? = some l ∧ l ∈ fs₁.map Prod.fst := by
      intro m hm
      have hm₂ : m < fs₂.length := hlen₂.symm ▸ hm
      have hget₂ : fs₂[m]? = some (fs₂[m]) := List.getElem?_eq_getElem hm₂
      have hmem := hsub₁ m _ _ hget₂
      have hlabm : (fs₂'.map Prod.fst)[m]? = some (fs₂[m]).1 := by
        rw [← hlab₂, List.getElem?_map, hget₂]; rfl
      exact ⟨(fs₂[m]).1, hlabm, hmem⟩
    -- Build annotated variables `ts` inhabiting `recTel (liftRec fs₁.length fs₂' 0)` in
    -- `recTel fs₁ ++ Γ`.
    have hbuild : ∀ n ≤ fs₂'.length, ∃ ts : List Term,
        ts.length = n ∧
        (∀ m (hm : m < n), ts[m]?.map Term.erase =
          some (bvar (fs₁.length - 1 -
            (((fs₂'.map Prod.fst)[m]?.bind fun l ↦ (fs₁.map Prod.fst).idxOf? l).getD 0)))) ∧
        (∀ (m : Nat) (l : Name) (A₂' : Term) (e : Term),
          fs₂'[m]? = some (l, A₂') → ts[m]? = some e →
          Inf E S U k1 (recTel fs₁ ++ Γ) e ((A₂'.liftN fs₁.length m).instList (ts.take m))) := by
      intro n
      induction n with
      | zero =>
        intro _
        exact ⟨[], rfl, fun _ hm ↦ absurd hm (Nat.not_lt_zero _), fun _ _ _ _ _ he ↦ by cases he⟩
      | succ n ihn =>
        intro hn
        obtain ⟨ts, hts_len, hts_er, hts_inf⟩ := ihn (Nat.le_of_succ_le hn)
        have hn_lt : n < fs₂'.length := hn
        have hn_lt₂ : n < fs₂.length := hlen₂.symm ▸ hn_lt
        let p₂' := fs₂'[n]
        let p₂ := fs₂[n]
        have hp₂' : fs₂'[n]? = some p₂' := List.getElem?_eq_getElem hn_lt
        have hp₂ : fs₂[n]? = some p₂ := List.getElem?_eq_getElem hn_lt₂
        have hl_eq : p₂.1 = p₂'.1 := by
          have h1 : (fs₂.map Prod.fst)[n]? = some p₂.1 := by rw [List.getElem?_map, hp₂]; rfl
          have h2 : (fs₂'.map Prod.fst)[n]? = some p₂'.1 := by rw [List.getElem?_map, hp₂']; rfl
          rw [hlab₂, h2] at h1
          exact Option.some.inj h1.symm
        have hA₂_deq : S.DefEq p₂.2 p₂'.2 :=
          hfields₂ n p₂'.1 p₂.2 p₂'.2 (by rw [← hl_eq]; exact hp₂) hp₂'
        have hmem₁ : p₂'.1 ∈ fs₁.map Prod.fst := by
          rw [← hl_eq]; exact hsub₁ n p₂.1 p₂.2 hp₂
        obtain ⟨i₁, hi₁, hlt₁, hget₁⟩ := listIdxOf?_of_mem hmem₁
        have hfs₁_get : ∃ A₁, fs₁[i₁]? = some (p₂'.1, A₁) := by
          rw [List.getElem?_map, Option.map_eq_some_iff] at hget₁
          obtain ⟨⟨l₁, A₁⟩, hfi, rfl⟩ := hget₁
          exact ⟨A₁, hfi⟩
        obtain ⟨A₁, hfi₁⟩ := hfs₁_get
        -- The target type `T_n := (p₂'.2.liftN fs₁.length n).instList ts` is a `KType`.
        have hA₂'K : KType E S U k1 (recTel (fs₂'.take n) ++ Γ) p₂'.2 :=
          Inf.recTel_prefix hR₂' hp₂'
        have htake_len : (fs₂'.take n).length = n := by
          simp [Nat.min_eq_left (Nat.le_of_lt hn_lt)]
        have hT_K : KType E S U k1 (recTel fs₁ ++ Γ) ((p₂'.2.liftN fs₁.length n).instList ts) := by
          obtain ⟨D, ℓ, hD, hDℓ⟩ := hA₂'K
          have hDw := Bidir.weakenRecTel hE (recTel fs₁) (fs := fs₂'.take n) rfl hD
          simp only [recTel_length, htake_len] at hDw
          have hDs := Bidir.substRecTel hE (fs := Term.liftRec fs₁.length (fs₂'.take n) 0)
            (es := ts) (by rw [Term.liftRec_length, htake_len, hts_len]) rfl hDw
            (fun m l A e hm he ↦ by
              rw [Term.liftRec_getElem?, Option.map_eq_some_iff] at hm
              obtain ⟨⟨l', A'⟩, hm₁, heq⟩ := hm
              simp only [Prod.mk.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              have hmlt : m < n := by
                have h := (List.getElem?_eq_some_iff.1 hm₁).1; omega
              rw [List.getElem?_take_of_lt hmlt] at hm₁
              simpa only [Nat.zero_add] using hts_inf m l' A' e hm₁ he)
          have hDℓ' : E.TypeSort S U k1 ((D.liftN fs₁.length n).instList ts) ℓ := by
            have hinst : ∀ (es : List Term) (X : Term),
                E.TypeSort S U k1 X ℓ → E.TypeSort S U k1 (X.instList es) ℓ := by
              intro es
              induction es with
              | nil => intro _ hX; exact hX
              | cons e es ihes => intro X hX; exact ihes _ (hX.inst e es.length)
            exact hinst ts _ (hDℓ.liftN fs₁.length n)
          exact ⟨_, ℓ, hDs, hDℓ'⟩
        -- `ts` is definitionally equal pointwise to the embedding `bvar` list.
        let bvars_n : List Term := (List.range n).map fun m ↦
          bvar (fs₁.length - 1 -
            (((fs₂'.map Prod.fst)[m]?.bind fun l ↦ (fs₁.map Prod.fst).idxOf? l).getD 0))
        have hpw_n : Pointwise S.DefEq bvars_n ts := by
          refine ⟨by simp [bvars_n, hts_len], fun m hm ↦ ?_⟩
          have hmlt : m < n := by simp [bvars_n] at hm; exact hm
          have htsm : ts[m]? = some (ts[m]'(hts_len.symm ▸ hmlt)) :=
            List.getElem?_eq_getElem (hts_len.symm ▸ hmlt)
          have her := hts_er m hmlt
          rw [htsm, Option.map_some, Option.some.injEq] at her
          simp only [bvars_n, List.getElem_map, List.getElem_range]
          exact RuleSet.DefEq.of_erase_eq (by simp [Term.erase, her])
        have hsub_lt_n : ∀ m < n, ∃ l, (fs₂'.map Prod.fst)[m]? = some l ∧ l ∈ fs₁.map Prod.fst :=
          fun m hm ↦ hsub₂₁ m (Nat.lt_trans hm hn_lt)
        have hren_n : (p₂'.2.liftN fs₁.length n).instList bvars_n =
            p₂'.2.rename (embedRen (fs₁.map Prod.fst) (fs₂'.map Prod.fst) n) := by
          simpa only [List.length_map] using
            Term.instList_liftN_eq_rename_embedRen (ls := fs₁.map Prod.fst)
              (ls' := fs₂'.map Prod.fst) (j := n) hsub_lt_n p₂'.2
        have hdeq_T : S.DefEq (p₂.2.rename (embedRen (fs₁.map Prod.fst) (fs₂.map Prod.fst) n))
            ((p₂'.2.liftN fs₁.length n).instList ts) := by
          have hren_p₂ : (p₂.2.liftN fs₁.length n).instList bvars_n =
              p₂.2.rename (embedRen (fs₁.map Prod.fst) (fs₂'.map Prod.fst) n) := by
            simpa only [List.length_map] using
              Term.instList_liftN_eq_rename_embedRen (ls := fs₁.map Prod.fst)
                (ls' := fs₂'.map Prod.fst) (j := n) hsub_lt_n p₂.2
          rw [hlab₂, ← hren_p₂]
          exact RuleSet.DefEq.instList (RuleSet.DefEq.liftN hA₂_deq fs₁.length n) hpw_n
        -- Define the annotated variable `e_n`.
        let T_n := (p₂'.2.liftN fs₁.length n).instList ts
        let e_n := ann (bvar (fs₁.length - 1 - i₁)) T_n
        have hvar_n : Inf E S U k1 (recTel fs₁ ++ Γ) (bvar (fs₁.length - 1 - i₁))
            (A₁.liftN (fs₁.length - i₁)) := Inf.recTel_var hfi₁
        have hsub_n : SubK E S U k1 (recTel fs₁ ++ Γ) (A₁.liftN (fs₁.length - i₁)) T_n :=
          SubK.defEq_right hS hL
            (hf₁ n p₂.1 p₂.2 i₁ A₁ hp₂ (by rw [hl_eq]; exact hfi₁)) hdeq_T
        have he_inf : Inf E S U k1 (recTel fs₁ ++ Γ) e_n T_n :=
          Chk.inf_ann (hT_K.chkSub hvar_n hsub_n)
        refine ⟨ts ++ [e_n], by simp [hts_len], fun m hm ↦ ?_, fun m l A' e hm he ↦ ?_⟩
        · by_cases hlt : m < n
          · rw [List.getElem?_append_left (hts_len.symm ▸ hlt)]
            exact hts_er m hlt
          · have hmeq : m = n := by omega
            subst hmeq
            rw [List.getElem?_append_right (by rw [hts_len]; exact Nat.le_refl _), hts_len,
              Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
            have hmapn : (fs₂'.map Prod.fst)[m]? = some p₂'.1 := by
              rw [List.getElem?_map, hp₂']; rfl
            simp only [e_n, Term.erase, hmapn, Option.bind_some, hi₁, Option.getD_some]
        · by_cases hlt : m < n
          · rw [List.getElem?_append_left (hts_len.symm ▸ hlt)] at he
            rw [List.take_append_of_le_length (by rw [hts_len]; exact Nat.le_of_lt hlt)]
            exact hts_inf m l A' e hm he
          · have hmlt : m < n + 1 := by
              have h := (List.getElem?_eq_some_iff.1 he).1; simp [hts_len] at h; exact h
            have hmeq : m = n := by omega
            subst hmeq
            rw [List.getElem?_append_right (by rw [hts_len]; exact Nat.le_refl _), hts_len,
              Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at he
            subst he
            rw [hp₂', Option.some.injEq] at hm
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
            rw [List.take_append_of_le_length (by rw [hts_len]; exact Nat.le_refl _),
              List.take_of_length_le (by rw [hts_len]; exact Nat.le_refl _)]
            exact he_inf
    obtain ⟨ts, hts_len, hts_er, hts_inf⟩ := hbuild fs₂'.length (Nat.le_refl _)
    let bvars_all : List Term := (List.range fs₂'.length).map fun m ↦
      bvar (fs₁.length - 1 -
        (((fs₂'.map Prod.fst)[m]?.bind fun l ↦ (fs₁.map Prod.fst).idxOf? l).getD 0))
    have hpw_all : Pointwise S.DefEq bvars_all ts := by
      refine ⟨by simp [bvars_all, hts_len], fun m hm ↦ ?_⟩
      have hmlt : m < fs₂'.length := by simp [bvars_all] at hm; exact hm
      have htsm : ts[m]? = some (ts[m]'(hts_len.symm ▸ hmlt)) :=
        List.getElem?_eq_getElem (hts_len.symm ▸ hmlt)
      have her := hts_er m hmlt
      rw [htsm, Option.map_some, Option.some.injEq] at her
      simp only [bvars_all, List.getElem_map, List.getElem_range]
      exact RuleSet.DefEq.of_erase_eq (by simp [Term.erase, her])
    refine .subRec hk hA₁ hC₃ hR₁ hR₃ (hw₁.trans (hw₂₂'.le.trans hw₂)) ?_ ?_
    · intro k l A₃ hk₃
      have hmem₂' : l ∈ fs₂'.map Prod.fst := hsub₂ k l A₃ hk₃
      rw [← hlab₂] at hmem₂'
      obtain ⟨⟨l', A₂⟩, hmem, rfl⟩ := List.mem_map.1 hmem₂'
      obtain ⟨j, hlt, hget⟩ := List.getElem_of_mem hmem
      exact hsub₁ j l' A₂ (by rw [List.getElem?_eq_getElem hlt, hget])
    · intro k l A₃ i A₁ hk₃ hi₁
      have hmem₂' : l ∈ fs₂'.map Prod.fst := hsub₂ k l A₃ hk₃
      obtain ⟨j, hj_idx, hj_lt, hget₂'⟩ := listIdxOf?_of_mem hmem₂'
      rw [List.getElem?_map, Option.map_eq_some_iff] at hget₂'
      obtain ⟨⟨l', A₂'⟩, hj₂', rfl⟩ := hget₂'
      have hj_lt' : j < fs₂'.length := (List.getElem?_eq_some_iff.1 hj₂').1
      have hj_lt₂ : j < fs₂.length := hlen₂.symm ▸ hj_lt'
      let p₂ := fs₂[j]
      have hj₂ : fs₂[j]? = some p₂ := List.getElem?_eq_getElem hj_lt₂
      have hl_eq : p₂.1 = l' := by
        have h1 : (fs₂.map Prod.fst)[j]? = some p₂.1 := by rw [List.getElem?_map, hj₂]; rfl
        have h2 : (fs₂'.map Prod.fst)[j]? = some l' := by rw [List.getElem?_map, hj₂']; rfl
        rw [hlab₂, h2] at h1
        exact Option.some.inj h1.symm
      have hA₂_deq : S.DefEq p₂.2 A₂' :=
        hfields₂ j l' p₂.2 A₂' (by rw [← hl_eq]; exact hj₂) hj₂'
      -- Weaken `hf₂` across `recTel fs₁` and substitute `ts`.
      have h2w := Bidir.weakenRecTel hE (recTel fs₁) (fs := fs₂') rfl (hf₂ k l' A₃ j A₂' hk₃ hj₂')
      simp only [recTel_length] at h2w
      have h2s := Bidir.substRecTel hE (fs := Term.liftRec fs₁.length fs₂' 0) (es := ts)
        (by rw [Term.liftRec_length, hts_len]) rfl h2w (fun m l_m A_m e_m hm he_m ↦ by
          rw [Term.liftRec_getElem?, Option.map_eq_some_iff] at hm
          obtain ⟨⟨l₁, A₁'⟩, hm₁, heq⟩ := hm
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          simpa only [Nat.zero_add] using hts_inf m l₁ A₁' e_m hm₁ he_m)
      -- Convert left side to `p₂.2.rename (embedRen ls₁ ls₂ j)`.
      have hleft_deq : S.DefEq (p₂.2.rename (embedRen (fs₁.map Prod.fst) (fs₂.map Prod.fst) j))
          (((A₂'.liftN (fs₂'.length - j)).liftN fs₁.length fs₂'.length).instList ts) := by
        have hsub_lt_j : ∀ m < j, ∃ l, (fs₂'.map Prod.fst)[m]? = some l ∧ l ∈ fs₁.map Prod.fst :=
          fun m hm ↦ hsub₂₁ m (Nat.lt_trans hm hj_lt')
        have hren_L₂ : ((p₂.2.liftN (fs₂'.length - j)).liftN fs₁.length fs₂'.length).instList
            bvars_all = p₂.2.rename (embedRen (fs₁.map Prod.fst) (fs₂'.map Prod.fst) j) := by
          have h1 := Term.instList_liftN_eq_rename_embedRen (ls := fs₁.map Prod.fst)
            (ls' := fs₂'.map Prod.fst) (j := fs₂'.length) hsub₂₁ (p₂.2.liftN (fs₂'.length - j))
          simp only [List.length_map] at h1
          rw [h1]
          simpa only [List.length_map] using Term.liftN_rename_embedRen_full
            (ls₁ := fs₁.map Prod.fst) (ls₂ := fs₂'.map Prod.fst) (j := j)
            (by rw [List.length_map]; exact Nat.le_of_lt hj_lt') hsub_lt_j p₂.2
        rw [hlab₂, ← hren_L₂]
        exact RuleSet.DefEq.instList
          (RuleSet.DefEq.liftN (RuleSet.DefEq.liftN hA₂_deq _ 0) _ _) hpw_all
      -- Convert right side to `A₃.rename (embedRen ls₁ ls₃ k)`.
      have hright_deq : S.DefEq
          (((A₃.rename (embedRen (fs₂'.map Prod.fst) (fs₃.map Prod.fst) k)).liftN
              fs₁.length fs₂'.length).instList ts)
          (A₃.rename (embedRen (fs₁.map Prod.fst) (fs₃.map Prod.fst) k)) := by
        have h1 := Term.instList_liftN_eq_rename_embedRen (ls := fs₁.map Prod.fst)
          (ls' := fs₂'.map Prod.fst) (j := fs₂'.length) hsub₂₁
          (A₃.rename (embedRen (fs₂'.map Prod.fst) (fs₃.map Prod.fst) k))
        simp only [List.length_map] at h1
        have hsub₃₂ : ∀ m < k, ∃ l, (fs₃.map Prod.fst)[m]? = some l ∧ l ∈ fs₂'.map Prod.fst := by
          intro m hm
          have hlt : m < fs₃.length := Nat.lt_trans hm (List.getElem?_eq_some_iff.1 hk₃).1
          exact ⟨(fs₃[m]).1, by simp [hlt], hsub₂ m _ _ (List.getElem?_eq_getElem hlt)⟩
        have hcomp : (A₃.rename (embedRen (fs₂'.map Prod.fst) (fs₃.map Prod.fst) k)).rename
            (embedRen (fs₁.map Prod.fst) (fs₂'.map Prod.fst) fs₂'.length) =
            A₃.rename (embedRen (fs₁.map Prod.fst) (fs₃.map Prod.fst) k) := by
          rw [Term.rename_rename]
          apply Term.rename_ext
          intro v
          simpa only [Function.comp_apply, List.length_map] using
            Term.embedRen_comp (ls₁ := fs₁.map Prod.fst) (ls₂ := fs₂'.map Prod.fst)
              (ls₃ := fs₃.map Prod.fst) (k := k)
              (by simpa only [List.length_map] using hsub₂₁) hsub₃₂ v
        rw [← hcomp, ← h1]
        exact (RuleSet.DefEq.instList (RuleSet.DefEq.refl _) hpw_all).symm
      exact ih₁ j l' p₂.2 i A₁ (by rw [← hl_eq]; exact hj₂) hi₁
        (SubK.defEq hS hL h2s hleft_deq.symm hright_deq)
  | subClassSet _ hBc _ hc _ _ =>
    cases he
    exact absurd (hB₂.symm.trans hS hL hBc)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR₂_ty rfl nofun (fun _ ↦ nofun)
        (fun _ he ↦ by cases he; exact hc.arity))
  | subClassVar hk' hc' _ hX hDc hBe' ih' _ =>
    cases he
    exact .subClassVar hk' hc' (ih' rfl) hX hDc hBe'
  | @subRef _ _ _ _ _ _ _ _ _ _ cs _ _ hr _ _ hBr _ _ _ hcs _ _ _ _ _ _ _ _ _ _ =>
    cases he
    cases cs with
    | nil => exact absurd rfl hcs
    | cons D ds =>
      rw [Term.mkRefs, Term.mkRef_eq_mkApp] at hBr
      exact absurd (hB₂.symm.trans hS hL hBr)
        (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR₂_ty (head?_mkApp_const _ _ _) nofun
          (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hr.arity))
  | _ => cases he

/-- `Class ⊑ Sort ℓ` composed with a subsumption from its right side. -/
theorem SubK.trans_classSet (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B : Term}
    {cls : Name} {ℓ : Level} (hk : k1 = true) (hAc : S.DefEq A (Term.const cls []))
    (hBℓ : S.DefEq B (Term.sort ℓ)) (hc : E.KGCls S cls) (hcum : (Level.succ .zero).CumLe ℓ)
    (hℓ : ℓ.WF U) {C : Term} (h₂ : SubK E S U k1 Γ B C) : SubK E S U k1 Γ A C := by
  unfold SubK at h₂
  generalize he : KJudgment.sub Γ B C = J at h₂
  induction h₂ generalizing C with
  | subConv hBC =>
    cases he
    exact .subClassSet hk hAc (hBC.symm.trans hS hL hBℓ) hc hcum hℓ
  | subCum hBm hCn hmn _ hn =>
    cases he
    have hle := Level.CumLe.of_equiv (RuleSet.DefEq.sort_inj (hBℓ.symm.trans hS hL hBm))
    exact .subClassSet hk hAc hCn hc (hcum.trans (hle.trans hmn)) hn
  | subPi _ hB₁ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBℓ.symm.trans hS hL hB₁)
      (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | subClassEnt _ hBC _ hC =>
    cases he
    exact absurd (hBC.symm.trans hS hL hBℓ)
      (RuleSet.DefEq.const_ne_former hC.arity_class rfl nofun nofun)
  | subClassSub _ hBC _ hC =>
    cases he
    exact absurd (hBC.symm.trans hS hL hBℓ)
      (RuleSet.DefEq.const_ne_former hC.arity_left rfl nofun nofun)
  | subJoinI hk' hCj hj hl hT₁ hT₂ hT _ _ _ ih' =>
    cases he
    exact .subJoinI hk' hCj hj hl hT₁ hT₂ hT (ih' rfl)
  | subJoinL _ hBj hj _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBℓ)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | subSing _ hBs hs _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBs.symm.trans hS hL hBℓ)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | subRec _ hBR _ hR _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBR.symm.trans hS hL hBℓ)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .sort) (Inf.mkRecTy_isRecTy hR) rfl nofun nofun nofun)
  | subClassSet _ hBc _ hc' _ _ =>
    cases he
    exact absurd (hBc.symm.trans hS hL hBℓ)
      (RuleSet.DefEq.const_ne_former hc'.arity rfl nofun nofun)
  | subClassVar hk' hc' _ hX hDc hBe ih' _ =>
    cases he
    exact .subClassVar hk' hc' (ih' rfl) hX hDc hBe
  | subRef _ hr _ _ hBr _ _ _ hcs _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBr.symm.trans hS hL hBℓ)
      (RuleSet.DefEq.mkRefs_ne_former hr.arity hcs rfl nofun nofun)
  | _ => cases he

/-- `subClassVar` composed with a subsumption from its right side: `Entity` is not a class. -/
theorem SubK.trans_classVar (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B X D : Term}
    {cls e : Name} (hk : k1 = true) (hc : E.KGClassEnt S cls e) (hAX : SubK E S U k1 Γ A X)
    (hX : Inf E S U k1 Γ X D) (hDc : S.DefEq D (Term.const cls []))
    (hBe : S.DefEq B (Term.const e [])) {C : Term} (h₂ : SubK E S U k1 Γ B C) :
    SubK E S U k1 Γ A C := by
  unfold SubK at h₂
  generalize he : KJudgment.sub Γ B C = J at h₂
  induction h₂ generalizing C with
  | subConv hBC =>
    cases he
    exact .subClassVar hk hc hAX hX hDc (hBC.symm.trans hS hL hBe)
  | subCum hBm _ _ _ _ =>
    cases he
    exact absurd (hBe.symm.trans hS hL hBm)
      (RuleSet.DefEq.const_ne_former hc.arity_entity rfl nofun nofun)
  | subPi _ hB₃ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBe.symm.trans hS hL hB₃)
      (RuleSet.DefEq.const_ne_former hc.arity_entity rfl nofun nofun)
  | subClassEnt _ hBC' _ hC' =>
    cases he
    obtain rfl := RuleSet.DefEq.const_name_eq (hBe.symm.trans hS hL hBC')
      hc.arity_entity hC'.arity_class
    obtain ⟨k, -, hek, hwf, -, rfl, -, -⟩ := id hc
    obtain ⟨k', hCk', -, -, hmem, -⟩ := id hC'
    have hkeq : k = k' := by rw [hek] at hCk'; cases hCk'; rfl
    subst hkeq
    exact (hwf.entity_not_class hmem).elim
  | subClassSub _ hBC' _ hC' =>
    cases he
    obtain rfl := RuleSet.DefEq.const_name_eq (hBe.symm.trans hS hL hBC')
      hc.arity_entity hC'.arity_left
    obtain ⟨k, -, hek, hwf, -, rfl, -, -⟩ := id hc
    obtain ⟨k', hCk', -, -, hmem, -⟩ := id hC'
    have hkeq : k = k' := by rw [hek] at hCk'; cases hCk'; rfl
    subst hkeq
    exact (hwf.entity_not_class hmem).elim
  | subJoinI hk' hCj hj hl hT₁ hT₂ hT _ _ _ ih' =>
    cases he
    exact .subJoinI hk' hCj hj hl hT₁ hT₂ hT (ih' rfl)
  | subJoinL _ hBj hj _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBe)
      (RuleSet.DefEq.mkApp_two_ne_const hj.arity hc.arity_entity)
  | subSing _ hBs hs _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBs.symm.trans hS hL hBe)
      (RuleSet.DefEq.mkApp_two_ne_const hs.arity hc.arity_entity)
  | subRec _ hBR _ hR _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBR.symm.trans hS hL hBe)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const e) (Inf.mkRecTy_isRecTy hR) rfl nofun
        (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hc.arity_entity))
  | subClassSet _ hBc _ hc' _ _ =>
    cases he
    obtain rfl := RuleSet.DefEq.const_name_eq (hBe.symm.trans hS hL hBc)
      hc.arity_entity hc'.arity
    exact (hc.kgConst_entity.ne_cls hc' rfl).elim
  | subClassVar hk' hc' _ hX' hDc' hBe' ih' _ =>
    cases he
    exact .subClassVar hk' hc' (ih' rfl) hX' hDc' hBe'
  | subRef _ hr _ _ hBr _ _ _ hcs _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBr.symm.trans hS hL hBe)
      (RuleSet.DefEq.mkRefs_ne_const hr.arity hc.arity_entity hcs)
  | _ => cases he

/-- `Ref-Sub` composed with a subsumption from its right side. -/
theorem SubK.trans_ref (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B R R' : Term}
    {r : Name} {l l' w w' : Level} {cs cs' : List Name} (hk : k1 = true) (hr : E.KGRef S r)
    (hl : l.WF U) (hl' : l'.WF U) (hA : S.DefEq A (mkRefs r l R cs))
    (hB : S.DefEq B (mkRefs r l' R' cs')) (hR : R.IsRecTy w) (hR' : R'.IsRecTy w')
    (hcs : cs ≠ []) (hcs' : cs' ≠ []) (hin : ∀ C ∈ cs, E.KGClassIn S C r)
    (hin' : ∀ C ∈ cs', E.KGClassIn S C r) (hRt : Chk E S U k1 Γ R (Term.sort (.succ l)))
    (hR't : Chk E S U k1 Γ R' (Term.sort (.succ l'))) (hsubR : SubK E S U k1 Γ R R')
    (hanc : ∀ D' ∈ cs', ∃ D ∈ cs, E.KGAnc S D D')
    (ihR : ∀ {X : Term}, SubK E S U k1 Γ R' X → SubK E S U k1 Γ R X) {C : Term}
    (h₂ : SubK E S U k1 Γ B C) : SubK E S U k1 Γ A C := by
  unfold SubK at h₂
  generalize he : KJudgment.sub Γ B C = J at h₂
  induction h₂ generalizing C with
  | subConv hBC =>
    cases he
    exact .subRef hk hr hl hl' hA (hBC.symm.trans hS hL hB) hR hR' hcs hcs' hin hin' hRt hR't
      hsubR hanc
  | subCum hBm _ _ _ _ =>
    cases he
    exact absurd (hB.symm.trans hS hL hBm)
      (RuleSet.DefEq.mkRefs_ne_former hr.arity hcs' rfl nofun nofun)
  | subPi _ hB₃ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hB.symm.trans hS hL hB₃)
      (RuleSet.DefEq.mkRefs_ne_former hr.arity hcs' rfl nofun nofun)
  | subClassEnt _ hBC _ hC =>
    cases he
    exact absurd (hB.symm.trans hS hL hBC)
      (RuleSet.DefEq.mkRefs_ne_const hr.arity hC.arity_class hcs')
  | subClassSub _ hBC _ hC =>
    cases he
    exact absurd (hB.symm.trans hS hL hBC)
      (RuleSet.DefEq.mkRefs_ne_const hr.arity hC.arity_left hcs')
  | subJoinI hk' hCj hj hl'' hT₁ hT₂ hT _ _ _ ih' =>
    cases he
    exact .subJoinI hk' hCj hj hl'' hT₁ hT₂ hT (ih' rfl)
  | subJoinL _ hBj hj _ _ _ _ _ _ _ _ _ _ =>
    cases he
    cases cs' with
    | nil => exact absurd rfl hcs'
    | cons D ds =>
      rw [Term.mkRefs, Term.mkRef_eq_mkApp] at hB
      obtain ⟨rfl, -⟩ := RuleSet.DefEq.mkApp_const_inj (as' := [_, _])
        hr.arity hj.arity (hB.symm.trans hS hL hBj)
      exact absurd rfl (hj.ne_ref hr)
  | subSing _ hBs hs _ _ _ _ _ _ _ _ =>
    cases he
    cases cs' with
    | nil => exact absurd rfl hcs'
    | cons D ds =>
      rw [Term.mkRefs, Term.mkRef_eq_mkApp] at hB
      obtain ⟨rfl, -⟩ := RuleSet.DefEq.mkApp_const_inj (as' := [_, _])
        hr.arity hs.arity (hB.symm.trans hS hL hBs)
      exact absurd rfl (hs.ne_ref hr)
  | subRec _ hBR _ hR₀ _ _ _ _ _ _ _ =>
    cases he
    cases cs' with
    | nil => exact absurd rfl hcs'
    | cons D ds =>
      rw [Term.mkRefs, Term.mkRef_eq_mkApp] at hB
      exact absurd (hBR.symm.trans hS hL hB)
        (RuleSet.DefEq.isRecTy_ne_former (hd := .const r) (Inf.mkRecTy_isRecTy hR₀)
          (head?_mkApp_const _ _ _) nofun (fun _ ↦ nofun) (fun _ he ↦ by cases he; exact hr.arity))
  | subClassSet _ hBc _ hc _ _ =>
    cases he
    exact absurd (hB.symm.trans hS hL hBc)
      (RuleSet.DefEq.mkRefs_ne_const hr.arity hc.arity hcs')
  | subClassVar hk' hc' _ hX hDc hBe ih' _ =>
    cases he
    exact .subClassVar hk' hc' (ih' rfl) hX hDc hBe
  | @subRef _ _ _ R₁ R₂ r₂ l₁ l₂ w₁ w₂ cs₁ cs₂ _ hr₂ _ hl₂ hB₂ hC₂ hR₁ hR₂ hcs₁ hcs₂
      hin₁ hin₂ _ hR₂t hsubR₂ hanc₂ _ _ _ =>
    cases he
    have hr_eq : r = r₂ := by
      cases cs' with
      | nil => exact absurd rfl hcs'
      | cons D ds =>
        cases cs₁ with
        | nil => exact absurd rfl hcs₁
        | cons D₁ ds₁ =>
          have h := hB.symm.trans hS hL hB₂
          rw [Term.mkRefs, Term.mkRef_eq_mkApp, Term.mkRefs, Term.mkRef_eq_mkApp] at h
          exact (RuleSet.DefEq.mkApp_const_inj hr.arity hr₂.arity h).1
    subst hr_eq
    obtain ⟨hRR₁, hcs_eq⟩ := RuleSet.DefEq.mkRefs_inj hr.arity hr₂.arity hR' hR₁
      (fun D hD ↦ let ⟨_, _, _, _, _, _, ha, _⟩ := hin' D hD; ha)
      (fun D hD ↦ let ⟨_, _, _, _, _, _, ha, _⟩ := hin₁ D hD; ha)
      (hB.symm.trans hS hL hB₂)
    subst hcs_eq
    refine .subRef hk hr hl hl₂ hA hC₂ hR hR₂ hcs hcs₂ hin hin₂ hRt hR₂t
      (ihR (SubK.defEq_left hS hL hsubR₂ hRR₁.symm)) fun D₂ hD₂ ↦ ?_
    obtain ⟨D₁, hD₁, ha₂⟩ := hanc₂ D₂ hD₂
    obtain ⟨D, hD, ha₁⟩ := hanc D₁ hD₁
    exact ⟨D, hD, ha₁.trans ha₂⟩
  | _ => cases he

/-- The statement of the transitivity of `⊑_K`, by judgment shape. -/
def KJudgment.TransMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .sub Γ A B => ∀ {C : Term}, SubK E S U k1 Γ B C → SubK E S U k1 Γ A C
  | _ => True

/-- By induction on the first subsumption and, where it ends at a universe, a `Π`-type, a class,
`Entity`, a join, a record type, or a refinement, on the second. -/
theorem Bidir.transMotive (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {j : KJudgment} (h : Bidir E S U k1 j) : j.TransMotive E S U k1 := by
  induction h with
  | subConv hAB =>
    intro C h₂
    exact SubK.defEq_left hS hL h₂ hAB.symm
  | subCum hAm hBn hmn hm hn =>
    intro C h₂
    exact SubK.trans_cum hS hL hAm hBn hmn hm hn h₂
  | subPi hk hA₁ hB₂ hP₁ hP₂ hdom hcod _ _ ih =>
    intro C h₂
    exact SubK.trans_pi hS hL hk hA₁ hB₂ hP₁ hP₂ hdom hcod ih h₂
  | subClassEnt hk hAC hBe hC =>
    intro C' h₂
    exact SubK.trans_classEnt hS hL hk hAC hBe hC h₂
  | subClassSub hk hAC hBD hC =>
    intro C' h₂
    exact SubK.trans_classSub hS hL hk hAC hBD hC h₂
  | subJoinI hk hBj hj hl hT₁ hT₂ hT hsub _ _ ih =>
    intro C h₂
    exact SubK.trans_joinI hS hL hk hBj hj hl hT₁ hT₂ hT hsub ih h₂
  | subJoinL hk hAj hj hl hT₁ hT₂ hB _ _ _ _ ih₁ ih₂ =>
    intro C h₂
    exact .subJoinL hk hAj hj hl hT₁ hT₂ (SubK.joinTarget_right hS hL hB h₂) (ih₁ h₂) (ih₂ h₂)
  | subSing hk hAs hs hl hT hb hB _ _ _ ih =>
    intro C h₂
    exact .subSing hk hAs hs hl hT hb (SubK.data_right hS hL hB h₂) (ih h₂)
  | subRec hk hA₁ hB₂ hR₁ hR₂ hw hsub hf _ _ ih =>
    intro C h₂
    exact SubK.trans_rec hE hS hL hk hA₁ hB₂ hR₁ hR₂ hw hsub hf ih h₂
  | subClassSet hk hAc hBℓ hc hcum hℓ =>
    intro C h₂
    exact SubK.trans_classSet hS hL hk hAc hBℓ hc hcum hℓ h₂
  | subClassVar hk hc hAX hX hDc hBe _ _ =>
    intro C h₂
    exact SubK.trans_classVar hS hL hk hc hAX hX hDc hBe h₂
  | subRef hk hr hl hl' hA hB hR hR' hcs hcs' hin hin' hRt hR't hsubR hanc _ _ ihR =>
    intro C h₂
    exact SubK.trans_ref hS hL hk hr hl hl' hA hB hR hR' hcs hcs' hin hin' hRt hR't hsubR hanc
      ihR h₂
  | _ => trivial

/-- `lem:mltt-k1-trans`: transitivity of `⊑_K`, in K₀ and K₁. -/
theorem SubK.trans (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {A B C : Term} (h₁ : SubK E S U k1 Γ A B) (h₂ : SubK E S U k1 Γ B C) :
    SubK E S U k1 Γ A C :=
  h₁.transMotive hE hS hL h₂

/-! ### The reduct under the outermost annotations -/

/-- The statement that a checked term that is neither an abstraction, a pair, a reflexivity proof,
nor a record literal infers a type, by judgment shape. -/
def KJudgment.InfMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .chk Γ a _ => (∀ A b, a ≠ Term.lam A b) → (∀ x y, a ≠ Term.pair x y) →
      (∀ x, a ≠ Term.refl x) → a ≠ Term.rvalEmpty → (∀ k x y, a ≠ Term.rvalCons k x y) →
      ∃ D, Inf E S U k1 Γ a D
  | _ => True

theorem Bidir.infMotive {j : KJudgment} (h : Bidir E S U k1 j) : j.InfMotive E S U k1 := by
  induction h with
  | chkLam => intro hl _ _ _ _; exact (hl _ _ rfl).elim
  | chkPair => intro _ hp _ _ _; exact (hp _ _ rfl).elim
  | chkRefl => intro _ _ hr _ _; exact (hr _ rfl).elim
  | chkRvalEmpty => intro _ _ _ he _; exact (he rfl).elim
  | chkRvalConsHit => intro _ _ _ _ hc; exact (hc _ _ _ rfl).elim
  | chkRvalConsExtra => intro _ _ _ _ hc; exact (hc _ _ _ rfl).elim
  | chkClassMem _ _ _ _ hc _ => intro _ _ _ _ _; exact ⟨_, .const hc.type?_class rfl (by simp)⟩
  | chkSub _ _ hinf _ _ _ _ => intro _ _ _ _ _; exact ⟨_, hinf⟩
  | chkSing _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | chkJoin _ _ _ _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | _ => trivial

/-- A checked term that is neither an abstraction, a pair, a reflexivity proof, nor a record
literal infers a type: `Chk-Sub` infers it, `chkClassMem` infers `Set`, and `Sing-I` and `Join-I`
in checking pass to their premises. -/
theorem Chk.inf_of_not_intro {Γ : Ctx} {a A : Term} (h : Chk E S U k1 Γ a A)
    (hl : ∀ A b, a ≠ Term.lam A b) (hp : ∀ x y, a ≠ Term.pair x y)
    (hr : ∀ x, a ≠ Term.refl x) (he : a ≠ Term.rvalEmpty)
    (hc : ∀ k x y, a ≠ Term.rvalCons k x y) : ∃ D, Inf E S U k1 Γ a D :=
  h.infMotive hl hp hr he hc

/-- A term checked against a type, whose form under its outermost annotations is a `Π`-type,
infers. -/
theorem Chk.inf_of_stripAnn_pi {Γ : Ctx} {t T A B : Term} (h : Chk E S U k1 Γ t T)
    (hs : t.stripAnn = Term.pi A B) : ∃ D, Inf E S U k1 Γ t D :=
  h.inf_of_not_intro (by rintro _ _ rfl; simp [stripAnn] at hs)
    (by rintro _ _ rfl; simp [stripAnn] at hs) (by rintro _ rfl; simp [stripAnn] at hs)
    (by rintro rfl; simp [stripAnn] at hs) (by rintro _ _ _ rfl; simp [stripAnn] at hs)

theorem Chk.inf_of_stripAnn_sigma {Γ : Ctx} {t T A B : Term} (h : Chk E S U k1 Γ t T)
    (hs : t.stripAnn = Term.sigma A B) : ∃ D, Inf E S U k1 Γ t D :=
  h.inf_of_not_intro (by rintro _ _ rfl; simp [stripAnn] at hs)
    (by rintro _ _ rfl; simp [stripAnn] at hs) (by rintro _ rfl; simp [stripAnn] at hs)
    (by rintro rfl; simp [stripAnn] at hs) (by rintro _ _ _ rfl; simp [stripAnn] at hs)

theorem Chk.inf_of_stripAnn_ident {Γ : Ctx} {t T A a b : Term} (h : Chk E S U k1 Γ t T)
    (hs : t.stripAnn = Term.ident A a b) : ∃ D, Inf E S U k1 Γ t D :=
  h.inf_of_not_intro (by rintro _ _ rfl; simp [stripAnn] at hs)
    (by rintro _ _ rfl; simp [stripAnn] at hs) (by rintro _ rfl; simp [stripAnn] at hs)
    (by rintro rfl; simp [stripAnn] at hs) (by rintro _ _ _ rfl; simp [stripAnn] at hs)

theorem Chk.inf_of_stripAnn_recEmpty {Γ : Ctx} {t T : Term} {w : Level} (h : Chk E S U k1 Γ t T)
    (hs : t.stripAnn = Term.recEmpty w) : ∃ D, Inf E S U k1 Γ t D :=
  h.inf_of_not_intro (by rintro _ _ rfl; simp [stripAnn] at hs)
    (by rintro _ _ rfl; simp [stripAnn] at hs) (by rintro _ rfl; simp [stripAnn] at hs)
    (by rintro rfl; simp [stripAnn] at hs) (by rintro _ _ _ rfl; simp [stripAnn] at hs)

theorem Chk.inf_of_stripAnn_recCons {Γ : Ctx} {t T A R : Term} {l : Name} (h : Chk E S U k1 Γ t T)
    (hs : t.stripAnn = Term.recCons l A R) : ∃ D, Inf E S U k1 Γ t D :=
  h.inf_of_not_intro (by rintro _ _ rfl; simp [stripAnn] at hs)
    (by rintro _ _ rfl; simp [stripAnn] at hs) (by rintro _ rfl; simp [stripAnn] at hs)
    (by rintro rfl; simp [stripAnn] at hs) (by rintro _ _ _ rfl; simp [stripAnn] at hs)

/-- A type whose form under its outermost annotations is a `Π`-type names that `Π`-type as its
reduct, a type. -/
theorem Inf.pi_of_stripAnn {Γ : Ctx} : ∀ {P D A B : Term}, Inf E S U k1 Γ P D →
    P.stripAnn = Term.pi A B → ∃ ℓ, Inf E S U k1 Γ (Term.pi A B) (Term.sort ℓ) := by
  intro P
  induction P with
  | ann a X iha _ =>
    intro D A B h hs
    obtain ⟨-, ha, -⟩ := h.ann_inv
    obtain ⟨D', hD'⟩ := ha.inf_of_stripAnn_pi hs
    exact iha hD' hs
  | pi A' B' _ _ =>
    intro D A B h hs
    cases hs
    obtain ⟨ℓ, rfl⟩ := h.pi_sort
    exact ⟨ℓ, h⟩
  | _ =>
    intro D A B _ hs
    simp [stripAnn] at hs

theorem Inf.sigma_of_stripAnn {Γ : Ctx} : ∀ {P D A B : Term}, Inf E S U k1 Γ P D →
    P.stripAnn = Term.sigma A B → ∃ ℓ, Inf E S U k1 Γ (Term.sigma A B) (Term.sort ℓ) := by
  intro P
  induction P with
  | ann a X iha _ =>
    intro D A B h hs
    obtain ⟨-, ha, -⟩ := h.ann_inv
    obtain ⟨D', hD'⟩ := ha.inf_of_stripAnn_sigma hs
    exact iha hD' hs
  | sigma A' B' _ _ =>
    intro D A B h hs
    cases hs
    obtain ⟨ℓ, rfl⟩ := h.sigma_sort
    exact ⟨ℓ, h⟩
  | _ =>
    intro D A B _ hs
    simp [stripAnn] at hs

theorem Inf.ident_of_stripAnn {Γ : Ctx} : ∀ {P D A a b : Term}, Inf E S U k1 Γ P D →
    P.stripAnn = Term.ident A a b → Inf E S U k1 Γ (Term.ident A a b) (Term.sort .zero) := by
  intro P
  induction P with
  | ann x X ihx _ =>
    intro D A a b h hs
    obtain ⟨-, hx, -⟩ := h.ann_inv
    obtain ⟨D', hD'⟩ := hx.inf_of_stripAnn_ident hs
    exact ihx hD' hs
  | ident A' a' b' _ _ _ =>
    intro D A a b h hs
    cases hs
    obtain rfl := h.ident_sort
    exact h
  | _ =>
    intro D A a b _ hs
    simp [stripAnn] at hs

theorem Inf.recEmpty_of_stripAnn {Γ : Ctx} : ∀ {P D : Term} {w : Level}, Inf E S U k1 Γ P D →
    P.stripAnn = Term.recEmpty w →
    Inf E S U k1 Γ (Term.recEmpty w) (Term.sort (.succ (.succ w))) := by
  intro P
  induction P with
  | ann x X ihx _ =>
    intro D w h hs
    obtain ⟨-, hx, -⟩ := h.ann_inv
    obtain ⟨D', hD'⟩ := hx.inf_of_stripAnn_recEmpty hs
    exact ihx hD' hs
  | recEmpty w' =>
    intro D w h hs
    cases hs
    obtain ⟨_, _, rfl⟩ := h.recEmpty_inv
    exact h
  | _ =>
    intro D w _ hs
    simp [stripAnn] at hs

theorem Inf.recCons_of_stripAnn {Γ : Ctx} : ∀ {P D A R : Term} {l : Name}, Inf E S U k1 Γ P D →
    P.stripAnn = Term.recCons l A R →
    ∃ w, Inf E S U k1 Γ (Term.recCons l A R) (Term.sort (.succ (.succ w))) := by
  intro P
  induction P with
  | ann x X ihx _ =>
    intro D A R l h hs
    obtain ⟨-, hx, -⟩ := h.ann_inv
    obtain ⟨D', hD'⟩ := hx.inf_of_stripAnn_recCons hs
    exact ihx hD' hs
  | recCons l' A' R' _ _ =>
    intro D A R l h hs
    cases hs
    obtain ⟨w, rfl⟩ := h.recCons_sort
    exact ⟨w, h⟩
  | _ =>
    intro D A R l _ hs
    simp [stripAnn] at hs

theorem KType.pi_of_stripAnn {Γ : Ctx} {P A B : Term} (h : KType E S U k1 Γ P)
    (hs : P.stripAnn = Term.pi A B) : ∃ ℓ, Inf E S U k1 Γ (Term.pi A B) (Term.sort ℓ) := by
  obtain ⟨D, -, hD, -⟩ := h
  exact hD.pi_of_stripAnn hs

theorem KType.sigma_of_stripAnn {Γ : Ctx} {P A B : Term} (h : KType E S U k1 Γ P)
    (hs : P.stripAnn = Term.sigma A B) :
    ∃ ℓ, Inf E S U k1 Γ (Term.sigma A B) (Term.sort ℓ) := by
  obtain ⟨D, -, hD, -⟩ := h
  exact hD.sigma_of_stripAnn hs

theorem KType.ident_of_stripAnn {Γ : Ctx} {P A a b : Term} (h : KType E S U k1 Γ P)
    (hs : P.stripAnn = Term.ident A a b) :
    Inf E S U k1 Γ (Term.ident A a b) (Term.sort .zero) := by
  obtain ⟨D, -, hD, -⟩ := h
  exact hD.ident_of_stripAnn hs

theorem KType.recEmpty_of_stripAnn {Γ : Ctx} {P : Term} {w : Level} (h : KType E S U k1 Γ P)
    (hs : P.stripAnn = Term.recEmpty w) :
    Inf E S U k1 Γ (Term.recEmpty w) (Term.sort (.succ (.succ w))) := by
  obtain ⟨D, -, hD, -⟩ := h
  exact hD.recEmpty_of_stripAnn hs

theorem KType.recCons_of_stripAnn {Γ : Ctx} {P A R : Term} {l : Name} (h : KType E S U k1 Γ P)
    (hs : P.stripAnn = Term.recCons l A R) :
    ∃ w, Inf E S U k1 Γ (Term.recCons l A R) (Term.sort (.succ (.succ w))) := by
  obtain ⟨D, -, hD, -⟩ := h
  exact hD.recCons_of_stripAnn hs

theorem KType.recTy_of_stripAnn {Γ : Ctx} {P R : Term} {w : Level} (h : KType E S U k1 Γ P)
    (hs : P.stripAnn = R) (hR : R.IsRecTy w) :
    Inf E S U k1 Γ R (Term.sort (.succ (.succ w))) := by
  cases hR with
  | empty _ => exact h.recEmpty_of_stripAnn hs
  | cons l A R' hR' hfresh =>
    obtain ⟨w', h'⟩ := h.recCons_of_stripAnn hs
    have heq := h'.recTy_sort (.cons l A R' hR' hfresh)
    rwa [heq] at h'

/-! ### Joins, singletons, and refinements -/

/-- The partial application of the join to a type of `Sort (l+1)`, and the types along the
spine: Rule `Const` and `Inf-App`. -/
theorem Inf.mkJoin_spine {Γ : Ctx} {j : Name} {l : Level} {T₁ : Term} (hj : E.KGJoin S j)
    (hl : l.WF U) (hT₁ : Chk E S U k1 Γ T₁ (Term.sort (.succ l))) :
    Inf E S U k1 Γ (Term.const j [l])
      (Term.pi (Term.sort (.succ l)) (Term.pi (Term.sort (.succ l)) (Term.sort (.succ l)))) ∧
    (∃ ℓ, Inf E S U k1 Γ (Term.pi (Term.sort (.succ l))
      (Term.pi (Term.sort (.succ l)) (Term.sort (.succ l)))) (Term.sort ℓ)) ∧
    Inf E S U k1 Γ (Term.app (Term.const j [l]) T₁)
      (Term.pi (Term.sort (.succ l)) (Term.sort (.succ l))) ∧
    ∃ ℓ, Inf E S U k1 Γ (Term.pi (Term.sort (.succ l)) (Term.sort (.succ l))) (Term.sort ℓ) := by
  have hl' : (Level.succ l).WF U := hl
  have hU : ∀ Δ : Ctx, Inf E S U k1 Δ (Term.sort (.succ l)) (Term.sort (.succ (.succ l))) :=
    fun _ ↦ .sort hl
  have hpi₁ : Inf E S U k1 Γ (Term.pi (Term.sort (.succ l)) (Term.sort (.succ l)))
      (Term.sort (.imax (.succ (.succ l)) (.succ (.succ l)))) :=
    .piF (hU _) (.sort (RuleSet.DefEq.refl _) hl') (hU _) (.sort (RuleSet.DefEq.refl _) hl')
  have hpi₂ : Inf E S U k1 Γ (Term.pi (Term.sort (.succ l))
      (Term.pi (Term.sort (.succ l)) (Term.sort (.succ l)))) (Term.sort (.imax (.succ (.succ l))
        (.imax (.succ (.succ l)) (.succ (.succ l))))) :=
    .piF (hU _) (.sort (RuleSet.DefEq.refl _) hl') (.piF (hU _) (.sort (RuleSet.DefEq.refl _) hl')
      (hU _) (.sort (RuleSet.DefEq.refl _) hl')) (.sort (RuleSet.DefEq.refl _) ⟨hl', hl'⟩)
  have hc : Inf E S U k1 Γ (Term.const j [l])
      (Term.pi (Term.sort (.succ l)) (Term.pi (Term.sort (.succ l)) (Term.sort (.succ l)))) :=
    .const hj.type? rfl (by simpa using hl)
  exact ⟨hc, ⟨_, hpi₂⟩, .infApp hc (RuleSet.DefEq.refl _) hpi₂ hT₁, ⟨_, hpi₁⟩⟩

/-- The join of two types of `Sort (l+1)` infers `Sort (l+1)`, by Rule `Const` and `Inf-App`
twice. -/
theorem Inf.mkJoin_sort {Γ : Ctx} {j : Name} {l : Level} {T₁ T₂ : Term}
    (hj : E.KGJoin S j) (hl : l.WF U) (hT₁ : Chk E S U k1 Γ T₁ (Term.sort (.succ l)))
    (hT₂ : Chk E S U k1 Γ T₂ (Term.sort (.succ l))) :
    Inf E S U k1 Γ (Term.mkJoin j l T₁ T₂) (Term.sort (.succ l)) := by
  obtain ⟨-, -, h₁, ⟨_, hpi₁⟩⟩ := Inf.mkJoin_spine hj hl hT₁
  exact .infApp h₁ (RuleSet.DefEq.refl _) hpi₁ hT₂

/-- The partial application of the singleton former to a type of `Sort (l+1)`, the types along
the spine, and an element of the type checked against the annotated domain. -/
theorem Inf.mkSing_spine (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {s : Name}
    {l : Level} {T a : Term} (hs : E.KGSing S s) (hl : l.WF U)
    (hT : Chk E S U k1 Γ T (Term.sort (.succ l))) (ha : Chk E S U k1 Γ a T) :
    Inf E S U k1 Γ (Term.const s [l])
      (Term.pi (Term.sort (.succ l)) (Term.pi (Term.bvar 0) (Term.sort (.succ l)))) ∧
    (∃ ℓ, Inf E S U k1 Γ (Term.pi (Term.sort (.succ l))
      (Term.pi (Term.bvar 0) (Term.sort (.succ l)))) (Term.sort ℓ)) ∧
    Inf E S U k1 Γ (Term.app (Term.const s [l]) T)
      (Term.pi (Term.ann T (Term.sort (.succ l))) (Term.sort (.succ l))) ∧
    (∃ ℓ, Inf E S U k1 Γ (Term.pi (Term.ann T (Term.sort (.succ l))) (Term.sort (.succ l)))
      (Term.sort ℓ)) ∧
    Chk E S U k1 Γ a (Term.ann T (Term.sort (.succ l))) := by
  have hl' : (Level.succ l).WF U := hl
  have hU : ∀ Δ : Ctx, Inf E S U k1 Δ (Term.sort (.succ l)) (Term.sort (.succ (.succ l))) :=
    fun _ ↦ .sort hl
  have hpi₂ : Inf E S U k1 Γ (Term.pi (Term.sort (.succ l))
      (Term.pi (Term.bvar 0) (Term.sort (.succ l)))) (Term.sort (.imax (.succ (.succ l))
        (.imax (.succ l) (.succ (.succ l))))) :=
    .piF (hU _) (.sort (RuleSet.DefEq.refl _) hl') (.piF (.var .zero)
      (.sort (RuleSet.DefEq.refl _) hl') (hU _) (.sort (RuleSet.DefEq.refl _) hl'))
      (.sort (RuleSet.DefEq.refl _) ⟨hl', hl'⟩)
  have hc : Inf E S U k1 Γ (Term.const s [l])
      (Term.pi (Term.sort (.succ l)) (Term.pi (Term.bvar 0) (Term.sort (.succ l)))) :=
    .const hs.type? rfl (by simpa using hl)
  have hTa : Inf E S U k1 Γ (Term.ann T (Term.sort (.succ l))) (Term.sort (.succ l)) :=
    .infAnn (hU _) (.sort (RuleSet.DefEq.refl _) hl') hT
  have h₁ : Inf E S U k1 Γ (Term.app (Term.const s [l]) T)
      (Term.pi (Term.ann T (Term.sort (.succ l))) (Term.sort (.succ l))) := by
    simpa [Term.inst] using Bidir.infApp hc (RuleSet.DefEq.refl _) hpi₂ hT
  have hpi₁ : Inf E S U k1 Γ (Term.pi (Term.ann T (Term.sort (.succ l))) (Term.sort (.succ l)))
      (Term.sort (.imax (.succ l) (.succ (.succ l)))) :=
    .piF hTa (.sort (RuleSet.DefEq.refl _) hl') (hU _) (.sort (RuleSet.DefEq.refl _) hl')
  have ha' : Chk E S U k1 Γ a (Term.ann T (Term.sort (.succ l))) :=
    Chk.conv' hS hL ha (RuleSet.DefEq.of_red (.annE _ _)).symm
      ⟨_, _, hTa, .sort (RuleSet.DefEq.refl _) hl'⟩
  exact ⟨hc, ⟨_, hpi₂⟩, h₁, ⟨_, hpi₁⟩, ha'⟩

/-- The singleton formed over a type of `Sort (l+1)` at an element infers `Sort (l+1)`. -/
theorem Inf.mkSing_sort (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {s : Name}
    {l : Level} {T a : Term} (hs : E.KGSing S s) (hl : l.WF U)
    (hT : Chk E S U k1 Γ T (Term.sort (.succ l))) (ha : Chk E S U k1 Γ a T) :
    Inf E S U k1 Γ (Term.mkSing s l T a) (Term.sort (.succ l)) := by
  obtain ⟨-, -, h₁, ⟨_, hpi₁⟩, ha'⟩ := Inf.mkSing_spine hS hL hs hl hT ha
  exact .infApp h₁ (RuleSet.DefEq.refl _) hpi₁ ha'

/-- The partial application of the refinement former to a type of `Sort (l+1)`. -/
theorem Inf.mkRef_spine {Γ : Ctx} {r : Name} {l : Level} {A : Term} (hr : E.KGRef S r)
    (hl : l.WF U) (hA : Chk E S U k1 Γ A (Term.sort (.succ l))) :
    Inf E S U k1 Γ (Term.const r [l])
      (Term.pi (Term.sort (.succ l)) (Term.pi (Term.sort (.succ .zero)) (Term.sort (.succ l)))) ∧
    (∃ ℓ, Inf E S U k1 Γ (Term.pi (Term.sort (.succ l))
      (Term.pi (Term.sort (.succ .zero)) (Term.sort (.succ l)))) (Term.sort ℓ)) ∧
    Inf E S U k1 Γ (Term.app (Term.const r [l]) A)
      (Term.pi (Term.sort (.succ .zero)) (Term.sort (.succ l))) ∧
    ∃ ℓ, Inf E S U k1 Γ (Term.pi (Term.sort (.succ .zero)) (Term.sort (.succ l)))
      (Term.sort ℓ) := by
  have hl' : (Level.succ l).WF U := hl
  have hU : ∀ Δ : Ctx, Inf E S U k1 Δ (Term.sort (.succ l)) (Term.sort (.succ (.succ l))) :=
    fun _ ↦ .sort hl
  have hS : ∀ Δ : Ctx, Inf E S U k1 Δ (Term.sort (.succ .zero)) (Term.sort (.succ (.succ .zero))) :=
    fun _ ↦ .sort trivial
  have hpi₁ : Inf E S U k1 Γ (Term.pi (Term.sort (.succ .zero)) (Term.sort (.succ l)))
      (Term.sort (.imax (.succ (.succ .zero)) (.succ (.succ l)))) :=
    .piF (hS _) (.sort (RuleSet.DefEq.refl _) trivial) (hU _) (.sort (RuleSet.DefEq.refl _) hl')
  have hpi₂ : Inf E S U k1 Γ (Term.pi (Term.sort (.succ l))
      (Term.pi (Term.sort (.succ .zero)) (Term.sort (.succ l))))
      (Term.sort (.imax (.succ (.succ l)) (.imax (.succ (.succ .zero)) (.succ (.succ l))))) :=
    .piF (hU _) (.sort (RuleSet.DefEq.refl _) hl')
      (.piF (hS _) (.sort (RuleSet.DefEq.refl _) trivial) (hU _) (.sort (RuleSet.DefEq.refl _) hl'))
      (.sort (RuleSet.DefEq.refl _) ⟨trivial, hl'⟩)
  have hc : Inf E S U k1 Γ (Term.const r [l])
      (Term.pi (Term.sort (.succ l)) (Term.pi (Term.sort (.succ .zero)) (Term.sort (.succ l)))) :=
    .const hr.type? rfl (by simpa using hl)
  exact ⟨hc, ⟨_, hpi₂⟩, .infApp hc (RuleSet.DefEq.refl _) hpi₂ hA, ⟨_, hpi₁⟩⟩

/-- A single refinement `ref.{l} A C` infers `Sort (l+1)`. -/
theorem Inf.mkRef_sort {Γ : Ctx} {r : Name} {l : Level} {A C : Term} (hr : E.KGRef S r)
    (hl : l.WF U) (hA : Chk E S U k1 Γ A (Term.sort (.succ l)))
    (hC : Chk E S U k1 Γ C (Term.sort (.succ .zero))) :
    Inf E S U k1 Γ (Term.mkRef r l A C) (Term.sort (.succ l)) := by
  obtain ⟨-, -, h₁, ⟨_, hpi₁⟩⟩ := Inf.mkRef_spine hr hl hA
  exact .infApp h₁ (RuleSet.DefEq.refl _) hpi₁ hC

/-- An iterated refinement `mkRefs r l R cs` infers `Sort (l+1)` when `cs` is non-empty, and
checks against `Sort (l+1)` for any `cs`. -/
theorem Chk.mkRefs_sort {Γ : Ctx} {r : Name} {l : Level} {R : Term} {cs : List Name}
    (hr : E.KGRef S r) (hl : l.WF U) (hR : Chk E S U k1 Γ R (Term.sort (.succ l)))
    (hcs : ∀ C ∈ cs, E.KGClassIn S C r) :
    Chk E S U k1 Γ (Term.mkRefs r l R cs) (Term.sort (.succ l)) := by
  induction cs with
  | nil => exact hR
  | cons C cs ih =>
    have hprev := ih fun D hD ↦ hcs D (List.mem_cons_of_mem _ hD)
    have hCty := (hcs C (List.mem_cons_self ..)).type?_class
    have hC : Chk E S U k1 Γ (Term.const C []) (Term.sort (.succ .zero)) :=
      Inf.chk_self (.const hCty rfl (by simp)) (KType.sort trivial)
    exact Inf.chk_self (Inf.mkRef_sort hr hl hprev hC) (KType.sort hl)

theorem Inf.mkRefs_sort {Γ : Ctx} {r : Name} {l : Level} {R : Term} {cs : List Name}
    (hr : E.KGRef S r) (hl : l.WF U) (hR : Chk E S U k1 Γ R (Term.sort (.succ l)))
    (hcs : cs ≠ []) (hin : ∀ C ∈ cs, E.KGClassIn S C r) :
    Inf E S U k1 Γ (Term.mkRefs r l R cs) (Term.sort (.succ l)) := by
  cases cs with
  | nil => exact absurd rfl hcs
  | cons C cs =>
    have hprev := Chk.mkRefs_sort hr hl hR fun D hD ↦ hin D (List.mem_cons_of_mem _ hD)
    have hCty := (hin C (List.mem_cons_self ..)).type?_class
    have hC : Chk E S U k1 Γ (Term.const C []) (Term.sort (.succ .zero)) :=
      Inf.chk_self (.const hCty rfl (by simp)) (KType.sort trivial)
    exact Inf.mkRef_sort hr hl hprev hC

theorem KType.join {Γ : Ctx} {j : Name} {l : Level} {T₁ T₂ : Term} (hj : E.KGJoin S j)
    (hl : l.WF U) (hT₁ : Chk E S U k1 Γ T₁ (Term.sort (.succ l)))
    (hT₂ : Chk E S U k1 Γ T₂ (Term.sort (.succ l))) :
    KType E S U k1 Γ (Term.mkJoin j l T₁ T₂) :=
  ⟨_, _, Inf.mkJoin_sort hj hl hT₁ hT₂, .sort (RuleSet.DefEq.refl _) hl⟩

theorem KType.sing (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {s : Name} {l : Level}
    {T a : Term} (hs : E.KGSing S s) (hl : l.WF U)
    (hT : Chk E S U k1 Γ T (Term.sort (.succ l))) (ha : Chk E S U k1 Γ a T) :
    KType E S U k1 Γ (Term.mkSing s l T a) :=
  ⟨_, _, Inf.mkSing_sort hS hL hs hl hT ha, .sort (RuleSet.DefEq.refl _) hl⟩

theorem KType.mkRefs {Γ : Ctx} {r : Name} {l : Level} {R : Term} {cs : List Name}
    (hr : E.KGRef S r) (hl : l.WF U) (hR : Chk E S U k1 Γ R (Term.sort (.succ l)))
    (hcs : cs ≠ []) (hin : ∀ C ∈ cs, E.KGClassIn S C r) :
    KType E S U k1 Γ (Term.mkRefs r l R cs) :=
  ⟨_, _, Inf.mkRefs_sort hr hl hR hcs hin, .sort (RuleSet.DefEq.refl _) hl⟩

/-! ### The types of the formers of joins, singletons, and refinements -/

/-- The type of the join is a type of K₀ and K₁. -/
theorem KGDecl.joinType_ktype : KType E S 1 k1 [] KGDecl.joinType := by
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have hl' : (Level.succ (.param 0)).WF 1 := hl
  have hU : ∀ Δ : Ctx, Inf E S 1 k1 Δ (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) :=
    fun _ ↦ .sort hl
  exact ⟨_, _, .piF (hU _) (.sort (RuleSet.DefEq.refl _) hl')
    (.piF (hU _) (.sort (RuleSet.DefEq.refl _) hl') (hU _) (.sort (RuleSet.DefEq.refl _) hl'))
    (.sort (RuleSet.DefEq.refl _) (by decide)), .sort (RuleSet.DefEq.refl _) (by decide)⟩

/-- The type of the singleton former is a type of K₀ and K₁. -/
theorem KGDecl.singType_ktype : KType E S 1 k1 [] KGDecl.singType := by
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have hl' : (Level.succ (.param 0)).WF 1 := hl
  have hU : ∀ Δ : Ctx, Inf E S 1 k1 Δ (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) :=
    fun _ ↦ .sort hl
  exact ⟨_, _, .piF (hU _) (.sort (RuleSet.DefEq.refl _) hl')
    (.piF (.var .zero) (.sort (RuleSet.DefEq.refl _) hl') (hU _) (.sort (RuleSet.DefEq.refl _) hl'))
    (.sort (RuleSet.DefEq.refl _) (by decide)), .sort (RuleSet.DefEq.refl _) (by decide)⟩

/-- The type of the refinement former is a type of K₀ and K₁. -/
theorem KGDecl.refType_ktype : KType E S 1 k1 [] KGDecl.refType := by
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have hl' : (Level.succ (.param 0)).WF 1 := hl
  have hU : ∀ Δ : Ctx, Inf E S 1 k1 Δ (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) :=
    fun _ ↦ .sort hl
  have hS : ∀ Δ : Ctx, Inf E S 1 k1 Δ (sort (.succ .zero)) (sort (.succ (.succ .zero))) :=
    fun _ ↦ .sort trivial
  exact ⟨_, _, .piF (hU _) (.sort (RuleSet.DefEq.refl _) hl')
    (.piF (hS _) (.sort (RuleSet.DefEq.refl _) trivial) (hU _) (.sort (RuleSet.DefEq.refl _) hl'))
    (.sort (RuleSet.DefEq.refl _) (by decide)), .sort (RuleSet.DefEq.refl _) (by decide)⟩

/-- The type of Rule `Sing-E` is a proposition of K₁, by Rule `Sing-I` at the element: it infers
a universe that is `Prop` at every valuation. -/
theorem KGDecl.singEType_inf (hS : S.Stable) (hL : S.LevelCompat) {k : KGDecl} (hk : k1 = true)
    (hs : E.KGSing S k.sing) :
    ∃ m : Level, Inf E S 1 k1 [] k.singEType (sort m) ∧ m.WF 1 ∧ ∀ lv, m.eval lv = 0 := by
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have hl' : (Level.succ (.param 0)).WF 1 := hl
  have hU : ∀ Δ : Ctx, Inf E S 1 k1 Δ (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) :=
    fun _ ↦ .sort hl
  have hUK : ∀ Δ : Ctx, KType E S 1 k1 Δ (sort (.succ (.param 0))) := fun _ ↦ KType.sort hl'
  -- `A : Sort (u+1)` and `a : A`
  have hA : Inf E S 1 k1 [sort (.succ (.param 0))] (bvar 0) (sort (.succ (.param 0))) := .var .zero
  have hA₂ : Chk E S 1 k1 [bvar 0, sort (.succ (.param 0))] (bvar 1) (sort (.succ (.param 0))) :=
    Inf.chk_self (.var (.succ .zero)) (hUK _)
  have hA₂K : KType E S 1 k1 [bvar 0, sort (.succ (.param 0))] (bvar 1) :=
    ⟨_, _, .var (.succ .zero), .sort (RuleSet.DefEq.refl _) hl'⟩
  have ha₂ : Chk E S 1 k1 [bvar 0, sort (.succ (.param 0))] (bvar 0) (bvar 1) :=
    Inf.chk_self (.var .zero) hA₂K
  have hSg := Inf.mkSing_sort hS hL hs hl hA₂ ha₂
  -- `x : sing A a`
  let Γ₃ : Ctx := [mkSing k.sing (.param 0) (bvar 1) (bvar 0), bvar 0, sort (.succ (.param 0))]
  have hA₃ : Chk E S 1 k1 Γ₃ (bvar 2) (sort (.succ (.param 0))) :=
    Inf.chk_self (.var (.succ (.succ .zero))) (hUK _)
  have hA₃K : KType E S 1 k1 Γ₃ (bvar 2) :=
    ⟨_, _, .var (.succ (.succ .zero)), .sort (RuleSet.DefEq.refl _) hl'⟩
  have ha₃ : Chk E S 1 k1 Γ₃ (bvar 1) (bvar 2) := Inf.chk_self (.var (.succ .zero)) hA₃K
  have hSg₃ := Inf.mkSing_sort hS hL hs hl hA₃ ha₃
  have hSg₃K : KType E S 1 k1 Γ₃ (mkSing k.sing (.param 0) (bvar 2) (bvar 1)) :=
    ⟨_, _, hSg₃, .sort (RuleSet.DefEq.refl _) hl'⟩
  have hx₃ : Chk E S 1 k1 Γ₃ (bvar 0) (mkSing k.sing (.param 0) (bvar 2) (bvar 1)) :=
    Inf.chk_self (.var .zero) hSg₃K
  have ha₃' : Chk E S 1 k1 Γ₃ (bvar 1) (mkSing k.sing (.param 0) (bvar 2) (bvar 1)) :=
    .chkSing hk hSg₃ (.sort (RuleSet.DefEq.refl _) hl') (RuleSet.DefEq.refl _) hs hl hA₃ ha₃
  have hId : Inf E S 1 k1 Γ₃ (ident (mkSing k.sing (.param 0) (bvar 2) (bvar 1)) (bvar 0) (bvar 1))
      (sort .zero) := .idF hSg₃ (.sort (RuleSet.DefEq.refl _) hl') hx₃ ha₃'
  have h₃ := Bidir.piF hSg (.sort (RuleSet.DefEq.refl _) hl') hId
    (.sort (RuleSet.DefEq.refl _) trivial)
  have h₂ := Bidir.piF hA (.sort (RuleSet.DefEq.refl _) hl') h₃
    (.sort (RuleSet.DefEq.refl _) (by decide))
  exact ⟨_, .piF (hU _) (.sort (RuleSet.DefEq.refl _) hl') h₂
    (.sort (RuleSet.DefEq.refl _) (by decide)), by decide, fun lv ↦ by simp [Level.eval]⟩

/-- The type of Rule `Sing-E` is a type of K₁. -/
theorem KGDecl.singEType_ktype (hS : S.Stable) (hL : S.LevelCompat) {k : KGDecl} (hk : k1 = true)
    (hs : E.KGSing S k.sing) : KType E S 1 k1 [] k.singEType :=
  let ⟨_, h, hm, _⟩ := KGDecl.singEType_inf hS hL hk hs
  ⟨_, _, h, .sort (RuleSet.DefEq.refl _) hm⟩

/-- The type of Rule `Join-E` is a proposition of K₁, by Rule `Join-I` at the elements of the two
types: it infers a universe that is `Prop` at every valuation. -/
theorem KGDecl.jcaseType_inf {k : KGDecl} (hk : k1 = true) (hj : E.KGJoin S k.join) :
    ∃ m : Level, Inf E S 1 k1 [] k.jcaseType (sort m) ∧ m.WF 1 ∧ ∀ lv, m.eval lv = 0 := by
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have hl' : (Level.succ (.param 0)).WF 1 := hl
  let U₁ : Term := sort (.succ (.param 0))
  have hU : ∀ Δ : Ctx, Inf E S 1 k1 Δ U₁ (sort (.succ (.succ (.param 0)))) := fun _ ↦ .sort hl
  have hUK : ∀ Δ : Ctx, KType E S 1 k1 Δ U₁ := fun _ ↦ KType.sort hl'
  -- a variable of `Sort (u+1)` checks against it
  have hvar : ∀ {Δ : Ctx} {i : Nat}, Δ.Lookup i U₁ → Chk E S 1 k1 Δ (bvar i) U₁ :=
    fun h ↦ Inf.chk_self (.var h) (hUK _)
  let PT : Term := pi (mkJoin k.join (.param 0) (bvar 1) (bvar 0)) (sort .zero)
  let J : Term := mkJoin k.join (.param 0) (bvar 2) (bvar 1)
  let H₁ : Term := pi (bvar 3) (app (bvar 2) (bvar 0))
  let H₂ : Term := pi (bvar 3) (app (bvar 3) (bvar 0))
  -- the motive's type
  have hJ₂ := Inf.mkJoin_sort (Γ := [U₁, U₁]) hj hl (hvar (.succ .zero)) (hvar .zero)
  have hPT : Inf E S 1 k1 [U₁, U₁] PT _ :=
    .piF hJ₂ (.sort (RuleSet.DefEq.refl _) hl') (.sort trivial)
      (.sort (RuleSet.DefEq.refl _) trivial)
  -- the type of the major premise
  have hJ := Inf.mkJoin_sort (Γ := [PT, U₁, U₁]) hj hl (hvar (.succ (.succ .zero)))
    (hvar (.succ .zero))
  -- the minor premise of the first type: `P x` for `x : T₁`, by `Join-I`
  have hx₄ : Chk E S 1 k1 [bvar 3, J, PT, U₁, U₁] (bvar 0)
      (mkJoin k.join (.param 0) (bvar 4) (bvar 3)) :=
    (KType.join hj hl (hvar (.succ (.succ (.succ (.succ .zero)))))
      (hvar (.succ (.succ (.succ .zero))))).chkSub (.var .zero)
      (.subJoinI hk (RuleSet.DefEq.refl _) hj hl (hvar (.succ (.succ (.succ (.succ .zero)))))
        (hvar (.succ (.succ (.succ .zero)))) (Or.inl rfl) (.subConv (RuleSet.DefEq.refl _)))
  have hP₄ : Inf E S 1 k1 [bvar 3, J, PT, U₁, U₁]
      (pi (mkJoin k.join (.param 0) (bvar 4) (bvar 3)) (sort .zero)) _ :=
    .piF (Inf.mkJoin_sort hj hl (hvar (.succ (.succ (.succ (.succ .zero)))))
      (hvar (.succ (.succ (.succ .zero))))) (.sort (RuleSet.DefEq.refl _) hl') (.sort trivial)
      (.sort (RuleSet.DefEq.refl _) trivial)
  have happ₄ : Inf E S 1 k1 [bvar 3, J, PT, U₁, U₁] (app (bvar 2) (bvar 0)) (sort .zero) :=
    .infApp (.var (.succ (.succ .zero))) (RuleSet.DefEq.refl _) hP₄ hx₄
  have hH₁ : Inf E S 1 k1 [J, PT, U₁, U₁] H₁ _ :=
    .piF (.var (.succ (.succ (.succ .zero)))) (.sort (RuleSet.DefEq.refl _) hl') happ₄
      (.sort (RuleSet.DefEq.refl _) trivial)
  -- the minor premise of the second type
  have hx₅ : Chk E S 1 k1 [bvar 3, H₁, J, PT, U₁, U₁] (bvar 0)
      (mkJoin k.join (.param 0) (bvar 5) (bvar 4)) :=
    (KType.join hj hl (hvar (.succ (.succ (.succ (.succ (.succ .zero))))))
      (hvar (.succ (.succ (.succ (.succ .zero)))))).chkSub (.var .zero)
      (.subJoinI hk (RuleSet.DefEq.refl _) hj hl
        (hvar (.succ (.succ (.succ (.succ (.succ .zero))))))
        (hvar (.succ (.succ (.succ (.succ .zero))))) (Or.inr rfl)
        (.subConv (RuleSet.DefEq.refl _)))
  have hP₅ : Inf E S 1 k1 [bvar 3, H₁, J, PT, U₁, U₁]
      (pi (mkJoin k.join (.param 0) (bvar 5) (bvar 4)) (sort .zero)) _ :=
    .piF (Inf.mkJoin_sort hj hl (hvar (.succ (.succ (.succ (.succ (.succ .zero))))))
      (hvar (.succ (.succ (.succ (.succ .zero)))))) (.sort (RuleSet.DefEq.refl _) hl')
      (.sort trivial) (.sort (RuleSet.DefEq.refl _) trivial)
  have happ₅ : Inf E S 1 k1 [bvar 3, H₁, J, PT, U₁, U₁] (app (bvar 3) (bvar 0)) (sort .zero) :=
    .infApp (.var (.succ (.succ (.succ .zero)))) (RuleSet.DefEq.refl _) hP₅ hx₅
  have hH₂ : Inf E S 1 k1 [H₁, J, PT, U₁, U₁] H₂ _ :=
    .piF (.var (.succ (.succ (.succ .zero)))) (.sort (RuleSet.DefEq.refl _) hl') happ₅
      (.sort (RuleSet.DefEq.refl _) trivial)
  -- the conclusion, the motive at the major premise
  have hJ₆ : KType E S 1 k1 [H₂, H₁, J, PT, U₁, U₁] (mkJoin k.join (.param 0) (bvar 5) (bvar 4)) :=
    KType.join hj hl (hvar (.succ (.succ (.succ (.succ (.succ .zero))))))
      (hvar (.succ (.succ (.succ (.succ .zero)))))
  have hP₆ : Inf E S 1 k1 [H₂, H₁, J, PT, U₁, U₁]
      (pi (mkJoin k.join (.param 0) (bvar 5) (bvar 4)) (sort .zero)) _ :=
    .piF (Inf.mkJoin_sort hj hl (hvar (.succ (.succ (.succ (.succ (.succ .zero))))))
      (hvar (.succ (.succ (.succ (.succ .zero)))))) (.sort (RuleSet.DefEq.refl _) hl')
      (.sort trivial) (.sort (RuleSet.DefEq.refl _) trivial)
  have hbody : Inf E S 1 k1 [H₂, H₁, J, PT, U₁, U₁] (app (bvar 3) (bvar 2)) (sort .zero) :=
    .infApp (.var (.succ (.succ (.succ .zero)))) (RuleSet.DefEq.refl _) hP₆
      (Inf.chk_self (.var (.succ (.succ .zero))) hJ₆)
  have h₅ := Bidir.piF hH₂ (.sort (RuleSet.DefEq.refl _) (by decide)) hbody
    (.sort (RuleSet.DefEq.refl _) (by decide))
  have h₄ := Bidir.piF hH₁ (.sort (RuleSet.DefEq.refl _) (by decide)) h₅
    (.sort (RuleSet.DefEq.refl _) (by decide))
  have h₃ := Bidir.piF hJ (.sort (RuleSet.DefEq.refl _) hl') h₄
    (.sort (RuleSet.DefEq.refl _) (by decide))
  have h₂ := Bidir.piF hPT (.sort (RuleSet.DefEq.refl _) (by decide)) h₃
    (.sort (RuleSet.DefEq.refl _) (by decide))
  have h₁ := Bidir.piF (hU _) (.sort (RuleSet.DefEq.refl _) hl') h₂
    (.sort (RuleSet.DefEq.refl _) (by decide))
  exact ⟨_, .piF (hU _) (.sort (RuleSet.DefEq.refl _) hl') h₁
    (.sort (RuleSet.DefEq.refl _) (by decide)), by decide, fun lv ↦ by simp [Level.eval]⟩

/-- The type of Rule `Join-E` is a type of K₁. -/
theorem KGDecl.jcaseType_ktype {k : KGDecl} (hk : k1 = true) (hj : E.KGJoin S k.join) :
    KType E S 1 k1 [] k.jcaseType :=
  let ⟨_, h, hm, _⟩ := KGDecl.jcaseType_inf hk hj
  ⟨_, _, h, .sort (RuleSet.DefEq.refl _) hm⟩

/-! ### Conversion of every entry of a context -/

/-- Context conversion below a prefix `Δ`, entry by entry. -/
theorem Inf.ctxConv_suffix (hS : S.Stable) (hL : S.LevelCompat) :
    ∀ {Γ₀ Γ₁ : Ctx} (Δ : Ctx) {t T : Term}, Γ₁.map Term.erase = Γ₀.map Term.erase →
    Inf E S U k1 (Δ ++ Γ₀) t T → ∃ T', Inf E S U k1 (Δ ++ Γ₁) t T' ∧ S.DefEq T' T := by
  intro Γ₀
  induction Γ₀ with
  | nil =>
    intro Γ₁ Δ t T hΓ h
    cases Γ₁ with
    | nil => exact ⟨T, h, RuleSet.DefEq.refl _⟩
    | cons _ _ => simp at hΓ
  | cons A₀ Γ₀ ih =>
    intro Γ₁ Δ t T hΓ h
    cases Γ₁ with
    | nil => simp at hΓ
    | cons A₁ Γ₁ =>
      simp only [List.map_cons, List.cons.injEq] at hΓ
      obtain ⟨hA, hΓ⟩ := hΓ
      obtain ⟨T₁, h₁, hT₁⟩ :=
        Bidir.ctxConv hS hL h (Δ := Δ) rfl (RuleSet.DefEq.of_erase_eq hA.symm)
      obtain ⟨T₂, h₂, hT₂⟩ := ih (Δ ++ [A₁]) hΓ (by simpa [List.append_assoc] using h₁)
      exact ⟨T₂, by simpa [List.append_assoc] using h₂, hT₂.trans hS hL hT₁⟩

/-- A type in a context is a type in every context with the same erasure. -/
theorem KType.ctxConv_all (hS : S.Stable) (hL : S.LevelCompat) {Γ₀ Γ₁ : Ctx} {A : Term}
    (hΓ : Γ₁.map Term.erase = Γ₀.map Term.erase) (h : KType E S U k1 Γ₀ A) :
    KType E S U k1 Γ₁ A := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := h
  obtain ⟨D', hD', hDD'⟩ := Inf.ctxConv_suffix hS hL [] hΓ hD
  exact ⟨_, _, hD', hDℓ.defEq_left hS hL hDD'⟩

end Eigenius
