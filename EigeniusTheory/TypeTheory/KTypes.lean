module

public import EigeniusTheory.TypeTheory.BidirConv
public import EigeniusTheory.TypeTheory.Validity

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

/-- `A` is a type of K₀ or K₁ in `Γ`: it infers a universe (the convention of `def:mltt-k0`
on the types that enter a derivation). -/
def KType (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (A : Term) : Prop :=
  ∃ D ℓ, Inf E S U k1 Γ A D ∧ S.DefEq D (Term.sort ℓ) ∧ ℓ.WF U

/-- The expected type of a checking judgment is a type. -/
theorem Chk.ktype {Γ : Ctx} {a A : Term} (h : Chk E S U k1 Γ a A) : KType E S U k1 Γ A :=
  h.expected_wf

theorem KType.sort {Γ : Ctx} {ℓ : Level} (hℓ : ℓ.WF U) : KType E S U k1 Γ (Term.sort ℓ) :=
  ⟨_, _, .sort hℓ, RuleSet.DefEq.refl _, hℓ⟩

/-- Rule `Chk-Sub` with the expected type a type. -/
theorem KType.chkSub {Γ : Ctx} {a A B : Term} (hB : KType E S U k1 Γ B)
    (ha : Inf E S U k1 Γ a A) (hsub : SubK E S U k1 Γ A B) : Chk E S U k1 Γ a B := by
  obtain ⟨D, ℓ, hD, hDℓ, hℓ⟩ := hB
  exact .chkSub hD hDℓ hℓ ha hsub

/-- A term that infers a type checks against it. -/
theorem Inf.chk_self {Γ : Ctx} {a A : Term} (h : Inf E S U k1 Γ a A)
    (hA : KType E S U k1 Γ A) : Chk E S U k1 Γ a A :=
  hA.chkSub h (.subConv (RuleSet.DefEq.refl _))

/-- `lem:mltt-k0-annotated` (1) with the new expected type a type. -/
theorem Chk.conv' (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {a A A' : Term}
    (h : Chk E S U k1 Γ a A) (hAA' : S.DefEq A A') (hA' : KType E S U k1 Γ A') :
    Chk E S U k1 Γ a A' := by
  obtain ⟨D, ℓ, hD, hDℓ, hℓ⟩ := hA'
  exact h.conv hS hL hAA' hD hDℓ hℓ

/-- Closure of checking under `⊑_K` up to annotation, with the new expected type a type. -/
theorem Chk.sub_ann' {Γ : Ctx} {a A B : Term} (h : Chk E S U k1 Γ a A)
    (hsub : SubK E S U k1 Γ A B) (hB : KType E S U k1 Γ B) :
    Chk E S U k1 Γ (ann a A) B := by
  obtain ⟨D, ℓ, hD, hDℓ, hℓ⟩ := hB
  exact h.sub_ann hsub hD hDℓ hℓ

theorem KType.weakenAt (hE : E.ClosedTypes) {Γ : Ctx} {A : Term} (h : KType E S U k1 Γ A)
    {B : Term} {Γ₁ : Ctx} {k : Nat} {Γ' : Ctx} (hW : Ctx.InsertAt B Γ₁ k Γ Γ') :
    KType E S U k1 Γ' (A.liftN 1 k) := by
  obtain ⟨D, ℓ, hD, hDℓ, hℓ⟩ := h
  exact ⟨_, _, hD.weakenAt hE hW, RuleSet.DefEq.liftN hDℓ 1 k, hℓ⟩

theorem KType.weaken₀ (hE : E.ClosedTypes) {Γ : Ctx} {A : Term} (h : KType E S U k1 Γ A)
    (B : Term) : KType E S U k1 (B :: Γ) A.lift :=
  h.weakenAt hE .zero

theorem KType.ctxConv (hS : S.Stable) (hL : S.LevelCompat) {Δ Γ : Ctx} {A A' T : Term}
    (h : KType E S U k1 (Δ ++ A :: Γ) T) (hAA' : S.DefEq A A') :
    KType E S U k1 (Δ ++ A' :: Γ) T := by
  obtain ⟨D, ℓ, hD, hDℓ, hℓ⟩ := h
  obtain ⟨D', hD', hDD'⟩ := hD.ctxConv hS hL (Δ := Δ) rfl hAA'
  exact ⟨_, _, hD', hDD'.trans hS hL hDℓ, hℓ⟩

theorem KType.ctxConv₀ (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A A' T : Term}
    (h : KType E S U k1 (A :: Γ) T) (hAA' : S.DefEq A A') : KType E S U k1 (A' :: Γ) T :=
  h.ctxConv hS hL (Δ := []) hAA'

/-- The type of a substitution instance, by `Inf.subst₀`. -/
theorem KType.subst₀ (hE : E.ClosedTypes) {Γ : Ctx} {A B t : Term}
    (h : KType E S U k1 (A :: Γ) B) (ht : Inf E S U k1 Γ t A) :
    KType E S U k1 Γ (B.inst t) := by
  obtain ⟨D, ℓ, hD, hDℓ, hℓ⟩ := h
  exact ⟨_, _, hD.subst₀ hE ht, RuleSet.DefEq.inst hDℓ (RuleSet.DefEq.refl _) 0, hℓ⟩

/-- `Π-F`: a `Π`-type over types is a type. -/
theorem KType.pi {Γ : Ctx} {A B : Term} (hA : KType E S U k1 Γ A)
    (hB : KType E S U k1 (A :: Γ) B) : KType E S U k1 Γ (Term.pi A B) := by
  obtain ⟨C₁, ℓ₁, h₁, hC₁, hℓ₁⟩ := hA
  obtain ⟨C₂, ℓ₂, h₂, hC₂, hℓ₂⟩ := hB
  exact ⟨_, _, .piF h₁ hC₁ hℓ₁ h₂ hC₂ hℓ₂, RuleSet.DefEq.refl _, ⟨hℓ₁, hℓ₂⟩⟩

theorem KType.sigma {Γ : Ctx} {A B : Term} (hA : KType E S U k1 Γ A)
    (hB : KType E S U k1 (A :: Γ) B) : KType E S U k1 Γ (Term.sigma A B) := by
  obtain ⟨C₁, ℓ₁, h₁, hC₁, hℓ₁⟩ := hA
  obtain ⟨C₂, ℓ₂, h₂, hC₂, hℓ₂⟩ := hB
  exact ⟨_, _, .sigmaF h₁ hC₁ hℓ₁ h₂ hC₂ hℓ₂, RuleSet.DefEq.refl _, ⟨hℓ₁, hℓ₂⟩⟩

theorem KType.ident {Γ : Ctx} {A a b : Term} (hA : KType E S U k1 Γ A)
    (ha : Chk E S U k1 Γ a A) (hb : Chk E S U k1 Γ b A) :
    KType E S U k1 Γ (Term.ident A a b) := by
  obtain ⟨C, ℓ, h, hC, hℓ⟩ := hA
  exact ⟨_, _, .idF h hC hℓ ha hb, RuleSet.DefEq.refl _, trivial⟩

/-- The universe a `Π`-type infers, as the reduct premises of the rules name it. -/
theorem KType.pi_sort {Γ : Ctx} {A B : Term} (h : KType E S U k1 Γ (Term.pi A B)) :
    ∃ ℓ, Inf E S U k1 Γ (Term.pi A B) (Term.sort ℓ) := by
  obtain ⟨D, -, hD, -, -⟩ := h
  obtain ⟨ℓ, rfl⟩ := hD.pi_sort
  exact ⟨ℓ, hD⟩

theorem KType.sigma_sort {Γ : Ctx} {A B : Term} (h : KType E S U k1 Γ (Term.sigma A B)) :
    ∃ ℓ, Inf E S U k1 Γ (Term.sigma A B) (Term.sort ℓ) := by
  obtain ⟨D, -, hD, -, -⟩ := h
  obtain ⟨ℓ, rfl⟩ := hD.sigma_sort
  exact ⟨ℓ, hD⟩

theorem KType.ident_sort {Γ : Ctx} {A a b : Term} (h : KType E S U k1 Γ (Term.ident A a b)) :
    Inf E S U k1 Γ (Term.ident A a b) (Term.sort .zero) := by
  obtain ⟨D, -, hD, -, -⟩ := h
  obtain rfl := hD.ident_sort
  exact hD

/-- Inversion of `Π-F`. -/
theorem Inf.pi_inv {Γ : Ctx} {A B T : Term} (h : Inf E S U k1 Γ (Term.pi A B) T) :
    KType E S U k1 Γ A ∧ KType E S U k1 (A :: Γ) B ∧ KType E S U k1 Γ (Term.pi A B) := by
  cases h with
  | piF hA hC₁ hℓ₁ hB hC₂ hℓ₂ =>
    exact ⟨⟨_, _, hA, hC₁, hℓ₁⟩, ⟨_, _, hB, hC₂, hℓ₂⟩,
      ⟨_, _, .piF hA hC₁ hℓ₁ hB hC₂ hℓ₂, RuleSet.DefEq.refl _, ⟨hℓ₁, hℓ₂⟩⟩⟩

theorem Inf.sigma_inv {Γ : Ctx} {A B T : Term} (h : Inf E S U k1 Γ (Term.sigma A B) T) :
    KType E S U k1 Γ A ∧ KType E S U k1 (A :: Γ) B ∧ KType E S U k1 Γ (Term.sigma A B) := by
  cases h with
  | sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂ =>
    exact ⟨⟨_, _, hA, hC₁, hℓ₁⟩, ⟨_, _, hB, hC₂, hℓ₂⟩,
      ⟨_, _, .sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂, RuleSet.DefEq.refl _, ⟨hℓ₁, hℓ₂⟩⟩⟩

theorem Inf.ident_inv {Γ : Ctx} {A a b T : Term} (h : Inf E S U k1 Γ (Term.ident A a b) T) :
    KType E S U k1 Γ A ∧ Chk E S U k1 Γ a A ∧ Chk E S U k1 Γ b A ∧
    KType E S U k1 Γ (Term.ident A a b) := by
  cases h with
  | idF hA hC hℓ ha hb =>
    exact ⟨⟨_, _, hA, hC, hℓ⟩, ha, hb, ⟨_, _, .idF hA hC hℓ ha hb, RuleSet.DefEq.refl _, trivial⟩⟩

/-- Inversion of `Inf-Ann`. -/
theorem Inf.ann_inv {Γ : Ctx} {a A T : Term} (h : Inf E S U k1 Γ (ann a A) T) :
    T = A ∧ Chk E S U k1 Γ a A ∧ KType E S U k1 Γ A := by
  cases h with
  | infAnn hA hC hℓ ha => exact ⟨rfl, ha, ⟨_, _, hA, hC, hℓ⟩⟩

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
  | piF _ hC₁ _ _ hC₂ _ ih₁ ih₂ =>
    exact .piF ih₁ (RuleSet.DefEq.instL hC₁ ls) (Level.WF.inst hls) ih₂
      (RuleSet.DefEq.instL hC₂ ls) (Level.WF.inst hls)
  | infLam _ hC _ _ ih₁ ih₂ =>
    exact .infLam ih₁ (RuleSet.DefEq.instL hC ls) (Level.WF.inst hls) ih₂
  | infApp _ hC _ _ ih₁ ih₂ ih₃ =>
    dsimp only [KJudgment.instL]
    rw [instL_instN]
    exact .infApp ih₁ (RuleSet.DefEq.instL hC ls) ih₂ ih₃
  | sigmaF _ hC₁ _ _ hC₂ _ ih₁ ih₂ =>
    exact .sigmaF ih₁ (RuleSet.DefEq.instL hC₁ ls) (Level.WF.inst hls) ih₂
      (RuleSet.DefEq.instL hC₂ ls) (Level.WF.inst hls)
  | infFst _ hC _ ih₁ ih₂ => exact .infFst ih₁ (RuleSet.DefEq.instL hC ls) ih₂
  | infSnd _ hC _ ih₁ ih₂ =>
    dsimp only [KJudgment.instL]
    rw [instL_instN]
    exact .infSnd ih₁ (RuleSet.DefEq.instL hC ls) ih₂
  | idF _ hC _ _ _ ih₁ ih₂ ih₃ =>
    exact .idF ih₁ (RuleSet.DefEq.instL hC ls) (Level.WF.inst hls) ih₂ ih₃
  | infJ _ hT _ _ _ _ _ ih₁ ih₂ ihA ih₃ ih₄ ih₅ =>
    have hT' := RuleSet.DefEq.instL hT ls
    have hPi := ih₂
    dsimp only [KJudgment.instL] at hPi
    simp only [Term.instL, instL_liftN] at hT' hPi
    exact .infJ ih₁ hT' hPi ihA ih₃ ih₄ ih₅
  | infAnn _ hC _ _ ih₁ ih₂ =>
    exact .infAnn ih₁ (RuleSet.DefEq.instL hC ls) (Level.WF.inst hls) ih₂
  | chkLam _ hD _ hC _ _ hC' _ hAA' _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkLam ih₁ (RuleSet.DefEq.instL hD ls) (Level.WF.inst hls)
      (RuleSet.DefEq.instL hC ls) ih₂ ih₃ (RuleSet.DefEq.instL hC' ls) (Level.WF.inst hls)
      (RuleSet.DefEq.instL hAA' ls) ih₄
  | chkPair _ hD _ hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    have hb := ih₄
    dsimp only [KJudgment.instL] at hb
    rw [instL_instN] at hb
    exact .chkPair ih₁ (RuleSet.DefEq.instL hD ls) (Level.WF.inst hls)
      (RuleSet.DefEq.instL hC ls) ih₂ ih₃ hb
  | chkRefl _ hD _ hC _ _ hxa hay ih₁ ih₂ ih₃ =>
    exact .chkRefl ih₁ (RuleSet.DefEq.instL hD ls) (Level.WF.inst hls)
      (RuleSet.DefEq.instL hC ls) ih₂ ih₃ (RuleSet.DefEq.instL hxa ls)
      (RuleSet.DefEq.instL hay ls)
  | chkSub _ hD _ _ _ ih₁ ih₂ ih₃ =>
    exact .chkSub ih₁ (RuleSet.DefEq.instL hD ls) (Level.WF.inst hls) ih₂ ih₃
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
  | chkSing hk _ hD _ hC hs _ _ _ ih₁ ih₂ ih₃ =>
    exact .chkSing hk ih₁ (RuleSet.DefEq.instL hD ls) (Level.WF.inst hls)
      (RuleSet.DefEq.instL hC ls) hs (Level.WF.inst hls) ih₂ ih₃
  | chkJoin hk _ hD _ hC hj _ _ _ hT _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkJoin hk ih₁ (RuleSet.DefEq.instL hD ls) (Level.WF.inst hls)
      (RuleSet.DefEq.instL hC ls) hj (Level.WF.inst hls) ih₂ ih₃
      (hT.imp (congrArg fun x : Term ↦ x.instL ls) (congrArg fun x : Term ↦ x.instL ls)) ih₄
  | subJoinI hk hB hj _ _ _ hT _ ih₁ ih₂ ih₃ =>
    exact .subJoinI hk (RuleSet.DefEq.instL hB ls) hj (Level.WF.inst hls) ih₁ ih₂
      (hT.imp (congrArg fun x : Term ↦ x.instL ls) (congrArg fun x : Term ↦ x.instL ls)) ih₃
  | subJoinL hk hA hj _ _ _ hB hc _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact .subJoinL hk (RuleSet.DefEq.instL hA ls) hj (Level.WF.inst hls) ih₁ ih₂
      (hB.instL_mkApp_const ls) hc ih₃ ih₄
  | subSing hk hA hs _ _ _ hB hc _ ih₁ ih₂ ih₃ =>
    exact .subSing hk (RuleSet.DefEq.instL hA ls) hs (Level.WF.inst hls) ih₁ ih₂
      (hB.instL_mkApp_const ls) hc ih₃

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
  obtain ⟨D, ℓ, hD, hDℓ, -⟩ := hK c n A hc
  have h₁ := Bidir.instL hls hD
  dsimp only [KJudgment.instL] at h₁
  simp only [Ctx.instL_nil] at h₁
  have h₂ := Inf.weakenMany hE Γ h₁
  rw [List.append_nil, (hE _ _ _ hc).instL.liftN_eq (Nat.zero_le _)] at h₂
  exact ⟨_, _, h₂, RuleSet.DefEq.liftN (RuleSet.DefEq.instL hDℓ ls) _ 0, Level.WF.inst hls⟩

/-- A constant declared at the type `Set` with no level parameters, as a class and `Entity`
are, is a type. -/
theorem KType.const_set {Γ : Ctx} {C : Name} (h : E.type? C = some (0, Term.sort (.succ .zero))) :
    KType E S U k1 Γ (Term.const C []) :=
  ⟨_, _, .const h rfl (by simp), RuleSet.DefEq.refl _, trivial⟩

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

/-! ### Subsumption at a universe -/

/-- The statement of the inversion of `⊑_K` at a universe, by judgment shape. -/
def KJudgment.SortInvMotive (S : RuleSet) (U : Nat) : KJudgment → Prop
  | .sub _ A B => ∀ {ℓ : Level}, ℓ.WF U → S.DefEq B (Term.sort ℓ) →
      ∃ m, S.DefEq A (Term.sort m) ∧ m.CumLe ℓ ∧ m.WF U
  | _ => True

theorem Bidir.sortInvMotive (hS : S.Stable) (hL : S.LevelCompat) {j : KJudgment}
    (h : Bidir E S U k1 j) : j.SortInvMotive S U := by
  induction h with
  | subConv hAB =>
    intro ℓ hℓ hB
    exact ⟨ℓ, hAB.trans hS hL hB, Level.CumLe.refl _, hℓ⟩
  | subCum hAm hBn hmn hm _ =>
    intro ℓ _ hB
    have hle := Level.CumLe.of_equiv (RuleSet.DefEq.sort_inj (hBn.symm.trans hS hL hB))
    exact ⟨_, hAm, hmn.trans hle, hm⟩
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
  | subJoinL _ _ _ _ _ _ hB hc _ _ _ _ _ _ =>
    intro ℓ _ hB'
    exact absurd (hB.symm.trans hS hL hB')
      (RuleSet.DefEq.mkApp_const_ne_former hc.arity rfl nofun nofun)
  | subSing _ _ _ _ _ _ hB hc _ _ _ _ =>
    intro ℓ _ hB'
    exact absurd (hB.symm.trans hS hL hB')
      (RuleSet.DefEq.mkApp_const_ne_former hc.arity rfl nofun nofun)
  | _ => trivial

/-- Inversion of `⊑_K` at a universe: the left side is a universe at a level below in the order
of cumulativity. -/
theorem SubK.sort_inv (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B : Term} {ℓ : Level}
    (h : SubK E S U k1 Γ A B) (hℓ : ℓ.WF U) (hB : S.DefEq B (Term.sort ℓ)) :
    ∃ m, S.DefEq A (Term.sort m) ∧ m.CumLe ℓ ∧ m.WF U :=
  h.sortInvMotive hS hL hℓ hB

/-- A term checked against a universe infers a universe at a level below in the order of
cumulativity. -/
theorem Chk.inf_sort_le (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A T : Term}
    {ℓ : Level} (h : Chk E S U k1 Γ A T) (hT : S.DefEq T (Term.sort ℓ)) (hℓ : ℓ.WF U) :
    ∃ D m, Inf E S U k1 Γ A D ∧ S.DefEq D (Term.sort m) ∧ m.CumLe ℓ ∧ m.WF U := by
  cases h with
  | chkSub _ _ _ hA hsub =>
    obtain ⟨m, hDm, hmℓ, hm⟩ := SubK.sort_inv hS hL hsub hℓ hT
    exact ⟨_, m, hA, hDm, hmℓ, hm⟩
  | chkLam _ _ _ hC _ _ _ _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | chkPair _ _ _ hC _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | chkRefl _ _ _ hC _ _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | chkSing _ _ _ _ hC hs _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | chkJoin _ _ _ _ hC hj _ _ _ _ _ =>
    exact absurd (hC.symm.trans hS hL hT) (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)

/-- A term checked against a universe is a type. -/
theorem Chk.ktype_of_sort (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A T : Term}
    {ℓ : Level} (h : Chk E S U k1 Γ A T) (hT : S.DefEq T (Term.sort ℓ)) (hℓ : ℓ.WF U) :
    KType E S U k1 Γ A := by
  obtain ⟨D, m, hD, hDm, -, hm⟩ := h.inf_sort_le hS hL hT hℓ
  exact ⟨D, m, hD, hDm, hm⟩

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

/-- Above a graph type, a constant of a class system applied to arguments, lie only graph types:
the rules into a universe or a `Π`-type do not start from one. -/
theorem SubK.data_right (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {B C : Term} {c : Name}
    {ls : List Level} {as : List Term} (hB : S.DefEq B (Term.mkApp (Term.const c ls) as))
    (hc : E.KGConst S c) (h : SubK E S U k1 Γ B C) :
    ∃ c' ls' as', S.DefEq C (Term.mkApp (Term.const c' ls') as') ∧ E.KGConst S c' := by
  cases h with
  | subConv hBC => exact ⟨c, ls, as, hBC.symm.trans hS hL hB, hc⟩
  | subCum hBm _ _ _ _ =>
    exact absurd (hB.symm.trans hS hL hBm)
      (RuleSet.DefEq.mkApp_const_ne_former hc.arity rfl nofun nofun)
  | subPi _ hB₁ _ _ _ _ _ =>
    exact absurd (hB.symm.trans hS hL hB₁)
      (RuleSet.DefEq.mkApp_const_ne_former hc.arity rfl nofun nofun)
  | subClassEnt _ _ hCe hC => exact ⟨_, [], [], hCe, hC.kgConst_entity⟩
  | subClassSub _ _ hCD hC => exact ⟨_, [], [], hCD, hC.kgConst_right⟩
  | subJoinI _ hCj hj _ _ _ _ _ => exact ⟨_, _, [_, _], hCj, hj.kgConst⟩
  | subJoinL _ _ _ _ _ _ hC' hc' _ _ => exact ⟨_, _, _, hC', hc'⟩
  | subSing _ _ _ _ _ _ hC' hc' _ => exact ⟨_, _, _, hC', hc'⟩

/-- Cumulativity composed with a subsumption from its right side, by induction on the latter:
`Join-I` passes to its premise. -/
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
  | subJoinL _ hBj hj _ _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBn)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | subSing _ hBs hs _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBs.symm.trans hS hL hBn)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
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
  | subJoinL _ hBj hj _ _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hB₂)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | subSing _ hBs hs _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBs.symm.trans hS hL hB₂)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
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
  | subJoinL _ hBj hj _ _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBe)
      (RuleSet.DefEq.mkApp_two_ne_const hj.arity hC.arity_entity)
  | subSing _ hBs hs _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBs.symm.trans hS hL hBe)
      (RuleSet.DefEq.mkApp_two_ne_const hs.arity hC.arity_entity)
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
  | subJoinL _ hBj hj _ _ _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBD)
      (RuleSet.DefEq.mkApp_two_ne_const hj.arity hC.arity_right)
  | subSing _ hBs hs _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBs.symm.trans hS hL hBD)
      (RuleSet.DefEq.mkApp_two_ne_const hs.arity hC.arity_right)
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
  | subJoinL _ hBj' hj' _ _ _ _ _ h₁ h₂ _ _ _ _ =>
    cases he
    obtain ⟨h₁₁, h₂₂⟩ := RuleSet.DefEq.mkJoin_inj hj.arity hj'.arity (hBj.symm.trans hS hL hBj')
    rcases hT with rfl | rfl
    · exact ih (SubK.defEq_left hS hL h₁ h₁₁.symm)
    · exact ih (SubK.defEq_left hS hL h₂ h₂₂.symm)
  | subSing _ hBs hs _ _ _ _ _ _ _ _ _ =>
    cases he
    exact absurd (hBj.symm.trans hS hL hBs)
      (RuleSet.DefEq.mkJoin_ne_mkSing hj hs hj.arity hs.arity)
  | _ => cases he

/-- The statement of the transitivity of `⊑_K`, by judgment shape. -/
def KJudgment.TransMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .sub Γ A B => ∀ {C : Term}, SubK E S U k1 Γ B C → SubK E S U k1 Γ A C
  | _ => True

/-- By induction on the first subsumption and, where it ends at a universe, a `Π`-type, a class,
`Entity`, or a join, on the second: `Join-I` on the right passes to its premise, the `Π`-case
composes with the `Π`-case through the joinable domains, `Join-I` with `Join-L` cuts on the
premises, and `Join-L` and `Sing-Sub` on the left pass the composition to their premises, into a
graph type. -/
theorem Bidir.transMotive (hS : S.Stable) (hL : S.LevelCompat) {j : KJudgment}
    (h : Bidir E S U k1 j) : j.TransMotive E S U k1 := by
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
  | subJoinL hk hAj hj hl hT₁ hT₂ hB hc _ _ _ _ ih₁ ih₂ =>
    intro C h₂
    obtain ⟨c', ls', as', hC, hc'⟩ := SubK.data_right hS hL hB hc h₂
    exact .subJoinL hk hAj hj hl hT₁ hT₂ hC hc' (ih₁ h₂) (ih₂ h₂)
  | subSing hk hAs hs hl hT hb hB hc _ _ _ ih =>
    intro C h₂
    obtain ⟨c', ls', as', hC, hc'⟩ := SubK.data_right hS hL hB hc h₂
    exact .subSing hk hAs hs hl hT hb hC hc' (ih h₂)
  | _ => trivial

/-- `lem:mltt-k1-trans`: transitivity of `⊑_K`, in K₀ and K₁. -/
theorem SubK.trans (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B C : Term}
    (h₁ : SubK E S U k1 Γ A B) (h₂ : SubK E S U k1 Γ B C) : SubK E S U k1 Γ A C :=
  h₁.transMotive hS hL h₂

/-! ### The reduct under the outermost annotations -/

/-- The statement that a checked term that is neither an abstraction, a pair, nor a reflexivity
proof infers a type, by judgment shape. -/
def KJudgment.InfMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .chk Γ a _ => (∀ A b, a ≠ Term.lam A b) → (∀ x y, a ≠ Term.pair x y) →
      (∀ x, a ≠ Term.refl x) → ∃ D, Inf E S U k1 Γ a D
  | _ => True

theorem Bidir.infMotive {j : KJudgment} (h : Bidir E S U k1 j) : j.InfMotive E S U k1 := by
  induction h with
  | chkLam => intro hl _ _; exact (hl _ _ rfl).elim
  | chkPair => intro _ hp _; exact (hp _ _ rfl).elim
  | chkRefl => intro _ _ hr; exact (hr _ rfl).elim
  | chkSub _ _ _ hinf _ _ _ _ => intro _ _ _; exact ⟨_, hinf⟩
  | chkSing _ _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | chkJoin _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | _ => trivial

/-- A checked term that is neither an abstraction, a pair, nor a reflexivity proof infers a type:
`Chk-Sub` infers it, and `Sing-I` and `Join-I` in checking pass to their premises. -/
theorem Chk.inf_of_not_intro {Γ : Ctx} {a A : Term} (h : Chk E S U k1 Γ a A)
    (hl : ∀ A b, a ≠ Term.lam A b) (hp : ∀ x y, a ≠ Term.pair x y)
    (hr : ∀ x, a ≠ Term.refl x) : ∃ D, Inf E S U k1 Γ a D :=
  h.infMotive hl hp hr

/-- A term checked against a type, whose form under its outermost annotations is a `Π`-type,
infers. -/
theorem Chk.inf_of_stripAnn_pi {Γ : Ctx} {t T A B : Term} (h : Chk E S U k1 Γ t T)
    (hs : t.stripAnn = Term.pi A B) : ∃ D, Inf E S U k1 Γ t D :=
  h.inf_of_not_intro (by rintro _ _ rfl; simp [stripAnn] at hs)
    (by rintro _ _ rfl; simp [stripAnn] at hs) (by rintro _ rfl; simp [stripAnn] at hs)

theorem Chk.inf_of_stripAnn_sigma {Γ : Ctx} {t T A B : Term} (h : Chk E S U k1 Γ t T)
    (hs : t.stripAnn = Term.sigma A B) : ∃ D, Inf E S U k1 Γ t D :=
  h.inf_of_not_intro (by rintro _ _ rfl; simp [stripAnn] at hs)
    (by rintro _ _ rfl; simp [stripAnn] at hs) (by rintro _ rfl; simp [stripAnn] at hs)

theorem Chk.inf_of_stripAnn_ident {Γ : Ctx} {t T A a b : Term} (h : Chk E S U k1 Γ t T)
    (hs : t.stripAnn = Term.ident A a b) : ∃ D, Inf E S U k1 Γ t D :=
  h.inf_of_not_intro (by rintro _ _ rfl; simp [stripAnn] at hs)
    (by rintro _ _ rfl; simp [stripAnn] at hs) (by rintro _ rfl; simp [stripAnn] at hs)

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

theorem KType.pi_of_stripAnn {Γ : Ctx} {P A B : Term} (h : KType E S U k1 Γ P)
    (hs : P.stripAnn = Term.pi A B) : ∃ ℓ, Inf E S U k1 Γ (Term.pi A B) (Term.sort ℓ) := by
  obtain ⟨D, -, hD, -, -⟩ := h
  exact hD.pi_of_stripAnn hs

theorem KType.sigma_of_stripAnn {Γ : Ctx} {P A B : Term} (h : KType E S U k1 Γ P)
    (hs : P.stripAnn = Term.sigma A B) :
    ∃ ℓ, Inf E S U k1 Γ (Term.sigma A B) (Term.sort ℓ) := by
  obtain ⟨D, -, hD, -, -⟩ := h
  exact hD.sigma_of_stripAnn hs

theorem KType.ident_of_stripAnn {Γ : Ctx} {P A a b : Term} (h : KType E S U k1 Γ P)
    (hs : P.stripAnn = Term.ident A a b) :
    Inf E S U k1 Γ (Term.ident A a b) (Term.sort .zero) := by
  obtain ⟨D, -, hD, -, -⟩ := h
  exact hD.ident_of_stripAnn hs

/-! ### Joins and singletons -/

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
    .piF (hU _) (RuleSet.DefEq.refl _) hl' (hU _) (RuleSet.DefEq.refl _) hl'
  have hpi₂ : Inf E S U k1 Γ (Term.pi (Term.sort (.succ l))
      (Term.pi (Term.sort (.succ l)) (Term.sort (.succ l)))) (Term.sort (.imax (.succ (.succ l))
        (.imax (.succ (.succ l)) (.succ (.succ l))))) :=
    .piF (hU _) (RuleSet.DefEq.refl _) hl' (.piF (hU _) (RuleSet.DefEq.refl _) hl' (hU _)
      (RuleSet.DefEq.refl _) hl') (RuleSet.DefEq.refl _) ⟨hl', hl'⟩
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
    .piF (hU _) (RuleSet.DefEq.refl _) hl' (.piF (.var .zero) (RuleSet.DefEq.refl _) hl' (hU _)
      (RuleSet.DefEq.refl _) hl') (RuleSet.DefEq.refl _) ⟨hl', hl'⟩
  have hc : Inf E S U k1 Γ (Term.const s [l])
      (Term.pi (Term.sort (.succ l)) (Term.pi (Term.bvar 0) (Term.sort (.succ l)))) :=
    .const hs.type? rfl (by simpa using hl)
  have hTa : Inf E S U k1 Γ (Term.ann T (Term.sort (.succ l))) (Term.sort (.succ l)) :=
    .infAnn (hU _) (RuleSet.DefEq.refl _) hl' hT
  have h₁ : Inf E S U k1 Γ (Term.app (Term.const s [l]) T)
      (Term.pi (Term.ann T (Term.sort (.succ l))) (Term.sort (.succ l))) := by
    simpa [Term.inst] using Bidir.infApp hc (RuleSet.DefEq.refl _) hpi₂ hT
  have hpi₁ : Inf E S U k1 Γ (Term.pi (Term.ann T (Term.sort (.succ l))) (Term.sort (.succ l)))
      (Term.sort (.imax (.succ l) (.succ (.succ l)))) :=
    .piF hTa (RuleSet.DefEq.refl _) hl' (hU _) (RuleSet.DefEq.refl _) hl'
  have ha' : Chk E S U k1 Γ a (Term.ann T (Term.sort (.succ l))) :=
    Chk.conv' hS hL ha (RuleSet.DefEq.of_red (.annE _ _)).symm
      ⟨_, _, hTa, RuleSet.DefEq.refl _, hl'⟩
  exact ⟨hc, ⟨_, hpi₂⟩, h₁, ⟨_, hpi₁⟩, ha'⟩

/-- The singleton formed over a type of `Sort (l+1)` at an element infers `Sort (l+1)`. -/
theorem Inf.mkSing_sort (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {s : Name}
    {l : Level} {T a : Term} (hs : E.KGSing S s) (hl : l.WF U)
    (hT : Chk E S U k1 Γ T (Term.sort (.succ l))) (ha : Chk E S U k1 Γ a T) :
    Inf E S U k1 Γ (Term.mkSing s l T a) (Term.sort (.succ l)) := by
  obtain ⟨-, -, h₁, ⟨_, hpi₁⟩, ha'⟩ := Inf.mkSing_spine hS hL hs hl hT ha
  exact .infApp h₁ (RuleSet.DefEq.refl _) hpi₁ ha'

theorem KType.join {Γ : Ctx} {j : Name} {l : Level} {T₁ T₂ : Term} (hj : E.KGJoin S j)
    (hl : l.WF U) (hT₁ : Chk E S U k1 Γ T₁ (Term.sort (.succ l)))
    (hT₂ : Chk E S U k1 Γ T₂ (Term.sort (.succ l))) :
    KType E S U k1 Γ (Term.mkJoin j l T₁ T₂) :=
  ⟨_, _, Inf.mkJoin_sort hj hl hT₁ hT₂, RuleSet.DefEq.refl _, hl⟩

theorem KType.sing (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {s : Name} {l : Level}
    {T a : Term} (hs : E.KGSing S s) (hl : l.WF U)
    (hT : Chk E S U k1 Γ T (Term.sort (.succ l))) (ha : Chk E S U k1 Γ a T) :
    KType E S U k1 Γ (Term.mkSing s l T a) :=
  ⟨_, _, Inf.mkSing_sort hS hL hs hl hT ha, RuleSet.DefEq.refl _, hl⟩

/-! ### The types of the formers of joins and singletons -/

/-- The type of the join is a type of K₀ and K₁. -/
theorem KGDecl.joinType_ktype : KType E S 1 k1 [] KGDecl.joinType := by
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have hl' : (Level.succ (.param 0)).WF 1 := hl
  have hU : ∀ Δ : Ctx, Inf E S 1 k1 Δ (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) :=
    fun _ ↦ .sort hl
  exact ⟨_, _, .piF (hU _) (RuleSet.DefEq.refl _) hl' (.piF (hU _) (RuleSet.DefEq.refl _) hl'
    (hU _) (RuleSet.DefEq.refl _) hl') (RuleSet.DefEq.refl _) (by decide), RuleSet.DefEq.refl _,
    by decide⟩

/-- The type of the singleton former is a type of K₀ and K₁. -/
theorem KGDecl.singType_ktype : KType E S 1 k1 [] KGDecl.singType := by
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have hl' : (Level.succ (.param 0)).WF 1 := hl
  have hU : ∀ Δ : Ctx, Inf E S 1 k1 Δ (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) :=
    fun _ ↦ .sort hl
  exact ⟨_, _, .piF (hU _) (RuleSet.DefEq.refl _) hl' (.piF (.var .zero) (RuleSet.DefEq.refl _) hl'
    (hU _) (RuleSet.DefEq.refl _) hl') (RuleSet.DefEq.refl _) (by decide), RuleSet.DefEq.refl _,
    by decide⟩

/-- The type of the refinement former is a type of K₀ and K₁. -/
theorem KGDecl.refType_ktype : KType E S 1 k1 [] KGDecl.refType := by
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have hl' : (Level.succ (.param 0)).WF 1 := hl
  have hU : ∀ Δ : Ctx, Inf E S 1 k1 Δ (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) :=
    fun _ ↦ .sort hl
  have hS : ∀ Δ : Ctx, Inf E S 1 k1 Δ (sort (.succ .zero)) (sort (.succ (.succ .zero))) :=
    fun _ ↦ .sort trivial
  exact ⟨_, _, .piF (hU _) (RuleSet.DefEq.refl _) hl' (.piF (hS _) (RuleSet.DefEq.refl _) trivial
    (hU _) (RuleSet.DefEq.refl _) hl') (RuleSet.DefEq.refl _) (by decide), RuleSet.DefEq.refl _,
    by decide⟩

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
    ⟨_, _, .var (.succ .zero), RuleSet.DefEq.refl _, hl'⟩
  have ha₂ : Chk E S 1 k1 [bvar 0, sort (.succ (.param 0))] (bvar 0) (bvar 1) :=
    Inf.chk_self (.var .zero) hA₂K
  have hSg := Inf.mkSing_sort hS hL hs hl hA₂ ha₂
  -- `x : sing A a`
  let Γ₃ : Ctx := [mkSing k.sing (.param 0) (bvar 1) (bvar 0), bvar 0, sort (.succ (.param 0))]
  have hA₃ : Chk E S 1 k1 Γ₃ (bvar 2) (sort (.succ (.param 0))) :=
    Inf.chk_self (.var (.succ (.succ .zero))) (hUK _)
  have hA₃K : KType E S 1 k1 Γ₃ (bvar 2) :=
    ⟨_, _, .var (.succ (.succ .zero)), RuleSet.DefEq.refl _, hl'⟩
  have ha₃ : Chk E S 1 k1 Γ₃ (bvar 1) (bvar 2) := Inf.chk_self (.var (.succ .zero)) hA₃K
  have hSg₃ := Inf.mkSing_sort hS hL hs hl hA₃ ha₃
  have hSg₃K : KType E S 1 k1 Γ₃ (mkSing k.sing (.param 0) (bvar 2) (bvar 1)) :=
    ⟨_, _, hSg₃, RuleSet.DefEq.refl _, hl'⟩
  have hx₃ : Chk E S 1 k1 Γ₃ (bvar 0) (mkSing k.sing (.param 0) (bvar 2) (bvar 1)) :=
    Inf.chk_self (.var .zero) hSg₃K
  have ha₃' : Chk E S 1 k1 Γ₃ (bvar 1) (mkSing k.sing (.param 0) (bvar 2) (bvar 1)) :=
    .chkSing hk hSg₃ (RuleSet.DefEq.refl _) hl' (RuleSet.DefEq.refl _) hs hl hA₃ ha₃
  have hId : Inf E S 1 k1 Γ₃ (ident (mkSing k.sing (.param 0) (bvar 2) (bvar 1)) (bvar 0) (bvar 1))
      (sort .zero) := .idF hSg₃ (RuleSet.DefEq.refl _) hl' hx₃ ha₃'
  have h₃ := Bidir.piF hSg (RuleSet.DefEq.refl _) hl' hId (RuleSet.DefEq.refl _) trivial
  have h₂ := Bidir.piF hA (RuleSet.DefEq.refl _) hl' h₃ (RuleSet.DefEq.refl _) (by decide)
  exact ⟨_, .piF (hU _) (RuleSet.DefEq.refl _) hl' h₂ (RuleSet.DefEq.refl _) (by decide),
    by decide, fun lv ↦ by simp [Level.eval]⟩

/-- The type of Rule `Sing-E` is a type of K₁. -/
theorem KGDecl.singEType_ktype (hS : S.Stable) (hL : S.LevelCompat) {k : KGDecl} (hk : k1 = true)
    (hs : E.KGSing S k.sing) : KType E S 1 k1 [] k.singEType :=
  let ⟨_, h, hm, _⟩ := KGDecl.singEType_inf hS hL hk hs
  ⟨_, _, h, RuleSet.DefEq.refl _, hm⟩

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
    .piF hJ₂ (RuleSet.DefEq.refl _) hl' (.sort trivial) (RuleSet.DefEq.refl _) trivial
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
      (hvar (.succ (.succ (.succ .zero))))) (RuleSet.DefEq.refl _) hl' (.sort trivial)
      (RuleSet.DefEq.refl _) trivial
  have happ₄ : Inf E S 1 k1 [bvar 3, J, PT, U₁, U₁] (app (bvar 2) (bvar 0)) (sort .zero) :=
    .infApp (.var (.succ (.succ .zero))) (RuleSet.DefEq.refl _) hP₄ hx₄
  have hH₁ : Inf E S 1 k1 [J, PT, U₁, U₁] H₁ _ :=
    .piF (.var (.succ (.succ (.succ .zero)))) (RuleSet.DefEq.refl _) hl' happ₄
      (RuleSet.DefEq.refl _) trivial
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
      (hvar (.succ (.succ (.succ (.succ .zero)))))) (RuleSet.DefEq.refl _) hl' (.sort trivial)
      (RuleSet.DefEq.refl _) trivial
  have happ₅ : Inf E S 1 k1 [bvar 3, H₁, J, PT, U₁, U₁] (app (bvar 3) (bvar 0)) (sort .zero) :=
    .infApp (.var (.succ (.succ (.succ .zero)))) (RuleSet.DefEq.refl _) hP₅ hx₅
  have hH₂ : Inf E S 1 k1 [H₁, J, PT, U₁, U₁] H₂ _ :=
    .piF (.var (.succ (.succ (.succ .zero)))) (RuleSet.DefEq.refl _) hl' happ₅
      (RuleSet.DefEq.refl _) trivial
  -- the conclusion, the motive at the major premise
  have hJ₆ : KType E S 1 k1 [H₂, H₁, J, PT, U₁, U₁] (mkJoin k.join (.param 0) (bvar 5) (bvar 4)) :=
    KType.join hj hl (hvar (.succ (.succ (.succ (.succ (.succ .zero))))))
      (hvar (.succ (.succ (.succ (.succ .zero)))))
  have hP₆ : Inf E S 1 k1 [H₂, H₁, J, PT, U₁, U₁]
      (pi (mkJoin k.join (.param 0) (bvar 5) (bvar 4)) (sort .zero)) _ :=
    .piF (Inf.mkJoin_sort hj hl (hvar (.succ (.succ (.succ (.succ (.succ .zero))))))
      (hvar (.succ (.succ (.succ (.succ .zero)))))) (RuleSet.DefEq.refl _) hl' (.sort trivial)
      (RuleSet.DefEq.refl _) trivial
  have hbody : Inf E S 1 k1 [H₂, H₁, J, PT, U₁, U₁] (app (bvar 3) (bvar 2)) (sort .zero) :=
    .infApp (.var (.succ (.succ (.succ .zero)))) (RuleSet.DefEq.refl _) hP₆
      (Inf.chk_self (.var (.succ (.succ .zero))) hJ₆)
  have h₅ := Bidir.piF hH₂ (RuleSet.DefEq.refl _) (by decide) hbody (RuleSet.DefEq.refl _)
    (by decide)
  have h₄ := Bidir.piF hH₁ (RuleSet.DefEq.refl _) (by decide) h₅ (RuleSet.DefEq.refl _)
    (by decide)
  have h₃ := Bidir.piF hJ (RuleSet.DefEq.refl _) hl' h₄ (RuleSet.DefEq.refl _) (by decide)
  have h₂ := Bidir.piF hPT (RuleSet.DefEq.refl _) (by decide) h₃ (RuleSet.DefEq.refl _)
    (by decide)
  have h₁ := Bidir.piF (hU _) (RuleSet.DefEq.refl _) hl' h₂ (RuleSet.DefEq.refl _) (by decide)
  exact ⟨_, .piF (hU _) (RuleSet.DefEq.refl _) hl' h₁ (RuleSet.DefEq.refl _) (by decide),
    by decide, fun lv ↦ by simp [Level.eval]⟩

/-- The type of Rule `Join-E` is a type of K₁. -/
theorem KGDecl.jcaseType_ktype {k : KGDecl} (hk : k1 = true) (hj : E.KGJoin S k.join) :
    KType E S 1 k1 [] k.jcaseType :=
  let ⟨_, h, hm, _⟩ := KGDecl.jcaseType_inf hk hj
  ⟨_, _, h, RuleSet.DefEq.refl _, hm⟩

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
  obtain ⟨D, ℓ, hD, hDℓ, hℓ⟩ := h
  obtain ⟨D', hD', hDD'⟩ := Inf.ctxConv_suffix hS hL [] hΓ hD
  exact ⟨_, _, hD', hDD'.trans hS hL hDℓ, hℓ⟩

end Eigenius
