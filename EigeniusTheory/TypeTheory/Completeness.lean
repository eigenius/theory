module

public import EigeniusTheory.TypeTheory.KTypes

/-!
# Completeness of K₁ for the declarative system

Chapter 2, Section 2.9.3 (`prop:mltt-k1-complete`).

Every declarative derivation translates into K₁ up to annotation: the context, the term, and
the type are annotated, their erasures are unchanged, and the annotated term checks against the
annotated type. The translation is by induction on the declarative derivation, for every
well-formed annotation of the context at once, so that the premises of a rule are translated
into one context. Types are read through the conventions of `def:mltt-k0`: the expected type of
every checking judgment is a type of K₁, which the translation carries along, and the reduct an
elimination names is found under the outermost annotations of the translated type of the head,
with the head annotated by that type (`Inf-Ann`), so that no inversion of `⊑_K` is needed. Rule
`Sub` is the closure of checking under `⊑_K` up to annotation, Rule `S-Trans` is the
admissible transitivity of `⊑_K` (`SubK.trans`), and Rule `S-Π` is the `Π`-case of `⊑_K`, with
the domains joinable. Rule `Sing-I` of Chapter 5 is Rule `Sing-I` in checking, at the singleton
as its own reduct, and Rules `Join-I`, `Join-L`, and `Sing-Sub` are their counterparts in `⊑_K`.

The environment is assumed to declare types of K₀ or K₁ in the empty context (`Env.KTyped`),
as an environment accepted by a kernel does, so that Rule `Const` reads them; the declarative
validity of the environment (`Env.TypedDecls`) supplies the well-formedness of the levels that
the universes name.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat}

/-! ### Annotated contexts -/

/-- `Γ'` annotates `Γ`: the entries erase to the same terms. -/
abbrev Ctx.Annotates (Γ' Γ : Ctx) : Prop :=
  Γ'.map Term.erase = Γ.map Term.erase

theorem Ctx.Annotates.cons {Γ' Γ : Ctx} {A' A : Term} (h : Ctx.Annotates Γ' Γ)
    (hA : A'.erase = A.erase) : Ctx.Annotates (A' :: Γ') (A :: Γ) := by
  simp only [Ctx.Annotates, List.map_cons, hA, h]

theorem Ctx.Annotates.cons_inv {Γ'' Γ : Ctx} {A : Term} (h : Ctx.Annotates Γ'' (A :: Γ)) :
    ∃ A' Γ', Γ'' = A' :: Γ' ∧ A'.erase = A.erase ∧ Ctx.Annotates Γ' Γ := by
  cases Γ'' with
  | nil => simp [Ctx.Annotates] at h
  | cons A' Γ' =>
    simp only [Ctx.Annotates, List.map_cons, List.cons.injEq] at h
    exact ⟨A', Γ', rfl, h.1, h.2⟩

/-- The entries of an annotated context annotate the entries. -/
theorem Ctx.Annotates.lookup {Γ' Γ : Ctx} (h : Ctx.Annotates Γ' Γ) {i : Nat} {A : Term}
    (hi : Γ.Lookup i A) : ∃ A', Γ'.Lookup i A' ∧ A'.erase = A.erase := by
  induction hi generalizing Γ' with
  | zero =>
    obtain ⟨B', Γ₀', rfl, hB, -⟩ := h.cons_inv
    exact ⟨B'.lift, .zero, by simp only [Term.lift, erase_liftN, hB]⟩
  | succ _ ih =>
    obtain ⟨B', Γ₀', rfl, -, hΓ⟩ := h.cons_inv
    obtain ⟨A', hA', hAe⟩ := ih hΓ
    exact ⟨A'.lift, .succ hA', by simp only [Term.lift, erase_liftN, hAe]⟩

/-- A well-formed context of K₁ that annotates `Γ`. -/
def TransCtx (E : Env) (S : RuleSet) (U : Nat) (Γ : Ctx) : Prop :=
  ∃ Γ', Ctx.Annotates Γ' Γ ∧ KWfCtx E S U true Γ'

theorem TransCtx.tail {Γ : Ctx} {A : Term} (h : TransCtx E S U (A :: Γ)) : TransCtx E S U Γ := by
  obtain ⟨Γ'', hΓ, hK⟩ := h
  obtain ⟨A', Γ', rfl, -, hΓ'⟩ := hΓ.cons_inv
  exact ⟨Γ', hΓ', hK.tail⟩

/-- The level of a universe that types a term is well formed, by validity. -/
theorem HasType.sort_wf (hE : E.ClosedTypes) (hT : E.TypedDecls S) {Γ : Ctx} {A : Term}
    {ℓ : Level} (h : HasType E S U Γ A (Term.sort ℓ)) : ℓ.WF U := by
  obtain ⟨ℓ', h'⟩ := h.valid hE hT
  exact HasType.sort_inv h'

/-! ### The translation -/

/-- The statement of `prop:mltt-k1-complete` by judgment shape: a context has a well-formed
annotation; a typing judgment translates, for every well-formed annotation of its context, into
a checking judgment between annotations of its term and its type; and a subsumption translates
into `⊑_K` between annotations of its sides, which are types of K₁. -/
def Judgment.TransMotive (E : Env) (S : RuleSet) (U : Nat) : Judgment → Prop
  | .ctx Γ => TransCtx E S U Γ
  | .typ Γ a A => TransCtx E S U Γ ∧ ∀ Γ', Ctx.Annotates Γ' Γ → KWfCtx E S U true Γ' →
      ∃ a' A', a'.erase = a.erase ∧ A'.erase = A.erase ∧ Chk E S U true Γ' a' A'
  | .sub Γ A B => TransCtx E S U Γ ∧ ∀ Γ', Ctx.Annotates Γ' Γ → KWfCtx E S U true Γ' →
      ∃ A' B', A'.erase = A.erase ∧ B'.erase = B.erase ∧ KType E S U true Γ' A' ∧
        KType E S U true Γ' B' ∧ SubK E S U true Γ' A' B'

theorem Derivable.transMotive (hE : E.ClosedTypes) (hT : E.TypedDecls S) (hK : E.KTyped S true)
    (hS : S.Stable) (hL : S.LevelCompat) {j : Judgment} (h : Derivable E S U j) :
    j.TransMotive E S U := by
  induction h with
  | empty => exact ⟨[], rfl, .nil⟩
  | ext hA ih =>
    obtain ⟨⟨Γ', hΓ', hK'⟩, ih⟩ := ih
    obtain ⟨A', T', hAe, hTe, hA'⟩ := ih Γ' hΓ' hK'
    exact ⟨A' :: Γ', hΓ'.cons hAe, hK'.cons (Chk.ktype_of_sort hS hL hA'
      (RuleSet.DefEq.of_erase_eq hTe) (HasType.sort_wf hE hT hA))⟩
  | var _ hi ih =>
    refine ⟨ih, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨A', hA', hAe⟩ := hΓ'.lookup hi
    exact ⟨_, A', rfl, hAe, Inf.chk_self (.var hA') (hK'.lookup hE hA')⟩
  | conv _ hAB hB iha ihB =>
    refine ⟨iha.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨a', A', hae, hAe, ha'⟩ := iha.2 Γ' hΓ' hK'
    obtain ⟨B', T', hBe, hTe, hB'⟩ := ihB.2 Γ' hΓ' hK'
    have hB'K := Chk.ktype_of_sort hS hL hB' (RuleSet.DefEq.of_erase_eq hTe)
      (HasType.sort_wf hE hT hB)
    have hA'B' : S.DefEq A' B' :=
      ((RuleSet.DefEq.of_erase_eq hAe).trans hS hL hAB).trans hS hL
        (RuleSet.DefEq.of_erase_eq hBe).symm
    exact ⟨a', B', hae, hBe, Chk.conv' hS hL ha' hA'B' hB'K⟩
  | sub _ _ hB iha ihsub ihB =>
    refine ⟨iha.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨a', A', hae, hAe, ha'⟩ := iha.2 Γ' hΓ' hK'
    obtain ⟨A'', B'', hA''e, hB''e, -, -, hsub⟩ := ihsub.2 Γ' hΓ' hK'
    obtain ⟨B', T', hBe, hTe, hB'⟩ := ihB.2 Γ' hΓ' hK'
    have hB'K := Chk.ktype_of_sort hS hL hB' (RuleSet.DefEq.of_erase_eq hTe)
      (HasType.sort_wf hE hT hB)
    have hsub' : SubK E S U true Γ' A' B' := SubK.defEq hS hL hsub
      (RuleSet.DefEq.of_erase_eq (hA''e.trans hAe.symm))
      (RuleSet.DefEq.of_erase_eq (hB''e.trans hBe.symm))
    exact ⟨Term.ann a' A', B', by simp [erase, hae], hBe, Chk.sub_ann' ha' hsub' hB'K⟩
  | sort _ hℓ ih =>
    refine ⟨ih, ?_⟩
    intro Γ' hΓ' hK'
    exact ⟨_, _, rfl, rfl, Inf.chk_self (.sort hℓ) (KType.sort hℓ)⟩
  | const _ hc hlen hls ih =>
    refine ⟨ih, ?_⟩
    intro Γ' hΓ' hK'
    exact ⟨_, _, rfl, rfl, Inf.chk_self (.const hc hlen hls) (KType.const hE hK hc hls)⟩
  | piF hA hB ihA ihB =>
    refine ⟨ihA.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨A', T₁, hAe, hT₁e, hA'⟩ := ihA.2 Γ' hΓ' hK'
    have hℓ₁ := HasType.sort_wf hE hT hA
    have hℓ₂ := HasType.sort_wf hE hT hB
    obtain ⟨C₁, m₁, hC₁, hC₁m, hm₁ℓ, hm₁⟩ :=
      Chk.inf_sort_le hS hL hA' (RuleSet.DefEq.of_erase_eq hT₁e) hℓ₁
    have hA'K : KType E S U true Γ' A' := ⟨_, _, hC₁, hC₁m, hm₁⟩
    obtain ⟨B', T₂, hBe, hT₂e, hB'⟩ := ihB.2 (A' :: Γ') (hΓ'.cons hAe) (hK'.cons hA'K)
    obtain ⟨C₂, m₂, hC₂, hC₂m, hm₂ℓ, hm₂⟩ :=
      Chk.inf_sort_le hS hL hB' (RuleSet.DefEq.of_erase_eq hT₂e) hℓ₂
    refine ⟨Term.pi A' B', Term.sort (.imax _ _), by simp [erase, hAe, hBe], rfl, ?_⟩
    exact KType.chkSub (KType.sort ⟨hℓ₁, hℓ₂⟩) (.piF hC₁ hC₁m hm₁ hC₂ hC₂m hm₂)
      (.subCum (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) (Level.CumLe.imax hm₁ℓ.le hm₂ℓ)
        ⟨hm₁, hm₂⟩ ⟨hℓ₁, hℓ₂⟩)
  | piI _ ihb =>
    refine ⟨ihb.1.tail, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨Γ₀'', hΓ₀, hK₀⟩ := ihb.1
    obtain ⟨A₀, Γ₀, rfl, hA₀e, hΓ₀'⟩ := hΓ₀.cons_inv
    have hA₀K : KType E S U true Γ' A₀ :=
      KType.ctxConv_all hS hL (hΓ'.trans hΓ₀'.symm) (by cases hK₀ with | cons _ h => exact h)
    obtain ⟨b', B', hbe, hBe, hb'⟩ := ihb.2 (A₀ :: Γ') (hΓ'.cons hA₀e) (hK'.cons hA₀K)
    have hPi : KType E S U true Γ' (Term.pi A₀ B') := KType.pi hA₀K (Chk.ktype hb')
    obtain ⟨ℓ, hPiℓ⟩ := KType.pi_sort hPi
    obtain ⟨D, ℓ₀, hD, hDℓ, hℓ₀⟩ := hPi
    obtain ⟨C', ℓ', hC', hC'ℓ, hℓ'⟩ := hA₀K
    refine ⟨Term.lam A₀ b', Term.pi A₀ B', by simp [erase, hA₀e, hbe],
      by simp [erase, hA₀e, hBe], ?_⟩
    exact .chkLam hD hDℓ hℓ₀ (RuleSet.DefEq.refl _) hPiℓ hC' hC'ℓ hℓ' (RuleSet.DefEq.refl _) hb'
  | piE _ _ ihf iha =>
    refine ⟨ihf.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨f', P', hfe, hPe, hf'⟩ := ihf.2 Γ' hΓ' hK'
    obtain ⟨a', A'', hae, hAe, ha'⟩ := iha.2 Γ' hΓ' hK'
    obtain ⟨A₁, B₁, hstrip, hA₁e, hB₁e⟩ := stripAnn_eq_pi_of_erase hPe
    obtain ⟨ℓP, hPi⟩ := KType.pi_of_stripAnn (Chk.ktype hf') hstrip
    obtain ⟨hA₁K, hB₁K, -⟩ := Inf.pi_inv hPi
    have hA''K : KType E S U true Γ' A'' := Chk.ktype ha'
    have hAA : S.DefEq A₁ A'' := RuleSet.DefEq.of_erase_eq (hA₁e.trans hAe.symm)
    have hB₁K' : KType E S U true (A'' :: Γ') B₁ := KType.ctxConv₀ hS hL hB₁K hAA
    obtain ⟨ℓ'', hPi''⟩ := KType.pi_sort (KType.pi hA''K hB₁K')
    have hP'eq : S.DefEq P' (Term.pi A'' B₁) := (RuleSet.DefEq.stripAnn P').trans hS hL
      (by rw [hstrip]; exact RuleSet.DefEq.pi hAA (RuleSet.DefEq.refl _))
    have happ : Inf E S U true Γ' (Term.app (Term.ann f' P') a') (B₁.inst (Term.ann a' A'')) :=
      .infApp (Chk.inf_ann hf') hP'eq hPi'' ha'
    have hres : KType E S U true Γ' (B₁.inst (Term.ann a' A'')) :=
      KType.subst₀ hE hB₁K' (Chk.inf_ann ha')
    refine ⟨_, _, ?_, ?_, Inf.chk_self happ hres⟩
    · simp [erase, hfe, hae]
    · simp [erase_inst, erase, hB₁e, hae]
  | sigmaF hA hB ihA ihB =>
    refine ⟨ihA.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨A', T₁, hAe, hT₁e, hA'⟩ := ihA.2 Γ' hΓ' hK'
    have hℓ₁ := HasType.sort_wf hE hT hA
    have hℓ₂ := HasType.sort_wf hE hT hB
    obtain ⟨C₁, m₁, hC₁, hC₁m, hm₁ℓ, hm₁⟩ :=
      Chk.inf_sort_le hS hL hA' (RuleSet.DefEq.of_erase_eq hT₁e) hℓ₁
    have hA'K : KType E S U true Γ' A' := ⟨_, _, hC₁, hC₁m, hm₁⟩
    obtain ⟨B', T₂, hBe, hT₂e, hB'⟩ := ihB.2 (A' :: Γ') (hΓ'.cons hAe) (hK'.cons hA'K)
    obtain ⟨C₂, m₂, hC₂, hC₂m, hm₂ℓ, hm₂⟩ :=
      Chk.inf_sort_le hS hL hB' (RuleSet.DefEq.of_erase_eq hT₂e) hℓ₂
    refine ⟨Term.sigma A' B', Term.sort (.max _ _), by simp [erase, hAe, hBe], rfl, ?_⟩
    exact KType.chkSub (KType.sort ⟨hℓ₁, hℓ₂⟩) (.sigmaF hC₁ hC₁m hm₁ hC₂ hC₂m hm₂)
      (.subCum (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) (Level.CumLe.max hm₁ℓ hm₂ℓ)
        ⟨hm₁, hm₂⟩ ⟨hℓ₁, hℓ₂⟩)
  | sigmaI _ _ hB iha ihb ihB =>
    refine ⟨iha.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨a', A', hae, hAe, ha'⟩ := iha.2 Γ' hΓ' hK'
    have hA'K := Chk.ktype ha'
    obtain ⟨B', T', hBe, hTe, hB'⟩ := ihB.2 (A' :: Γ') (hΓ'.cons hAe) (hK'.cons hA'K)
    have hB'K : KType E S U true (A' :: Γ') B' := Chk.ktype_of_sort hS hL hB'
      (RuleSet.DefEq.of_erase_eq hTe) (HasType.sort_wf hE hT hB)
    obtain ⟨b', Bb', hbe, hBbe, hb'⟩ := ihb.2 Γ' hΓ' hK'
    have hBa : KType E S U true Γ' (B'.inst (Term.ann a' A')) :=
      KType.subst₀ hE hB'K (Chk.inf_ann ha')
    have hb'' : Chk E S U true Γ' b' (B'.inst (Term.ann a' A')) := Chk.conv' hS hL hb'
      (RuleSet.DefEq.of_erase_eq (by simp [erase_inst, erase, hBbe, hBe, hae])) hBa
    have hSig := KType.sigma hA'K hB'K
    obtain ⟨ℓ', hSigℓ⟩ := KType.sigma_sort hSig
    obtain ⟨D, ℓ₀, hD, hDℓ, hℓ₀⟩ := hSig
    exact ⟨Term.pair a' b', Term.sigma A' B', by simp [erase, hae, hbe], by simp [erase, hAe, hBe],
      .chkPair hD hDℓ hℓ₀ (RuleSet.DefEq.refl _) hSigℓ ha' hb''⟩
  | sigmaE₁ _ ihp =>
    refine ⟨ihp.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨p', P', hpe, hPe, hp'⟩ := ihp.2 Γ' hΓ' hK'
    obtain ⟨A₁, B₁, hstrip, hA₁e, -⟩ := stripAnn_eq_sigma_of_erase hPe
    obtain ⟨ℓP, hSig⟩ := KType.sigma_of_stripAnn (Chk.ktype hp') hstrip
    obtain ⟨hA₁K, -, -⟩ := Inf.sigma_inv hSig
    have hP'eq : S.DefEq P' (Term.sigma A₁ B₁) := (RuleSet.DefEq.stripAnn P').trans hS hL
      (by rw [hstrip]; exact RuleSet.DefEq.refl _)
    have hfst : Inf E S U true Γ' (Term.fst (Term.ann p' P')) A₁ :=
      .infFst (Chk.inf_ann hp') hP'eq hSig
    exact ⟨_, _, by simp [erase, hpe], hA₁e, Inf.chk_self hfst hA₁K⟩
  | sigmaE₂ _ ihp =>
    refine ⟨ihp.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨p', P', hpe, hPe, hp'⟩ := ihp.2 Γ' hΓ' hK'
    obtain ⟨A₁, B₁, hstrip, -, hB₁e⟩ := stripAnn_eq_sigma_of_erase hPe
    obtain ⟨ℓP, hSig⟩ := KType.sigma_of_stripAnn (Chk.ktype hp') hstrip
    obtain ⟨-, hB₁K, -⟩ := Inf.sigma_inv hSig
    have hP'eq : S.DefEq P' (Term.sigma A₁ B₁) := (RuleSet.DefEq.stripAnn P').trans hS hL
      (by rw [hstrip]; exact RuleSet.DefEq.refl _)
    have hfst : Inf E S U true Γ' (Term.fst (Term.ann p' P')) A₁ :=
      .infFst (Chk.inf_ann hp') hP'eq hSig
    have hsnd :
        Inf E S U true Γ' (Term.snd (Term.ann p' P')) (B₁.inst (Term.fst (Term.ann p' P'))) :=
      .infSnd (Chk.inf_ann hp') hP'eq hSig
    have hres := KType.subst₀ hE hB₁K hfst
    exact ⟨_, _, by simp [erase, hpe], by simp [erase_inst, erase, hB₁e, hpe],
      Inf.chk_self hsnd hres⟩
  | ann hA _ ihA iha =>
    refine ⟨ihA.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨A', T', hAe, hTe, hA'⟩ := ihA.2 Γ' hΓ' hK'
    have hA'K := Chk.ktype_of_sort hS hL hA' (RuleSet.DefEq.of_erase_eq hTe)
      (HasType.sort_wf hE hT hA)
    obtain ⟨a', A'', hae, hA''e, ha'⟩ := iha.2 Γ' hΓ' hK'
    have ha'' := Chk.conv' hS hL ha' (RuleSet.DefEq.of_erase_eq (hA''e.trans hAe.symm)) hA'K
    exact ⟨Term.ann a' A', A', by simp [erase, hae], hAe, Inf.chk_self (Chk.inf_ann ha'') hA'K⟩
  | idF hA _ _ ihA iha ihb =>
    refine ⟨ihA.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨A', T', hAe, hTe, hA'⟩ := ihA.2 Γ' hΓ' hK'
    have hA'K := Chk.ktype_of_sort hS hL hA' (RuleSet.DefEq.of_erase_eq hTe)
      (HasType.sort_wf hE hT hA)
    obtain ⟨a', A₁, hae, hA₁e, ha'⟩ := iha.2 Γ' hΓ' hK'
    obtain ⟨b', A₂, hbe, hA₂e, hb'⟩ := ihb.2 Γ' hΓ' hK'
    have ha'' := Chk.conv' hS hL ha' (RuleSet.DefEq.of_erase_eq (hA₁e.trans hAe.symm)) hA'K
    have hb'' := Chk.conv' hS hL hb' (RuleSet.DefEq.of_erase_eq (hA₂e.trans hAe.symm)) hA'K
    obtain ⟨C, ℓ', hC, hCℓ, hℓ'⟩ := hA'K
    exact ⟨Term.ident A' a' b', Term.sort .zero, by simp [erase, hAe, hae, hbe], rfl,
      Inf.chk_self (.idF hC hCℓ hℓ' ha'' hb'') (KType.sort trivial)⟩
  | idI _ iha =>
    refine ⟨iha.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨a', A', hae, hAe, ha'⟩ := iha.2 Γ' hΓ' hK'
    have hA'K := Chk.ktype ha'
    have hId := KType.ident hA'K ha' ha'
    have hIdℓ := KType.ident_sort hId
    exact ⟨Term.refl a', Term.ident A' a' a', by simp [erase, hae], by simp [erase, hAe, hae],
      .chkRefl hIdℓ (RuleSet.DefEq.refl _) trivial (RuleSet.DefEq.refl _) hIdℓ ha'
        (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)⟩
  | idE hC _ _ _ ihC ihd ihb ihp =>
    rename_i a _ _ _ _ A v hd hb hp
    refine ⟨ihC.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨C', T', hCe, hTe, hC'⟩ := ihC.2 Γ' hΓ' hK'
    obtain ⟨d', D', hde, hDe, hd'⟩ := ihd.2 Γ' hΓ' hK'
    obtain ⟨b', A', hbe, hAe, hb'⟩ := ihb.2 Γ' hΓ' hK'
    obtain ⟨p', I', hpe, hIe, hp'⟩ := ihp.2 Γ' hΓ' hK'
    -- the identity type under the annotations of the type of `p'`
    obtain ⟨A₁, a₁, b₁, hstrip, hA₁e, ha₁e, -⟩ := stripAnn_eq_ident_of_erase hIe
    obtain ⟨hA₁K, ha₁, -, -⟩ := Inf.ident_inv (KType.ident_of_stripAnn (Chk.ktype hp') hstrip)
    -- the level of the motive, by declarative validity
    have hv : v.WF U := by
      obtain ⟨ℓ₁, hPi₁⟩ := HasType.valid hE hT hC
      obtain ⟨_, _, -, hPi₂⟩ := HasType.pi_inv hPi₁
      obtain ⟨_, _, -, hSort⟩ := HasType.pi_inv hPi₂
      exact HasType.sort_inv hSort
    -- the type of the motive, as a type of K₁
    have hA₁l : KType E S U true (A₁ :: Γ') A₁.lift := KType.weaken₀ hE hA₁K _
    have ha₁l : Chk E S U true (A₁ :: Γ') a₁.lift A₁.lift := Bidir.weakenAt hE ha₁ .zero
    have hvar : Chk E S U true (A₁ :: Γ') (Term.bvar 0) A₁.lift := Inf.chk_self (.var .zero) hA₁l
    have hM : KType E S U true Γ'
        (Term.pi A₁ (Term.pi (Term.ident A₁.lift a₁.lift (Term.bvar 0)) (Term.sort v))) :=
      KType.pi hA₁K (KType.pi (KType.ident hA₁l ha₁l hvar) (KType.sort hv))
    obtain ⟨ℓM, hMℓ⟩ := KType.pi_sort hM
    have hT'M : S.DefEq T'
        (Term.pi A₁ (Term.pi (Term.ident A₁.lift a₁.lift (Term.bvar 0)) (Term.sort v))) :=
      RuleSet.DefEq.of_erase_eq (by simp [erase, Term.lift, erase_liftN, hTe, hA₁e, ha₁e])
    have hhead : Inf E S U true Γ' (Term.ann C' T') T' := Chk.inf_ann hC'
    -- the motive applied to the base point and `refl` is a universe
    have hann : Inf E S U true Γ' (Term.ann a₁ A₁) A₁ := Chk.inf_ann ha₁
    have hIda : KType E S U true Γ' (Term.ident A₁ a₁ (Term.ann a₁ A₁)) :=
      KType.ident hA₁K ha₁ (Inf.chk_self hann hA₁K)
    have hIdaℓ := KType.ident_sort hIda
    have hCa : Inf E S U true Γ' (Term.app (Term.ann C' T') a₁)
        ((Term.pi (Term.ident A₁.lift a₁.lift (Term.bvar 0)) (Term.sort v)).inst
          (Term.ann a₁ A₁)) :=
      .infApp hhead hT'M hMℓ ha₁
    have hN : (Term.pi (Term.ident A₁.lift a₁.lift (Term.bvar 0)) (Term.sort v)).inst
        (Term.ann a₁ A₁) =
        pi (Term.ident A₁ a₁ (Term.ann a₁ A₁)) (Term.sort v) := by
      simp [inst, Term.lift, inst_liftN]
    rw [hN] at hCa
    obtain ⟨ℓN, hNℓ⟩ := KType.pi_sort (KType.pi hIda (KType.sort hv))
    have hrefl : Chk E S U true Γ' (Term.refl a₁) (Term.ident A₁ a₁ (Term.ann a₁ A₁)) :=
      .chkRefl hIdaℓ (RuleSet.DefEq.refl _) trivial (RuleSet.DefEq.refl _) hIdaℓ ha₁
        (RuleSet.DefEq.refl _) (RuleSet.DefEq.of_erase_eq rfl)
    have hCarK : KType E S U true Γ' (Term.app (Term.app (Term.ann C' T') a₁) (Term.refl a₁)) :=
      ⟨_, v, .infApp hCa (RuleSet.DefEq.refl _) hNℓ hrefl, RuleSet.DefEq.refl _, hv⟩
    -- the premises of `Id-E`
    have hd'' : Chk E S U true Γ' d' (Term.app (Term.app (Term.ann C' T') a₁) (Term.refl a₁)) :=
      Chk.conv' hS hL hd'
      (RuleSet.DefEq.of_erase_eq (by simp [erase, hDe, hCe, ha₁e])) hCarK
    have hb'' : Chk E S U true Γ' b' A₁ :=
      Chk.conv' hS hL hb' (RuleSet.DefEq.of_erase_eq (hAe.trans hA₁e.symm)) hA₁K
    have hIdb : KType E S U true Γ' (Term.ident A₁ a₁ b') := KType.ident hA₁K ha₁ hb''
    have hp'' : Chk E S U true Γ' p' (Term.ident A₁ a₁ b') := Chk.conv' hS hL hp'
      (RuleSet.DefEq.of_erase_eq (by simp [erase, hIe, hA₁e, ha₁e, hbe])) hIdb
    have hJ : Inf E S U true Γ' (Term.jelim a₁ (Term.ann C' T') d' b' p')
        (Term.app (Term.app (Term.ann C' T') b') p') :=
      .infJ hhead hT'M hMℓ ha₁ hd'' hb'' hp''
    -- the type of the result is a universe
    have hCb : Inf E S U true Γ' (Term.app (Term.ann C' T') b')
        ((Term.pi (Term.ident A₁.lift a₁.lift (Term.bvar 0)) (Term.sort v)).inst
          (Term.ann b' A₁)) :=
      .infApp hhead hT'M hMℓ hb''
    have hN' : (Term.pi (Term.ident A₁.lift a₁.lift (Term.bvar 0)) (Term.sort v)).inst
        (Term.ann b' A₁) =
        pi (Term.ident A₁ a₁ (Term.ann b' A₁)) (Term.sort v) := by
      simp [inst, Term.lift, inst_liftN]
    rw [hN'] at hCb
    have hannb : Inf E S U true Γ' (Term.ann b' A₁) A₁ := Chk.inf_ann hb''
    have hIdb' : KType E S U true Γ' (Term.ident A₁ a₁ (Term.ann b' A₁)) :=
      KType.ident hA₁K ha₁ (Inf.chk_self hannb hA₁K)
    obtain ⟨ℓN', hN'ℓ⟩ := KType.pi_sort (KType.pi hIdb' (KType.sort hv))
    have hp''' : Chk E S U true Γ' p' (Term.ident A₁ a₁ (Term.ann b' A₁)) := Chk.conv' hS hL hp''
      (RuleSet.DefEq.ident (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
        (RuleSet.DefEq.of_erase_eq rfl)) hIdb'
    have hres : KType E S U true Γ' (Term.app (Term.app (Term.ann C' T') b') p') :=
      ⟨_, v, .infApp hCb (RuleSet.DefEq.refl _) hN'ℓ hp''', RuleSet.DefEq.refl _, hv⟩
    exact ⟨_, _, by simp [erase, ha₁e, hCe, hde, hbe, hpe], by simp [erase, hCe, hbe, hpe],
      Inf.chk_self hJ hres⟩
  | subConv hAB hA hB ihA ihB =>
    refine ⟨ihA.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨A', T₁, hAe, hT₁e, hA'⟩ := ihA.2 Γ' hΓ' hK'
    obtain ⟨B', T₂, hBe, hT₂e, hB'⟩ := ihB.2 Γ' hΓ' hK'
    have hA'K := Chk.ktype_of_sort hS hL hA' (RuleSet.DefEq.of_erase_eq hT₁e)
      (HasType.sort_wf hE hT hA)
    have hB'K := Chk.ktype_of_sort hS hL hB' (RuleSet.DefEq.of_erase_eq hT₂e)
      (HasType.sort_wf hE hT hB)
    exact ⟨A', B', hAe, hBe, hA'K, hB'K, .subConv (((RuleSet.DefEq.of_erase_eq hAe).trans hS hL
      hAB).trans hS hL (RuleSet.DefEq.of_erase_eq hBe).symm)⟩
  | subCum _ hmn hm hn ih =>
    refine ⟨ih, ?_⟩
    intro Γ' hΓ' hK'
    exact ⟨_, _, rfl, rfl, KType.sort hm, KType.sort hn,
      .subCum (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) hmn hm hn⟩
  | subTrans _ _ _ ih₁ _ ih₃ =>
    refine ⟨ih₁.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨A', B₁, hAe, hB₁e, hA'K, -, hsub₁⟩ := ih₁.2 Γ' hΓ' hK'
    obtain ⟨B₂, C', hB₂e, hCe, -, hC'K, hsub₂⟩ := ih₃.2 Γ' hΓ' hK'
    have h₁ := SubK.defEq_right hS hL hsub₁ (RuleSet.DefEq.of_erase_eq (hB₁e.trans hB₂e.symm))
    exact ⟨A', C', hAe, hCe, hA'K, hC'K, SubK.trans hS hL h₁ hsub₂⟩
  | subPi hAA _ hP₁ hP₂ ih₁ ih₂ ih₃ =>
    refine ⟨ih₂.1, ?_⟩
    intro Γ' hΓ' hK'
    obtain ⟨P₁, T₁, hP₁e, hT₁e, hP₁'⟩ := ih₂.2 Γ' hΓ' hK'
    obtain ⟨P₂, T₂, hP₂e, hT₂e, hP₂'⟩ := ih₃.2 Γ' hΓ' hK'
    have hP₁K := Chk.ktype_of_sort hS hL hP₁' (RuleSet.DefEq.of_erase_eq hT₁e)
      (HasType.sort_wf hE hT hP₁)
    have hP₂K := Chk.ktype_of_sort hS hL hP₂' (RuleSet.DefEq.of_erase_eq hT₂e)
      (HasType.sort_wf hE hT hP₂)
    obtain ⟨A₁, B₁, hs₁, hA₁e, hB₁e⟩ := stripAnn_eq_pi_of_erase hP₁e
    obtain ⟨A₂, B₂, hs₂, hA₂e, hB₂e⟩ := stripAnn_eq_pi_of_erase hP₂e
    obtain ⟨ℓ₁, hPi₁⟩ := KType.pi_of_stripAnn hP₁K hs₁
    obtain ⟨ℓ₂, hPi₂⟩ := KType.pi_of_stripAnn hP₂K hs₂
    have hA₂K : KType E S U true Γ' A₂ := (Inf.pi_inv hPi₂).1
    obtain ⟨B₁', B₂', hB₁'e, hB₂'e, -, -, hcod⟩ := ih₁.2 (A₂ :: Γ') (hΓ'.cons hA₂e) (hK'.cons hA₂K)
    have hdom : S.DefEq A₁ A₂ := ((RuleSet.DefEq.of_erase_eq hA₁e).trans hS hL hAA).trans hS hL
      (RuleSet.DefEq.of_erase_eq hA₂e).symm
    have hcod' : SubK E S U true (A₂ :: Γ') B₁ B₂ := SubK.defEq hS hL hcod
      (RuleSet.DefEq.of_erase_eq (hB₁'e.trans hB₁e.symm))
      (RuleSet.DefEq.of_erase_eq (hB₂'e.trans hB₂e.symm))
    refine ⟨P₁, P₂, hP₁e, hP₂e, hP₁K, hP₂K, ?_⟩
    exact .subPi rfl
      ((RuleSet.DefEq.stripAnn P₁).trans hS hL (by rw [hs₁]; exact RuleSet.DefEq.refl _))
      ((RuleSet.DefEq.stripAnn P₂).trans hS hL (by rw [hs₂]; exact RuleSet.DefEq.refl _))
      hPi₁ hPi₂ hdom hcod'
  | subClassEnt _ hC ih =>
    refine ⟨ih, ?_⟩
    intro Γ' hΓ' hK'
    exact ⟨_, _, rfl, rfl, KType.const_set hC.type?_class, KType.const_set hC.type?_entity,
      .subClassEnt rfl (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) hC⟩
  | subClassSub _ hC ih =>
    refine ⟨ih, ?_⟩
    intro Γ' hΓ' hK'
    exact ⟨_, _, rfl, rfl, KType.const_set hC.type?_left, KType.const_set hC.type?_right,
      .subClassSub rfl (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) hC⟩
  | @singI Γ₀ a₀ T₀ s₀ l₀ hs ha hT iha ihT =>
    refine ⟨iha.1, ?_⟩
    intro Γ' hΓ' hK'
    have hl := HasType.valid_sort_wf hT
    obtain ⟨a', T', hae, hTe, ha'⟩ := iha.2 Γ' hΓ' hK'
    obtain ⟨T'', X, hT''e, hXe, hT''⟩ := ihT.2 Γ' hΓ' hK'
    have hT''s : Chk E S U true Γ' T'' (Term.sort (.succ l₀)) :=
      Chk.conv' hS hL hT'' (RuleSet.DefEq.of_erase_eq hXe) (KType.sort (ℓ := .succ l₀) hl)
    have hT''K := Chk.ktype_of_sort (ℓ := .succ l₀) hS hL hT''s (RuleSet.DefEq.refl _) hl
    have ha'' : Chk E S U true Γ' a' T'' :=
      Chk.conv' hS hL ha' (RuleSet.DefEq.of_erase_eq (hTe.trans hT''e.symm)) hT''K
    obtain ⟨D, ℓ₀, hD, hDℓ, hℓ₀⟩ := KType.sing hS hL hs hl hT''s ha''
    exact ⟨a', Term.mkSing s₀ l₀ T'' a', hae, by simp [hT''e, hae],
      .chkSing rfl hD hDℓ hℓ₀ (RuleSet.DefEq.refl _) hs hl hT''s ha''⟩
  | @subJoinI Γ₀ T₀ T₁ T₂ j₀ l₀ hj hT₁ hT₂ hT ih₁ ih₂ =>
    refine ⟨ih₁.1, ?_⟩
    intro Γ' hΓ' hK'
    have hl := HasType.valid_sort_wf hT₁
    obtain ⟨T₁', X₁, hT₁e, hX₁e, hT₁'⟩ := ih₁.2 Γ' hΓ' hK'
    obtain ⟨T₂', X₂, hT₂e, hX₂e, hT₂'⟩ := ih₂.2 Γ' hΓ' hK'
    have hT₁s : Chk E S U true Γ' T₁' (Term.sort (.succ l₀)) :=
      Chk.conv' hS hL hT₁' (RuleSet.DefEq.of_erase_eq hX₁e) (KType.sort (ℓ := .succ l₀) hl)
    have hT₂s : Chk E S U true Γ' T₂' (Term.sort (.succ l₀)) :=
      Chk.conv' hS hL hT₂' (RuleSet.DefEq.of_erase_eq hX₂e) (KType.sort (ℓ := .succ l₀) hl)
    have hJ := KType.join hj hl hT₁s hT₂s
    have hJe : (Term.mkJoin j₀ l₀ T₁' T₂').erase = (Term.mkJoin j₀ l₀ T₁ T₂).erase := by
      simp [hT₁e, hT₂e]
    rcases hT with rfl | rfl
    · exact ⟨T₁', _, hT₁e, hJe,
        Chk.ktype_of_sort (ℓ := .succ l₀) hS hL hT₁s (RuleSet.DefEq.refl _) hl, hJ,
        .subJoinI rfl (RuleSet.DefEq.refl _) hj hl hT₁s hT₂s (Or.inl rfl)
          (.subConv (RuleSet.DefEq.refl _))⟩
    · exact ⟨T₂', _, hT₂e, hJe,
        Chk.ktype_of_sort (ℓ := .succ l₀) hS hL hT₂s (RuleSet.DefEq.refl _) hl, hJ,
        .subJoinI rfl (RuleSet.DefEq.refl _) hj hl hT₁s hT₂s (Or.inr rfl)
          (.subConv (RuleSet.DefEq.refl _))⟩
  | @subJoinL Γ₀ T₁ T₂ B₀ j₀ c₀ l₀ ls₀ as₀ hj hT₁ hT₂ hB hc _ _ ihT₁ ihT₂ ih₁ ih₂ =>
    refine ⟨ihT₁.1, ?_⟩
    intro Γ' hΓ' hK'
    have hl := HasType.valid_sort_wf hT₁
    obtain ⟨T₁', X₁, hT₁e, hX₁e, hT₁'⟩ := ihT₁.2 Γ' hΓ' hK'
    obtain ⟨T₂', X₂, hT₂e, hX₂e, hT₂'⟩ := ihT₂.2 Γ' hΓ' hK'
    have hT₁s : Chk E S U true Γ' T₁' (Term.sort (.succ l₀)) :=
      Chk.conv' hS hL hT₁' (RuleSet.DefEq.of_erase_eq hX₁e) (KType.sort (ℓ := .succ l₀) hl)
    have hT₂s : Chk E S U true Γ' T₂' (Term.sort (.succ l₀)) :=
      Chk.conv' hS hL hT₂' (RuleSet.DefEq.of_erase_eq hX₂e) (KType.sort (ℓ := .succ l₀) hl)
    obtain ⟨Y₁, B₁, hY₁e, hB₁e, -, hB₁K, hs₁⟩ := ih₁.2 Γ' hΓ' hK'
    obtain ⟨Y₂, B₂, hY₂e, hB₂e, -, -, hs₂⟩ := ih₂.2 Γ' hΓ' hK'
    have hs₁' : SubK E S U true Γ' T₁' B₁ :=
      SubK.defEq_left hS hL hs₁ (RuleSet.DefEq.of_erase_eq (hY₁e.trans hT₁e.symm))
    have hs₂' : SubK E S U true Γ' T₂' B₁ :=
      SubK.defEq hS hL hs₂ (RuleSet.DefEq.of_erase_eq (hY₂e.trans hT₂e.symm))
        (RuleSet.DefEq.of_erase_eq (hB₂e.trans hB₁e.symm))
    have hB₁d := (RuleSet.DefEq.of_erase_eq hB₁e).trans hS hL hB
    exact ⟨_, B₁, by simp [hT₁e, hT₂e], hB₁e, KType.join hj hl hT₁s hT₂s, hB₁K,
      .subJoinL rfl (RuleSet.DefEq.refl _) hj hl hT₁s hT₂s hB₁d hc hs₁' hs₂'⟩
  | @subSing Γ₀ T₀ a₀ B₀ s₀ c₀ l₀ ls₀ as₀ hs ha hT hB hc _ iha ihT ihsub =>
    refine ⟨iha.1, ?_⟩
    intro Γ' hΓ' hK'
    have hl := HasType.valid_sort_wf hT
    obtain ⟨T'', X, hT''e, hXe, hT''⟩ := ihT.2 Γ' hΓ' hK'
    have hT''s : Chk E S U true Γ' T'' (Term.sort (.succ l₀)) :=
      Chk.conv' hS hL hT'' (RuleSet.DefEq.of_erase_eq hXe) (KType.sort (ℓ := .succ l₀) hl)
    have hT''K := Chk.ktype_of_sort (ℓ := .succ l₀) hS hL hT''s (RuleSet.DefEq.refl _) hl
    obtain ⟨a', T', hae, hTe, ha'⟩ := iha.2 Γ' hΓ' hK'
    have ha'' : Chk E S U true Γ' a' T'' :=
      Chk.conv' hS hL ha' (RuleSet.DefEq.of_erase_eq (hTe.trans hT''e.symm)) hT''K
    obtain ⟨Y, B', hYe, hB'e, -, hB'K, hs'⟩ := ihsub.2 Γ' hΓ' hK'
    have hs'' : SubK E S U true Γ' T'' B' :=
      SubK.defEq_left hS hL hs' (RuleSet.DefEq.of_erase_eq (hYe.trans hT''e.symm))
    have hB'd := (RuleSet.DefEq.of_erase_eq hB'e).trans hS hL hB
    exact ⟨_, B', by simp [hT''e, hae], hB'e, KType.sing hS hL hs hl hT''s ha'', hB'K,
      .subSing rfl (RuleSet.DefEq.refl _) hs hl hT''s ha'' hB'd hc hs''⟩

/-! ### `prop:mltt-k1-complete` -/

/-- Every well-formed context has a well-formed annotation in K₁. -/
theorem WfCtx.translate (hE : E.ClosedTypes) (hT : E.TypedDecls S) (hK : E.KTyped S true)
    (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} (h : WfCtx E S U Γ) :
    ∃ Γ', Ctx.Annotates Γ' Γ ∧ KWfCtx E S U true Γ' :=
  h.transMotive hE hT hK hS hL

/-- `prop:mltt-k1-complete`, first clause, at a given well-formed annotation of the context:
the term and the type are annotated, with the erasures unchanged, and the annotated term checks
against the annotated type in K₁. -/
theorem HasType.translate_at (hE : E.ClosedTypes) (hT : E.TypedDecls S) (hK : E.KTyped S true)
    (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {a A : Term} (h : HasType E S U Γ a A)
    {Γ' : Ctx} (hΓ' : Ctx.Annotates Γ' Γ) (hK' : KWfCtx E S U true Γ') :
    ∃ a' A', a'.erase = a.erase ∧ A'.erase = A.erase ∧ Chk E S U true Γ' a' A' :=
  (h.transMotive hE hT hK hS hL).2 Γ' hΓ' hK'

/-- `prop:mltt-k1-complete`, first clause: a declarative typing judgment holds in K₁ up to
annotation of the context, the term, and the type. -/
theorem HasType.translate (hE : E.ClosedTypes) (hT : E.TypedDecls S) (hK : E.KTyped S true)
    (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {a A : Term} (h : HasType E S U Γ a A) :
    ∃ Γ' a' A', Ctx.Annotates Γ' Γ ∧ KWfCtx E S U true Γ' ∧ a'.erase = a.erase ∧
      A'.erase = A.erase ∧ Chk E S U true Γ' a' A' := by
  obtain ⟨⟨Γ', hΓ', hK'⟩, h'⟩ := h.transMotive hE hT hK hS hL
  obtain ⟨a', A', hae, hAe, ha'⟩ := h' Γ' hΓ' hK'
  exact ⟨Γ', a', A', hΓ', hK', hae, hAe, ha'⟩

/-- `prop:mltt-k1-complete`, second clause: a declarative subsumption holds as `⊑_K` between
annotations of its sides, which are types of K₁. -/
theorem Sub.translate_at (hE : E.ClosedTypes) (hT : E.TypedDecls S) (hK : E.KTyped S true)
    (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B : Term} (h : Sub E S U Γ A B)
    {Γ' : Ctx} (hΓ' : Ctx.Annotates Γ' Γ) (hK' : KWfCtx E S U true Γ') :
    ∃ A' B', A'.erase = A.erase ∧ B'.erase = B.erase ∧ KType E S U true Γ' A' ∧
      KType E S U true Γ' B' ∧ SubK E S U true Γ' A' B' :=
  (h.transMotive hE hT hK hS hL).2 Γ' hΓ' hK'

/-- The first clause for a closed term: the translation lives in the empty context, and the
annotated term and type are definitionally equal to the originals. -/
theorem HasType.translate_closed (hE : E.ClosedTypes) (hT : E.TypedDecls S)
    (hK : E.KTyped S true) (hS : S.Stable) (hL : S.LevelCompat) {a A : Term}
    (h : HasType E S U [] a A) :
    ∃ a' A', a'.erase = a.erase ∧ A'.erase = A.erase ∧ S.DefEq a a' ∧ S.DefEq A A' ∧
      Chk E S U true [] a' A' := by
  obtain ⟨a', A', hae, hAe, ha'⟩ := h.translate_at hE hT hK hS hL rfl .nil
  exact ⟨a', A', hae, hAe, RuleSet.DefEq.of_erase_eq hae.symm, RuleSet.DefEq.of_erase_eq hAe.symm,
    ha'⟩

end Eigenius
