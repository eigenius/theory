module

public import EigeniusTheory.TypeTheory.KProofs

/-!
# The sorts of the stratified model

Chapter 2, Section 2.9.3 (the sorts of the stratified model).

The stratified model interprets a proof by `∅` and records the domain of a data abstraction, so
its interpretation asks of every subterm whether it is a proof and of every type whether it is a
proposition. The answers are read off derivations. A term is a proof in `Γ` at a valuation of
the level parameters (`KIsProof`) when a term of its erasure up to level equivalence checks, in
a well-formed context joinable with `Γ` entry by entry (`CtxJoin`), against a type formed at a
universe that is `Prop` at the valuation; a type is a proposition (`KIsProp`) when a term of its
erasure infers such a universe. Both depend on the term only through its erasure up to level
equivalence and on the context only up to joinability (`KIsProof.congr`, `KIsProp.congr`). By
`lem:mltt-k0-sorts`, every derivation gives the same answer (`KIsProof.iff_chk`,
`KIsProp.iff_inf`): a term is a proof exactly when its type is a proposition
(`KIsProof.iff_isProp`), and the answers commute with substitution and weakening and, over an
annotation of a well-formed environment, are kept by annotated reduction. The sorts are defined
for derivations of K₀ and of K₁ alike, the flag `k1` selecting the system, and over an
environment they are kept by the annotated reduction of the system (`KIsProof.redA_inf_env` and
the like). A type of a universe above `Prop`, as a join or a singleton is, is not a proposition
(`KIsProp.not_of_succ`, `KIsProp.not_of_chk_succ`), and neither is a `Π`-type into a universe
(`KIsProp.not_pi_sort`).
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-! ### Joinable contexts -/

/-- Contexts joinable entry by entry. -/
abbrev CtxJoin (S : RuleSet) (Γ Γ' : Ctx) : Prop :=
  List.Forall₂ S.DefEq Γ Γ'

namespace CtxJoin

theorem refl : ∀ Γ : Ctx, CtxJoin S Γ Γ
  | [] => .nil
  | A :: Γ => .cons (RuleSet.DefEq.refl A) (refl Γ)

theorem symm {Γ Γ' : Ctx} (h : CtxJoin S Γ Γ') : CtxJoin S Γ' Γ := by
  induction h with
  | nil => exact .nil
  | cons hA _ ih => exact .cons hA.symm ih

theorem trans (hS : S.Stable) (hL : S.LevelCompat) {Γ₁ Γ₂ Γ₃ : Ctx} (h : CtxJoin S Γ₁ Γ₂)
    (h' : CtxJoin S Γ₂ Γ₃) : CtxJoin S Γ₁ Γ₃ := by
  induction h generalizing Γ₃ with
  | nil => exact h'
  | cons hA _ ih =>
    cases h' with
    | cons hA' hs' => exact .cons (hA.trans hS hL hA') (ih hs')

end CtxJoin

section Transfer

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

/-- Context conversion along joinable contexts below a prefix, for checking. -/
theorem Chk.ctxJoinAt {Γ Γ' : Ctx} (hc : CtxJoin S Γ Γ') : ∀ {Δ : Ctx} {t T : Term},
    Chk E S U k1 (Δ ++ Γ) t T → Chk E S U k1 (Δ ++ Γ') t T := by
  induction hc with
  | nil => exact fun h ↦ h
  | @cons A A' Γ₁ Γ₁' hA _ ih =>
    intro Δ t T h
    have h₁ : Chk E S U k1 (Δ ++ A' :: Γ₁) t T := Bidir.ctxConv hS hL h (Δ := Δ) rfl hA
    have h₂ := ih (Δ := Δ ++ [A']) (by rw [List.append_assoc, List.singleton_append]; exact h₁)
    rwa [List.append_assoc, List.singleton_append] at h₂

/-- Context conversion along joinable contexts below a prefix, for inference: the inferred type
changes to a joinable one. -/
theorem Inf.ctxJoinAt {Γ Γ' : Ctx} (hc : CtxJoin S Γ Γ') : ∀ {Δ : Ctx} {t T : Term},
    Inf E S U k1 (Δ ++ Γ) t T → ∃ T', Inf E S U k1 (Δ ++ Γ') t T' ∧ S.DefEq T' T := by
  induction hc with
  | nil => exact fun h ↦ ⟨_, h, RuleSet.DefEq.refl _⟩
  | @cons A A' Γ₁ Γ₁' hA _ ih =>
    intro Δ t T h
    obtain ⟨T₁, h₁, hT₁⟩ : ∃ T₁, Inf E S U k1 (Δ ++ A' :: Γ₁) t T₁ ∧ S.DefEq T₁ T :=
      Bidir.ctxConv hS hL h (Δ := Δ) rfl hA
    obtain ⟨T₂, h₂, hT₂⟩ :=
      ih (Δ := Δ ++ [A']) (by rw [List.append_assoc, List.singleton_append]; exact h₁)
    rw [List.append_assoc, List.singleton_append] at h₂
    exact ⟨T₂, h₂, hT₂.trans hS hL hT₁⟩

theorem Chk.ctxJoin {Γ Γ' : Ctx} {t T : Term} (h : Chk E S U k1 Γ t T) (hc : CtxJoin S Γ Γ') :
    Chk E S U k1 Γ' t T :=
  Chk.ctxJoinAt hS hL hc (Δ := []) h

theorem Inf.ctxJoin {Γ Γ' : Ctx} {t T : Term} (h : Inf E S U k1 Γ t T) (hc : CtxJoin S Γ Γ') :
    ∃ T', Inf E S U k1 Γ' t T' ∧ S.DefEq T' T :=
  Inf.ctxJoinAt hS hL hc (Δ := []) h

end Transfer

/-- Substitution keeps a context well formed. -/
theorem KWfCtx.substAt (hE : E.ClosedTypes) {k1 : Bool} {a A : Term} {Γ₁ : Ctx}
    (ha : Inf E S U k1 Γ₁ a A) {k : Nat} {Γ Γ' : Ctx} (hW : Ctx.SubstAt a A Γ₁ k Γ Γ') :
    KWfCtx E S U k1 Γ → KWfCtx E S U k1 Γ' := by
  induction hW with
  | zero => exact fun h ↦ h.tail
  | @succ k Γ Γ' C hW ih =>
    intro h
    cases h with
    | cons hΓ hC =>
      obtain ⟨D, ℓ, hCD, hD, hℓ⟩ := hC
      exact .cons (ih hΓ)
        ⟨_, ℓ, Bidir.substAt hE hCD hW ha, RuleSet.DefEq.inst hD (RuleSet.DefEq.refl a) k, hℓ⟩

/-! ### Proofs and propositions -/

/-- `KIsProof E S U k1 lv Γ t`: `t` is a proof in `Γ` at the level valuation `lv`. A term of its
erasure up to level equivalence checks, in a well-formed context joinable with `Γ`, against a
type formed at a universe that is `Prop` at `lv`. -/
def KIsProof (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (lv : Nat → Nat) (Γ : Ctx) (t : Term) :
    Prop :=
  ∃ Γ₀ t₀ T D m, CtxJoin S Γ₀ Γ ∧ KWfCtx E S U k1 Γ₀ ∧ LEquiv t₀.erase t.erase ∧
    Chk E S U k1 Γ₀ t₀ T ∧ Inf E S U k1 Γ₀ T D ∧ S.DefEq D (sort m) ∧ m.eval lv = 0

/-- `KIsProp E S U k1 lv Γ X`: `X` is a proposition in `Γ` at `lv`. A term of its erasure up to
level equivalence infers, in a well-formed context joinable with `Γ`, a universe that is `Prop`
at `lv`. -/
def KIsProp (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (lv : Nat → Nat) (Γ : Ctx) (X : Term) :
    Prop :=
  ∃ Γ₀ X₀ D m, CtxJoin S Γ₀ Γ ∧ KWfCtx E S U k1 Γ₀ ∧ LEquiv X₀.erase X.erase ∧
    Inf E S U k1 Γ₀ X₀ D ∧ S.DefEq D (sort m) ∧ m.eval lv = 0

/-- Being a proof depends on the term through its erasure up to level equivalence and on the
context up to joinability. -/
theorem KIsProof.congr (hS : S.Stable) (hL : S.LevelCompat) {lv : Nat → Nat} {Γ Γ' : Ctx}
    {t t' : Term} (hc : CtxJoin S Γ Γ') (ht : LEquiv t.erase t'.erase)
    (h : KIsProof E S U k1 lv Γ t) : KIsProof E S U k1 lv Γ' t' := by
  obtain ⟨Γ₀, t₀, T, D, m, hc₀, hΓ₀, he, h₀, hT, hD, hm⟩ := h
  exact ⟨Γ₀, t₀, T, D, m, hc₀.trans hS hL hc, hΓ₀, he.trans ht, h₀, hT, hD, hm⟩

theorem KIsProof.congr_iff (hS : S.Stable) (hL : S.LevelCompat) {lv : Nat → Nat} {Γ Γ' : Ctx}
    {t t' : Term} (hc : CtxJoin S Γ Γ') (ht : LEquiv t.erase t'.erase) :
    KIsProof E S U k1 lv Γ t ↔ KIsProof E S U k1 lv Γ' t' :=
  ⟨KIsProof.congr hS hL hc ht, KIsProof.congr hS hL hc.symm ht.symm⟩

theorem KIsProp.congr (hS : S.Stable) (hL : S.LevelCompat) {lv : Nat → Nat} {Γ Γ' : Ctx}
    {X X' : Term} (hc : CtxJoin S Γ Γ') (hX : LEquiv X.erase X'.erase)
    (h : KIsProp E S U k1 lv Γ X) : KIsProp E S U k1 lv Γ' X' := by
  obtain ⟨Γ₀, X₀, D, m, hc₀, hΓ₀, he, h₀, hD, hm⟩ := h
  exact ⟨Γ₀, X₀, D, m, hc₀.trans hS hL hc, hΓ₀, he.trans hX, h₀, hD, hm⟩

theorem KIsProp.congr_iff (hS : S.Stable) (hL : S.LevelCompat) {lv : Nat → Nat} {Γ Γ' : Ctx}
    {X X' : Term} (hc : CtxJoin S Γ Γ') (hX : LEquiv X.erase X'.erase) :
    KIsProp E S U k1 lv Γ X ↔ KIsProp E S U k1 lv Γ' X' :=
  ⟨KIsProp.congr hS hL hc hX, KIsProp.congr hS hL hc.symm hX.symm⟩

/-- The core of a checked term checks against a type. -/
theorem Chk.stripAnn_chk : ∀ {Γ : Ctx} {t T : Term}, Chk E S U k1 Γ t T →
    ∃ W, Chk E S U k1 Γ t.stripAnn W
  | _, .ann u _, _, h => by
    obtain ⟨D, hinf⟩ := h.inf_of_not_intro nofun nofun nofun
    obtain ⟨-, hchk, -⟩ := Inf.ann_inv hinf
    exact Chk.stripAnn_chk (t := u) hchk
  | _, .bvar _, T, h | _, .sort _, T, h | _, .const _ _, T, h | _, .pi _ _, T, h
  | _, .lam _ _, T, h | _, .app _ _, T, h | _, .sigma _ _, T, h | _, .pair _ _, T, h
  | _, .fst _, T, h | _, .snd _, T, h | _, .ident _ _ _, T, h | _, .refl _, T, h
  | _, .jelim _ _ _ _ _, T, h | _, .recEmpty _, T, h | _, .recCons _ _ _, T, h
  | _, .rvalEmpty, T, h | _, .rvalCons _ _ _, T, h | _, .proj _ _, T, h => ⟨T, h⟩

/-! ### Agreement with derivations -/

section Agreement

variable (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable) (hL : S.LevelCompat)
include hE hK hS hL

/-- A checked term is a proof exactly when the universe of the type it checks against is `Prop`
at the valuation (`lem:mltt-k0-sorts` (2)). -/
theorem KIsProof.iff_chk (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {t T D : Term}
    {m : Level} (hΓ : KWfCtx E S U k1 Γ) (h : Chk E S U k1 Γ t T)
    (hT : Inf E S U k1 Γ T D) (hD : S.DefEq D (sort m)) :
    KIsProof E S U k1 lv Γ t ↔ m.eval lv = 0 := by
  refine ⟨fun ⟨Γ₀, t₀, T₀, D₀, m₀, hc, hΓ₀, he, h₀, hT₀, hD₀, hm₀⟩ ↦ ?_,
    fun hm ↦ ⟨Γ, t, T, D, m, CtxJoin.refl Γ, hΓ, LEquiv.refl _, h, hT, hD, hm⟩⟩
  have h₁ := Chk.ctxJoin hS hL h₀ hc
  obtain ⟨D₁, hT₁, hD₁⟩ := Inf.ctxJoin hS hL hT₀ hc
  exact ((Chk.proof_zeq hE hK hS hL hJ hΓ h h₁ he hT hD hT₁ (hD₁.trans hS hL hD₀)) lv).mpr hm₀

/-- An inferring term is a proof exactly when the universe of its type is `Prop`. -/
theorem KIsProof.iff_inf (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {t T D : Term}
    {m : Level} (hΓ : KWfCtx E S U k1 Γ) (h : Inf E S U k1 Γ t T)
    (hT : Inf E S U k1 Γ T D) (hD : S.DefEq D (sort m)) :
    KIsProof E S U k1 lv Γ t ↔ m.eval lv = 0 :=
  KIsProof.iff_chk hE hK hS hL hJ hΓ (Inf.chk_self h (Inf.valid hE hK hS hL hΓ h)) hT hD

/-- A type is a proposition exactly when the universe it infers is `Prop` at the valuation
(`lem:mltt-k0-sorts` (1)). -/
theorem KIsProp.iff_inf {lv : Nat → Nat} {Γ : Ctx} {X D : Term} {m : Level}
    (hΓ : KWfCtx E S U k1 Γ) (h : Inf E S U k1 Γ X D) (hD : S.DefEq D (sort m)) :
    KIsProp E S U k1 lv Γ X ↔ m.eval lv = 0 := by
  refine ⟨fun ⟨Γ₀, X₀, D₀, m₀, hc, hΓ₀, he, h₀, hD₀, hm₀⟩ ↦ ?_,
    fun hm ↦ ⟨Γ, X, D, m, CtxJoin.refl Γ, hΓ, LEquiv.refl _, h, hD, hm⟩⟩
  obtain ⟨D₁, h₁, hD₁⟩ := Inf.ctxJoin hS hL h₀ hc
  exact ((Inf.sort_zeq hE hK hS hL hΓ h hD h₁ (hD₁.trans hS hL hD₀) he) lv).mpr hm₀

/-- A term is a proof exactly when its type is a proposition. -/
theorem KIsProof.iff_isProp (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {t T : Term}
    (hΓ : KWfCtx E S U k1 Γ) (h : Chk E S U k1 Γ t T) :
    KIsProof E S U k1 lv Γ t ↔ KIsProp E S U k1 lv Γ T := by
  obtain ⟨D, m, hT, hD, -⟩ := h.ktype
  rw [KIsProof.iff_chk hE hK hS hL hJ hΓ h hT hD, KIsProp.iff_inf hE hK hS hL hΓ hT hD]

/-- Joinable types are propositions together. -/
theorem KIsProp.iff_of_defEq (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {X X' : Term}
    (hΓ : KWfCtx E S U k1 Γ) (hX : KType E S U k1 Γ X) (hX' : KType E S U k1 Γ X')
    (hXX' : S.DefEq X X') : KIsProp E S U k1 lv Γ X ↔ KIsProp E S U k1 lv Γ X' := by
  obtain ⟨D, m, hXD, hD, -⟩ := hX
  obtain ⟨D', m', hXD', hD', -⟩ := hX'
  rw [KIsProp.iff_inf hE hK hS hL hΓ hXD hD, KIsProp.iff_inf hE hK hS hL hΓ hXD' hD']
  exact hJ hΓ hXD hD hXD' hD' hXX' lv

/-- A universe is not a proposition. -/
theorem KIsProp.not_sort {lv : Nat → Nat} {Γ : Ctx} {ℓ : Level} (hΓ : KWfCtx E S U k1 Γ)
    (hℓ : ℓ.WF U) : ¬ KIsProp E S U k1 lv Γ (sort ℓ) := by
  rw [KIsProp.iff_inf hE hK hS hL hΓ (.sort hℓ) (RuleSet.DefEq.refl _)]
  simp [Level.eval]

/-- A constant declared at `Set`, as a class and `Entity` are, is not a proposition. -/
theorem KIsProp.not_const_set {lv : Nat → Nat} {Γ : Ctx} {C : Name} (hΓ : KWfCtx E S U k1 Γ)
    (h : E.type? C = some (0, sort (.succ .zero))) : ¬ KIsProp E S U k1 lv Γ (const C []) := by
  rw [KIsProp.iff_inf hE hK hS hL hΓ (.const h rfl (by simp)) (RuleSet.DefEq.refl _)]
  simp [Level.eval, Level.inst]

/-- A type of a universe above `Prop`, as a join or a singleton is, is not a proposition. -/
theorem KIsProp.not_of_succ {lv : Nat → Nat} {Γ : Ctx} {X D : Term} {l : Level}
    (hΓ : KWfCtx E S U k1 Γ) (h : Inf E S U k1 Γ X D) (hD : S.DefEq D (sort (.succ l))) :
    ¬ KIsProp E S U k1 lv Γ X := by
  rw [KIsProp.iff_inf hE hK hS hL hΓ h hD]
  simp [Level.eval]

/-- A type checked against a universe above `Prop` is not a proposition. -/
theorem KIsProp.not_of_chk_succ {lv : Nat → Nat} {Γ : Ctx} {X : Term} {l : Level}
    (hΓ : KWfCtx E S U k1 Γ) (hl : l.WF U) (h : Chk E S U k1 Γ X (sort (.succ l))) :
    ¬ KIsProp E S U k1 lv Γ X := by
  obtain ⟨D, m, hD, hDm, hmℓ, -⟩ := Chk.inf_sort_le (ℓ := .succ l) hS hL h (RuleSet.DefEq.refl _) hl
  rw [KIsProp.iff_inf hE hK hS hL hΓ hD hDm, Level.ZEq.of_cumLe hmℓ lv]
  simp [Level.eval]

/-- A type is not a proof. -/
theorem KIsProof.not_of_type (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {X : Term}
    (hΓ : KWfCtx E S U k1 Γ) (hX : KType E S U k1 Γ X) : ¬ KIsProof E S U k1 lv Γ X := by
  obtain ⟨D, ℓ, hXD, hD, hℓ⟩ := hX
  have hDty := Inf.valid hE hK hS hL hΓ hXD
  rw [KIsProof.iff_isProp hE hK hS hL hJ hΓ (Inf.chk_self hXD hDty),
    KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hDty (KType.sort hℓ) hD]
  exact KIsProp.not_sort hE hK hS hL hΓ hℓ

/-- A term is not a proof when the core of every term of its erasure that checks is a type. -/
theorem KIsProof.not_of_core (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {t : Term}
    (hcore : ∀ {Γ₀ : Ctx} {t₀ W : Term}, LEquiv t₀.erase t.erase →
      Chk E S U k1 Γ₀ t₀.stripAnn W → KType E S U k1 Γ₀ t₀.stripAnn)
    (h : KIsProof E S U k1 lv Γ t) : False := by
  obtain ⟨Γ₀, t₀, T, D, m, -, hΓ₀, he, h₀, hT, hD, hm⟩ := h
  obtain ⟨W, hW⟩ := Chk.stripAnn_chk h₀
  have hP : KIsProof E S U k1 lv Γ₀ t₀.stripAnn :=
    KIsProof.congr hS hL (CtxJoin.refl Γ₀) (by rw [erase_stripAnn]; exact LEquiv.refl _)
      ⟨Γ₀, t₀, T, D, m, CtxJoin.refl Γ₀, hΓ₀, LEquiv.refl _, h₀, hT, hD, hm⟩
  exact KIsProof.not_of_type hE hK hS hL hJ hΓ₀ (hcore he hW) hP

/-- No term with a universe at its core is a proof, typed or not. -/
theorem KIsProof.not_sort (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {ℓ : Level} :
    ¬ KIsProof E S U k1 lv Γ (sort ℓ) :=
  KIsProof.not_of_core hE hK hS hL hJ fun he hW ↦ by
    obtain ⟨ℓ', hcore, -⟩ := Term.stripAnn_sort_of_lequiv he
    rw [hcore] at hW ⊢
    obtain ⟨_, hinf⟩ := hW.inf_of_not_intro nofun nofun nofun
    cases hinf with | sort hℓ => exact KType.sort hℓ

/-- No `Π`-type is a proof. -/
theorem KIsProof.not_pi (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {A B : Term} :
    ¬ KIsProof E S U k1 lv Γ (pi A B) :=
  KIsProof.not_of_core hE hK hS hL hJ fun he hW ↦ by
    obtain ⟨A', B', hcore, -, -⟩ := Term.stripAnn_pi_of_lequiv he
    rw [hcore] at hW ⊢
    obtain ⟨_, hinf⟩ := hW.inf_of_not_intro nofun nofun nofun
    exact (Inf.pi_inv hinf).2.2

/-- No `Σ`-type is a proof. -/
theorem KIsProof.not_sigma (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {A B : Term} :
    ¬ KIsProof E S U k1 lv Γ (sigma A B) :=
  KIsProof.not_of_core hE hK hS hL hJ fun he hW ↦ by
    obtain ⟨A', B', hcore, -, -⟩ := Term.stripAnn_sigma_of_lequiv he
    rw [hcore] at hW ⊢
    obtain ⟨_, hinf⟩ := hW.inf_of_not_intro nofun nofun nofun
    exact (Inf.sigma_inv hinf).2.2

/-- No identity type is a proof. -/
theorem KIsProof.not_ident (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {A a b : Term} :
    ¬ KIsProof E S U k1 lv Γ (ident A a b) :=
  KIsProof.not_of_core hE hK hS hL hJ fun he hW ↦ by
    obtain ⟨A', a', b', hcore, -, -, -⟩ := Term.stripAnn_ident_of_lequiv he
    rw [hcore] at hW ⊢
    obtain ⟨_, hinf⟩ := hW.inf_of_not_intro nofun nofun nofun
    exact (Inf.ident_inv hinf).2.2.2

/-- No empty record type is a proof. -/
theorem KIsProof.not_recEmpty (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {w : Level} :
    ¬ KIsProof E S U k1 lv Γ (recEmpty w) :=
  KIsProof.not_of_core hE hK hS hL hJ fun he hW ↦ by
    obtain ⟨w', hcore, -⟩ := Term.stripAnn_recEmpty_of_lequiv he
    rw [hcore] at hW ⊢
    obtain ⟨_, hinf⟩ := hW.inf_of_not_intro nofun nofun nofun
    cases hinf

/-- No record cons type is a proof. -/
theorem KIsProof.not_recCons (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {l : Name}
    {A R : Term} : ¬ KIsProof E S U k1 lv Γ (recCons l A R) :=
  KIsProof.not_of_core hE hK hS hL hJ fun he hW ↦ by
    obtain ⟨A', R', hcore, -, -⟩ := Term.stripAnn_recCons_of_lequiv he
    rw [hcore] at hW ⊢
    obtain ⟨_, hinf⟩ := hW.inf_of_not_intro nofun nofun nofun
    cases hinf

/-- A `Π`-type is a proposition exactly when its codomain is. -/
theorem KIsProp.pi_iff {lv : Nat → Nat} {Γ : Ctx} {A B T : Term}
    (hΓ : KWfCtx E S U k1 Γ) (h : Inf E S U k1 Γ (pi A B) T) :
    KIsProp E S U k1 lv Γ (pi A B) ↔ KIsProp E S U k1 lv (A :: Γ) B := by
  cases h with
  | piF hA hC₁ hℓ₁ hB hC₂ hℓ₂ =>
    rw [KIsProp.iff_inf hE hK hS hL hΓ (.piF hA hC₁ hℓ₁ hB hC₂ hℓ₂) (RuleSet.DefEq.refl _),
      KIsProp.iff_inf hE hK hS hL (.cons hΓ ⟨_, _, hA, hC₁, hℓ₁⟩) hB hC₂]
    simp only [Level.eval, Level.natImax, Nat.max_def]
    split_ifs <;> omega

/-- A `Π`-type into a universe is not a proposition. -/
theorem KIsProp.not_pi_sort {lv : Nat → Nat} {Γ : Ctx} {A : Term} {ℓ : Level}
    (hΓ : KWfCtx E S U k1 Γ) (h : KType E S U k1 Γ (pi A (sort ℓ))) (hℓ : ℓ.WF U) :
    ¬ KIsProp E S U k1 lv Γ (pi A (sort ℓ)) := by
  obtain ⟨_, _, hinf, -, -⟩ := h
  rw [KIsProp.pi_iff hE hK hS hL hΓ hinf]
  exact KIsProp.not_sort hE hK hS hL (.cons hΓ (Inf.pi_inv hinf).1) hℓ

/-- The statement that subsumption keeps whether a type is a proposition, by judgment shape. -/
def KJudgment.SubPropMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (lv : Nat → Nat) :
    KJudgment → Prop
  | .sub Γ A B => KWfCtx E S U k1 Γ → KType E S U k1 Γ A → KType E S U k1 Γ B →
      (KIsProp E S U k1 lv Γ A ↔ KIsProp E S U k1 lv Γ B)
  | _ => True

/-- By induction on the subsumption: joinable types agree, universes are not propositions, and
a `Π`-type is one exactly when its codomain is, the codomains compared under joinable
domains. -/
theorem Bidir.subPropMotive (hJ : SortJoin E S U k1) {lv : Nat → Nat} {j : KJudgment}
    (h : Bidir E S U k1 j) : j.SubPropMotive E S U k1 lv := by
  induction h with
  | subConv hAB =>
    intro hΓ hAK hBK
    exact KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hAK hBK hAB
  | subCum hA hB _ hl₁ hl₂ =>
    intro hΓ hAK hBK
    rw [KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hAK (KType.sort hl₁) hA,
      KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hBK (KType.sort hl₂) hB]
    exact iff_of_false (KIsProp.not_sort hE hK hS hL hΓ hl₁) (KIsProp.not_sort hE hK hS hL hΓ hl₂)
  | subPi _ hA hB hP₁ hP₂ hdom _ _ _ ih =>
    intro hΓ hAK hBK
    have hP₁K : KType E S U k1 _ _ := ⟨_, _, hP₁, RuleSet.DefEq.refl _, Inf.pi_sort_wf hP₁⟩
    have hP₂K : KType E S U k1 _ _ := ⟨_, _, hP₂, RuleSet.DefEq.refl _, Inf.pi_sort_wf hP₂⟩
    obtain ⟨hA₂K, hB₂K⟩ := KType.pi_inv hP₂K
    obtain ⟨-, hB₁K⟩ := KType.pi_inv hP₁K
    rw [KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hAK hP₁K hA,
      KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hBK hP₂K hB,
      KIsProp.pi_iff hE hK hS hL hΓ hP₁, KIsProp.pi_iff hE hK hS hL hΓ hP₂,
      KIsProp.congr_iff hS hL (.cons hdom (CtxJoin.refl _)) (LEquiv.refl _)]
    exact ih (hΓ.cons hA₂K) (hB₁K.ctxConv₀ hS hL hdom) hB₂K
  | subClassEnt _ hA hB hC =>
    intro hΓ hAK hBK
    rw [KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hAK (KType.const_set hC.type?_class) hA,
      KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hBK (KType.const_set hC.type?_entity) hB]
    exact iff_of_false (KIsProp.not_const_set hE hK hS hL hΓ hC.type?_class)
      (KIsProp.not_const_set hE hK hS hL hΓ hC.type?_entity)
  | subClassSub _ hA hB hC =>
    intro hΓ hAK hBK
    rw [KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hAK (KType.const_set hC.type?_left) hA,
      KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hBK (KType.const_set hC.type?_right) hB]
    exact iff_of_false (KIsProp.not_const_set hE hK hS hL hΓ hC.type?_left)
      (KIsProp.not_const_set hE hK hS hL hΓ hC.type?_right)
  | subJoinI _ hB hj hl hT₁ hT₂ hT _ _ _ ih =>
    intro hΓ hAK hBK
    have hTc := Term.of_eq_or (P := fun X ↦ Chk E S U k1 _ X (Term.sort (.succ _))) hT hT₁ hT₂
    have hTK := Chk.ktype_of_sort (ℓ := .succ _) hS hL hTc (RuleSet.DefEq.refl _) hl
    rw [ih hΓ hAK hTK, KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hBK (KType.join hj hl hT₁ hT₂) hB]
    exact iff_of_false (KIsProp.not_of_chk_succ hE hK hS hL hΓ hl hTc)
      (KIsProp.not_of_succ hE hK hS hL hΓ (Inf.mkJoin_sort hj hl hT₁ hT₂) (RuleSet.DefEq.refl _))
  | subJoinL _ hA hj hl hT₁ hT₂ _ _ _ _ _ _ ih₁ _ =>
    intro hΓ hAK hBK
    have hT₁K := Chk.ktype_of_sort (ℓ := .succ _) hS hL hT₁ (RuleSet.DefEq.refl _) hl
    rw [KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hAK (KType.join hj hl hT₁ hT₂) hA,
      ← ih₁ hΓ hT₁K hBK]
    exact iff_of_false
      (KIsProp.not_of_succ hE hK hS hL hΓ (Inf.mkJoin_sort hj hl hT₁ hT₂) (RuleSet.DefEq.refl _))
      (KIsProp.not_of_chk_succ hE hK hS hL hΓ hl hT₁)
  | subSing _ hA hs hl hT hb _ _ _ _ _ ih =>
    intro hΓ hAK hBK
    have hTK := Chk.ktype_of_sort (ℓ := .succ _) hS hL hT (RuleSet.DefEq.refl _) hl
    rw [KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hAK (KType.sing hS hL hs hl hT hb) hA,
      ← ih hΓ hTK hBK]
    exact iff_of_false
      (KIsProp.not_of_succ hE hK hS hL hΓ (Inf.mkSing_sort hS hL hs hl hT hb)
        (RuleSet.DefEq.refl _))
      (KIsProp.not_of_chk_succ hE hK hS hL hΓ hl hT)
  | _ => trivial

/-- Subsumption keeps whether a type is a proposition. -/
theorem SubK.isProp_iff (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {A B : Term}
    (hΓ : KWfCtx E S U k1 Γ) (h : SubK E S U k1 Γ A B) (hA : KType E S U k1 Γ A)
    (hB : KType E S U k1 Γ B) : KIsProp E S U k1 lv Γ A ↔ KIsProp E S U k1 lv Γ B :=
  Bidir.subPropMotive hE hK hS hL hJ h hΓ hA hB

/-- A `Σ`-type is a proposition exactly when both of its components are. -/
theorem KIsProp.sigma_iff {lv : Nat → Nat} {Γ : Ctx} {A B T : Term}
    (hΓ : KWfCtx E S U k1 Γ) (h : Inf E S U k1 Γ (sigma A B) T) :
    KIsProp E S U k1 lv Γ (sigma A B) ↔
      KIsProp E S U k1 lv Γ A ∧ KIsProp E S U k1 lv (A :: Γ) B := by
  cases h with
  | sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂ =>
    rw [KIsProp.iff_inf hE hK hS hL hΓ (.sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂) (RuleSet.DefEq.refl _),
      KIsProp.iff_inf hE hK hS hL hΓ hA hC₁,
      KIsProp.iff_inf hE hK hS hL (.cons hΓ ⟨_, _, hA, hC₁, hℓ₁⟩) hB hC₂]
    simp only [Level.eval, Nat.max_def]
    split_ifs <;> omega

/-- An identity type is a proposition. -/
theorem KIsProp.ident {lv : Nat → Nat} {Γ : Ctx} {A a b T : Term}
    (hΓ : KWfCtx E S U k1 Γ) (h : Inf E S U k1 Γ (ident A a b) T) :
    KIsProp E S U k1 lv Γ (ident A a b) := by
  cases h with
  | idF hA hC hℓ ha hb =>
    exact (KIsProp.iff_inf hE hK hS hL hΓ (.idF hA hC hℓ ha hb) (RuleSet.DefEq.refl _)).mpr rfl

/-! ### Substitution and weakening -/

/-- Substitution does not change whether a checked term is a proof. -/
theorem KIsProof.subst_chk (hJ : SortJoin E S U k1) {lv : Nat → Nat} {a A : Term} {Γ₁ : Ctx}
    {k : Nat} {Γ Γ' : Ctx} {s T : Term} (hW : Ctx.SubstAt a A Γ₁ k Γ Γ')
    (hΓ : KWfCtx E S U k1 Γ) (ha : Inf E S U k1 Γ₁ a A) (h : Chk E S U k1 Γ s T) :
    KIsProof E S U k1 lv Γ s ↔ KIsProof E S U k1 lv Γ' (s.inst a k) := by
  obtain ⟨D, m, hT, hD, -⟩ := h.ktype
  have hΓ' := KWfCtx.substAt hE ha hW hΓ
  have h' : Chk E S U k1 Γ' (s.inst a k) (T.inst a k) := Bidir.substAt hE h hW ha
  have hT' : Inf E S U k1 Γ' (T.inst a k) (D.inst a k) := Bidir.substAt hE hT hW ha
  rw [KIsProof.iff_chk hE hK hS hL hJ hΓ h hT hD,
    KIsProof.iff_chk hE hK hS hL hJ hΓ' h' hT' (RuleSet.DefEq.inst hD (RuleSet.DefEq.refl a) k)]

/-- Substitution does not change whether an inferring term is a proof. -/
theorem KIsProof.subst_inf (hJ : SortJoin E S U k1) {lv : Nat → Nat} {a A : Term} {Γ₁ : Ctx}
    {k : Nat} {Γ Γ' : Ctx} {s T : Term} (hW : Ctx.SubstAt a A Γ₁ k Γ Γ')
    (hΓ : KWfCtx E S U k1 Γ) (ha : Inf E S U k1 Γ₁ a A) (h : Inf E S U k1 Γ s T) :
    KIsProof E S U k1 lv Γ s ↔ KIsProof E S U k1 lv Γ' (s.inst a k) :=
  KIsProof.subst_chk hE hK hS hL hJ hW hΓ ha (Inf.chk_self h (Inf.valid hE hK hS hL hΓ h))

/-- Substitution does not change whether a type is a proposition. -/
theorem KIsProp.subst {lv : Nat → Nat} {a A : Term} {Γ₁ : Ctx} {k : Nat} {Γ Γ' : Ctx}
    {X D : Term} {m : Level} (hW : Ctx.SubstAt a A Γ₁ k Γ Γ') (hΓ : KWfCtx E S U k1 Γ)
    (ha : Inf E S U k1 Γ₁ a A) (h : Inf E S U k1 Γ X D) (hD : S.DefEq D (sort m)) :
    KIsProp E S U k1 lv Γ X ↔ KIsProp E S U k1 lv Γ' (X.inst a k) := by
  have hΓ' := KWfCtx.substAt hE ha hW hΓ
  have h' : Inf E S U k1 Γ' (X.inst a k) (D.inst a k) := Bidir.substAt hE h hW ha
  rw [KIsProp.iff_inf hE hK hS hL hΓ h hD,
    KIsProp.iff_inf hE hK hS hL hΓ' h' (RuleSet.DefEq.inst hD (RuleSet.DefEq.refl a) k)]

/-- Weakening does not change whether a checked term is a proof. -/
theorem KIsProof.weaken_chk (hJ : SortJoin E S U k1) {lv : Nat → Nat} {B : Term} {Γ₁ : Ctx}
    {k : Nat} {Γ Γ' : Ctx} {s T : Term} (hW : Ctx.InsertAt B Γ₁ k Γ Γ')
    (hΓ : KWfCtx E S U k1 Γ) (hΓ' : KWfCtx E S U k1 Γ') (h : Chk E S U k1 Γ s T) :
    KIsProof E S U k1 lv Γ s ↔ KIsProof E S U k1 lv Γ' (s.liftN 1 k) := by
  obtain ⟨D, m, hT, hD, -⟩ := h.ktype
  have h' : Chk E S U k1 Γ' (s.liftN 1 k) (T.liftN 1 k) := Bidir.weakenAt hE h hW
  have hT' : Inf E S U k1 Γ' (T.liftN 1 k) (D.liftN 1 k) := Bidir.weakenAt hE hT hW
  rw [KIsProof.iff_chk hE hK hS hL hJ hΓ h hT hD,
    KIsProof.iff_chk hE hK hS hL hJ hΓ' h' hT' (RuleSet.DefEq.liftN hD 1 k)]

/-- Weakening does not change whether an inferring term is a proof. -/
theorem KIsProof.weaken_inf (hJ : SortJoin E S U k1) {lv : Nat → Nat} {B : Term} {Γ₁ : Ctx}
    {k : Nat} {Γ Γ' : Ctx} {s T : Term} (hW : Ctx.InsertAt B Γ₁ k Γ Γ')
    (hΓ : KWfCtx E S U k1 Γ) (hΓ' : KWfCtx E S U k1 Γ') (h : Inf E S U k1 Γ s T) :
    KIsProof E S U k1 lv Γ s ↔ KIsProof E S U k1 lv Γ' (s.liftN 1 k) :=
  KIsProof.weaken_chk hE hK hS hL hJ hW hΓ hΓ' (Inf.chk_self h (Inf.valid hE hK hS hL hΓ h))

/-- Weakening does not change whether a type is a proposition. -/
theorem KIsProp.weaken {lv : Nat → Nat} {B : Term} {Γ₁ : Ctx} {k : Nat} {Γ Γ' : Ctx}
    {X D : Term} {m : Level} (hW : Ctx.InsertAt B Γ₁ k Γ Γ') (hΓ : KWfCtx E S U k1 Γ)
    (hΓ' : KWfCtx E S U k1 Γ') (h : Inf E S U k1 Γ X D) (hD : S.DefEq D (sort m)) :
    KIsProp E S U k1 lv Γ X ↔ KIsProp E S U k1 lv Γ' (X.liftN 1 k) := by
  have h' : Inf E S U k1 Γ' (X.liftN 1 k) (D.liftN 1 k) := Bidir.weakenAt hE h hW
  rw [KIsProp.iff_inf hE hK hS hL hΓ h hD,
    KIsProp.iff_inf hE hK hS hL hΓ' h' (RuleSet.DefEq.liftN hD 1 k)]

/-! ### Eliminations -/

/-- An application is a proof exactly when its head is. -/
theorem KIsProof.app_iff (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {f a C A B : Term}
    {ℓ : Level} (hΓ : KWfCtx E S U k1 Γ) (hf : Inf E S U k1 Γ f C)
    (hC : S.DefEq C (pi A B)) (hpi : Inf E S U k1 Γ (pi A B) (sort ℓ))
    (ha : Chk E S U k1 Γ a A) :
    KIsProof E S U k1 lv Γ (app f a) ↔ KIsProof E S U k1 lv Γ f := by
  obtain ⟨hAK, ⟨D, m, hB, hD, -⟩, hpiK⟩ := Inf.pi_inv hpi
  have happ : Inf E S U k1 Γ (app f a) (B.inst (ann a A)) := .infApp hf hC hpi ha
  have hCK := Inf.valid hE hK hS hL hΓ hf
  rw [KIsProof.iff_isProp hE hK hS hL hJ hΓ (Inf.chk_self happ (Inf.valid hE hK hS hL hΓ happ)),
    KIsProof.iff_isProp hE hK hS hL hJ hΓ (Inf.chk_self hf hCK),
    KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hCK hpiK hC, KIsProp.pi_iff hE hK hS hL hΓ hpi,
    KIsProp.subst hE hK hS hL .zero (.cons hΓ hAK) (Chk.inf_ann ha) hB hD]

/-- The first projection of a proof is a proof. -/
theorem KIsProof.fst_of_proof (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {p C A B : Term}
    {ℓ : Level} (hΓ : KWfCtx E S U k1 Γ) (hp : Inf E S U k1 Γ p C)
    (hC : S.DefEq C (sigma A B)) (hsig : Inf E S U k1 Γ (sigma A B) (sort ℓ))
    (h : KIsProof E S U k1 lv Γ p) : KIsProof E S U k1 lv Γ (fst p) := by
  have hfst : Inf E S U k1 Γ (fst p) A := .infFst hp hC hsig
  have hCK := Inf.valid hE hK hS hL hΓ hp
  rw [KIsProof.iff_isProp hE hK hS hL hJ hΓ (Inf.chk_self hp hCK),
    KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hCK (Inf.sigma_inv hsig).2.2 hC,
    KIsProp.sigma_iff hE hK hS hL hΓ hsig] at h
  rw [KIsProof.iff_isProp hE hK hS hL hJ hΓ (Inf.chk_self hfst (Inf.valid hE hK hS hL hΓ hfst))]
  exact h.1

/-- The second projection of a proof is a proof. -/
theorem KIsProof.snd_of_proof (hJ : SortJoin E S U k1) {lv : Nat → Nat} {Γ : Ctx} {p C A B : Term}
    {ℓ : Level} (hΓ : KWfCtx E S U k1 Γ) (hp : Inf E S U k1 Γ p C)
    (hC : S.DefEq C (sigma A B)) (hsig : Inf E S U k1 Γ (sigma A B) (sort ℓ))
    (h : KIsProof E S U k1 lv Γ p) : KIsProof E S U k1 lv Γ (snd p) := by
  obtain ⟨hAK, ⟨D, m, hB, hD, -⟩, hsigK⟩ := Inf.sigma_inv hsig
  have hsnd : Inf E S U k1 Γ (snd p) (B.inst (fst p)) := .infSnd hp hC hsig
  have hCK := Inf.valid hE hK hS hL hΓ hp
  rw [KIsProof.iff_isProp hE hK hS hL hJ hΓ (Inf.chk_self hp hCK),
    KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hCK hsigK hC,
    KIsProp.sigma_iff hE hK hS hL hΓ hsig] at h
  rw [KIsProof.iff_isProp hE hK hS hL hJ hΓ (Inf.chk_self hsnd (Inf.valid hE hK hS hL hΓ hsnd)),
    ← KIsProp.subst hE hK hS hL .zero (.cons hΓ hAK) (.infFst hp hC hsig) hB hD]
  exact h.2

end Agreement

/-! ### Annotated reduction -/

/-- Over an annotation of a well-formed environment, sort agreement for joinable types holds
(`Inf.sort_zeq_of_defEq_env`). -/
theorem SortJoin.env {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf) :
    SortJoin E' E'.rules U k1 := by
  intro Γ A B D D' m n hΓ hA hD hB' hD' hAB
  exact Inf.sort_zeq_of_defEq_env hW h₀ hK hB hI hΓ hA hD hB' hD' hAB

/-- Subject reduction in a checking position for an inferring term, over an environment whose
declarations are typed as the kernel checks them: the reduct checks against the inferred type. -/
theorem Inf.redA_chk_env {E : Env} (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1)
    (hB : E.KTypedBodies E.rules k1) (hI : E.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E E.rules U k1 Γ) {t T t' : Term}
    (h : Inf E E.rules U k1 Γ t T) (hst : RedA E E.rules U k1 E.RulesA Γ false t t') :
    Chk E E.rules U k1 Γ t' T :=
  (Bidir.srMotive hE hK (Env.rules_stable E) (Env.rules_levelCompat E)
    (fun hΓ' hr ht ↦ hr.inf hE hK hB hI hΓ' ht) (fun hr ↦ Env.RulesA.defEq hr)
    (fun hr ↦ Env.RulesA.shape hr) h hΓ).2 T
    (Inf.valid hE hK (Env.rules_stable E) (Env.rules_levelCompat E) hΓ h)
    (.subConv (RuleSet.DefEq.refl _)) t' hst

section Reduction

variable {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E) (hK : E'.KTyped E'.rules k1)
  (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
include hW h₀ hK hB hI

/-- An annotated step in an inferring position does not change whether a term is a proof. -/
theorem KIsProof.redA_inf_env {lv : Nat → Nat} {Γ : Ctx} {t T t' : Term}
    (hΓ : KWfCtx E' E'.rules U k1 Γ) (h : Inf E' E'.rules U k1 Γ t T)
    (hst : RedA E' E'.rules U k1 E'.RulesA Γ true t t') :
    KIsProof E' E'.rules U k1 lv Γ t ↔ KIsProof E' E'.rules U k1 lv Γ t' := by
  have hE := h₀.wf.closedTypes
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hJ : SortJoin E' E'.rules U k1 := SortJoin.env hW h₀ hK hB hI
  obtain ⟨T', h', hT'⟩ := Inf.redA_env hE hK hB hI hΓ h hst
  obtain ⟨D, m, hT, hD, -⟩ := Inf.valid hE hK hS hL hΓ h
  obtain ⟨D', m', hTD', hD', -⟩ := Inf.valid hE hK hS hL hΓ h'
  rw [KIsProof.iff_inf hE hK hS hL hJ hΓ h hT hD, KIsProof.iff_inf hE hK hS hL hJ hΓ h' hTD' hD']
  exact hJ hΓ hT hD hTD' hD' hT'.symm lv

/-- An annotated step in a checking position does not change whether a checked term is a
proof. -/
theorem KIsProof.redA_chk_env {lv : Nat → Nat} {Γ : Ctx} {t T t' : Term}
    (hΓ : KWfCtx E' E'.rules U k1 Γ) (h : Chk E' E'.rules U k1 Γ t T)
    (hst : RedA E' E'.rules U k1 E'.RulesA Γ false t t') :
    KIsProof E' E'.rules U k1 lv Γ t ↔ KIsProof E' E'.rules U k1 lv Γ t' := by
  have hE := h₀.wf.closedTypes
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hJ : SortJoin E' E'.rules U k1 := SortJoin.env hW h₀ hK hB hI
  obtain ⟨D, m, hT, hD, -⟩ := h.ktype
  rw [KIsProof.iff_chk hE hK hS hL hJ hΓ h hT hD,
    KIsProof.iff_chk hE hK hS hL hJ hΓ (Chk.redA_env hE hK hB hI hΓ h hst) hT hD]

/-- An annotated step in a checking position does not change whether an inferring term is a
proof. -/
theorem KIsProof.redA_inf_chk_env {lv : Nat → Nat} {Γ : Ctx} {t T t' : Term}
    (hΓ : KWfCtx E' E'.rules U k1 Γ) (h : Inf E' E'.rules U k1 Γ t T)
    (hst : RedA E' E'.rules U k1 E'.RulesA Γ false t t') :
    KIsProof E' E'.rules U k1 lv Γ t ↔ KIsProof E' E'.rules U k1 lv Γ t' := by
  have hE := h₀.wf.closedTypes
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hJ : SortJoin E' E'.rules U k1 := SortJoin.env hW h₀ hK hB hI
  have hchk := Inf.chk_self h (Inf.valid hE hK hS hL hΓ h)
  obtain ⟨D, m, hT, hD, -⟩ := hchk.ktype
  rw [KIsProof.iff_chk hE hK hS hL hJ hΓ hchk hT hD,
    KIsProof.iff_chk hE hK hS hL hJ hΓ (Inf.redA_chk_env hE hK hB hI hΓ h hst) hT hD]

end Reduction

/-- An annotated step of a type does not change whether it is a proposition. -/
theorem KIsProp.redA_env {E : Env} (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1)
    (hB : E.KTypedBodies E.rules k1) (hI : E.KIndWf) {lv : Nat → Nat} {Γ : Ctx} {X D X' : Term}
    {m : Level} (hΓ : KWfCtx E E.rules U k1 Γ) (h : Inf E E.rules U k1 Γ X D)
    (hD : E.rules.DefEq D (sort m)) (hst : RedA E E.rules U k1 E.RulesA Γ true X X') :
    KIsProp E E.rules U k1 lv Γ X ↔ KIsProp E E.rules U k1 lv Γ X' := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨D', h', hD'⟩ := Inf.redA_env hE hK hB hI hΓ h hst
  rw [KIsProp.iff_inf hE hK hS hL hΓ h hD,
    KIsProp.iff_inf hE hK hS hL hΓ h' (hD'.trans hS hL hD)]

end Eigenius
