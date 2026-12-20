module

public import EigeniusTheory.TypeTheory.KSorts

/-!
# Proof agreement in K₀ and K₁

Chapter 2, Section 2.9.3 (`lem:mltt-k0-sorts` (2), and `lem:mltt-k1-sorts` for K₁).

Two typed terms of K₀, or of K₁, whose erasures are equal up to level equivalence agree on being
proofs: the types they check against are formed at universes that are zero at the same level
valuations. The proof follows sort agreement (`KSorts.lean`): observations under simultaneous
substitutions of joinable arguments, by induction on a derivation of the first term
(`Bidir.proofsMotive`), with the second term's annotations peeled off. An observation now ends at a
term whose type is joinable with a type formed at a universe (`ObsProof`), and two such ends at
joinable types are compared by sort agreement for joinable types, taken as a hypothesis (`SortJoin`,
the conclusion of `Inf.sort_zeq_of_defEq`). An observation can end at an abstraction, a pair, or a
reflexivity proof: an abstraction is a proof exactly when its body is, a pair exactly when both
components are, a reflexivity proof always is, and a type never is. Rules `Sing-I` and `Join-I` in
checking keep the term, and an observation at a singleton or a join ends at once, at a universe zero
together with those of the types it is formed over (`ObsProof.sing_base`, `ObsProof.join_base`), so
those layers of the second derivation are stripped off (`ObsProof.strip`). Since substitution does
not change the universe of a type, the body and the components are compared without the
substitution. An observation passes along subsumption to the type below (`Bidir.obsProofSubMotive`);
where it ends at a `Π`-case of K₁, the two `Π`-types are formed at universes zero where those of
their codomains are, and the codomains compare under the domain of the right side, to which the
domain of the left side is joinable.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-! ### Universes of types up to joinability -/

/-- `X` is joinable with a type of `Γ` formed at the universe `Sort k`. -/
def UnivOf (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (X : Term) (k : Level) :
    Prop :=
  ∃ Y D, S.DefEq X Y ∧ Inf E S U k1 Γ Y D ∧ S.DefEq D (sort k)

/-- Sort agreement for joinable types (the conclusion of `Inf.sort_zeq_of_defEq`). -/
def SortJoin (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : Prop :=
  ∀ {Γ : Ctx} {A B D D' : Term} {m n : Level}, KWfCtx E S U k1 Γ →
    Inf E S U k1 Γ A D → S.DefEq D (sort m) → Inf E S U k1 Γ B D' →
    S.DefEq D' (sort n) → S.DefEq A B → m.ZEq n

/-- A suffix of a well-formed context is well formed. -/
theorem KWfCtx.of_append {k1 : Bool} {Θ Γ₀ : Ctx} (h : KWfCtx E S U k1 (Θ ++ Γ₀)) :
    KWfCtx E S U k1 Γ₀ := by
  simpa using h.drop Θ.length

namespace UnivOf

theorem of_inf {Γ : Ctx} {X D : Term} {k : Level} (h : Inf E S U k1 Γ X D)
    (hD : S.DefEq D (sort k)) : UnivOf E S U k1 Γ X k :=
  ⟨X, D, RuleSet.DefEq.refl _, h, hD⟩

/-- A constant declared at `Set`, as a class and `Entity` are, is formed at the universe of
`Set`. -/
theorem const_set {Γ : Ctx} {C : Name} (h : E.type? C = some (0, sort (.succ .zero))) :
    UnivOf E S U k1 Γ (const C []) (.succ .zero) :=
  of_inf (.const h rfl (by simp)) (RuleSet.DefEq.refl _)

/-- Substitution does not change the universe of a type. -/
theorem instRev₀ (hE : E.ClosedTypes) {Θ es : List Term} {Γ₀ : Ctx} {X : Term} {k : Level}
    (hes : KArgsInf E S U k1 Γ₀ Θ es) (h : UnivOf E S U k1 (Θ ++ Γ₀) X k) :
    UnivOf E S U k1 Γ₀ (instRevAt X es 0) k := by
  obtain ⟨Y, D, hXY, hY, hD⟩ := h
  have hD' := RuleSet.DefEq.instRevAt hD es 0
  rw [instRevAt_sort] at hD'
  exact ⟨_, _, RuleSet.DefEq.instRevAt hXY es 0, Inf.instRev₀ hE hes hY, hD'⟩

theorem subst_ann (hE : E.ClosedTypes) {Γ : Ctx} {A a B : Term} {k : Level}
    (h : UnivOf E S U k1 (A :: Γ) B k) (ha : Chk E S U k1 Γ a A) :
    UnivOf E S U k1 Γ (B.inst (ann a A)) k := by
  obtain ⟨Y, D, hBY, hY, hD⟩ := h
  exact ⟨_, _, RuleSet.DefEq.inst hBY (RuleSet.DefEq.refl _) 0, Inf.subst₀ hE hY (Chk.inf_ann ha),
    RuleSet.DefEq.inst hD (RuleSet.DefEq.refl _) 0⟩

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

theorem congr {Γ : Ctx} {X X' : Term} {k : Level} (h : UnivOf E S U k1 Γ X k)
    (hX : S.DefEq X X') : UnivOf E S U k1 Γ X' k := by
  obtain ⟨Y, D, hXY, hY, hD⟩ := h
  exact ⟨Y, D, hX.symm.trans hS hL hXY, hY, hD⟩

theorem ctxConv₀ {Γ : Ctx} {A A' X : Term} {k : Level} (h : UnivOf E S U k1 (A :: Γ) X k)
    (hAA' : S.DefEq A A') : UnivOf E S U k1 (A' :: Γ) X k := by
  obtain ⟨Y, D, hXY, hY, hD⟩ := h
  obtain ⟨D₂, hY₂, hD₂⟩ := Inf.ctxConv₀ hS hL hY hAA'
  exact ⟨Y, D₂, hXY, hY₂, hD₂.trans hS hL hD⟩

/-- Joinable types are formed at universes that are zero together. -/
theorem zeq (hJ : SortJoin E S U k1) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {X X' : Term}
    {k k' : Level} (h : UnivOf E S U k1 Γ X k) (h' : UnivOf E S U k1 Γ X' k')
    (hX : S.DefEq X X') : k.ZEq k' := by
  obtain ⟨Y, D, hXY, hY, hD⟩ := h
  obtain ⟨Y', D', hXY', hY', hD'⟩ := h'
  exact hJ hΓ hY hD hY' hD' ((hXY.symm.trans hS hL hX).trans hS hL hXY')

/-- A type joinable with a universe is formed at a universe that is not `Prop`. -/
theorem sort (hJ : SortJoin E S U k1) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {X : Term}
    {k ℓ : Level} (h : UnivOf E S U k1 Γ X k) (hX : S.DefEq X (Term.sort ℓ)) (hℓ : ℓ.WF U) :
    k.ZEq (.succ ℓ) :=
  zeq hS hL hJ hΓ h (of_inf (.sort hℓ) (RuleSet.DefEq.refl _)) hX

end UnivOf

/-- The universes of a `Π`-type and of its codomain. -/
theorem Inf.pi_univ {Γ : Ctx} {A B T : Term} (h : Inf E S U k1 Γ (pi A B) T) :
    ∃ ℓ₁ ℓ₂, UnivOf E S U k1 Γ (pi A B) (.imax ℓ₁ ℓ₂) ∧ UnivOf E S U k1 (A :: Γ) B ℓ₂ := by
  cases h with
  | piF hA hC₁ hℓ₁ hB hC₂ hℓ₂ =>
    exact ⟨_, _, .of_inf (.piF hA hC₁ hℓ₁ hB hC₂ hℓ₂) (RuleSet.DefEq.refl _), .of_inf hB hC₂⟩

/-- The universes of a `Σ`-type and of its components. -/
theorem Inf.sigma_univ {Γ : Ctx} {A B T : Term} (h : Inf E S U k1 Γ (sigma A B) T) :
    ∃ ℓ₁ ℓ₂, UnivOf E S U k1 Γ (sigma A B) (.max ℓ₁ ℓ₂) ∧ UnivOf E S U k1 Γ A ℓ₁ ∧
      UnivOf E S U k1 (A :: Γ) B ℓ₂ := by
  cases h with
  | sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂ =>
    exact ⟨_, _, .of_inf (.sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂) (RuleSet.DefEq.refl _), .of_inf hA hC₁,
      .of_inf hB hC₂⟩

/-- An identity type is a proposition. -/
theorem Inf.ident_univ {Γ : Ctx} {A a b T : Term} (h : Inf E S U k1 Γ (ident A a b) T) :
    UnivOf E S U k1 Γ (ident A a b) .zero := by
  cases h with
  | idF hA hC hℓ ha hb => exact .of_inf (.idF hA hC hℓ ha hb) (RuleSet.DefEq.refl _)

/-! ### Observations of proofs -/

/-- `ObsProof E S U k1 Γ u X P k`: observing the term `u` at the type `X` along the path `P`, in the
context `Γ`, reaches a term whose type is joinable with a type formed at `Sort k`. The steps are
those of `ObsSort`. -/
inductive ObsProof (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) :
    Term → Term → List ObsStep → Level → Prop
  | nil {u X : Term} {k : Level} : UnivOf E S U k1 Γ X k → ObsProof E S U k1 Γ u X [] k
  | app {u X A B A' c : Term} {P : List ObsStep} {k : Level} :
      S.DefEq X (pi A B) → Chk E S U k1 Γ c A' → SubK E S U k1 Γ A' A →
      ObsProof E S U k1 Γ (app u c) (B.inst c) P k → ObsProof E S U k1 Γ u X (.app c :: P) k
  | fst {u X A B : Term} {P : List ObsStep} {k : Level} :
      S.DefEq X (sigma A B) → ObsProof E S U k1 Γ (fst u) A P k →
      ObsProof E S U k1 Γ u X (.fst :: P) k
  | snd {u X A B : Term} {P : List ObsStep} {k : Level} :
      S.DefEq X (sigma A B) → ObsProof E S U k1 Γ (snd u) (B.inst (fst u)) P k →
      ObsProof E S U k1 Γ u X (.snd :: P) k

namespace ObsProof

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

/-- Observations of joinable terms at joinable types along parallel paths reach universes that
are zero together. -/
theorem zeq (hJ : SortJoin E S U k1) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {u u' X X' : Term}
    {P P' : List ObsStep} {k k' : Level}
    (h : ObsProof E S U k1 Γ u X P k) (h' : ObsProof E S U k1 Γ u' X' P' k')
    (hu : S.DefEq u u') (hX : S.DefEq X X') (hP : List.Forall₂ (ObsStep.Par S) P P') :
    k.ZEq k' := by
  induction h generalizing u' X' P' k' with
  | nil hX₀ =>
    cases hP
    cases h' with
    | nil hX₀' => exact hX₀.zeq hS hL hJ hΓ hX₀' hX
  | app hX₀ _ _ _ ih =>
    cases hP with
    | cons hpar hP =>
      cases h' with
      | app hX₀' _ _ hrest' =>
        have hpi := (hX₀.symm.trans hS hL hX).trans hS hL hX₀'
        obtain ⟨-, hB⟩ := RuleSet.DefEq.pi_inj hpi
        exact ih hrest' (RuleSet.DefEq.app hu hpar) (RuleSet.DefEq.inst hB hpar 0) hP
      | fst => exact (hpar : False).elim
      | snd => exact (hpar : False).elim
  | fst hX₀ _ ih =>
    cases hP with
    | cons hpar hP =>
      cases h' with
      | fst hX₀' hrest' =>
        have hsig := (hX₀.symm.trans hS hL hX).trans hS hL hX₀'
        obtain ⟨hA, -⟩ := RuleSet.DefEq.sigma_inj hsig
        exact ih hrest' (RuleSet.DefEq.fst hu) hA hP
      | app => exact (hpar : False).elim
      | snd => exact (hpar : False).elim
  | snd hX₀ _ ih =>
    cases hP with
    | cons hpar hP =>
      cases h' with
      | snd hX₀' hrest' =>
        have hsig := (hX₀.symm.trans hS hL hX).trans hS hL hX₀'
        obtain ⟨-, hB⟩ := RuleSet.DefEq.sigma_inj hsig
        exact ih hrest' (RuleSet.DefEq.snd hu)
          (RuleSet.DefEq.inst hB (RuleSet.DefEq.fst hu) 0) hP
      | app => exact (hpar : False).elim
      | fst => exact (hpar : False).elim

/-- An observation passes to a joinable term at a joinable type along the same path. -/
theorem congr {Γ : Ctx} {u u' X X' : Term} {P : List ObsStep} {k : Level}
    (h : ObsProof E S U k1 Γ u X P k) (hu : S.DefEq u u') (hX : S.DefEq X X') :
    ObsProof E S U k1 Γ u' X' P k := by
  induction h generalizing u' X' with
  | nil hX₀ => exact .nil (hX₀.congr hS hL hX)
  | app hX₀ hc hcA _ ih =>
    exact .app (hX.symm.trans hS hL hX₀) hc hcA
      (ih (RuleSet.DefEq.app hu (RuleSet.DefEq.refl _)) (RuleSet.DefEq.refl _))
  | fst hX₀ _ ih =>
    exact .fst (hX.symm.trans hS hL hX₀) (ih (RuleSet.DefEq.fst hu) (RuleSet.DefEq.refl _))
  | snd hX₀ _ ih =>
    exact .snd (hX.symm.trans hS hL hX₀)
      (ih (RuleSet.DefEq.snd hu)
        (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.fst hu) 0))

end ObsProof

/-- The statement of the passage of an observation of proofs to a type below, by judgment shape,
for paths of length at most `n`. -/
def KJudgment.ObsProofSubMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (n : Nat) :
    KJudgment → Prop
  | .sub Γ X X' => KWfCtx E S U k1 Γ → ∀ {u : Term} {P : List ObsStep} {k' : Level},
      P.length ≤ n → ObsProof E S U k1 Γ u X' P k' →
      ∃ k, ObsProof E S U k1 Γ u X P k ∧ k.ZEq k'
  | _ => True

/-- An observation at a type passes to a type below it along the same path, reaching a universe
that is zero together with the original. Below a universe there are only universes, which are
not `Prop`. A `Π`-type is formed at a universe zero exactly where its codomain's is, and at the end
of a path at a `Π`-case of K₁ the codomains compare under the domain of the right side, the
first by conversion of its context; along a path the `Π`-case passes the argument as for
`ObsSort`. -/
theorem Bidir.obsProofSubMotive (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) (hJ : SortJoin E S U k1) :
    ∀ (n : Nat) {j : KJudgment}, Bidir E S U k1 j → j.ObsProofSubMotive E S U k1 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    intro j h
    induction h with
    | subConv hXX' =>
      intro _ u P k' _ hobs
      exact ⟨k', hobs.congr hS hL (RuleSet.DefEq.refl _) hXX'.symm, .refl _⟩
    | @subCum Γ X X' l₁ l₂ hX hX' _ hl₁ hl₂ =>
      intro hΓ u P k' _ hobs
      cases hobs with
      | nil hX₀ =>
        exact ⟨.succ l₁,
          .nil ((UnivOf.of_inf (.sort hl₁) (RuleSet.DefEq.refl _)).congr hS hL hX.symm),
          (Level.ZEq.succ l₁ l₂).trans (hX₀.sort hS hL hJ hΓ hX' hl₂).symm⟩
      | app hX₀ _ _ _ => exact (RuleSet.DefEq.sort_pi (hX'.symm.trans hS hL hX₀)).elim
      | fst hX₀ _ => exact (RuleSet.DefEq.sort_sigma (hX'.symm.trans hS hL hX₀)).elim
      | snd hX₀ _ => exact (RuleSet.DefEq.sort_sigma (hX'.symm.trans hS hL hX₀)).elim
    | @subPi Γ X X' A₁ B₁ A₂ B₂ ℓ ℓ' hk hX hX' hP₁ hP₂ hdom hs₂ _ _ ih₃ =>
      subst hk
      intro hΓ u P k' hlen hobs
      obtain ⟨hA₂K, -, -⟩ := Inf.pi_inv hP₂
      have hΓ₂ : KWfCtx E S U true (A₂ :: Γ) := hΓ.cons hA₂K
      cases hobs with
      | nil hX₀ =>
        cases hP₁ with
        | piF hA₁ hC₁ hℓ₁ hB₁ hC₂ hℓ₂ =>
          cases hP₂ with
          | piF hA₂ hC₁' hℓ₁' hB₂ hC₂' hℓ₂' =>
            obtain ⟨C', hB₁', hC'⟩ := Inf.ctxConv₀ hS hL hB₁ hdom
            have hU₁ := UnivOf.of_inf (E := E) (S := S) (U := U) hB₁' (hC'.trans hS hL hC₂)
            obtain ⟨k₀, hobs₀, hk₀⟩ :=
              ih₃ hΓ₂ (u := bvar 0) (P := []) (Nat.zero_le _) (.nil (.of_inf hB₂ hC₂'))
            have hU₀ : UnivOf E S U true (A₂ :: Γ) B₁ k₀ := by
              cases hobs₀ with
              | nil h => exact h
            have hcod := (hU₁.zeq hS hL hJ hΓ₂ hU₀ (RuleSet.DefEq.refl _)).trans hk₀
            refine ⟨_, .nil ((UnivOf.of_inf (.piF hA₁ hC₁ hℓ₁ hB₁ hC₂ hℓ₂)
              (RuleSet.DefEq.refl _)).congr hS hL hX.symm), ?_⟩
            exact (Level.ZEq.imax hcod).trans ((UnivOf.of_inf (.piF hA₂ hC₁' hℓ₁' hB₂ hC₂' hℓ₂')
              (RuleSet.DefEq.refl _)).zeq hS hL hJ hΓ hX₀ hX'.symm)
      | fst hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX'.symm.trans hS hL hX₀)).elim
      | snd hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX'.symm.trans hS hL hX₀)).elim
      | @app _ _ A B A' c P' _ hX₀ hc hcA hrest =>
        obtain ⟨hAA₂, hBB₂⟩ := RuleSet.DefEq.pi_inj (hX₀.symm.trans hS hL hX')
        have hcA₂ := SubK.defEq_right hS hL hcA hAA₂
        have ht := Chk.inf_ann (hA₂K.chkSub (Chk.inf_ann hc) hcA₂)
        have hct : S.DefEq c (ann (ann c A') A₂) := RuleSet.DefEq.of_erase_eq rfl
        have hrest' := hrest.congr hS hL (RuleSet.DefEq.app (RuleSet.DefEq.refl _) hct)
          (RuleSet.DefEq.inst hBB₂ hct 0)
        have hlen' : P'.length < n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨k, hobs₁, hk⟩ :=
          ihn P'.length hlen' (SubK.subst₀ hE hs₂ ht) hΓ (Nat.le_refl _) hrest'
        exact ⟨k, .app hX hc (SubK.defEq_right hS hL hcA₂ hdom.symm)
          (hobs₁.congr hS hL (RuleSet.DefEq.app (RuleSet.DefEq.refl _) hct.symm)
            (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) hct.symm 0)), hk⟩
    | subClassEnt _ hX hX' hC =>
      intro hΓ u P k' _ hobs
      cases hobs with
      | nil hU =>
        exact ⟨_, .nil ((UnivOf.const_set hC.type?_class).congr hS hL hX.symm),
          UnivOf.zeq hS hL hJ hΓ (UnivOf.const_set hC.type?_entity) hU hX'.symm⟩
      | app hX₀ _ _ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_entity rfl nofun nofun)
      | fst hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_entity rfl nofun nofun)
      | snd hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_entity rfl nofun nofun)
    | subClassSub _ hX hX' hC =>
      intro hΓ u P k' _ hobs
      cases hobs with
      | nil hU =>
        exact ⟨_, .nil ((UnivOf.const_set hC.type?_left).congr hS hL hX.symm),
          UnivOf.zeq hS hL hJ hΓ (UnivOf.const_set hC.type?_right) hU hX'.symm⟩
      | app hX₀ _ _ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_right rfl nofun nofun)
      | fst hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_right rfl nofun nofun)
      | snd hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.const_ne_former hC.arity_right rfl nofun nofun)
    | subJoinI _ hX' hj hl hT₁ hT₂ hT _ _ _ ih =>
      intro hΓ u P k' _ hobs
      cases hobs with
      | nil hU =>
        have hTc := Term.of_eq_or (P := fun X ↦ Chk E S U k1 _ X (Term.sort (.succ _))) hT hT₁ hT₂
        obtain ⟨D, m, hD, hDm, hmℓ, -⟩ := Chk.inf_sort_le hS hL hTc (RuleSet.DefEq.refl _) hl
        have hk' := hU.zeq hS hL hJ hΓ
          (.of_inf (Inf.mkJoin_sort hj hl hT₁ hT₂) (RuleSet.DefEq.refl _)) hX'
        obtain ⟨k, hobsX, hk⟩ := ih hΓ (u := u) (P := []) (Nat.zero_le _) (.nil (.of_inf hD hDm))
        exact ⟨k, hobsX, hk.trans ((Level.ZEq.of_cumLe hmℓ).trans hk'.symm)⟩
      | app hX₀ _ _ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
      | fst hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
      | snd hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
    | subJoinL _ hX hj hl hT₁ hT₂ hX' hc _ _ _ _ ih₁ _ =>
      intro hΓ u P k' _ hobs
      cases hobs with
      | nil hU =>
        obtain ⟨k₁, hobs₁, hk₁⟩ := ih₁ hΓ (u := u) (Nat.zero_le _) (.nil hU)
        cases hobs₁ with
        | nil hU₁ =>
          obtain ⟨D, m, hD, hDm, hmℓ, -⟩ := Chk.inf_sort_le hS hL hT₁ (RuleSet.DefEq.refl _) hl
          have hz := hU₁.zeq hS hL hJ hΓ (.of_inf hD hDm) (RuleSet.DefEq.refl _)
          exact ⟨_, .nil ((UnivOf.of_inf (Inf.mkJoin_sort hj hl hT₁ hT₂)
            (RuleSet.DefEq.refl _)).congr hS hL hX.symm),
            (Level.ZEq.of_cumLe hmℓ).symm.trans (hz.symm.trans hk₁)⟩
      | app hX₀ _ _ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.mkApp_const_ne_former hc.arity rfl nofun nofun)
      | fst hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.mkApp_const_ne_former hc.arity rfl nofun nofun)
      | snd hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.mkApp_const_ne_former hc.arity rfl nofun nofun)
    | subSing _ hX hs hl hT hb hX' hc _ _ _ ih =>
      intro hΓ u P k' _ hobs
      cases hobs with
      | nil hU =>
        obtain ⟨k₁, hobs₁, hk₁⟩ := ih hΓ (u := u) (Nat.zero_le _) (.nil hU)
        cases hobs₁ with
        | nil hU₁ =>
          obtain ⟨D, m, hD, hDm, hmℓ, -⟩ := Chk.inf_sort_le hS hL hT (RuleSet.DefEq.refl _) hl
          have hz := hU₁.zeq hS hL hJ hΓ (.of_inf hD hDm) (RuleSet.DefEq.refl _)
          exact ⟨_, .nil ((UnivOf.of_inf (Inf.mkSing_sort hS hL hs hl hT hb)
            (RuleSet.DefEq.refl _)).congr hS hL hX.symm),
            (Level.ZEq.of_cumLe hmℓ).symm.trans (hz.symm.trans hk₁)⟩
      | app hX₀ _ _ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.mkApp_const_ne_former hc.arity rfl nofun nofun)
      | fst hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.mkApp_const_ne_former hc.arity rfl nofun nofun)
      | snd hX₀ _ =>
        exact absurd (hX'.symm.trans hS hL hX₀)
          (RuleSet.DefEq.mkApp_const_ne_former hc.arity rfl nofun nofun)
    | _ => trivial

namespace ObsProof

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

/-- An observation at a type passes to a type below it, reaching a universe that is zero
together with the original. -/
theorem sub (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hJ : SortJoin E S U k1) {Γ : Ctx}
    (hΓ : KWfCtx E S U k1 Γ) {u X X' : Term} {P : List ObsStep} {k' : Level}
    (hsub : SubK E S U k1 Γ X X') (h : ObsProof E S U k1 Γ u X' P k') :
    ∃ k, ObsProof E S U k1 Γ u X P k ∧ k.ZEq k' :=
  Bidir.obsProofSubMotive hE hK hS hL hJ _ hsub hΓ (Nat.le_refl _) h

/-- An observation of a type ends at once, at a universe that is not `Prop`. -/
theorem sort_zeq (hJ : SortJoin E S U k1) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {u X : Term}
    {P : List ObsStep} {k ℓ : Level} (h : ObsProof E S U k1 Γ u X P k)
    (hX : S.DefEq X (Term.sort ℓ)) (hℓ : ℓ.WF U) : k.ZEq (.succ ℓ) := by
  cases h with
  | nil hX₀ => exact hX₀.sort hS hL hJ hΓ hX hℓ
  | app hX₀ _ _ _ => exact (RuleSet.DefEq.sort_pi (hX.symm.trans hS hL hX₀)).elim
  | fst hX₀ _ => exact (RuleSet.DefEq.sort_sigma (hX.symm.trans hS hL hX₀)).elim
  | snd hX₀ _ => exact (RuleSet.DefEq.sort_sigma (hX.symm.trans hS hL hX₀)).elim

/-- An observation of a term of an identity type ends at once, at `Prop`. -/
theorem ident_zeq (hJ : SortJoin E S U k1) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ)
    {u X A a b : Term} {P : List ObsStep} {k : Level} (h : ObsProof E S U k1 Γ u X P k)
    (hX : S.DefEq X (Term.ident A a b)) (hid : UnivOf E S U k1 Γ (Term.ident A a b) .zero) :
    k.ZEq .zero := by
  cases h with
  | nil hX₀ => exact hX₀.zeq hS hL hJ hΓ hid hX
  | app hX₀ _ _ _ => exact (RuleSet.DefEq.ident_pi (hX.symm.trans hS hL hX₀)).elim
  | fst hX₀ _ => exact (RuleSet.DefEq.ident_sigma (hX.symm.trans hS hL hX₀)).elim
  | snd hX₀ _ => exact (RuleSet.DefEq.ident_sigma (hX.symm.trans hS hL hX₀)).elim

end ObsProof

/-- An observation at a singleton ends at once, at a universe zero together with that of the
type it is formed over. -/
theorem ObsProof.sing_base (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    (hJ : SortJoin E S U k1) {Θ Γ₀ : Ctx} (hΓ₀ : KWfCtx E S U k1 Γ₀) {es : List Term}
    (hes : KArgsInf E S U k1 Γ₀ Θ es) {u C X b : Term} {s : Name} {l : Level}
    {P : List ObsStep} {k : Level} (hC : S.DefEq C (mkSing s l X b)) (hs : E.KGSing S s)
    (hl : l.WF U) (hX : Chk E S U k1 (Θ ++ Γ₀) X (sort (.succ l)))
    (hb : Chk E S U k1 (Θ ++ Γ₀) b X)
    (hobs : ObsProof E S U k1 Γ₀ u (instRevAt C es 0) P k) :
    P = [] ∧ ∃ m, ObsProof E S U k1 Γ₀ u (instRevAt X es 0) [] m ∧ m.ZEq k := by
  have hC' := RuleSet.DefEq.instRevAt hC es 0
  cases hobs with
  | nil hU =>
    refine ⟨rfl, ?_⟩
    obtain ⟨D, m, hD, hDm, hmℓ, -⟩ := Chk.inf_sort_le hS hL hX (RuleSet.DefEq.refl _) hl
    have hSU := (UnivOf.of_inf (Inf.mkSing_sort hS hL hs hl hX hb)
      (RuleSet.DefEq.refl _)).instRev₀ hE hes
    have hk := hU.zeq hS hL hJ hΓ₀ hSU hC'
    exact ⟨m, .nil ((UnivOf.of_inf hD hDm).instRev₀ hE hes),
      (Level.ZEq.of_cumLe hmℓ).trans hk.symm⟩
  | app hX₀ _ _ _ =>
    rw [instRevAt_mkSing] at hC'
    exact absurd (hC'.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | fst hX₀ _ =>
    rw [instRevAt_mkSing] at hC'
    exact absurd (hC'.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | snd hX₀ _ =>
    rw [instRevAt_mkSing] at hC'
    exact absurd (hC'.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)

/-- An observation at a join ends at once, at a universe zero together with those of its
types. -/
theorem ObsProof.join_base (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    (hJ : SortJoin E S U k1) {Θ Γ₀ : Ctx} (hΓ₀ : KWfCtx E S U k1 Γ₀) {es : List Term}
    (hes : KArgsInf E S U k1 Γ₀ Θ es) {u C T T₁ T₂ : Term} {j : Name} {l : Level}
    {P : List ObsStep} {k : Level} (hC : S.DefEq C (mkJoin j l T₁ T₂)) (hj : E.KGJoin S j)
    (hl : l.WF U) (hT₁ : Chk E S U k1 (Θ ++ Γ₀) T₁ (sort (.succ l)))
    (hT₂ : Chk E S U k1 (Θ ++ Γ₀) T₂ (sort (.succ l))) (hT : T = T₁ ∨ T = T₂)
    (hobs : ObsProof E S U k1 Γ₀ u (instRevAt C es 0) P k) :
    P = [] ∧ ∃ m, ObsProof E S U k1 Γ₀ u (instRevAt T es 0) [] m ∧ m.ZEq k := by
  have hC' := RuleSet.DefEq.instRevAt hC es 0
  cases hobs with
  | nil hU =>
    refine ⟨rfl, ?_⟩
    have hTc := Term.of_eq_or (P := fun X ↦ Chk E S U k1 _ X (sort (.succ _))) hT hT₁ hT₂
    obtain ⟨D, m, hD, hDm, hmℓ, -⟩ := Chk.inf_sort_le hS hL hTc (RuleSet.DefEq.refl _) hl
    have hJU := (UnivOf.of_inf (Inf.mkJoin_sort hj hl hT₁ hT₂)
      (RuleSet.DefEq.refl _)).instRev₀ hE hes
    have hk := hU.zeq hS hL hJ hΓ₀ hJU hC'
    exact ⟨m, .nil ((UnivOf.of_inf hD hDm).instRev₀ hE hes),
      (Level.ZEq.of_cumLe hmℓ).trans hk.symm⟩
  | app hX₀ _ _ _ =>
    rw [instRevAt_mkJoin] at hC'
    exact absurd (hC'.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | fst hX₀ _ =>
    rw [instRevAt_mkJoin] at hC'
    exact absurd (hC'.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | snd hX₀ _ =>
    rw [instRevAt_mkJoin] at hC'
    exact absurd (hC'.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)

/-- The layers of `Sing-I` and of `Join-I` in checking at the top of a checking derivation strip
off, as an observation at a singleton or a join ends at once, at a universe of the type below:
the derivation that remains is by another rule, so that the term infers a type below the type it
checks against, or that type is neither a singleton nor a join. -/
theorem ObsProof.strip (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    (hJ : SortJoin E S U k1) {Θ Γ₀ : Ctx} (hΓ₀ : KWfCtx E S U k1 Γ₀) {es : List Term}
    (hes : KArgsInf E S U k1 Γ₀ Θ es) {t W : Term} {P : List ObsStep} {k : Level}
    (hW : Chk E S U k1 (Θ ++ Γ₀) t W)
    (hobs : ObsProof E S U k1 Γ₀ (instRevAt t es 0) (instRevAt W es 0) P k) :
    ∃ W' k', Chk E S U k1 (Θ ++ Γ₀) t W' ∧
      ObsProof E S U k1 Γ₀ (instRevAt t es 0) (instRevAt W' es 0) P k' ∧ k'.ZEq k ∧
      ((∃ A, Inf E S U k1 (Θ ++ Γ₀) t A ∧ SubK E S U k1 (Θ ++ Γ₀) A W') ∨
        ((∀ {s : Name} {l : Level} {X b : Term}, E.KGSing S s →
            ¬ S.DefEq W' (mkSing s l X b)) ∧
          (∀ {j : Name} {l : Level} {X Y : Term}, E.KGJoin S j →
            ¬ S.DefEq W' (mkJoin j l X Y)))) := by
  unfold Chk at hW
  generalize he : KJudgment.chk (Θ ++ Γ₀) t W = J at hW
  induction hW generalizing W P k with
  | chkSub hBD hDℓ hℓ₀ hinf hsub _ _ _ =>
    cases he
    exact ⟨_, k, .chkSub hBD hDℓ hℓ₀ hinf hsub, hobs, .refl _, Or.inl ⟨_, hinf, hsub⟩⟩
  | chkLam hCD hDℓ hℓ₀ hCpi hpi hA hC' hℓ' hAA' hb _ _ _ _ =>
    cases he
    refine ⟨_, k, .chkLam hCD hDℓ hℓ₀ hCpi hpi hA hC' hℓ' hAA' hb, hobs, .refl _,
      Or.inr ⟨fun hs h ↦ ?_, fun hj h ↦ ?_⟩⟩
    · exact RuleSet.DefEq.mkSing_ne_former (T := Term.pi _ _) hs.arity rfl nofun nofun
        (h.symm.trans hS hL hCpi)
    · exact RuleSet.DefEq.mkJoin_ne_former (T := Term.pi _ _) hj.arity rfl nofun nofun
        (h.symm.trans hS hL hCpi)
  | chkPair hCD hDℓ hℓ₀ hCs hsig ha hb _ _ _ _ =>
    cases he
    refine ⟨_, k, .chkPair hCD hDℓ hℓ₀ hCs hsig ha hb, hobs, .refl _,
      Or.inr ⟨fun hs h ↦ ?_, fun hj h ↦ ?_⟩⟩
    · exact RuleSet.DefEq.mkSing_ne_former (T := Term.sigma _ _) hs.arity rfl nofun nofun
        (h.symm.trans hS hL hCs)
    · exact RuleSet.DefEq.mkJoin_ne_former (T := Term.sigma _ _) hj.arity rfl nofun nofun
        (h.symm.trans hS hL hCs)
  | chkRefl hCD hDℓ hℓ₀ hCid hid ha hxa hay _ _ _ =>
    cases he
    refine ⟨_, k, .chkRefl hCD hDℓ hℓ₀ hCid hid ha hxa hay, hobs, .refl _,
      Or.inr ⟨fun hs h ↦ ?_, fun hj h ↦ ?_⟩⟩
    · exact RuleSet.DefEq.mkSing_ne_former (T := Term.ident _ _ _) hs.arity rfl nofun nofun
        (h.symm.trans hS hL hCid)
    · exact RuleSet.DefEq.mkJoin_ne_former (T := Term.ident _ _ _) hj.arity rfl nofun nofun
        (h.symm.trans hS hL hCid)
  | chkSing _ _ _ _ hC hs hl hX ha _ _ iha =>
    cases he
    obtain ⟨rfl, m, hobsX, hm⟩ := ObsProof.sing_base hE hS hL hJ hΓ₀ hes hC hs hl hX ha hobs
    obtain ⟨W', k', hW', hobs', hk', hcase⟩ := iha hobsX rfl
    exact ⟨W', k', hW', hobs', hk'.trans hm, hcase⟩
  | chkJoin _ _ _ _ hC hj hl hT₁ hT₂ hT _ _ _ _ iha =>
    cases he
    obtain ⟨rfl, m, hobsX, hm⟩ :=
      ObsProof.join_base hE hS hL hJ hΓ₀ hes hC hj hl hT₁ hT₂ hT hobs
    obtain ⟨W', k', hW', hobs', hk', hcase⟩ := iha hobsX rfl
    exact ⟨W', k', hW', hobs', hk'.trans hm, hcase⟩
  | _ => cases he

/-- A checked core that is neither an abstraction, a pair, nor a reflexivity proof infers a type,
at which the observation passes. -/
theorem ObsProof.core_inf (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat)
    (hJ : SortJoin E S U k1) {Θ Γ₀ : Ctx} (hΓ₀ : KWfCtx E S U k1 Γ₀) {es : List Term}
    (hes : KArgsInf E S U k1 Γ₀ Θ es) {c W : Term} {P : List ObsStep} {k : Level}
    (hW : Chk E S U k1 (Θ ++ Γ₀) c W)
    (hobs : ObsProof E S U k1 Γ₀ (instRevAt c es 0) (instRevAt W es 0) P k)
    (hl : ∀ A b, c ≠ lam A b) (hp : ∀ a b, c ≠ pair a b) (hr : ∀ a, c ≠ Term.refl a) :
    ∃ A₀ k₀, Inf E S U k1 (Θ ++ Γ₀) c A₀ ∧
      ObsProof E S U k1 Γ₀ (instRevAt c es 0) (instRevAt A₀ es 0) P k₀ ∧ k₀.ZEq k := by
  obtain ⟨W', k', hW', hobs', hk', hcase⟩ := ObsProof.strip hE hS hL hJ hΓ₀ hes hW hobs
  have hinfCase : ∀ {A : Term}, Inf E S U k1 (Θ ++ Γ₀) c A → SubK E S U k1 (Θ ++ Γ₀) A W' →
      ∃ A₀ k₀, Inf E S U k1 (Θ ++ Γ₀) c A₀ ∧
        ObsProof E S U k1 Γ₀ (instRevAt c es 0) (instRevAt A₀ es 0) P k₀ ∧ k₀.ZEq k := by
    intro A hinf hsub
    obtain ⟨k₀, hobs₀, hk₀⟩ := ObsProof.sub hS hL hE hK hJ hΓ₀ (SubK.instRev₀ hE hes hsub) hobs'
    exact ⟨_, k₀, hinf, hobs₀, hk₀.trans hk'⟩
  rcases hcase with ⟨A, hinf, hsub⟩ | ⟨hNs, hNj⟩
  · exact hinfCase hinf hsub
  · cases hW' with
    | chkSub _ _ _ hinf hsub => exact hinfCase hinf hsub
    | chkLam => exact (hl _ _ rfl).elim
    | chkPair => exact (hp _ _ rfl).elim
    | chkRefl => exact (hr _ rfl).elim
    | chkSing _ _ _ _ hC hs _ _ _ => exact (hNs hs hC).elim
    | chkJoin _ _ _ _ hC hj _ _ _ _ _ => exact (hNj hj hC).elim

/-- The annotations at the top of a checked term peel off: its core checks against a type at
which the observation passes, reaching a universe that is zero together with the original. -/
theorem ObsProof.peel (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat)
    (hJ : SortJoin E S U k1) {Θ Γ₀ : Ctx} (hΓ₀ : KWfCtx E S U k1 Γ₀) {es : List Term}
    (hes : KArgsInf E S U k1 Γ₀ Θ es) :
    ∀ {t T : Term} {P : List ObsStep} {k : Level}, Chk E S U k1 (Θ ++ Γ₀) t T →
    ObsProof E S U k1 Γ₀ (instRevAt t es 0) (instRevAt T es 0) P k →
    ∃ W k₀, Chk E S U k1 (Θ ++ Γ₀) t.stripAnn W ∧
      ObsProof E S U k1 Γ₀ (instRevAt t.stripAnn es 0) (instRevAt W es 0) P k₀ ∧ k₀.ZEq k
  | Term.ann u V, T, P, k, h, hobs => by
    obtain ⟨A, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes h hobs nofun nofun nofun
    obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv hinf
    have hobs₂ := hobs₁.congr hS hL (u' := instRevAt u es 0)
      (by rw [instRevAt_ann]; exact RuleSet.DefEq.of_red (.annE _ _)) (RuleSet.DefEq.refl _)
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes hchk hobs₂
    exact ⟨W, k₀, hW, hobsW, hk₀.trans hk₁⟩
  | Term.bvar _, _, _, _, h, hobs | Term.sort _, _, _, _, h, hobs
  | Term.const _ _, _, _, _, h, hobs | Term.pi _ _, _, _, _, h, hobs
  | Term.lam _ _, _, _, _, h, hobs | Term.app _ _, _, _, _, h, hobs
  | Term.sigma _ _, _, _, _, h, hobs | Term.pair _ _, _, _, _, h, hobs
  | Term.fst _, _, _, _, h, hobs | Term.snd _, _, _, _, h, hobs
  | Term.ident _ _ _, _, _, _, h, hobs | Term.refl _, _, _, _, h, hobs
  | Term.jelim _ _ _ _ _, _, _, _, h, hobs | Term.recEmpty _, _, _, _, h, hobs
  | Term.recCons _ _ _, _, _, _, h, hobs | Term.rvalEmpty, _, _, _, h, hobs
  | Term.rvalCons _ _ _, _, _, _, h, hobs | Term.proj _ _, _, _, _, h, hobs =>
    ⟨_, _, h, hobs, .refl _⟩

theorem Term.stripAnn_refl_of_lequiv : ∀ {t X : Term}, LEquiv t.erase (Term.refl X) →
    ∃ a, t.stripAnn = Term.refl a ∧ LEquiv a.erase X
  | .ann a _, _, h => stripAnn_refl_of_lequiv (t := a) h
  | .refl _, _, h => by cases h with | reflC h => exact ⟨_, rfl, h⟩
  | .bvar _, _, h | .sort _, _, h | .const _ _, _, h | .pi _ _, _, h | .lam _ _, _, h
  | .app _ _, _, h | .sigma _ _, _, h | .pair _ _, _, h | .fst _, _, h | .snd _, _, h
  | .ident _ _ _, _, h | .jelim _ _ _ _ _, _, h | .recEmpty _, _, h | .recCons _ _ _, _, h
  | .rvalEmpty, _, h | .rvalCons _ _ _, _, h | .proj _ _, _, h => by cases h

/-- Observations of terms of one erasure, up to level equivalence, at joinable types, under
joinable substitutions, along parallel paths, reach universes that are zero together. -/
theorem ObsProof.zeq_of_erase (hS : S.Stable) (hL : S.LevelCompat) (hJ : SortJoin E S U k1)
    {Γ₀ : Ctx} (hΓ₀ : KWfCtx E S U k1 Γ₀) {t t' T T' : Term} {es es' : List Term}
    {P P' : List ObsStep} {k k' : Level}
    (hobs : ObsProof E S U k1 Γ₀ (instRevAt t es 0) (instRevAt T es 0) P k)
    (hobs' : ObsProof E S U k1 Γ₀ (instRevAt t' es' 0) (instRevAt T' es' 0) P' k')
    (ht : LEquiv t'.erase t.erase) (hT : S.DefEq T T') (hees : List.Forall₂ S.DefEq es es')
    (hpar : List.Forall₂ (ObsStep.Par S) P P') : k.ZEq k' :=
  ObsProof.zeq hS hL hJ hΓ₀ hobs hobs'
    (RuleSet.DefEq.instRevAt_congr (RuleSet.DefEq.of_lequiv_erase hS hL ht).symm hees 0)
    (RuleSet.DefEq.instRevAt_congr hT hees 0) hpar

/-! ### Proof agreement -/

/-- Proof agreement for a term `t` at `T` in `Γ`: under simultaneous substitutions of joinable
arguments, an observation of `t` at `T` and an observation of a term of the same erasure checked
against any type, along parallel paths, reach terms whose types are formed at universes that are
zero together. -/
def ProofsAgree (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (t T : Term) : Prop :=
  KWfCtx E S U k1 Γ → ∀ {Θ Γ₀ : Ctx} {es es' : List Term} {t' T' : Term}
    {P P' : List ObsStep} {k k' : Level}, Γ = Θ ++ Γ₀ →
    KArgsInf E S U k1 Γ₀ Θ es → KArgsInf E S U k1 Γ₀ Θ es' →
    List.Forall₂ S.DefEq es es' → LEquiv t'.erase t.erase → Chk E S U k1 Γ t' T' →
    ObsProof E S U k1 Γ₀ (instRevAt t es 0) (instRevAt T es 0) P k →
    ObsProof E S U k1 Γ₀ (instRevAt t' es' 0) (instRevAt T' es' 0) P' k' →
    List.Forall₂ (ObsStep.Par S) P P' → k.ZEq k'

/-- The case of an abstraction. An observation of `λ x:D. b` that ends at once compares the
universes of the two `Π`-types, which are zero exactly where those of the codomains are, and
these agree by the body without the substitution. An observation that starts with an application
continues as an observation of `b` with the argument, annotated by the domain, for `x`. -/
theorem ProofsAgree.lam (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    (hJ : SortJoin E S U k1) {Θ Γ₀ : Ctx} {es es' : List Term}
    {D D₀ D' D₀' b b' E₀ E₀' X X' : Term} {P P' : List ObsStep} {k k' ℓ₁ ℓ₂ ℓ₁' ℓ₂' : Level}
    (ihb : ProofsAgree E S U k1 (D :: (Θ ++ Γ₀)) b E₀)
    (hΓ : KWfCtx E S U k1 (Θ ++ Γ₀)) (hD : KType E S U k1 (Θ ++ Γ₀) D)
    (hes : KArgsInf E S U k1 Γ₀ Θ es) (hes' : KArgsInf E S U k1 Γ₀ Θ es')
    (hees : List.Forall₂ S.DefEq es es')
    (hDD₀ : S.DefEq D D₀) (hX : S.DefEq X (instRevAt (pi D₀ E₀) es 0))
    (hpiU : UnivOf E S U k1 (Θ ++ Γ₀) (pi D₀ E₀) (.imax ℓ₁ ℓ₂))
    (hE₀U : UnivOf E S U k1 (D₀ :: (Θ ++ Γ₀)) E₀ ℓ₂)
    (hobs : ObsProof E S U k1 Γ₀ (instRevAt (lam D b) es 0) X P k)
    (hDe : LEquiv D'.erase D.erase) (hbe : LEquiv b'.erase b.erase)
    (hb' : Chk E S U k1 (D' :: (Θ ++ Γ₀)) b' E₀') (hD'D₀' : S.DefEq D' D₀')
    (hX' : S.DefEq X' (instRevAt (pi D₀' E₀') es' 0))
    (hpiU' : UnivOf E S U k1 (Θ ++ Γ₀) (pi D₀' E₀') (.imax ℓ₁' ℓ₂'))
    (hE₀U' : UnivOf E S U k1 (D₀' :: (Θ ++ Γ₀)) E₀' ℓ₂')
    (hobs' : ObsProof E S U k1 Γ₀ (instRevAt (lam D' b') es' 0) X' P' k')
    (hpar : List.Forall₂ (ObsStep.Par S) P P') : k.ZEq k' := by
  have hΓ₀ : KWfCtx E S U k1 Γ₀ := hΓ.of_append
  have hDD' : S.DefEq D' D := RuleSet.DefEq.of_lequiv_erase hS hL hDe
  have hU₀ := hpiU.instRev₀ hE hes
  have hU₀' := hpiU'.instRev₀ hE hes'
  rw [instRevAt_pi] at hX hX' hU₀ hU₀'
  cases hobs with
  | nil hU =>
    cases hpar
    cases hobs' with
    | nil hU' =>
      have hz := ihb (.cons hΓ hD) (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil hbe
        (Chk.ctxConv₀ hS hL hb' hDD') (.nil (hE₀U.ctxConv₀ hS hL hDD₀.symm))
        (.nil (hE₀U'.ctxConv₀ hS hL (hD'D₀'.symm.trans hS hL hDD'))) .nil
      exact (hU.zeq hS hL hJ hΓ₀ hU₀ hX).trans
        ((Level.ZEq.imax hz).trans (hU'.zeq hS hL hJ hΓ₀ hU₀' hX').symm)
  | fst hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX.symm.trans hS hL hX₀)).elim
  | snd hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX.symm.trans hS hL hX₀)).elim
  | @app _ _ A₁ B₁ A₀ c P₁ _ hX₀ hc hcA hrest =>
    cases hpar with
    | @cons _ _ _ Q hpc hpar₁ =>
      cases hobs' with
      | fst _ _ => exact (hpc : False).elim
      | snd _ _ => exact (hpc : False).elim
      | @app _ _ A₁' B₁' A₀' c' P₁' _ hX₀' hc' hcA' hrest' =>
        obtain ⟨hA₁, hB₁⟩ := RuleSet.DefEq.pi_inj (hX.symm.trans hS hL hX₀)
        obtain ⟨hA₁', hB₁'⟩ := RuleSet.DefEq.pi_inj (hX'.symm.trans hS hL hX₀')
        -- the arguments, annotated by the types they check against and then by the domain
        have hcD : Chk E S U k1 Γ₀ (ann c A₀) (instRevAt D es 0) :=
          (KType.instRev₀ hE hes hD).chkSub (Chk.inf_ann hc) (SubK.defEq_right hS hL hcA
            (hA₁.symm.trans hS hL (RuleSet.DefEq.instRevAt hDD₀ es 0).symm))
        have hc'D : Chk E S U k1 Γ₀ (ann c' A₀') (instRevAt D es' 0) :=
          (KType.instRev₀ hE hes' hD).chkSub (Chk.inf_ann hc') (SubK.defEq_right hS hL hcA'
            (hA₁'.symm.trans hS hL ((RuleSet.DefEq.instRevAt hD'D₀' es' 0).symm.trans hS hL
              (RuleSet.DefEq.instRevAt hDD' es' 0))))
        have hesx := hes.snoc (Chk.inf_ann hcD)
        have hes'x := hes'.snoc (Chk.inf_ann hc'D)
        have hce : S.DefEq c (ann (ann c A₀) (instRevAt D es 0)) := RuleSet.DefEq.of_erase_eq rfl
        have hce' : S.DefEq c' (ann (ann c' A₀') (instRevAt D es' 0)) :=
          RuleSet.DefEq.of_erase_eq rfl
        have hee : S.DefEq (ann (ann c A₀) (instRevAt D es 0))
            (ann (ann c' A₀') (instRevAt D es' 0)) :=
          (hce.symm.trans hS hL hpc).trans hS hL hce'
        have heesx : List.Forall₂ S.DefEq (es ++ [ann (ann c A₀) (instRevAt D es 0)])
            (es' ++ [ann (ann c' A₀') (instRevAt D es' 0)]) :=
          List.rel_append hees (.cons hee .nil)
        have hobsb : ObsProof E S U k1 Γ₀
            (instRevAt b (es ++ [ann (ann c A₀) (instRevAt D es 0)]) 0)
            (instRevAt E₀ (es ++ [ann (ann c A₀) (instRevAt D es 0)]) 0) P₁ k := by
          refine hrest.congr hS hL ?_ ?_
          · rw [instRevAt_lam, instRevAt_append_singleton]
            exact (RuleSet.DefEq.of_red (.beta _ _ _)).trans hS hL
              (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) hce 0)
          · rw [instRevAt_append_singleton]
            exact RuleSet.DefEq.inst hB₁.symm hce 0
        have hobsb' : ObsProof E S U k1 Γ₀
            (instRevAt b' (es' ++ [ann (ann c' A₀') (instRevAt D es' 0)]) 0)
            (instRevAt E₀' (es' ++ [ann (ann c' A₀') (instRevAt D es' 0)]) 0) Q k' := by
          refine hrest'.congr hS hL ?_ ?_
          · rw [instRevAt_lam, instRevAt_append_singleton]
            exact (RuleSet.DefEq.of_red (.beta _ _ _)).trans hS hL
              (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) hce' 0)
          · rw [instRevAt_append_singleton]
            exact RuleSet.DefEq.inst hB₁'.symm hce' 0
        exact ihb (.cons hΓ hD) rfl hesx hes'x heesx hbe (Chk.ctxConv₀ hS hL hb' hDD') hobsb
          hobsb' hpar₁

/-- The case of an abstraction, with the other term's annotations peeled and its abstraction
inferred or checked. -/
theorem ProofsAgree.lam_core (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) (hJ : SortJoin E S U k1) {Θ Γ₀ : Ctx} {es es' : List Term}
    {D D₀ b E₀ X t' T' : Term} {P P' : List ObsStep} {k k' ℓ₁ ℓ₂ : Level}
    (ihb : ProofsAgree E S U k1 (D :: (Θ ++ Γ₀)) b E₀)
    (hΓ : KWfCtx E S U k1 (Θ ++ Γ₀)) (hD : KType E S U k1 (Θ ++ Γ₀) D)
    (hes : KArgsInf E S U k1 Γ₀ Θ es) (hes' : KArgsInf E S U k1 Γ₀ Θ es')
    (hees : List.Forall₂ S.DefEq es es')
    (hDD₀ : S.DefEq D D₀) (hX : S.DefEq X (instRevAt (pi D₀ E₀) es 0))
    (hpiU : UnivOf E S U k1 (Θ ++ Γ₀) (pi D₀ E₀) (.imax ℓ₁ ℓ₂))
    (hE₀U : UnivOf E S U k1 (D₀ :: (Θ ++ Γ₀)) E₀ ℓ₂)
    (hobs : ObsProof E S U k1 Γ₀ (instRevAt (Term.lam D b) es 0) X P k)
    (ht' : LEquiv t'.erase (Term.lam D b).erase) (hchk' : Chk E S U k1 (Θ ++ Γ₀) t' T')
    (hobs' : ObsProof E S U k1 Γ₀ (instRevAt t' es' 0) (instRevAt T' es' 0) P' k')
    (hpar : List.Forall₂ (ObsStep.Par S) P P') : k.ZEq k' := by
  have hΓ₀ : KWfCtx E S U k1 Γ₀ := hΓ.of_append
  obtain ⟨W₀, k₀₀, hW₀, hobsW₀, hk₀₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
  obtain ⟨D', b', hcore, hDe, hbe⟩ := Term.stripAnn_lam_of_lequiv ht'
  rw [hcore] at hW₀ hobsW₀
  obtain ⟨W, k₂, hW, hobsW, hk₂, hcase⟩ := ObsProof.strip hE hS hL hJ hΓ₀ hes' hW₀ hobsW₀
  have hk₀ := hk₂.trans hk₀₀
  have hinfCase : ∀ {A : Term}, Inf E S U k1 (Θ ++ Γ₀) (Term.lam D' b') A →
      SubK E S U k1 (Θ ++ Γ₀) A W → k.ZEq k' := by
    intro A hinf hsub
    cases hinf with
    | infLam hA' hC' hℓ' hb' =>
      obtain ⟨k₁, hobs₁, hk₁⟩ := ObsProof.sub hS hL hE hK hJ hΓ₀ (SubK.instRev₀ hE hes' hsub) hobsW
      obtain ⟨C₂, ℓ₂', hB', hC₂, hℓ₂'⟩ :=
        Inf.valid hE hK hS hL (.cons hΓ ⟨_, _, hA', hC', hℓ'⟩) hb'
      exact (ProofsAgree.lam hE hS hL hJ ihb hΓ hD hes hes' hees hDD₀ hX hpiU hE₀U hobs hDe hbe
        (Inf.chk_self hb' ⟨_, _, hB', hC₂, hℓ₂'⟩) (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
        (.of_inf (.piF hA' hC' hℓ' hB' hC₂ hℓ₂') (RuleSet.DefEq.refl _)) (.of_inf hB' hC₂)
        hobs₁ hpar).trans (hk₁.trans hk₀)
  rcases hcase with ⟨A, hinf, hsub⟩ | ⟨hNs, hNj⟩
  · exact hinfCase hinf hsub
  · cases hW with
    | chkSub _ _ _ hinf hsub => exact hinfCase hinf hsub
    | chkLam _ _ _ hCpi' hpi' _ _ _ hAA' hb' =>
      obtain ⟨ℓ₁', ℓ₂', hpiU', hE₀U'⟩ := Inf.pi_univ hpi'
      exact (ProofsAgree.lam hE hS hL hJ ihb hΓ hD hes hes' hees hDD₀ hX hpiU hE₀U hobs hDe hbe
        hb' hAA' (RuleSet.DefEq.instRevAt hCpi' es' 0) hpiU' hE₀U' hobsW hpar).trans hk₀
    | chkSing _ _ _ _ hC hs _ _ _ => exact (hNs hs hC).elim
    | chkJoin _ _ _ _ hC hj _ _ _ _ _ => exact (hNj hj hC).elim

/-- Proof agreement by judgment shape. -/
def KJudgment.ProofsMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .inf Γ t T => ProofsAgree E S U k1 Γ t T
  | .chk Γ t T => ProofsAgree E S U k1 Γ t T
  | .sub _ _ _ => True

theorem Bidir.proofsMotive (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) (hJ : SortJoin E S U k1) {j : KJudgment} (h : Bidir E S U k1 j) :
    j.ProofsMotive E S U k1 := by
  induction h with
  | var hi =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    rw [Term.stripAnn_bvar_of_lequiv ht'] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun
    cases hinf with
    | var hi' =>
      obtain rfl := Ctx.Lookup.unique hi hi'
      exact (ObsProof.zeq_of_erase hS hL hJ hΓ₀ hobs hobs₁ (LEquiv.refl _)
        (RuleSet.DefEq.refl _) hees hpar).trans (hk₁.trans hk₀)
  | sort hℓ =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨ℓ', hcore, hℓ'⟩ := Term.stripAnn_sort_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun
    cases hinf with
    | sort _ =>
      have hℓ'' : ℓ' ≈ _ := hℓ'
      exact (ObsProof.zeq_of_erase hS hL hJ hΓ₀ hobs hobs₁ (.sort hℓ')
        (RuleSet.DefEq.of_lequiv (.sort (Level.succ_congr
          (Level.equiv_def.mpr fun ρ ↦ (Level.equiv_def.mp hℓ'' ρ).symm)))) hees hpar).trans
        (hk₁.trans hk₀)
  | const hc hlen hls =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨ls', hcore, hls'⟩ := Term.stripAnn_const_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun
    cases hinf with
    | const hc' _ _ =>
      rw [hc] at hc'
      cases hc'
      have hsymm : Pointwise (· ≈ ·) _ ls' := Pointwise.symm
        (fun {a b} (h : a ≈ b) ↦ Level.equiv_def.mpr fun ρ ↦ (Level.equiv_def.mp h ρ).symm) hls'
      exact (ObsProof.zeq_of_erase hS hL hJ hΓ₀ hobs hobs₁ (.const _ hls')
        (RuleSet.DefEq.of_lequiv (LEquiv.instL_congr (LEquiv.refl _) hsymm)) hees hpar).trans
        (hk₁.trans hk₀)
  | piF hA hC₁ hℓ₁ hB hC₂ hℓ₂ ihA ihB =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨A', B', hcore, -, -⟩ := Term.stripAnn_pi_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun
    cases hinf with
    | piF _ _ hℓ₁' _ _ hℓ₂' =>
      rw [instRevAt_sort] at hobs hobs₁
      exact ((hobs.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _) ⟨hℓ₁, hℓ₂⟩).trans
        ((Level.ZEq.succ _ _).trans
          (hobs₁.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _) ⟨hℓ₁', hℓ₂'⟩).symm)).trans
        (hk₁.trans hk₀)
  | infLam hA hC hℓ hb ihA ihb =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨C₂, ℓ₂, hB, hC₂, hℓ₂⟩ := Inf.valid hE hK hS hL (.cons hΓ ⟨_, _, hA, hC, hℓ⟩) hb
    exact ProofsAgree.lam_core hE hK hS hL hJ ihb hΓ ⟨_, _, hA, hC, hℓ⟩ hes hes' hees
      (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
      (.of_inf (.piF hA hC hℓ hB hC₂ hℓ₂) (RuleSet.DefEq.refl _)) (.of_inf hB hC₂)
      hobs ht' hchk' hobs' hpar
  | infApp hf hC hpi ha ihf ihpi iha =>
    rename_i f a C A B ℓ
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨f', a', hcore, hfe, hae⟩ := Term.stripAnn_app_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun
    cases hinf with
    | infApp hf' hC' hpi' ha' =>
      rename_i C' A' B' ℓ'
      rw [instRevAt_app, instRevAt_inst₀, instRevAt_ann] at hobs hobs₁
      have hCσ := RuleSet.DefEq.instRevAt hC es 0
      rw [instRevAt_pi, Nat.zero_add] at hCσ
      have hCσ' := RuleSet.DefEq.instRevAt hC' es' 0
      rw [instRevAt_pi, Nat.zero_add] at hCσ'
      have hobsf : ObsProof E S U k1 Γ₀ (instRevAt f es 0) (instRevAt C es 0)
          (.app (instRevAt a es 0) :: P) k :=
        .app hCσ (Chk.instRev₀ hE hes ha) (.subConv (RuleSet.DefEq.refl _))
          (hobs.congr hS hL (RuleSet.DefEq.refl _)
            (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.of_red (.annE _ _)) 0))
      have hobsf' : ObsProof E S U k1 Γ₀ (instRevAt f' es' 0) (instRevAt C' es' 0)
          (.app (instRevAt a' es' 0) :: P') k₁ :=
        .app hCσ' (Chk.instRev₀ hE hes' ha') (.subConv (RuleSet.DefEq.refl _))
          (hobs₁.congr hS hL (RuleSet.DefEq.refl _)
            (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.of_red (.annE _ _)) 0))
      have hpa : ObsStep.Par S (.app (instRevAt a es 0)) (.app (instRevAt a' es' 0)) :=
        RuleSet.DefEq.instRevAt_congr (RuleSet.DefEq.of_lequiv_erase hS hL hae).symm hees 0
      exact (ihf hΓ rfl hes hes' hees hfe (Inf.chk_self hf' (Inf.valid hE hK hS hL hΓ hf'))
        hobsf hobsf' (.cons hpa hpar)).trans (hk₁.trans hk₀)
  | sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂ ihA ihB =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨A', B', hcore, -, -⟩ := Term.stripAnn_sigma_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun
    cases hinf with
    | sigmaF _ _ hℓ₁' _ _ hℓ₂' =>
      rw [instRevAt_sort] at hobs hobs₁
      exact ((hobs.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _) ⟨hℓ₁, hℓ₂⟩).trans
        ((Level.ZEq.succ _ _).trans
          (hobs₁.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _) ⟨hℓ₁', hℓ₂'⟩).symm)).trans
        (hk₁.trans hk₀)
  | infFst hp hC hsig ihp ihsig =>
    rename_i p C A B ℓ
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨p', hcore, hpe⟩ := Term.stripAnn_fst_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun
    cases hinf with
    | infFst hp' hC' hsig' =>
      rw [instRevAt_fst] at hobs hobs₁
      have hCσ := RuleSet.DefEq.instRevAt hC es 0
      rw [instRevAt_sigma, Nat.zero_add] at hCσ
      have hCσ' := RuleSet.DefEq.instRevAt hC' es' 0
      rw [instRevAt_sigma, Nat.zero_add] at hCσ'
      exact (ihp hΓ rfl hes hes' hees hpe (Inf.chk_self hp' (Inf.valid hE hK hS hL hΓ hp'))
        (.fst hCσ hobs) (.fst hCσ' hobs₁) (.cons trivial hpar)).trans (hk₁.trans hk₀)
  | infSnd hp hC hsig ihp ihsig =>
    rename_i p C A B ℓ
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨p', hcore, hpe⟩ := Term.stripAnn_snd_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun
    cases hinf with
    | infSnd hp' hC' hsig' =>
      rw [instRevAt_snd, instRevAt_inst₀, instRevAt_fst] at hobs hobs₁
      have hCσ := RuleSet.DefEq.instRevAt hC es 0
      rw [instRevAt_sigma, Nat.zero_add] at hCσ
      have hCσ' := RuleSet.DefEq.instRevAt hC' es' 0
      rw [instRevAt_sigma, Nat.zero_add] at hCσ'
      exact (ihp hΓ rfl hes hes' hees hpe (Inf.chk_self hp' (Inf.valid hE hK hS hL hΓ hp'))
        (.snd hCσ hobs) (.snd hCσ' hobs₁) (.cons trivial hpar)).trans (hk₁.trans hk₀)
  | idF hA hC hℓ ha hb ihA iha ihb =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨A', a', b', hcore, hAe, hae, hbe⟩ := Term.stripAnn_ident_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun
    cases hinf with
    | idF _ _ _ _ _ =>
      exact (ObsProof.zeq_of_erase hS hL hJ hΓ₀ hobs hobs₁ (.ident hAe hae hbe)
        (RuleSet.DefEq.refl _) hees hpar).trans (hk₁.trans hk₀)
  | infJ hCm hT hM ha hd hb hp ihCm ihM iha ihd ihb ihp =>
    rename_i am Cm dm bm pm _ _ _ _
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨a', C', d', b', p', hcore, hae, hCe, hde, hbe, hpe⟩ :=
      Term.stripAnn_jelim_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun
    cases hinf with
    | infJ _ _ _ _ _ _ _ =>
      exact (ObsProof.zeq_of_erase hS hL hJ hΓ₀ hobs hobs₁ (.jelim hae hCe hde hbe hpe)
        (RuleSet.DefEq.of_lequiv_erase hS hL (a := app (app C' b') p') (b := app (app Cm bm) pm)
          (.app (.app hCe hbe) hpe)).symm hees hpar).trans
        (hk₁.trans hk₀)
  | infAnn hA hC hℓ ha ihA iha =>
    rename_i a A _ _
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hobs₁ := hobs.congr hS hL (u' := instRevAt a es 0)
      (by rw [instRevAt_ann]; exact RuleSet.DefEq.of_red (.annE _ _)) (RuleSet.DefEq.refl _)
    exact iha hΓ rfl hes hes' hees ht' hchk' hobs₁ hobs' hpar
  | chkLam hC hD hℓ₀ hCpi hpi hA hC' hℓ' hAA' hb ihC ihpi ihA ihb =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨ℓ₁, ℓ₂, hpiU, hE₀U⟩ := Inf.pi_univ hpi
    exact ProofsAgree.lam_core hE hK hS hL hJ ihb hΓ ⟨_, _, hA, hC', hℓ'⟩ hes hes' hees hAA'
      (RuleSet.DefEq.instRevAt hCpi es 0) hpiU hE₀U hobs ht' hchk' hobs' hpar
  | chkPair hC hD hℓ₀ hCsig hsig ha hb ihC ihsig iha ihb =>
    rename_i a b C D A B ℓ₀ ℓ
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W₀, k₀₀, hW₀, hobsW₀, hk₀₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨a', b', hcore, hae, hbe⟩ := Term.stripAnn_pair_of_lequiv ht'
    rw [hcore] at hW₀ hobsW₀
    obtain ⟨W, k₂, hW, hobsW, hk₂, hcase⟩ := ObsProof.strip hE hS hL hJ hΓ₀ hes' hW₀ hobsW₀
    have hk₀ := hk₂.trans hk₀₀
    obtain ⟨hNs, hNj⟩ : (∀ {s : Name} {l : Level} {X b : Term}, E.KGSing S s →
        ¬ S.DefEq W (mkSing s l X b)) ∧ (∀ {j : Name} {l : Level} {X Y : Term}, E.KGJoin S j →
        ¬ S.DefEq W (mkJoin j l X Y)) := by
      rcases hcase with ⟨A, hinf, -⟩ | h
      · cases hinf
      · exact h
    cases hW with
    | chkSub _ _ _ hinf _ => cases hinf
    | chkSing _ _ _ _ hC hs _ _ _ => exact (hNs hs hC).elim
    | chkJoin _ _ _ _ hC hj _ _ _ _ _ => exact (hNj hj hC).elim
    | @chkPair _ _ _ _ _ A' B' _ _ _ _ _ hCsig' hsig' ha' hb' =>
      rw [instRevAt_pair] at hobs hobsW
      have hCσ := RuleSet.DefEq.instRevAt hCsig es 0
      have hWσ := RuleSet.DefEq.instRevAt hCsig' es' 0
      obtain ⟨ℓ₁, ℓ₂, hσU, hAU, hBU⟩ := Inf.sigma_univ hsig
      obtain ⟨ℓ₁', ℓ₂', hσU', hAU', hBU'⟩ := Inf.sigma_univ hsig'
      have hU₀ := hσU.instRev₀ hE hes
      have hU₀' := hσU'.instRev₀ hE hes'
      rw [instRevAt_sigma, Nat.zero_add] at hCσ hWσ hU₀ hU₀'
      cases hobs with
      | nil hU =>
        cases hpar
        cases hobsW with
        | nil hU' =>
          have hz₁ := iha hΓ (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil hae ha'
            (.nil hAU) (.nil hAU') .nil
          have hz₂ := ihb hΓ (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil hbe hb'
            (.nil (hBU.subst_ann hE ha)) (.nil (hBU'.subst_ann hE ha')) .nil
          exact ((hU.zeq hS hL hJ hΓ₀ hU₀ hCσ).trans ((Level.ZEq.max hz₁ hz₂).trans
            (hU'.zeq hS hL hJ hΓ₀ hU₀' hWσ).symm)).trans hk₀
      | app hX _ _ => exact (RuleSet.DefEq.pi_sigma (hX.symm.trans hS hL hCσ)).elim
      | @fst _ _ A₁ B₁ P₁ _ hX hrest =>
        cases hpar with
        | @cons _ _ _ Q hpc hpar₁ =>
          cases hobsW with
          | app _ _ _ => exact (hpc : False).elim
          | snd _ _ => exact (hpc : False).elim
          | @fst _ _ A₁' B₁' _ _ hX' hrest' =>
            obtain ⟨hA₁, -⟩ := RuleSet.DefEq.sigma_inj (hCσ.symm.trans hS hL hX)
            obtain ⟨hA₁', -⟩ := RuleSet.DefEq.sigma_inj (hWσ.symm.trans hS hL hX')
            exact (iha hΓ rfl hes hes' hees hae ha'
              (hrest.congr hS hL (RuleSet.DefEq.of_red (.fstPair _ _)) hA₁.symm)
              (hrest'.congr hS hL (RuleSet.DefEq.of_red (.fstPair _ _)) hA₁'.symm)
              hpar₁).trans hk₀
      | @snd _ _ A₁ B₁ P₁ _ hX hrest =>
        cases hpar with
        | @cons _ _ _ Q hpc hpar₁ =>
          cases hobsW with
          | app _ _ _ => exact (hpc : False).elim
          | fst _ _ => exact (hpc : False).elim
          | @snd _ _ A₁' B₁' _ _ hX' hrest' =>
            obtain ⟨-, hB₁⟩ := RuleSet.DefEq.sigma_inj (hCσ.symm.trans hS hL hX)
            obtain ⟨-, hB₁'⟩ := RuleSet.DefEq.sigma_inj (hWσ.symm.trans hS hL hX')
            have hfa : S.DefEq (Term.fst (pair (instRevAt a es 0) (instRevAt b es 0)))
                (ann (instRevAt a es 0) (instRevAt A es 0)) :=
              (RuleSet.DefEq.of_red (.fstPair _ _)).trans hS hL
                (RuleSet.DefEq.of_red (.annE _ _)).symm
            have hfa' : S.DefEq (Term.fst (pair (instRevAt a' es' 0) (instRevAt b' es' 0)))
                (ann (instRevAt a' es' 0) (instRevAt A' es' 0)) :=
              (RuleSet.DefEq.of_red (.fstPair _ _)).trans hS hL
                (RuleSet.DefEq.of_red (.annE _ _)).symm
            have hobsb : ObsProof E S U k1 Γ₀ (instRevAt b es 0)
                (instRevAt (B.inst (ann a A)) es 0) P₁ k := by
              rw [instRevAt_inst₀, instRevAt_ann]
              exact hrest.congr hS hL (RuleSet.DefEq.of_red (.sndPair _ _))
                (RuleSet.DefEq.inst hB₁.symm hfa 0)
            have hobsb' : ObsProof E S U k1 Γ₀ (instRevAt b' es' 0)
                (instRevAt (B'.inst (ann a' A')) es' 0) Q k₂ := by
              rw [instRevAt_inst₀, instRevAt_ann]
              exact hrest'.congr hS hL (RuleSet.DefEq.of_red (.sndPair _ _))
                (RuleSet.DefEq.inst hB₁'.symm hfa' 0)
            exact (ihb hΓ rfl hes hes' hees hbe hb' hobsb hobsb' hpar₁).trans hk₀
  | chkRefl hC hD hℓ₀ hCid hid ha hxa hay ihC ihid iha =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W₀, k₀₀, hW₀, hobsW₀, hk₀₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨a', hcore, -⟩ := Term.stripAnn_refl_of_lequiv ht'
    rw [hcore] at hW₀ hobsW₀
    obtain ⟨W, k₂, hW, hobsW, hk₂, hcase⟩ := ObsProof.strip hE hS hL hJ hΓ₀ hes' hW₀ hobsW₀
    have hk₀ := hk₂.trans hk₀₀
    obtain ⟨hNs, hNj⟩ : (∀ {s : Name} {l : Level} {X b : Term}, E.KGSing S s →
        ¬ S.DefEq W (mkSing s l X b)) ∧ (∀ {j : Name} {l : Level} {X Y : Term}, E.KGJoin S j →
        ¬ S.DefEq W (mkJoin j l X Y)) := by
      rcases hcase with ⟨A, hinf, -⟩ | h
      · cases hinf
      · exact h
    cases hW with
    | chkSub _ _ _ hinf _ => cases hinf
    | chkSing _ _ _ _ hC hs _ _ _ => exact (hNs hs hC).elim
    | chkJoin _ _ _ _ hC hj _ _ _ _ _ => exact (hNj hj hC).elim
    | chkRefl _ _ _ hCid' hid' _ _ _ =>
      have hCσ := RuleSet.DefEq.instRevAt hCid es 0
      have hU := (Inf.ident_univ hid).instRev₀ hE hes
      have hWσ := RuleSet.DefEq.instRevAt hCid' es' 0
      have hU' := (Inf.ident_univ hid').instRev₀ hE hes'
      rw [instRevAt_ident] at hCσ hU hWσ hU'
      exact ((hobs.ident_zeq hS hL hJ hΓ₀ hCσ hU).trans
        (hobsW.ident_zeq hS hL hJ hΓ₀ hWσ hU').symm).trans hk₀
  | chkSub hB hD hℓ₀ ha hsub ihB iha ihsub =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨k₁, hobs₁, hk₁⟩ :=
      ObsProof.sub hS hL hE hK hJ hΓ.of_append (SubK.instRev₀ hE hes hsub) hobs
    exact hk₁.symm.trans (iha hΓ rfl hes hes' hees ht' hchk' hobs₁ hobs' hpar)
  | chkSing _ _ _ _ hC hs hl hX ha _ _ iha =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨rfl, m, hobsX, hm⟩ :=
      ObsProof.sing_base hE hS hL hJ hΓ.of_append hes hC hs hl hX ha hobs
    exact hm.symm.trans (iha hΓ rfl hes hes' hees ht' hchk' hobsX hobs' hpar)
  | chkJoin _ _ _ _ hC hj hl hT₁ hT₂ hT _ _ _ _ iha =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨rfl, m, hobsX, hm⟩ :=
      ObsProof.join_base hE hS hL hJ hΓ.of_append hes hC hj hl hT₁ hT₂ hT hobs
    exact hm.symm.trans (iha hΓ rfl hes hes' hees ht' hchk' hobsX hobs' hpar)
  | subConv _ => trivial
  | subCum _ _ _ _ _ => trivial
  | subPi _ _ _ _ _ _ _ _ _ _ => trivial
  | subClassEnt _ _ _ _ => trivial
  | subClassSub _ _ _ _ => trivial
  | subJoinI => trivial
  | subJoinL => trivial
  | subSing => trivial

/-! ### Corollaries -/

/-- Two terms of K₀ whose erasures are equal up to level equivalence, checked against types,
check against types formed at universes that are zero together: one is a proof exactly when the
other is. -/
theorem Chk.proof_zeq (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) (hJ : SortJoin E S U k1) {Γ : Ctx} {t t' T T' D D' : Term}
    {m m' : Level} (hΓ : KWfCtx E S U k1 Γ) (h : Chk E S U k1 Γ t T)
    (h' : Chk E S U k1 Γ t' T') (he : LEquiv t'.erase t.erase)
    (hT : Inf E S U k1 Γ T D) (hD : S.DefEq D (sort m))
    (hT' : Inf E S U k1 Γ T' D') (hD' : S.DefEq D' (sort m')) : m.ZEq m' :=
  Bidir.proofsMotive hE hK hS hL hJ h hΓ (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil he h'
    (.nil (.of_inf hT hD)) (.nil (.of_inf hT' hD')) .nil

/-- Proof agreement over an environment annotating a well-formed one, whose definitions and
inductive declarations are typed as the kernel checks them: sort agreement for joinable types
holds there (`Inf.sort_zeq_of_defEq_env`). -/
theorem Chk.proof_zeq_env {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} {t t' T T' D D' : Term} {m m' : Level} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (h : Chk E' E'.rules U k1 Γ t T) (h' : Chk E' E'.rules U k1 Γ t' T')
    (he : LEquiv t'.erase t.erase) (hT : Inf E' E'.rules U k1 Γ T D)
    (hD : E'.rules.DefEq D (sort m)) (hT' : Inf E' E'.rules U k1 Γ T' D')
    (hD' : E'.rules.DefEq D' (sort m')) : m.ZEq m' :=
  Chk.proof_zeq h₀.wf.closedTypes hK (Env.rules_stable E') (Env.rules_levelCompat E')
    (by
      intro Γ' A B D₁ D₂ n₁ n₂ hΓ' hA hD₁ hB' hD₂ hAB
      exact Inf.sort_zeq_of_defEq_env hW h₀ hK hB hI hΓ' hA hD₁ hB' hD₂ hAB)
    hΓ h h' he hT hD hT' hD'

end Eigenius
