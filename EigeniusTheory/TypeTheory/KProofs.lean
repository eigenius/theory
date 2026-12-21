module

public import EigeniusTheory.TypeTheory.KRecords
public import EigeniusTheory.TypeTheory.Completeness

/-!
# Proof agreement in K₀ and K₁

Chapter 2, Section 2.9.3 (`lem:mltt-k0-sorts` (2), and `lem:mltt-k1-sorts` for K₁).

Two typed terms of K₀, or of K₁, whose erasures are equal up to level equivalence agree on being
proofs: the types they check against are formed at universes that are zero at the same level
valuations. The proof follows sort agreement (`KSorts.lean`): observations under simultaneous
substitutions of joinable arguments, by induction on a derivation of the first term
(`Bidir.proofsMotive`), with the second term's annotations peeled off.

An observation (`ObsProof`) ends at a term whose type is joinable with a type formed at a
universe (`UnivOf`), and two such ends at joinable types are compared by sort agreement for
joinable types, taken as a hypothesis (`SortJoin`). It steps along applications, the
projections of a `Σ`-type, and the projections of a record type, and it passes through a
singleton to the type the singleton is formed over (`ObsProof.sing`), since a term of a
singleton over a record type is used at that record type by Rule `Sing-Sub`. A universe, an
identity type, `Class`, a class, `Entity`, and a refinement are inert: an observation at one of
them ends at once (`Inert`, `ObsProof.inert`). An observation that steps at a join is an
observation at a join target above the join that is not itself a join (`ObsProof.up`), since a
term of a join is used at a record type above the join by Rule `Join-L`.

An observation at a type passes to a type below it (`ObsProof.sub`). The term observed is typed
at the type below, so that along Rule `Rec-Sub` the telescope of the record type below is
instantiated by the typed projections of the term (`SubK.rec_field_sub`), and along the `Π`-case
by the typed argument. Under Rule `Sing-Sub` the term is typed at a singleton over the type
below (`SingOver`), and the layers are removed by annotating the term where a record type is
reached. Under Rule `Join-L` the observation at the join target above is the observation at the
join; from the join it passes further down along the composed subsumption (`SubK.trans`), and
to a type of the join that the term checks against by the premises of the rule
(`SubK.join_left_inv`, `ObsProof.join_inv`). Where the observation ends at once, the universes
of the two types agree by subsumption alone (`SubK.univ_zeq`).

Two observations that step at joinable joins are at join targets that need not be joinable: a
term of a join is typed at neither of its components, and its projections at one record type
above the join do not instantiate the telescope of another. Both observations reach universes
that are not `Prop`, because a join target is graph data, formed above `Prop` together with
every field of it, at any depth (`ObsProof.data_zeq`, by `SortJoin.data`). This is the one place
where the restriction of `Join-L` to graph data is used.

An observation can end at an abstraction, a pair, a reflexivity proof, or a record literal: an
abstraction is a proof exactly when its body is, a pair exactly when both components are, a
reflexivity proof always is, and a type and a record literal never are.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-! ### Universes of types up to joinability -/

/-- `X` is joinable with a type of `Γ` formed at the observable sort `k` (either `Sort k` or
`Class` at `k = 1`). -/
def UnivOf (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (X : Term) (k : Level) :
    Prop :=
  ∃ Y D, S.DefEq X Y ∧ Inf E S U k1 Γ Y D ∧ ObsTypeSort E S k1 D k

/-- Sort agreement for joinable types (discharged over an annotated environment by
`SortJoin.env`). -/
structure SortJoin (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : Prop where
  /-- Joinable types infer observable sorts that are zero together. -/
  zeq : ∀ {Γ : Ctx} {A B D D' : Term} {m n : Level}, KWfCtx E S U k1 Γ →
    Inf E S U k1 Γ A D → ObsTypeSort E S k1 D m → Inf E S U k1 Γ B D' →
    ObsTypeSort E S k1 D' n → S.DefEq A B → m.ZEq n
  /-- A type joinable with graph data is formed at a universe that is not `Prop`. -/
  data : ∀ {Γ : Ctx} {A D R : Term} {m : Level}, KWfCtx E S U k1 Γ →
    Inf E S U k1 Γ A D → ObsTypeSort E S k1 D m → S.DefEq A R → E.IsData S R →
    m.ZEq (.succ .zero)

/-- A suffix of a well-formed context is well formed. -/
theorem KWfCtx.of_append {k1 : Bool} {Θ Γ₀ : Ctx} (h : KWfCtx E S U k1 (Θ ++ Γ₀)) :
    KWfCtx E S U k1 Γ₀ := by
  simpa using h.drop Θ.length

/-- Every kernel-typed environment has declaratively typed declarations. -/
theorem Env.KTyped.typedDecls (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    (hK : E.KTyped S k1) : E.TypedDecls S := by
  intro c n A hc
  obtain ⟨D, ℓ, hAD, hD⟩ := hK c n A hc
  exact ⟨ℓ, hD.hasType .empty (hAD.sound hE hS hL .empty)⟩

namespace UnivOf

/-- A type that infers a type joinable with a universe is formed at that universe. -/
theorem of_inf {Γ : Ctx} {X D : Term} {k : Level} (h : Inf E S U k1 Γ X D)
    (hD : S.DefEq D (sort k)) : UnivOf E S U k1 Γ X k :=
  ⟨X, D, RuleSet.DefEq.refl _, h, Or.inl hD⟩

/-- A type that infers a universe, or `Class` in K₁, is formed at its level. -/
theorem of_typeSort {Γ : Ctx} {X D : Term} {k : Level} (h : Inf E S U k1 Γ X D)
    (hD : E.TypeSort S U k1 D k) : UnivOf E S U k1 Γ X k :=
  ⟨X, D, RuleSet.DefEq.refl _, h, hD.toObs⟩

/-- A type of K₀ or K₁ is formed at a universe. -/
theorem of_ktype {Γ : Ctx} {X : Term} (h : KType E S U k1 Γ X) :
    ∃ k, UnivOf E S U k1 Γ X k := by
  obtain ⟨D, k, hinf, hD⟩ := h
  exact ⟨k, of_typeSort hinf hD⟩

/-- A constant declared at `Set`, as a class and `Entity` are, is formed at the universe of
`Set`. -/
theorem const_set {Γ : Ctx} {C : Name} (h : E.type? C = some (0, sort (.succ .zero))) :
    UnivOf E S U k1 Γ (const C []) (.succ .zero) :=
  of_inf (.const h rfl (by simp)) (RuleSet.DefEq.refl _)

/-- `Class` is formed at `Sort 2`. -/
theorem const_cls {Γ : Ctx} {cls : Name} (h : E.type? cls = some (0, sort (.succ (.succ .zero)))) :
    UnivOf E S U k1 Γ (const cls []) (.succ (.succ .zero)) :=
  of_inf (.const h rfl (by simp)) (RuleSet.DefEq.refl _)

/-- Substitution does not change the universe of a type. -/
theorem instRev₀ (hE : E.ClosedTypes) {Θ es : List Term} {Γ₀ : Ctx} {X : Term} {k : Level}
    (hes : KArgsInf E S U k1 Γ₀ Θ es) (h : UnivOf E S U k1 (Θ ++ Γ₀) X k) :
    UnivOf E S U k1 Γ₀ (instRevAt X es 0) k := by
  obtain ⟨Y, D, hXY, hY, hD⟩ := h
  refine ⟨_, _, RuleSet.DefEq.instRevAt hXY es 0, Inf.instRev₀ hE hes hY, ?_⟩
  rcases hD with hDs | ⟨hk, cls, hDc, hc, rfl⟩
  · have hD' := RuleSet.DefEq.instRevAt hDs es 0
    rw [instRevAt_sort] at hD'
    exact Or.inl hD'
  · have hD' := RuleSet.DefEq.instRevAt hDc es 0
    rw [instRevAt_const] at hD'
    exact Or.inr ⟨hk, cls, hD', hc, rfl⟩

/-- Substitution of an annotated term does not change the universe of a type. -/
theorem subst_ann (hE : E.ClosedTypes) {Γ : Ctx} {A a B : Term} {k : Level}
    (h : UnivOf E S U k1 (A :: Γ) B k) (ha : Chk E S U k1 Γ a A) :
    UnivOf E S U k1 Γ (B.inst (ann a A)) k := by
  obtain ⟨Y, D, hBY, hY, hD⟩ := h
  refine ⟨_, _, RuleSet.DefEq.inst hBY (RuleSet.DefEq.refl _) 0, Inf.subst₀ hE hY (Chk.inf_ann ha),
    ?_⟩
  rcases hD with hDs | ⟨hk, cls, hDc, hc, rfl⟩
  · exact Or.inl (RuleSet.DefEq.inst hDs (RuleSet.DefEq.refl _) 0)
  · exact Or.inr ⟨hk, cls, RuleSet.DefEq.inst hDc (RuleSet.DefEq.refl _) 0, hc, rfl⟩

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

/-- The universe of a type is that of every type joinable with it. -/
theorem congr {Γ : Ctx} {X X' : Term} {k : Level} (h : UnivOf E S U k1 Γ X k)
    (hX : S.DefEq X X') : UnivOf E S U k1 Γ X' k := by
  obtain ⟨Y, D, hXY, hY, hD⟩ := h
  exact ⟨Y, D, hX.symm.trans hS hL hXY, hY, hD⟩

/-- Conversion of the innermost context entry does not change the universe of a type. -/
theorem ctxConv₀ {Γ : Ctx} {A A' X : Term} {k : Level} (h : UnivOf E S U k1 (A :: Γ) X k)
    (hAA' : S.DefEq A A') : UnivOf E S U k1 (A' :: Γ) X k := by
  obtain ⟨Y, D, hXY, hY, hD⟩ := h
  obtain ⟨D₂, hY₂, hD₂⟩ := Inf.ctxConv₀ hS hL hY hAA'
  exact ⟨Y, D₂, hXY, hY₂, hD.congr hS hL hD₂.symm⟩

/-- Joinable types are formed at universes that are zero together. -/
theorem zeq (hJ : SortJoin E S U k1) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {X X' : Term}
    {k k' : Level} (h : UnivOf E S U k1 Γ X k) (h' : UnivOf E S U k1 Γ X' k')
    (hX : S.DefEq X X') : k.ZEq k' := by
  obtain ⟨Y, D, hXY, hY, hD⟩ := h
  obtain ⟨Y', D', hXY', hY', hD'⟩ := h'
  exact hJ.zeq hΓ hY hD hY' hD' ((hXY.symm.trans hS hL hX).trans hS hL hXY')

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
  | piF hA hC₁ hB hC₂ =>
    exact ⟨_, _, .of_inf (.piF hA hC₁ hB hC₂) (RuleSet.DefEq.refl _), .of_typeSort hB hC₂⟩

/-- The universes of a `Σ`-type and of its components. -/
theorem Inf.sigma_univ {Γ : Ctx} {A B T : Term} (h : Inf E S U k1 Γ (sigma A B) T) :
    ∃ ℓ₁ ℓ₂, UnivOf E S U k1 Γ (sigma A B) (.max ℓ₁ ℓ₂) ∧ UnivOf E S U k1 Γ A ℓ₁ ∧
      UnivOf E S U k1 (A :: Γ) B ℓ₂ := by
  cases h with
  | sigmaF hA hC₁ hB hC₂ =>
    exact ⟨_, _, .of_inf (.sigmaF hA hC₁ hB hC₂) (RuleSet.DefEq.refl _), .of_typeSort hA hC₁,
      .of_typeSort hB hC₂⟩

/-- An identity type is a proposition. -/
theorem Inf.ident_univ {Γ : Ctx} {A a b T : Term} (h : Inf E S U k1 Γ (ident A a b) T) :
    UnivOf E S U k1 Γ (ident A a b) .zero := by
  cases h with
  | idF hA hC ha hb => exact .of_inf (.idF hA hC ha hb) (RuleSet.DefEq.refl _)

/-! ### Subsumption preserves universes up to `ZEq` -/

private theorem Bidir.subUnivZeqMotive (hS : S.Stable) (hL : S.LevelCompat) (hJ : SortJoin E S U k1)
    {j : KJudgment} (h : Bidir E S U k1 j) :
    match j with
    | .sub Γ A B => KWfCtx E S U k1 Γ → ∀ {m n : Level},
        UnivOf E S U k1 Γ A m → UnivOf E S U k1 Γ B n → m.ZEq n
    | _ => True := by
  induction h with
  | subConv hAB =>
    intro hΓ m n hA hB
    exact hA.zeq hS hL hJ hΓ hB hAB
  | subCum hA hB _ hl₁ hl₂ =>
    intro hΓ m n hUA hUB
    exact (hUA.sort hS hL hJ hΓ hA hl₁).trans
      ((Level.ZEq.succ _ _).trans (hUB.sort hS hL hJ hΓ hB hl₂).symm)
  | subPi _ hA hB hP₁ hP₂ hdom _ _ _ ih =>
    intro hΓ m n hUA hUB
    obtain ⟨ℓ₁, ℓ₂, hpi₁, hB₁⟩ := Inf.pi_univ hP₁
    obtain ⟨ℓ₁', ℓ₂', hpi₂, hB₂⟩ := Inf.pi_univ hP₂
    obtain ⟨hA₂K, _, _⟩ := Inf.pi_inv hP₂
    have hcod := ih (hΓ.cons hA₂K) (hB₁.ctxConv₀ hS hL hdom) hB₂
    exact (hUA.zeq hS hL hJ hΓ hpi₁ hA).trans
      ((Level.ZEq.imax hcod).trans (hUB.zeq hS hL hJ hΓ hpi₂ hB).symm)
  | subRec _ hA hB hR₁ hR₂ _ _ _ _ _ _ =>
    intro hΓ m n hUA hUB
    have hU₁ : UnivOf E S U k1 _ _ (.succ (.succ _)) := .of_inf hR₁ (RuleSet.DefEq.refl _)
    have hU₂ : UnivOf E S U k1 _ _ (.succ (.succ _)) := .of_inf hR₂ (RuleSet.DefEq.refl _)
    exact (hUA.zeq hS hL hJ hΓ hU₁ hA).trans
      ((Level.ZEq.succ _ _).trans (hUB.zeq hS hL hJ hΓ hU₂ hB).symm)
  | subClassSet _ hA hB hc _ hℓ =>
    intro hΓ m n hUA hUB
    exact (hUA.zeq hS hL hJ hΓ (.const_cls hc.type?) hA).trans
      ((Level.ZEq.succ _ _).trans (hUB.sort hS hL hJ hΓ hB hℓ).symm)
  | subClassEnt _ hA hB hC =>
    intro hΓ m n hUA hUB
    exact (hUA.zeq hS hL hJ hΓ (.const_set hC.type?_class) hA).trans
      (hUB.zeq hS hL hJ hΓ (.const_set hC.type?_entity) hB).symm
  | subClassSub _ hA hB hC =>
    intro hΓ m n hUA hUB
    exact (hUA.zeq hS hL hJ hΓ (.const_set hC.type?_left) hA).trans
      (hUB.zeq hS hL hJ hΓ (.const_set hC.type?_right) hB).symm
  | subClassVar hk hc _ hXc hCcls hB ih _ =>
    intro hΓ m n hUA hUB
    have hUX : UnivOf E S U k1 _ _ (.succ .zero) :=
      ⟨_, _, RuleSet.DefEq.refl _, hXc, Or.inr ⟨hk, _, hCcls, hc.kgCls, rfl⟩⟩
    exact (ih hΓ hUA hUX).trans
      (hUB.zeq hS hL hJ hΓ (.const_set hc.type?_entity) hB).symm
  | subRef _ hr hl hl' hA hB _ _ hcs hcs' hC hC' hR hR' _ _ _ _ _ =>
    intro hΓ m n hUA hUB
    have hU₁ : UnivOf E S U k1 _ _ (.succ _) :=
      .of_inf (Inf.mkRefs_sort hr hl hR hcs hC) (RuleSet.DefEq.refl _)
    have hU₂ : UnivOf E S U k1 _ _ (.succ _) :=
      .of_inf (Inf.mkRefs_sort hr hl' hR' hcs' hC') (RuleSet.DefEq.refl _)
    exact (hUA.zeq hS hL hJ hΓ hU₁ hA).trans
      ((Level.ZEq.succ _ _).trans (hUB.zeq hS hL hJ hΓ hU₂ hB).symm)
  | subJoinI _ hB hj hl hT₁ hT₂ hT _ _ _ ih =>
    intro hΓ m n hUA hUB
    have hTc := Term.of_eq_or (P := fun X ↦ Chk E S U k1 _ X (Term.sort (.succ _))) hT hT₁ hT₂
    obtain ⟨D, mT, hD, hDm, hmℓ⟩ := Chk.inf_sort_le hS hL hTc (RuleSet.DefEq.refl _) hl
    have hUJ : UnivOf E S U k1 _ _ (.succ _) :=
      .of_inf (Inf.mkJoin_sort hj hl hT₁ hT₂) (RuleSet.DefEq.refl _)
    exact (ih hΓ hUA (.of_typeSort hD hDm)).trans
      ((Level.ZEq.of_cumLe hmℓ).trans (hUB.zeq hS hL hJ hΓ hUJ hB).symm)
  | subJoinL _ hA hj hl hT₁ hT₂ _ _ _ _ _ ih₁ _ =>
    intro hΓ m n hUA hUB
    obtain ⟨D, m₁, hD, hDm, hmℓ⟩ := Chk.inf_sort_le hS hL hT₁ (RuleSet.DefEq.refl _) hl
    have hUJ : UnivOf E S U k1 _ _ (.succ _) :=
      .of_inf (Inf.mkJoin_sort hj hl hT₁ hT₂) (RuleSet.DefEq.refl _)
    exact (hUA.zeq hS hL hJ hΓ hUJ hA).trans
      ((Level.ZEq.of_cumLe hmℓ).symm.trans (ih₁ hΓ (.of_typeSort hD hDm) hUB))
  | subSing _ hA hs hl hT hb _ _ _ _ ih =>
    intro hΓ m n hUA hUB
    obtain ⟨D, mT, hD, hDm, hmℓ⟩ := Chk.inf_sort_le hS hL hT (RuleSet.DefEq.refl _) hl
    have hUS : UnivOf E S U k1 _ _ (.succ _) :=
      .of_inf (Inf.mkSing_sort hS hL hs hl hT hb) (RuleSet.DefEq.refl _)
    exact (hUA.zeq hS hL hJ hΓ hUS hA).trans
      ((Level.ZEq.of_cumLe hmℓ).symm.trans (ih hΓ (.of_typeSort hD hDm) hUB))
  | _ => trivial

/-- Subsumption preserves universes up to `ZEq`. -/
theorem SubK.univ_zeq (hS : S.Stable) (hL : S.LevelCompat) (hJ : SortJoin E S U k1) {Γ : Ctx}
    (hΓ : KWfCtx E S U k1 Γ) {A B : Term} {m n : Level}
    (hsub : SubK E S U k1 Γ A B) (hUA : UnivOf E S U k1 Γ A m) (hUB : UnivOf E S U k1 Γ B n) :
    m.ZEq n :=
  Bidir.subUnivZeqMotive hS hL hJ hsub hΓ hUA hUB

/-! ### Record field types up to joinability -/

/-- Joinable record types have the same fields, of joinable types at joinable terms. -/
theorem RuleSet.DefEq.recFieldType?_exists {r r' R R' A : Term} {w w' : Level} {l : Name}
    (hr : S.DefEq r r') (hR₁ : R.IsRecTy w) (hR₂ : R'.IsRecTy w') (hR : S.DefEq R R')
    (h₁ : Term.recFieldType? r l R = some A) :
    ∃ A', Term.recFieldType? r' l R' = some A' ∧ S.DefEq A A' := by
  have hl : l ∈ R'.recLabels := by
    obtain ⟨fs, rfl, -⟩ := hR₁.exists_mkRecTy
    obtain ⟨fs', rfl, -⟩ := hR₂.exists_mkRecTy
    obtain ⟨-, -, hlab, -⟩ := RuleSet.DefEq.mkRecTy_inj hR
    rw [Term.recLabels_mkRecTy, ← hlab, ← Term.recLabels_mkRecTy w]
    exact (Term.recFieldType?_isSome_iff r l _).1 (by rw [h₁]; rfl)
  obtain ⟨A', h₂⟩ := Option.isSome_iff_exists.1 ((Term.recFieldType?_isSome_iff r' l _).2 hl)
  exact ⟨A', h₂, RuleSet.DefEq.recFieldType? hr hR₁ hR₂ hR h₁ h₂⟩

/-- The type of a field of a record type that is a join target, at any record, is a join
target. -/
theorem Env.IsJoinTarget.recField (hS : S.Stable) (hL : S.LevelCompat) {X R r A : Term}
    {w : Level} {l : Name} (h : E.IsJoinTarget S X) (hX : S.DefEq X R) (hR : R.IsRecTy w)
    (hf : Term.recFieldType? r l R = some A) : E.IsJoinTarget S A := by
  obtain ⟨hXD, hD⟩ := h
  have hDR := hXD.symm.trans hS hL hX
  obtain ⟨w', hD'⟩ := hD.isRecTy_of_defEq hR hDR
  obtain ⟨A', hf', hAA'⟩ :=
    RuleSet.DefEq.recFieldType?_exists (RuleSet.DefEq.refl r) hR hD' hDR.symm hf
  exact .mk hAA' (hD.recFieldType? hf')

/-- A simultaneous substitution keeps the labels of a record type. -/
theorem Term.IsRecTy.recLabels_instRevAt : ∀ (es : List Term) {R : Term} {w : Level},
    R.IsRecTy w → ∀ k, (Term.instRevAt R es k).recLabels = R.recLabels
  | [], _, _, _, _ => rfl
  | e :: es, _, _, hR, k => by
    rw [Term.instRevAt_cons, Term.IsRecTy.recLabels_instRevAt es (hR.inst e _),
      hR.recLabels_inst]

/-! ### Inert types -/

/-- `X` is joinable with no `Π`-type, `Σ`-type, record type, singleton, or join: the types at
which an observation continues. -/
def Inert (E : Env) (S : RuleSet) (X : Term) : Prop :=
  (∀ A B, ¬ S.DefEq X (pi A B)) ∧ (∀ A B, ¬ S.DefEq X (sigma A B)) ∧
    (∀ R w, IsRecTy R w → ¬ S.DefEq X R) ∧
    (∀ s l T b, E.KGSing S s → ¬ S.DefEq X (mkSing s l T b)) ∧
    ∀ j l A B, E.KGJoin S j → ¬ S.DefEq X (mkJoin j l A B)

/-- `X` is joinable with no join. -/
def NotJoin (E : Env) (S : RuleSet) (X : Term) : Prop :=
  ∀ (j : Name) (l : Level) (A B : Term), E.KGJoin S j → ¬ S.DefEq X (mkJoin j l A B)

namespace Inert

/-- A universe is inert. -/
theorem sort (ℓ : Level) : Inert E S (Term.sort ℓ) :=
  ⟨fun _ _ h ↦ RuleSet.DefEq.sort_pi h, fun _ _ h ↦ RuleSet.DefEq.sort_sigma h,
    fun _ _ hR h ↦ RuleSet.DefEq.isRecTy_ne_former (hd := .sort) hR rfl nofun (fun _ ↦ nofun)
      nofun h.symm,
    fun _ _ _ _ hs h ↦
      RuleSet.DefEq.mkSing_ne_former (hd := .sort) hs.arity rfl nofun nofun h.symm,
    fun _ _ _ _ hj h ↦
      RuleSet.DefEq.mkJoin_ne_former (hd := .sort) hj.arity rfl nofun nofun h.symm⟩

/-- An identity type is inert. -/
theorem ident (A a b : Term) : Inert E S (Term.ident A a b) :=
  ⟨fun _ _ h ↦ RuleSet.DefEq.ident_pi h, fun _ _ h ↦ RuleSet.DefEq.ident_sigma h,
    fun _ _ hR h ↦ RuleSet.DefEq.isRecTy_ne_former (hd := .ident) hR rfl nofun (fun _ ↦ nofun)
      nofun h.symm,
    fun _ _ _ _ hs h ↦
      RuleSet.DefEq.mkSing_ne_former (hd := .ident) hs.arity rfl nofun nofun h.symm,
    fun _ _ _ _ hj h ↦
      RuleSet.DefEq.mkJoin_ne_former (hd := .ident) hj.arity rfl nofun nofun h.symm⟩

/-- A constant without rules is inert: a class and `Entity` are. -/
theorem of_const {c : Name} (hc : S.arity c = none) : Inert E S (Term.const c []) :=
  ⟨fun _ _ h ↦ RuleSet.DefEq.const_ne_former (hd := .pi) hc rfl nofun nofun h,
    fun _ _ h ↦ RuleSet.DefEq.const_ne_former (hd := .sigma) hc rfl nofun nofun h,
    fun _ _ hR h ↦ RuleSet.DefEq.isRecTy_ne_former (hd := .const c) hR rfl nofun
      (fun _ ↦ nofun) (fun _ e ↦ by cases e; exact hc) h.symm,
    fun _ _ _ _ hs h ↦ RuleSet.DefEq.mkApp_two_ne_const hs.arity hc h.symm,
    fun _ _ _ _ hj h ↦ RuleSet.DefEq.mkApp_two_ne_const hj.arity hc h.symm⟩

/-- `Class` is inert. -/
theorem cls {c : Name} (hc : E.KGCls S c) : Inert E S (Term.const c []) :=
  of_const hc.arity

/-- A refinement is inert. -/
theorem of_ref {r : Name} {l : Level} {A C : Term} (hr : E.KGRef S r) :
    Inert E S (mkRef r l A C) := by
  rw [Term.mkRef_eq_mkApp]
  exact ⟨fun _ _ h ↦
      RuleSet.DefEq.mkApp_const_ne_former (hd := .pi) hr.arity rfl nofun nofun h,
    fun _ _ h ↦
      RuleSet.DefEq.mkApp_const_ne_former (hd := .sigma) hr.arity rfl nofun nofun h,
    fun _ _ hR h ↦ RuleSet.DefEq.isRecTy_ne_former (hd := .const r) hR
      (Term.head?_mkApp_const ..) nofun (fun _ ↦ nofun)
      (fun _ e ↦ by cases e; exact hr.arity) h.symm,
    fun s l' T b hs h ↦ by
      obtain ⟨rfl, -⟩ :=
        RuleSet.DefEq.mkApp_const_inj (as := [A, C]) (as' := [T, b]) hr.arity hs.arity h
      exact hs.ne_ref hr rfl,
    fun j l' T₁ T₂ hj h ↦ by
      obtain ⟨rfl, -⟩ :=
        RuleSet.DefEq.mkApp_const_inj (as := [A, C]) (as' := [T₁, T₂]) hr.arity hj.arity h
      exact hj.ne_ref hr rfl⟩

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

/-- A type joinable with an inert type is inert. -/
theorem congr {X X' : Term} (h : Inert E S X) (hX : S.DefEq X X') : Inert E S X' :=
  ⟨fun A B h' ↦ h.1 A B (hX.trans hS hL h'), fun A B h' ↦ h.2.1 A B (hX.trans hS hL h'),
    fun R w hR h' ↦ h.2.2.1 R w hR (hX.trans hS hL h'),
    fun s l T b hs h' ↦ h.2.2.2.1 s l T b hs (hX.trans hS hL h'),
    fun j l A B hj h' ↦ h.2.2.2.2 j l A B hj (hX.trans hS hL h')⟩

end Inert

/-! ### Observations of proofs -/

/-- `ObsProof E S U k1 Γ u X P k`: observing the term `u` at the type `X` along the path `P`, in the
context `Γ`, reaches a term whose type is joinable with a type formed at the observable sort `k`.
The steps are those of `ObsSort`; at a singleton the observation passes to the type the
singleton is formed over, and an observation that steps at a join is one at a join target above
the join that is not itself a join (`up`). -/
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
  | proj {u X R A : Term} {l : Name} {w : Level} {P : List ObsStep} {k : Level} :
      S.DefEq X R → R.IsRecTy w → recFieldType? u l R = some A →
      ObsProof E S U k1 Γ (proj u l) A P k → ObsProof E S U k1 Γ u X (.proj l :: P) k
  | sing {u X T b : Term} {s : Name} {l : Level} {P : List ObsStep} {k : Level} :
      S.DefEq X (mkSing s l T b) → E.KGSing S s → l.WF U →
      Chk E S U k1 Γ T (sort (.succ l)) → Chk E S U k1 Γ b T →
      ObsProof E S U k1 Γ u T P k → ObsProof E S U k1 Γ u X P k
  | up {u X V T₁ T₂ : Term} {j : Name} {l : Level} {st : ObsStep} {P : List ObsStep}
      {k : Level} :
      S.DefEq X (mkJoin j l T₁ T₂) → E.KGJoin S j → E.IsJoinTarget S V → NotJoin E S V →
      SubK E S U k1 Γ X V → ObsProof E S U k1 Γ u V (st :: P) k →
      ObsProof E S U k1 Γ u X (st :: P) k

namespace ObsProof

/-- An observation at an inert type ends at once, at the universe of the type. -/
theorem inert {Γ : Ctx} {u X : Term} {P : List ObsStep} {k : Level}
    (h : ObsProof E S U k1 Γ u X P k) (hX : Inert E S X) :
    P = [] ∧ UnivOf E S U k1 Γ X k := by
  cases h with
  | nil hU => exact ⟨rfl, hU⟩
  | app hX₀ _ _ _ => exact absurd hX₀ (hX.1 _ _)
  | fst hX₀ _ => exact absurd hX₀ (hX.2.1 _ _)
  | snd hX₀ _ => exact absurd hX₀ (hX.2.1 _ _)
  | proj hX₀ hR _ _ => exact absurd hX₀ (hX.2.2.1 _ _ hR)
  | sing hX₀ hs _ _ _ _ => exact absurd hX₀ (hX.2.2.2.1 _ _ _ _ hs)
  | up hX₀ hj _ _ _ _ => exact absurd hX₀ (hX.2.2.2.2 _ _ _ _ hj)

/-- No observation at an inert type steps. -/
theorem not_inert {Γ : Ctx} {u X : Term} {st : ObsStep} {P : List ObsStep} {k : Level}
    (h : ObsProof E S U k1 Γ u X (st :: P) k) (hX : Inert E S X) : False :=
  absurd (h.inert hX).1 (List.cons_ne_nil _ _)

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

/-- An observation that ends at once is at a type formed at a universe that is zero together with
the one reached: a singleton is formed at the universe of the type it is formed over. -/
theorem nil_univ (hJ : SortJoin E S U k1) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {u X : Term}
    {k : Level} (h : ObsProof E S U k1 Γ u X [] k) :
    ∃ k₀, UnivOf E S U k1 Γ X k₀ ∧ k₀.ZEq k := by
  generalize hP : ([] : List ObsStep) = P at h
  induction h with
  | nil hU => exact ⟨_, hU, .refl _⟩
  | app => cases hP
  | fst => cases hP
  | snd => cases hP
  | proj => cases hP
  | sing hX₀ hs hl hT hb _ ih =>
    obtain ⟨k₁, hU₁, hk₁⟩ := ih hP
    obtain ⟨D, m, hD, hDm, hmℓ⟩ := Chk.inf_sort_le hS hL hT (RuleSet.DefEq.refl _) hl
    have hz := (UnivOf.of_typeSort hD hDm).zeq hS hL hJ hΓ hU₁ (RuleSet.DefEq.refl _)
    exact ⟨_, (UnivOf.of_inf (Inf.mkSing_sort hS hL hs hl hT hb)
      (RuleSet.DefEq.refl _)).congr hS hL hX₀.symm,
      (Level.ZEq.of_cumLe hmℓ).symm.trans (hz.trans hk₁)⟩
  | up => cases hP

/-- An observation at a join target reaches a universe that is not `Prop`: graph data is formed
at a universe above `Prop`, the fields of a record type of graph data are graph data, and so is
the type a singleton of graph data is formed over. -/
theorem data_zeq (hJ : SortJoin E S U k1) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {u X : Term}
    {P : List ObsStep} {k : Level} (h : ObsProof E S U k1 Γ u X P k)
    (hX : E.IsJoinTarget S X) : k.ZEq (.succ .zero) := by
  induction h with
  | nil hU =>
    obtain ⟨Y, D, hXY, hY, hD⟩ := hU
    obtain ⟨hXR, hR⟩ := hX
    exact hJ.data hΓ hY hD (hXY.symm.trans hS hL hXR) hR
  | app hX₀ _ _ _ _ => exact absurd hX₀ (hX.ne_pi hS hL)
  | fst hX₀ _ _ => exact absurd hX₀ (hX.ne_sigma hS hL)
  | snd hX₀ _ _ => exact absurd hX₀ (hX.ne_sigma hS hL)
  | proj hX₀ hR hf _ ih => exact ih (hX.recField hS hL hX₀ hR hf)
  | sing hX₀ hs _ _ _ _ ih => exact ih (hX.sing_inv hS hL hs hX₀)
  | up _ _ hV _ _ _ ih => exact ih hV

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
    obtain ⟨k₀, hU', hk₀⟩ := h'.nil_univ hS hL hJ hΓ
    exact (hX₀.zeq hS hL hJ hΓ hU' hX).trans hk₀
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
      | proj => exact (hpar : False).elim
      | sing hX₀' hs' _ _ _ _ =>
        exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
          (RuleSet.DefEq.mkSing_ne_former hs'.arity rfl nofun nofun)
      | up hX₀' hj' _ _ _ _ =>
        exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
          (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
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
      | proj => exact (hpar : False).elim
      | sing hX₀' hs' _ _ _ _ =>
        exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
          (RuleSet.DefEq.mkSing_ne_former hs'.arity rfl nofun nofun)
      | up hX₀' hj' _ _ _ _ =>
        exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
          (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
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
      | proj => exact (hpar : False).elim
      | sing hX₀' hs' _ _ _ _ =>
        exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
          (RuleSet.DefEq.mkSing_ne_former hs'.arity rfl nofun nofun)
      | up hX₀' hj' _ _ _ _ =>
        exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
          (RuleSet.DefEq.mkJoin_ne_former hj'.arity rfl nofun nofun)
  | proj hX₀ hR hf _ ih =>
    cases hP with
    | cons hpar hP =>
      cases h' with
      | proj hX₀' hR' hf' hrest' =>
        have hleq : _ = _ := hpar
        subst hleq
        have hRR' := (hX₀.symm.trans hS hL hX).trans hS hL hX₀'
        have hAA' := RuleSet.DefEq.recFieldType? hu hR hR' hRR' hf hf'
        exact ih hrest' (RuleSet.DefEq.proj _ hu) hAA' hP
      | app => exact (hpar : False).elim
      | fst => exact (hpar : False).elim
      | snd => exact (hpar : False).elim
      | sing hX₀' hs' _ _ _ _ =>
        exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
          (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun (fun _ ↦ nofun)
            (fun _ e ↦ by cases e; exact hs'.arity))
      | up hX₀' hj' _ _ _ _ =>
        exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
          (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun (fun _ ↦ nofun)
            (fun _ e ↦ by cases e; exact hj'.arity))
  | sing hX₀ hs hl hT hb hin ih =>
    cases h' with
    | nil hX₀' =>
      cases hP
      obtain ⟨k₀, hU, hk₀⟩ := (ObsProof.sing hX₀ hs hl hT hb hin).nil_univ hS hL hJ hΓ
      exact hk₀.symm.trans (hU.zeq hS hL hJ hΓ hX₀' hX)
    | app hX₀' _ _ _ =>
      exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
        (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
    | fst hX₀' _ =>
      exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
        (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
    | snd hX₀' _ =>
      exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
        (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
    | proj hX₀' hR' _ _ =>
      exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
        (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR' rfl nofun (fun _ ↦ nofun)
          (fun _ e ↦ by cases e; exact hs.arity))
    | sing hX₀' hs' _ _ _ hin' =>
      obtain ⟨hTT', -⟩ :=
        RuleSet.DefEq.mkSing_inj hs.arity hs'.arity ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
      exact ih hin' hu hTT' hP
    | up hX₀' hj' _ _ _ _ =>
      exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
        (RuleSet.DefEq.mkJoin_ne_mkSing hj' hs hj'.arity hs.arity)
  | up hX₀ hj hV _ _ hin _ =>
    -- an observation that steps at a join: both sides are at join targets, above `Prop`
    cases h' with
    | nil => cases hP
    | app hX₀' _ _ _ =>
      exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
        (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
    | fst hX₀' _ =>
      exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
        (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
    | snd hX₀' _ =>
      exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
        (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
    | proj hX₀' hR' _ _ =>
      exact absurd (hX₀'.symm.trans hS hL (hX.symm.trans hS hL hX₀))
        (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR' rfl nofun (fun _ ↦ nofun)
          (fun _ e ↦ by cases e; exact hj.arity))
    | sing hX₀' hs' _ _ _ _ =>
      exact absurd ((hX₀.symm.trans hS hL hX).trans hS hL hX₀')
        (RuleSet.DefEq.mkJoin_ne_mkSing hj hs' hj.arity hs'.arity)
    | up _ _ hV' _ _ hin' =>
      exact (hin.data_zeq hS hL hJ hΓ hV).trans (hin'.data_zeq hS hL hJ hΓ hV').symm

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
  | proj hX₀ hR hf _ ih =>
    obtain ⟨A', hf', hAA'⟩ :=
      RuleSet.DefEq.recFieldType?_exists hu hR hR (RuleSet.DefEq.refl _) hf
    exact .proj (hX.symm.trans hS hL hX₀) hR hf' (ih (RuleSet.DefEq.proj _ hu) hAA')
  | sing hX₀ hs hl hT hb _ ih =>
    exact .sing (hX.symm.trans hS hL hX₀) hs hl hT hb (ih hu (RuleSet.DefEq.refl _))
  | up hX₀ hj hV hVn hsub _ ih =>
    exact .up (hX.symm.trans hS hL hX₀) hj hV hVn (SubK.defEq_left hS hL hsub hX)
      (ih hu (RuleSet.DefEq.refl _))

/-- An observation at a `Π`-type ends at once or steps along an application, to the instance of
the codomain. -/
theorem pi_inv {Γ : Ctx} {u X A B : Term} {P : List ObsStep} {k : Level}
    (h : ObsProof E S U k1 Γ u X P k) (hX : S.DefEq X (pi A B)) :
    (P = [] ∧ UnivOf E S U k1 Γ X k) ∨ ∃ A' c P₁, P = .app c :: P₁ ∧ Chk E S U k1 Γ c A' ∧
      SubK E S U k1 Γ A' A ∧ ObsProof E S U k1 Γ (Term.app u c) (B.inst c) P₁ k := by
  cases h with
  | nil hU => exact Or.inl ⟨rfl, hU⟩
  | app hX₀ hc hcA hrest =>
    obtain ⟨hA, hB⟩ := RuleSet.DefEq.pi_inj (hX₀.symm.trans hS hL hX)
    exact Or.inr ⟨_, _, _, rfl, hc, SubK.defEq_right hS hL hcA hA,
      hrest.congr hS hL (RuleSet.DefEq.refl _) (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl _) 0)⟩
  | fst hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX.symm.trans hS hL hX₀)).elim
  | snd hX₀ _ => exact (RuleSet.DefEq.pi_sigma (hX.symm.trans hS hL hX₀)).elim
  | proj hX₀ hR _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .pi) hR rfl nofun (fun _ ↦ nofun) nofun)
  | sing hX₀ hs _ _ _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | up hX₀ hj _ _ _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)

/-- An observation at a `Σ`-type ends at once or steps along a projection, to the type of the
component. -/
theorem sigma_inv {Γ : Ctx} {u X A B : Term} {P : List ObsStep} {k : Level}
    (h : ObsProof E S U k1 Γ u X P k) (hX : S.DefEq X (sigma A B)) :
    (P = [] ∧ UnivOf E S U k1 Γ X k) ∨
      (∃ P₁, P = .fst :: P₁ ∧ ObsProof E S U k1 Γ (Term.fst u) A P₁ k) ∨
      ∃ P₁, P = .snd :: P₁ ∧ ObsProof E S U k1 Γ (Term.snd u) (B.inst (Term.fst u)) P₁ k := by
  cases h with
  | nil hU => exact Or.inl ⟨rfl, hU⟩
  | app hX₀ _ _ _ => exact (RuleSet.DefEq.pi_sigma (hX₀.symm.trans hS hL hX)).elim
  | fst hX₀ hrest =>
    obtain ⟨hA, -⟩ := RuleSet.DefEq.sigma_inj (hX₀.symm.trans hS hL hX)
    exact Or.inr (Or.inl ⟨_, rfl, hrest.congr hS hL (RuleSet.DefEq.refl _) hA⟩)
  | snd hX₀ hrest =>
    obtain ⟨-, hB⟩ := RuleSet.DefEq.sigma_inj (hX₀.symm.trans hS hL hX)
    exact Or.inr (Or.inr ⟨_, rfl, hrest.congr hS hL (RuleSet.DefEq.refl _)
      (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl _) 0)⟩)
  | proj hX₀ hR _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .sigma) hR rfl nofun (fun _ ↦ nofun) nofun)
  | sing hX₀ hs _ _ _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | up hX₀ hj _ _ _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)

/-- An observation at a record type ends at once or steps along a projection at one of its
labels, to the type of the field. -/
theorem recTy_inv {Γ : Ctx} {u X R : Term} {w : Level} {P : List ObsStep} {k : Level}
    (h : ObsProof E S U k1 Γ u X P k) (hX : S.DefEq X R) (hR : R.IsRecTy w) :
    (P = [] ∧ UnivOf E S U k1 Γ X k) ∨ ∃ l A P₁, P = .proj l :: P₁ ∧
      recFieldType? u l R = some A ∧ ObsProof E S U k1 Γ (Term.proj u l) A P₁ k := by
  cases h with
  | nil hU => exact Or.inl ⟨rfl, hU⟩
  | app hX₀ _ _ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .pi) hR rfl nofun (fun _ ↦ nofun) nofun)
  | fst hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .sigma) hR rfl nofun (fun _ ↦ nofun) nofun)
  | snd hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .sigma) hR rfl nofun (fun _ ↦ nofun) nofun)
  | proj hX₀ hR' hf hrest =>
    obtain ⟨A, hfA, hAA⟩ := RuleSet.DefEq.recFieldType?_exists (RuleSet.DefEq.refl u) hR' hR
      (hX₀.symm.trans hS hL hX) hf
    exact Or.inr ⟨_, A, _, rfl, hfA, hrest.congr hS hL (RuleSet.DefEq.refl _) hAA⟩
  | sing hX₀ hs _ _ _ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hs.arity))
  | up hX₀ hj _ _ _ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hj.arity))

/-- The label of a projection step at a record type is a label of the type. -/
theorem proj_label {Γ : Ctx} {u X R : Term} {w : Level} {l : Name} {P : List ObsStep}
    {k : Level} (h : ObsProof E S U k1 Γ u X (.proj l :: P) k) (hX : S.DefEq X R)
    (hR : R.IsRecTy w) : l ∈ R.recLabels := by
  rcases h.recTy_inv hS hL hX hR with ⟨hP, -⟩ | ⟨l', A, P₁, hP, hf, -⟩
  · cases hP
  · obtain ⟨hl, -⟩ := List.cons.inj hP
    cases hl
    exact (Term.recFieldType?_isSome_iff u l R).1 (by rw [hf]; rfl)

/-- An observation of a type ends at once, at a universe that is not `Prop`. -/
theorem sort_zeq (hJ : SortJoin E S U k1) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {u X : Term}
    {P : List ObsStep} {k ℓ : Level} (h : ObsProof E S U k1 Γ u X P k)
    (hX : S.DefEq X (Term.sort ℓ)) (hℓ : ℓ.WF U) : k.ZEq (.succ ℓ) :=
  (h.inert ((Inert.sort ℓ).congr hS hL hX.symm)).2.sort hS hL hJ hΓ hX hℓ

/-- An observation of a term of an identity type ends at once, at `Prop`. -/
theorem ident_zeq (hJ : SortJoin E S U k1) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ)
    {u X A a b : Term} {P : List ObsStep} {k : Level} (h : ObsProof E S U k1 Γ u X P k)
    (hX : S.DefEq X (Term.ident A a b)) (hid : UnivOf E S U k1 Γ (Term.ident A a b) .zero) :
    k.ZEq .zero :=
  (h.inert ((Inert.ident A a b).congr hS hL hX.symm)).2.zeq hS hL hJ hΓ hid hX

/-- An observation of a class at `Class` ends at once, at a universe that is not `Prop`. -/
theorem cls_inv (hJ : SortJoin E S U k1) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {u X : Term}
    {c : Name} {P : List ObsStep} {k : Level} (h : ObsProof E S U k1 Γ u X P k)
    (hX : S.DefEq X (const c [])) (hc : E.KGCls S c) :
    P = [] ∧ k.ZEq (.succ (.succ .zero)) := by
  obtain ⟨hP, hU⟩ := h.inert ((Inert.cls hc).congr hS hL hX.symm)
  exact ⟨hP, hU.zeq hS hL hJ hΓ (UnivOf.const_cls hc.type?) hX⟩

/-- An observation of a record at the empty record type ends at once, at a universe that is not
`Prop`. -/
theorem recEmpty_zeq (hJ : SortJoin E S U k1) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {u X : Term}
    {w : Level} {P : List ObsStep} {k : Level} (h : ObsProof E S U k1 Γ u X P k)
    (hk : k1 = true) (hX : S.DefEq X (recEmpty w)) (hw : w.WF U) :
    k.ZEq (.succ (.succ w)) := by
  rcases h.recTy_inv hS hL hX (.empty w) with ⟨-, hU⟩ | ⟨l, A, P₁, -, hf, -⟩
  · exact hU.zeq hS hL hJ hΓ (.of_inf (.recEmptyF hk hw) (RuleSet.DefEq.refl _)) hX
  · simp [Term.recFieldType?, Term.recFieldTypeAux] at hf

/-- An observation at a singleton passes to the type the singleton is formed over, along the
same path, reaching a universe that is zero together with the original. -/
theorem sing_inv (hJ : SortJoin E S U k1) {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ)
    {u X T b : Term} {s : Name} {l : Level} {P : List ObsStep} {k : Level}
    (h : ObsProof E S U k1 Γ u X P k) (hX : S.DefEq X (mkSing s l T b)) (hs : E.KGSing S s)
    (hl : l.WF U) (hT : Chk E S U k1 Γ T (sort (.succ l))) (hb : Chk E S U k1 Γ b T) :
    ∃ m, ObsProof E S U k1 Γ u T P m ∧ m.ZEq k := by
  cases h with
  | nil hU =>
    obtain ⟨D, m, hD, hDm, hmℓ⟩ := Chk.inf_sort_le hS hL hT (RuleSet.DefEq.refl _) hl
    have hk := hU.zeq hS hL hJ hΓ
      (.of_inf (Inf.mkSing_sort hS hL hs hl hT hb) (RuleSet.DefEq.refl _)) hX
    exact ⟨m, .nil (.of_typeSort hD hDm), (Level.ZEq.of_cumLe hmℓ).trans hk.symm⟩
  | app hX₀ _ _ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | fst hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | snd hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkSing_ne_former hs.arity rfl nofun nofun)
  | proj hX₀ hR _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hs.arity))
  | sing hX₀ hs' _ _ _ hin =>
    obtain ⟨hTT, -⟩ :=
      RuleSet.DefEq.mkSing_inj hs'.arity hs.arity (hX₀.symm.trans hS hL hX)
    exact ⟨k, hin.congr hS hL (RuleSet.DefEq.refl _) hTT, .refl _⟩
  | up hX₀ hj _ _ _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.mkJoin_ne_mkSing hj hs hj.arity hs.arity)

/-- An observation that steps is at a type that is not a join, or is one at a join target above
the type that is not a join. -/
theorem up_or_notJoin {Γ : Ctx} {u X : Term} {st : ObsStep} {P : List ObsStep} {k : Level}
    (h : ObsProof E S U k1 Γ u X (st :: P) k) :
    (∃ V, E.IsJoinTarget S V ∧ NotJoin E S V ∧ SubK E S U k1 Γ X V ∧
      ObsProof E S U k1 Γ u V (st :: P) k) ∨ NotJoin E S X := by
  cases h with
  | app hX₀ _ _ _ =>
    refine Or.inr fun j _ _ _ hj h ↦ ?_
    exact absurd (h.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | fst hX₀ _ =>
    refine Or.inr fun j _ _ _ hj h ↦ ?_
    exact absurd (h.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | snd hX₀ _ =>
    refine Or.inr fun j _ _ _ hj h ↦ ?_
    exact absurd (h.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | proj hX₀ hR _ _ =>
    refine Or.inr fun j _ _ _ hj h ↦ ?_
    exact absurd (hX₀.symm.trans hS hL h)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const j) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hj.arity))
  | sing hX₀ hs _ _ _ _ =>
    refine Or.inr fun j _ _ _ hj h ↦ ?_
    exact absurd (h.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkJoin_ne_mkSing hj hs hj.arity hs.arity)
  | up _ _ hV hVn hsub hin => exact Or.inl ⟨_, hV, hVn, hsub, hin⟩

end ObsProof

/-! ### Singletons over a type -/

/-- `SingOver E S U k1 Γ G X C`: the type `C` is joinable with `X`, or, where `G` holds, is a
singleton formed, through a number of layers, over a type joinable with `X`. These are the types
inferred by the subject of an observation as subsumption passes through `Sing-Sub`, where `G`
records that the type on the right of the subsumption is a graph type. -/
inductive SingOver (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (G : Prop)
    (X : Term) : Term → Prop
  | here {C : Term} : S.DefEq C X → SingOver E S U k1 Γ G X C
  | layer {C T b : Term} {s : Name} {l : Level} : G → S.DefEq C (mkSing s l T b) →
      E.KGSing S s → l.WF U → Chk E S U k1 Γ T (sort (.succ l)) → Chk E S U k1 Γ b T →
      SingOver E S U k1 Γ G X T → SingOver E S U k1 Γ G X C

namespace SingOver

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

/-- A layer is added at the bottom: a type over a singleton is over the type the singleton is
formed over. -/
theorem push {Γ : Ctx} {G : Prop} {C X T b : Term} {s : Name} {l : Level}
    (h : SingOver E S U k1 Γ G X C) (hG : G) (hX : S.DefEq X (mkSing s l T b))
    (hs : E.KGSing S s) (hl : l.WF U) (hT : Chk E S U k1 Γ T (sort (.succ l)))
    (hb : Chk E S U k1 Γ b T) : SingOver E S U k1 Γ G T C := by
  induction h with
  | here hCX =>
    exact .layer hG (hCX.trans hS hL hX) hs hl hT hb (.here (RuleSet.DefEq.refl _))
  | layer hG' hC hs' hl' hT' hb' _ ih => exact .layer hG' hC hs' hl' hT' hb' ih

/-- A type over a graph type lies below it, by `Sing-Sub` at each layer. -/
theorem sub (hk : k1 = true) {Γ : Ctx} {G : Prop} {C X Y : Term}
    (h : SingOver E S U k1 Γ G X C) (hXY : S.DefEq X Y) (hY : E.IsGraphType S Y) :
    SubK E S U k1 Γ C Y := by
  induction h with
  | here hCX => exact .subConv (hCX.trans hS hL hXY)
  | layer _ hC hs hl hT hb _ ih => exact .subSing hk hC hs hl hT hb hY ih

end SingOver

/-! ### Subsumption from a join -/

private theorem Bidir.joinLeftInvMotive (hS : S.Stable) (hL : S.LevelCompat) {jd : KJudgment}
    (h : Bidir E S U k1 jd) :
    match jd with
    | .sub Γ X V => ∀ {T T₁ T₂ : Term} {j : Name} {l : Level}, k1 = true → E.KGJoin S j →
        l.WF U → Chk E S U k1 Γ T₁ (Term.sort (.succ l)) →
        Chk E S U k1 Γ T₂ (Term.sort (.succ l)) → (T = T₁ ∨ T = T₂) →
        S.DefEq X (mkJoin j l T₁ T₂) → SubK E S U k1 Γ T V
    | _ => True := by
  induction h with
  | subConv hXV =>
    intro T T₁ T₂ j l hk hj hl hT₁ hT₂ hT hX
    exact .subJoinI hk (hXV.symm.trans hS hL hX) hj hl hT₁ hT₂ hT
      (.subConv (RuleSet.DefEq.refl _))
  | subCum hA _ _ _ _ =>
    intro T T₁ T₂ j l _ hj _ _ _ _ hX
    exact absurd (hX.symm.trans hS hL hA)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | subPi _ hA _ _ _ _ _ _ _ _ =>
    intro T T₁ T₂ j l _ hj _ _ _ _ hX
    exact absurd (hX.symm.trans hS hL hA)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | subRec _ hA _ hR₁ _ _ _ _ _ _ _ =>
    intro T T₁ T₂ j l _ hj _ _ _ _ hX
    exact absurd (hA.symm.trans hS hL hX)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) (Inf.mkRecTy_isRecTy hR₁) rfl nofun
        (fun _ ↦ nofun) (fun _ e ↦ by cases e; exact hj.arity))
  | subClassSet _ hA _ hc _ _ =>
    intro T T₁ T₂ j l _ hj _ _ _ _ hX
    exact absurd (hX.symm.trans hS hL hA) (RuleSet.DefEq.mkApp_two_ne_const hj.arity hc.arity)
  | subClassEnt _ hA _ hC =>
    intro T T₁ T₂ j l _ hj _ _ _ _ hX
    exact absurd (hX.symm.trans hS hL hA)
      (RuleSet.DefEq.mkApp_two_ne_const hj.arity hC.arity_class)
  | subClassSub _ hA _ hC =>
    intro T T₁ T₂ j l _ hj _ _ _ _ hX
    exact absurd (hX.symm.trans hS hL hA)
      (RuleSet.DefEq.mkApp_two_ne_const hj.arity hC.arity_left)
  | subClassVar hk' hc _ hXc hD hB ih _ =>
    intro T T₁ T₂ j l hk hj hl hT₁ hT₂ hT hX
    exact .subClassVar hk' hc (ih hk hj hl hT₁ hT₂ hT hX) hXc hD hB
  | @subRef _ _ _ _ _ _ _ _ _ _ cs _ _ hr _ _ hA _ _ _ hcs _ _ _ _ _ _ _ _ _ _ =>
    intro T T₁ T₂ j l _ hj _ _ _ _ hX
    cases cs with
    | nil => exact absurd rfl hcs
    | cons D ds =>
      rw [Term.mkRefs, Term.mkRef_eq_mkApp] at hA
      obtain ⟨rfl, -⟩ := RuleSet.DefEq.mkApp_const_inj (as := [T₁, T₂]) hj.arity hr.arity
        (hX.symm.trans hS hL hA)
      exact absurd rfl (hj.ne_ref hr)
  | subJoinI hk' hB hj' hl' hT₁' hT₂' hT' _ _ _ ih =>
    intro T T₁ T₂ j l hk hj hl hT₁ hT₂ hT hX
    exact .subJoinI hk' hB hj' hl' hT₁' hT₂' hT' (ih hk hj hl hT₁ hT₂ hT hX)
  | subJoinL _ hA hj' _ _ _ _ h₁ h₂ _ _ _ _ =>
    intro T T₁ T₂ j l _ hj _ _ _ hT hX
    obtain ⟨e₁, e₂⟩ := RuleSet.DefEq.mkJoin_inj hj.arity hj'.arity (hX.symm.trans hS hL hA)
    rcases hT with rfl | rfl
    · exact SubK.defEq_left hS hL h₁ e₁.symm
    · exact SubK.defEq_left hS hL h₂ e₂.symm
  | subSing _ hA hs _ _ _ _ _ _ _ _ =>
    intro T T₁ T₂ j l _ hj _ _ _ _ hX
    exact absurd (hX.symm.trans hS hL hA)
      (RuleSet.DefEq.mkJoin_ne_mkSing hj hs hj.arity hs.arity)
  | _ => trivial

/-- A type of a join lies below every type the join lies below: by `Join-I` where the two are
joinable or the type above is a join, and by the premises of `Join-L`. -/
theorem SubK.join_left_inv (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {X V T T₁ T₂ : Term} {j : Name} {l : Level} (hk : k1 = true) (hj : E.KGJoin S j)
    (hl : l.WF U) (hT₁ : Chk E S U k1 Γ T₁ (sort (.succ l)))
    (hT₂ : Chk E S U k1 Γ T₂ (sort (.succ l))) (hT : T = T₁ ∨ T = T₂)
    (hX : S.DefEq X (mkJoin j l T₁ T₂)) (h : SubK E S U k1 Γ X V) : SubK E S U k1 Γ T V :=
  Bidir.joinLeftInvMotive hS hL h hk hj hl hT₁ hT₂ hT hX

/-! ### Observations pass to a type below -/

/-- The passage of an observation to a type below, for paths of length at most `n`: the term
observed is joinable with a subject that infers a type joinable with the type below. -/
def ObsProof.SubPass (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (n : Nat) : Prop :=
  ∀ {Γ : Ctx} {X X' u u₀ C : Term} {P : List ObsStep} {k' : Level}, KWfCtx E S U k1 Γ →
    SubK E S U k1 Γ X X' → P.length ≤ n → S.DefEq u u₀ → Inf E S U k1 Γ u₀ C → S.DefEq C X →
    ObsProof E S U k1 Γ u X' P k' → ∃ k, ObsProof E S U k1 Γ u X P k ∧ k.ZEq k'

/-- The statement of the passage of an observation that steps to a type below, by judgment
shape, for paths of length at most `n`: the subject infers a type over the type below. -/
def KJudgment.ObsProofSubMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (n : Nat) :
    KJudgment → Prop
  | .sub Γ X X' => KWfCtx E S U k1 Γ → NotJoin E S X' →
      ∀ {u u₀ C : Term} {st : ObsStep} {P : List ObsStep} {k' : Level}, P.length < n →
      S.DefEq u u₀ → Inf E S U k1 Γ u₀ C →
      SingOver E S U k1 Γ (E.IsGraphType S X') X C →
      ObsProof E S U k1 Γ u X' (st :: P) k' →
      ∃ k, ObsProof E S U k1 Γ u X (st :: P) k ∧ k.ZEq k'
  | _ => True

/-- An observation that steps at a type that is not a join passes to a type below it along the
same path, reaching a universe that is zero together with the original, given the passage along
shorter paths. No observation steps at a universe, a class, `Entity`, or a refinement, which
leaves the `Π`-case of K₁, `Rec-Sub`, `Sing-Sub`, and `Join-L`. At the `Π`-case the subject is
applied to the argument and the codomains compare at it. At `Rec-Sub` the subject, coerced to the
record type on the left, is projected, and the field types compare at its projections
(`SubK.rec_field_sub`). At `Sing-Sub` the observation on the left passes through the singleton,
over which the type of the subject then lies. At `Join-L` the observation at the join on the
left is the one at the join target on the right (`ObsProof.up`). -/
theorem Bidir.obsProofSubMotive (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {n : Nat} (ihn : ∀ m, m < n → ObsProof.SubPass E S U k1 m) {j : KJudgment}
    (h : Bidir E S U k1 j) : j.ObsProofSubMotive E S U k1 n := by
  induction h with
  | subConv hXX' =>
    intro _ _ u u₀ C st P k' _ _ _ _ hobs
    exact ⟨k', hobs.congr hS hL (RuleSet.DefEq.refl _) hXX'.symm, .refl _⟩
  | subCum _ hX' _ _ _ =>
    intro _ _ u u₀ C st P k' _ _ _ _ hobs
    exact (hobs.not_inert ((Inert.sort _).congr hS hL hX'.symm)).elim
  | subClassSet _ _ hX' _ _ _ =>
    intro _ _ u u₀ C st P k' _ _ _ _ hobs
    exact (hobs.not_inert ((Inert.sort _).congr hS hL hX'.symm)).elim
  | @subPi Γ X X' A₁ B₁ A₂ B₂ ℓ ℓ' hk hX hX' hP₁ hP₂ hdom hs₂ _ _ _ =>
    intro hΓ hnj u u₀ C st P k' hlen huu₀ hu₀ hC hobs
    -- a layer would make the `Π`-type on the right a graph type
    have hCX : S.DefEq C X := by
      cases hC with
      | here h => exact h
      | layer hG _ _ _ _ _ _ => exact absurd hX' (hG.ne_pi hS hL)
    obtain ⟨hA₁K, -, -⟩ := Inf.pi_inv hP₁
    obtain ⟨hA₂K, -, -⟩ := Inf.pi_inv hP₂
    rcases hobs.pi_inv hS hL hX' with ⟨hnil, -⟩ | ⟨A', c, P₁, hP, hc, hcA, hrest⟩
    · cases hnil
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hP
      -- the argument, annotated by the type it checks against and then by the domain
      have ht := Chk.inf_ann (hA₂K.chkSub (Chk.inf_ann hc) hcA)
      have hct : S.DefEq c (ann (ann c A') A₂) := RuleSet.DefEq.of_erase_eq rfl
      have hsubj : Inf E S U k1 Γ (Term.app u₀ (ann (ann c A') A₂))
          (B₁.inst (ann (ann (ann c A') A₂) A₁)) :=
        .infApp hu₀ (hCX.trans hS hL hX) hP₁ (hA₁K.chkSub ht (.subConv hdom.symm))
      have hrest' := hrest.congr hS hL (RuleSet.DefEq.app (RuleSet.DefEq.refl u) hct)
        (RuleSet.DefEq.inst (RuleSet.DefEq.refl B₂) hct 0)
      obtain ⟨k, hobs₁, hk⟩ := ihn _ hlen hΓ (SubK.subst₀ hE hs₂ ht) (Nat.le_refl _)
        (RuleSet.DefEq.app huu₀ (RuleSet.DefEq.refl _)) hsubj
        (RuleSet.DefEq.inst (RuleSet.DefEq.refl B₁) (RuleSet.DefEq.of_red (.annE _ _)) 0) hrest'
      exact ⟨k, .app hX hc (SubK.defEq_right hS hL hcA hdom.symm)
        (hobs₁.congr hS hL (RuleSet.DefEq.app (RuleSet.DefEq.refl u) hct.symm)
          (RuleSet.DefEq.inst (RuleSet.DefEq.refl B₁) hct.symm 0)), hk⟩
  | @subRec Γ X X' w w' fs fs' hk hX hX' hR₁ hR₂ hww hsub_lbl hfields _ _ _ =>
    intro hΓ hnj u u₀ C st P k' hlen huu₀ hu₀ hC hobs
    have hR₁s := Inf.mkRecTy_isRecTy hR₁
    have hR₂s := Inf.mkRecTy_isRecTy hR₂
    rcases hobs.recTy_inv hS hL hX' hR₂s with ⟨hnil, -⟩ | ⟨l, A, P₁, hP, hf, hrest⟩
    · cases hnil
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hP
      -- the subject, coerced to the record type on the left
      have hw : w.WF U := Inf.recTy_wf hR₁s hR₁
      have ht₀ : Inf E S U k1 Γ (ann u₀ (mkRecTy w fs)) (mkRecTy w fs) :=
        Chk.inf_ann (KType.chkSub ⟨_, _, hR₁, .sort (RuleSet.DefEq.refl _) hw⟩ hu₀
          (hC.sub hS hL hk hX (.recTy (RuleSet.DefEq.refl _) hR₁s)))
      have ht₀u : S.DefEq (ann u₀ (mkRecTy w fs)) u :=
        (RuleSet.DefEq.of_red (.annE _ _)).trans hS hL huu₀.symm
      obtain ⟨B₀, hB₀, hsubB⟩ := SubK.rec_field_sub hE hS hL ht₀ ht₀u hR₁s hR₂s
        (.subRec hk (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) hR₁ hR₂ hww hsub_lbl hfields)
        hf
      obtain ⟨k, hobs₁, hk⟩ := ihn _ hlen hΓ hsubB (Nat.le_refl _)
        (RuleSet.DefEq.proj l ht₀u.symm) (.infProj hk ht₀ (RuleSet.DefEq.refl _) hR₁ hR₁s hB₀)
        (RuleSet.DefEq.refl _) hrest
      obtain ⟨B, hB, hBB⟩ := RuleSet.DefEq.recFieldType?_exists ht₀u hR₁s hR₁s
        (RuleSet.DefEq.refl _) hB₀
      exact ⟨k, .proj hX hR₁s hB (hobs₁.congr hS hL (RuleSet.DefEq.refl _) hBB), hk⟩
  | subClassEnt _ _ hX' hC =>
    intro _ _ u u₀ C st P k' _ _ _ _ hobs
    exact (hobs.not_inert ((Inert.of_const hC.arity_entity).congr hS hL hX'.symm)).elim
  | subClassSub _ _ hX' hC =>
    intro _ _ u u₀ C st P k' _ _ _ _ hobs
    exact (hobs.not_inert ((Inert.of_const hC.arity_right).congr hS hL hX'.symm)).elim
  | subClassVar _ hc _ _ _ hX' _ _ =>
    intro _ _ u u₀ C st P k' _ _ _ _ hobs
    exact (hobs.not_inert ((Inert.of_const hc.arity_entity).congr hS hL hX'.symm)).elim
  | @subRef _ _ _ _ _ _ _ _ _ _ _ cs' _ hr _ _ _ hX' _ _ _ hcs' _ _ _ _ _ _ _ _ _ =>
    intro _ _ u u₀ C st P k' _ _ _ _ hobs
    cases cs' with
    | nil => exact absurd rfl hcs'
    | cons D ds =>
      rw [Term.mkRefs] at hX'
      exact (hobs.not_inert ((Inert.of_ref hr).congr hS hL hX'.symm)).elim
  | subJoinI _ hX' hj _ _ _ _ _ _ _ _ =>
    intro _ hnj u u₀ C st P k' _ _ _ _ _
    exact absurd hX' (hnj _ _ _ _ hj)
  | subJoinL hk hX hj hl hT₁ hT₂ hX' h₁ h₂ _ _ _ _ =>
    intro _ hnj u u₀ C st P k' _ _ _ _ hobs
    exact ⟨k', .up hX hj hX' hnj (.subJoinL hk hX hj hl hT₁ hT₂ hX' h₁ h₂) hobs, .refl _⟩
  | subSing hk hX hs hl hT hb hG _ _ _ ih =>
    intro hΓ hnj u u₀ C st P k' hlen huu₀ hu₀ hC hobs
    obtain ⟨k, hobs₁, hk⟩ := ih hΓ hnj hlen huu₀ hu₀ (hC.push hS hL hG hX hs hl hT hb) hobs
    exact ⟨k, .sing hX hs hl hT hb hobs₁, hk⟩
  | _ => trivial

namespace ObsProof

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

/-- The passage of an observation to a type below, along paths of any length. Where the
observation ends at once the universes of the two types are compared (`SubK.univ_zeq`); where it
steps at a join, it is one at a join target above the join, below which the type on the left
lies by transitivity (`SubK.trans`). -/
theorem subPass (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hJ : SortJoin E S U k1) (n : Nat) :
    SubPass E S U k1 n := by
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    intro Γ X X' u u₀ C P k' hΓ hsub hlen huu₀ hu₀ hCX hobs
    cases P with
    | nil =>
      obtain ⟨k₀, hU', hk₀⟩ := hobs.nil_univ hS hL hJ hΓ
      obtain ⟨k, hUC⟩ := UnivOf.of_ktype (Inf.valid hE hK hS hL hΓ hu₀)
      have hU := hUC.congr hS hL hCX
      exact ⟨k, .nil hU, (SubK.univ_zeq hS hL hJ hΓ hsub hU hU').trans hk₀⟩
    | cons st P =>
      -- an observation at a join target above a join passes along the composed subsumption
      rcases hobs.up_or_notJoin hS hL with ⟨V, -, hVn, hsubV, hobsV⟩ | hnj
      · exact Bidir.obsProofSubMotive hE hS hL ihn (SubK.trans hE hS hL hsub hsubV) hΓ hVn
          (Nat.lt_of_succ_le hlen) huu₀ hu₀ (.here hCX) hobsV
      · exact Bidir.obsProofSubMotive hE hS hL ihn hsub hΓ hnj (Nat.lt_of_succ_le hlen) huu₀
          hu₀ (.here hCX) hobs

/-- An observation of a term at a type passes to a type below it that the term infers, along the
same path, reaching a universe that is zero together with the original. -/
theorem sub (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hJ : SortJoin E S U k1) {Γ : Ctx}
    (hΓ : KWfCtx E S U k1 Γ) {u X X' : Term} {P : List ObsStep} {k' : Level}
    (hsub : SubK E S U k1 Γ X X') (hu : Inf E S U k1 Γ u X)
    (h : ObsProof E S U k1 Γ u X' P k') : ∃ k, ObsProof E S U k1 Γ u X P k ∧ k.ZEq k' :=
  subPass hS hL hE hK hJ P.length hΓ hsub (Nat.le_refl _) (RuleSet.DefEq.refl _) hu
    (RuleSet.DefEq.refl _) h

/-- An observation at a join of a term checked against one of its types passes to that type,
along the same path, reaching a universe that is zero together with the original. Where the
observation steps, it is one at a join target above the join, below which the type lies
(`SubK.join_left_inv`). -/
theorem join_inv (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hJ : SortJoin E S U k1) {Γ : Ctx}
    (hΓ : KWfCtx E S U k1 Γ) {u X T T₁ T₂ : Term} {j : Name} {l : Level} {P : List ObsStep}
    {k : Level} (h : ObsProof E S U k1 Γ u X P k) (hk : k1 = true)
    (hX : S.DefEq X (mkJoin j l T₁ T₂)) (hj : E.KGJoin S j) (hl : l.WF U)
    (hT₁ : Chk E S U k1 Γ T₁ (sort (.succ l))) (hT₂ : Chk E S U k1 Γ T₂ (sort (.succ l)))
    (hT : T = T₁ ∨ T = T₂) (hu : Chk E S U k1 Γ u T) :
    ∃ m, ObsProof E S U k1 Γ u T P m ∧ m.ZEq k := by
  cases h with
  | nil hU =>
    have hTc := Term.of_eq_or (P := fun Y ↦ Chk E S U k1 Γ Y (sort (.succ l))) hT hT₁ hT₂
    obtain ⟨D, m, hD, hDm, hmℓ⟩ := Chk.inf_sort_le hS hL hTc (RuleSet.DefEq.refl _) hl
    have hk' := hU.zeq hS hL hJ hΓ
      (.of_inf (Inf.mkJoin_sort hj hl hT₁ hT₂) (RuleSet.DefEq.refl _)) hX
    exact ⟨m, .nil (.of_typeSort hD hDm), (Level.ZEq.of_cumLe hmℓ).trans hk'.symm⟩
  | app hX₀ _ _ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | fst hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | snd hX₀ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkJoin_ne_former hj.arity rfl nofun nofun)
  | proj hX₀ hR _ _ =>
    exact absurd (hX₀.symm.trans hS hL hX)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hj.arity))
  | sing hX₀ hs _ _ _ _ =>
    exact absurd (hX.symm.trans hS hL hX₀)
      (RuleSet.DefEq.mkJoin_ne_mkSing hj hs hj.arity hs.arity)
  | up _ _ _ _ hsubV hin =>
    have hTV := SubK.join_left_inv hS hL hk hj hl hT₁ hT₂ hT hX hsubV
    exact subPass hS hL hE hK hJ _ hΓ hTV (Nat.le_refl _)
      (RuleSet.DefEq.of_red (.annE _ _)).symm (Chk.inf_ann hu) (RuleSet.DefEq.refl _) hin

end ObsProof

/-! ### Checked cores -/

/-- `W` is neither a singleton nor a join. -/
def NotSingJoin (E : Env) (S : RuleSet) (W : Term) : Prop :=
  (∀ {s : Name} {l : Level} {X b : Term}, E.KGSing S s → ¬ S.DefEq W (mkSing s l X b)) ∧
    ∀ {j : Name} {l : Level} {X Y : Term}, E.KGJoin S j → ¬ S.DefEq W (mkJoin j l X Y)

namespace NotSingJoin

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

/-- A type joinable with a former that is not a constant is neither a singleton nor a join. -/
theorem of_head {W T : Term} {hd : Head} (hW : S.DefEq W T) (hT : head? T = some hd)
    (hc : ∀ c, hd ≠ .const c) : NotSingJoin E S W :=
  ⟨fun hs h ↦ RuleSet.DefEq.mkSing_ne_former hs.arity hT (hc _)
      (fun c' e ↦ absurd e (hc c')) (h.symm.trans hS hL hW),
    fun hj h ↦ RuleSet.DefEq.mkJoin_ne_former hj.arity hT (hc _)
      (fun c' e ↦ absurd e (hc c')) (h.symm.trans hS hL hW)⟩

/-- A type joinable with a record type is neither a singleton nor a join. -/
theorem of_recTy {W R : Term} {w : Level} (hW : S.DefEq W R) (hR : R.IsRecTy w) :
    NotSingJoin E S W := by
  refine ⟨fun {s l X b} hs h ↦ ?_, fun {j l X Y} hj h ↦ ?_⟩
  · exact absurd (hW.symm.trans hS hL h)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const s) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hs.arity))
  · exact absurd (hW.symm.trans hS hL h)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const j) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hj.arity))

/-- A type joinable with `Class` is neither a singleton nor a join. -/
theorem of_cls {W : Term} {c : Name} (hW : S.DefEq W (const c [])) (hc : E.KGCls S c) :
    NotSingJoin E S W :=
  ⟨fun hs h ↦ RuleSet.DefEq.mkApp_two_ne_const hs.arity hc.arity (h.symm.trans hS hL hW),
    fun hj h ↦ RuleSet.DefEq.mkApp_two_ne_const hj.arity hc.arity (h.symm.trans hS hL hW)⟩

end NotSingJoin

/-- The layers of `Sing-I` and of `Join-I` in checking at the top of a checking derivation strip
off, as an observation at a singleton passes to the type it is formed over and an observation at
a join to the type of the join the term checks against (`ObsProof.join_inv`): the derivation
that remains is by another rule, so that the term infers a type below the type it checks
against, or that type is neither a singleton nor a join. -/
theorem ObsProof.strip (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) (hJ : SortJoin E S U k1) {Θ Γ₀ : Ctx} (hΓ₀ : KWfCtx E S U k1 Γ₀)
    {es : List Term} (hes : KArgsInf E S U k1 Γ₀ Θ es) {t W : Term} {P : List ObsStep}
    {k : Level} (hW : Chk E S U k1 (Θ ++ Γ₀) t W)
    (hobs : ObsProof E S U k1 Γ₀ (instRevAt t es 0) (instRevAt W es 0) P k) :
    ∃ W' k', Chk E S U k1 (Θ ++ Γ₀) t W' ∧
      ObsProof E S U k1 Γ₀ (instRevAt t es 0) (instRevAt W' es 0) P k' ∧ k'.ZEq k ∧
      ((∃ A, Inf E S U k1 (Θ ++ Γ₀) t A ∧ SubK E S U k1 (Θ ++ Γ₀) A W') ∨
        NotSingJoin E S W') := by
  unfold Chk at hW
  generalize he : KJudgment.chk (Θ ++ Γ₀) t W = J at hW
  induction hW generalizing W P k with
  | chkSub hBD hDℓ hinf hsub _ _ _ =>
    cases he
    exact ⟨_, k, .chkSub hBD hDℓ hinf hsub, hobs, .refl _, Or.inl ⟨_, hinf, hsub⟩⟩
  | chkLam hCD hDℓ hCpi hpi hA hC' hAA' hb _ _ _ _ =>
    cases he
    exact ⟨_, k, .chkLam hCD hDℓ hCpi hpi hA hC' hAA' hb, hobs, .refl _,
      Or.inr (.of_head (hd := .pi) hS hL hCpi rfl nofun)⟩
  | chkPair hCD hDℓ hCs hsig ha hb _ _ _ _ =>
    cases he
    exact ⟨_, k, .chkPair hCD hDℓ hCs hsig ha hb, hobs, .refl _,
      Or.inr (.of_head (hd := .sigma) hS hL hCs rfl nofun)⟩
  | chkRefl hCD hDℓ hCid hid ha hxa hay _ _ _ =>
    cases he
    exact ⟨_, k, .chkRefl hCD hDℓ hCid hid ha hxa hay, hobs, .refl _,
      Or.inr (.of_head (hd := .ident) hS hL hCid rfl nofun)⟩
  | chkRvalEmpty hk hCD hDℓ hCe hw _ =>
    cases he
    exact ⟨_, k, .chkRvalEmpty hk hCD hDℓ hCe hw, hobs, .refl _,
      Or.inr (.of_recTy hS hL hCe (.empty _))⟩
  | chkRvalConsHit hk hCD hDℓ hCR hR ha hr _ _ _ _ =>
    cases he
    obtain ⟨_, _, _, _, _, _, _, _, hRt, hfresh⟩ := Inf.recCons_inv hR
    exact ⟨_, k, .chkRvalConsHit hk hCD hDℓ hCR hR ha hr, hobs, .refl _,
      Or.inr (.of_recTy hS hL hCR (.cons _ _ _ hRt hfresh))⟩
  | chkRvalConsExtra hk hCD hDℓ hCR hR hRs hnot ha hTT₀ hT₀ hUT hu hr _ _ _ _ _ =>
    cases he
    exact ⟨_, k, .chkRvalConsExtra hk hCD hDℓ hCR hR hRs hnot ha hTT₀ hT₀ hUT hu hr, hobs,
      .refl _, Or.inr (.of_recTy hS hL hCR hRs)⟩
  | chkClassMem hk hT hD hC hc _ =>
    cases he
    exact ⟨_, k, .chkClassMem hk hT hD hC hc, hobs, .refl _,
      Or.inr (.of_cls hS hL hC hc.kgCls)⟩
  | chkSing _ _ _ hC hs hl hX ha _ _ iha =>
    cases he
    have hC' := RuleSet.DefEq.instRevAt hC es 0
    rw [instRevAt_mkSing] at hC'
    have hX' := Chk.instRev₀ hE hes hX
    rw [instRevAt_sort] at hX'
    obtain ⟨m, hobsX, hm⟩ :=
      hobs.sing_inv hS hL hJ hΓ₀ hC' hs hl hX' (Chk.instRev₀ hE hes ha)
    obtain ⟨W', k', hW', hobs', hk', hcase⟩ := iha hobsX rfl
    exact ⟨W', k', hW', hobs', hk'.trans hm, hcase⟩
  | chkJoin hk _ _ hC hj hl hT₁ hT₂ hT ha _ _ _ iha =>
    cases he
    have hC' := RuleSet.DefEq.instRevAt hC es 0
    rw [instRevAt_mkJoin] at hC'
    have hT₁' := Chk.instRev₀ hE hes hT₁
    have hT₂' := Chk.instRev₀ hE hes hT₂
    rw [instRevAt_sort] at hT₁' hT₂'
    have hT' := hT.imp (congrArg (instRevAt · es 0)) (congrArg (instRevAt · es 0))
    beta_reduce at hT'
    obtain ⟨m, hobsX, hm⟩ := hobs.join_inv hS hL hE hK hJ hΓ₀ hk hC' hj hl hT₁' hT₂' hT'
      (Chk.instRev₀ hE hes ha)
    obtain ⟨W', k', hW', hobs', hk', hcase⟩ := iha hobsX rfl
    exact ⟨W', k', hW', hobs', hk'.trans hm, hcase⟩
  | _ => cases he

/-- A checked core that is not an introduction form infers a type, at which the observation
passes. A declared class checked against `Class` infers `Set`. -/
theorem ObsProof.core_inf (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat)
    (hJ : SortJoin E S U k1) {Θ Γ₀ : Ctx} (hΓ₀ : KWfCtx E S U k1 Γ₀) {es : List Term}
    (hes : KArgsInf E S U k1 Γ₀ Θ es) {c W : Term} {P : List ObsStep} {k : Level}
    (hW : Chk E S U k1 (Θ ++ Γ₀) c W)
    (hobs : ObsProof E S U k1 Γ₀ (instRevAt c es 0) (instRevAt W es 0) P k)
    (hl : ∀ A b, c ≠ lam A b) (hp : ∀ a b, c ≠ pair a b) (hr : ∀ a, c ≠ Term.refl a)
    (hre : c ≠ rvalEmpty) (hrc : ∀ l a r, c ≠ rvalCons l a r) :
    ∃ A₀ k₀, Inf E S U k1 (Θ ++ Γ₀) c A₀ ∧
      ObsProof E S U k1 Γ₀ (instRevAt c es 0) (instRevAt A₀ es 0) P k₀ ∧ k₀.ZEq k := by
  obtain ⟨W', k', hW', hobs', hk', hcase⟩ := ObsProof.strip hE hK hS hL hJ hΓ₀ hes hW hobs
  have hinfCase : ∀ {A : Term}, Inf E S U k1 (Θ ++ Γ₀) c A → SubK E S U k1 (Θ ++ Γ₀) A W' →
      ∃ A₀ k₀, Inf E S U k1 (Θ ++ Γ₀) c A₀ ∧
        ObsProof E S U k1 Γ₀ (instRevAt c es 0) (instRevAt A₀ es 0) P k₀ ∧ k₀.ZEq k := by
    intro A hinf hsub
    obtain ⟨k₀, hobs₀, hk₀⟩ := ObsProof.sub hS hL hE hK hJ hΓ₀ (SubK.instRev₀ hE hes hsub)
      (Inf.instRev₀ hE hes hinf) hobs'
    exact ⟨_, k₀, hinf, hobs₀, hk₀.trans hk'⟩
  rcases hcase with ⟨A, hinf, hsub⟩ | ⟨hNs, hNj⟩
  · exact hinfCase hinf hsub
  · cases hW' with
    | chkSub _ _ hinf hsub => exact hinfCase hinf hsub
    | chkLam => exact (hl _ _ rfl).elim
    | chkPair => exact (hp _ _ rfl).elim
    | chkRefl => exact (hr _ rfl).elim
    | chkRvalEmpty => exact (hre rfl).elim
    | chkRvalConsHit => exact (hrc _ _ _ rfl).elim
    | chkRvalConsExtra => exact (hrc _ _ _ rfl).elim
    | chkClassMem _ _ _ hC hc =>
      have hC' := RuleSet.DefEq.instRevAt hC es 0
      rw [instRevAt_const] at hC'
      obtain ⟨rfl, hk₁⟩ := hobs'.cls_inv hS hL hJ hΓ₀ hC' hc.kgCls
      have hwf : (Level.succ Level.zero).WF U := trivial
      refine ⟨sort (.succ .zero), .succ (.succ .zero), .const hc.type?_class rfl (by simp),
        .nil ?_, hk₁.symm.trans hk'⟩
      rw [instRevAt_sort]
      exact .of_inf (.sort hwf) (RuleSet.DefEq.refl _)
    | chkSing _ _ _ hC hs _ _ _ => exact (hNs hs hC).elim
    | chkJoin _ _ _ hC hj _ _ _ _ _ => exact (hNj hj hC).elim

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
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes h hobs nofun nofun nofun nofun nofun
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

/-- A term whose erasure is a reflexivity proof, up to level equivalence, is one under its
annotations. -/
theorem Term.stripAnn_refl_of_lequiv : ∀ {t X : Term}, LEquiv t.erase (Term.refl X) →
    ∃ a, t.stripAnn = Term.refl a ∧ LEquiv a.erase X
  | .ann a _, _, h => stripAnn_refl_of_lequiv (t := a) h
  | .refl _, _, h => by cases h with | reflC h => exact ⟨_, rfl, h⟩
  | .bvar _, _, h | .sort _, _, h | .const _ _, _, h | .pi _ _, _, h | .lam _ _, _, h
  | .app _ _, _, h | .sigma _ _, _, h | .pair _ _, _, h | .fst _, _, h | .snd _, _, h
  | .ident _ _ _, _, h | .jelim _ _ _ _ _, _, h | .recEmpty _, _, h | .recCons _ _ _, _, h
  | .rvalEmpty, _, h | .rvalCons _ _ _, _, h | .proj _ _, _, h => by cases h

/-- A term whose erasure is the empty record, up to level equivalence, is the empty record under
its annotations. -/
theorem Term.stripAnn_rvalEmpty_of_lequiv : ∀ {t : Term}, LEquiv t.erase Term.rvalEmpty →
    t.stripAnn = Term.rvalEmpty
  | .ann a _, h => stripAnn_rvalEmpty_of_lequiv (t := a) h
  | .rvalEmpty, _ => rfl
  | .bvar _, h | .sort _, h | .const _ _, h | .pi _ _, h | .lam _ _, h
  | .app _ _, h | .sigma _ _, h | .pair _ _, h | .fst _, h | .snd _, h
  | .ident _ _ _, h | .refl _, h | .jelim _ _ _ _ _, h | .recEmpty _, h | .recCons _ _ _, h
  | .rvalCons _ _ _, h | .proj _ _, h => by cases h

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
    (hobs : ObsProof E S U k1 Γ₀ (instRevAt (Term.lam D b) es 0) X P k)
    (hDe : LEquiv D'.erase D.erase) (hbe : LEquiv b'.erase b.erase)
    (hb' : Chk E S U k1 (D' :: (Θ ++ Γ₀)) b' E₀') (hD'D₀' : S.DefEq D' D₀')
    (hX' : S.DefEq X' (instRevAt (pi D₀' E₀') es' 0))
    (hpiU' : UnivOf E S U k1 (Θ ++ Γ₀) (pi D₀' E₀') (.imax ℓ₁' ℓ₂'))
    (hE₀U' : UnivOf E S U k1 (D₀' :: (Θ ++ Γ₀)) E₀' ℓ₂')
    (hobs' : ObsProof E S U k1 Γ₀ (instRevAt (Term.lam D' b') es' 0) X' P' k')
    (hpar : List.Forall₂ (ObsStep.Par S) P P') : k.ZEq k' := by
  have hΓ₀ : KWfCtx E S U k1 Γ₀ := hΓ.of_append
  have hDD' : S.DefEq D' D := RuleSet.DefEq.of_lequiv_erase hS hL hDe
  have hU₀ := hpiU.instRev₀ hE hes
  have hU₀' := hpiU'.instRev₀ hE hes'
  rw [instRevAt_pi] at hX hX' hU₀ hU₀'
  rcases hobs.pi_inv hS hL hX with ⟨rfl, hU⟩ | ⟨A₀, c, P₁, rfl, hc, hcA, hrest⟩
  · cases hpar
    rcases hobs'.pi_inv hS hL hX' with ⟨-, hU'⟩ | ⟨_, _, _, hP, -⟩
    · have hz := ihb (.cons hΓ hD) (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil hbe
        (Chk.ctxConv₀ hS hL hb' hDD') (.nil (hE₀U.ctxConv₀ hS hL hDD₀.symm))
        (.nil (hE₀U'.ctxConv₀ hS hL (hD'D₀'.symm.trans hS hL hDD'))) .nil
      exact (hU.zeq hS hL hJ hΓ₀ hU₀ hX).trans
        ((Level.ZEq.imax hz).trans (hU'.zeq hS hL hJ hΓ₀ hU₀' hX').symm)
    · cases hP
  · cases hpar with
    | @cons _ s' _ Q hpc hpar₁ =>
      rcases hobs'.pi_inv hS hL hX' with ⟨hP, -⟩ | ⟨A₀', c', P₁', hP, hc', hcA', hrest'⟩
      · cases hP
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hP
        -- the arguments, annotated by the types they check against and then by the domain
        have hcD : Chk E S U k1 Γ₀ (ann c A₀) (instRevAt D es 0) :=
          (KType.instRev₀ hE hes hD).chkSub (Chk.inf_ann hc)
            (SubK.defEq_right hS hL hcA (RuleSet.DefEq.instRevAt hDD₀ es 0).symm)
        have hc'D : Chk E S U k1 Γ₀ (ann c' A₀') (instRevAt D es' 0) :=
          (KType.instRev₀ hE hes' hD).chkSub (Chk.inf_ann hc') (SubK.defEq_right hS hL hcA'
            ((RuleSet.DefEq.instRevAt hD'D₀' es' 0).symm.trans hS hL
              (RuleSet.DefEq.instRevAt hDD' es' 0)))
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
            exact RuleSet.DefEq.inst (RuleSet.DefEq.refl _) hce 0
        have hobsb' : ObsProof E S U k1 Γ₀
            (instRevAt b' (es' ++ [ann (ann c' A₀') (instRevAt D es' 0)]) 0)
            (instRevAt E₀' (es' ++ [ann (ann c' A₀') (instRevAt D es' 0)]) 0) Q k' := by
          refine hrest'.congr hS hL ?_ ?_
          · rw [instRevAt_lam, instRevAt_append_singleton]
            exact (RuleSet.DefEq.of_red (.beta _ _ _)).trans hS hL
              (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) hce' 0)
          · rw [instRevAt_append_singleton]
            exact RuleSet.DefEq.inst (RuleSet.DefEq.refl _) hce' 0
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
  obtain ⟨W, k₂, hW, hobsW, hk₂, hcase⟩ := ObsProof.strip hE hK hS hL hJ hΓ₀ hes' hW₀ hobsW₀
  have hk₀ := hk₂.trans hk₀₀
  have hinfCase : ∀ {A : Term}, Inf E S U k1 (Θ ++ Γ₀) (Term.lam D' b') A →
      SubK E S U k1 (Θ ++ Γ₀) A W → k.ZEq k' := by
    intro A hinf hsub
    obtain ⟨k₁, hobs₁, hk₁⟩ := ObsProof.sub hS hL hE hK hJ hΓ₀ (SubK.instRev₀ hE hes' hsub)
      (Inf.instRev₀ hE hes' hinf) hobsW
    cases hinf with
    | infLam hA' hC' hb' =>
      obtain ⟨C₂, ℓ₂', hB', hC₂⟩ := Inf.valid hE hK hS hL (.cons hΓ ⟨_, _, hA', hC'⟩) hb'
      exact (ProofsAgree.lam hE hS hL hJ ihb hΓ hD hes hes' hees hDD₀ hX hpiU hE₀U hobs hDe hbe
        (Inf.chk_self hb' ⟨_, _, hB', hC₂⟩) (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
        (.of_inf (.piF hA' hC' hB' hC₂) (RuleSet.DefEq.refl _)) (.of_typeSort hB' hC₂)
        hobs₁ hpar).trans (hk₁.trans hk₀)
  rcases hcase with ⟨A, hinf, hsub⟩ | ⟨hNs, hNj⟩
  · exact hinfCase hinf hsub
  · cases hW with
    | chkSub _ _ hinf hsub => exact hinfCase hinf hsub
    | chkLam _ _ hCpi' hpi' _ _ hAA' hb' =>
      obtain ⟨ℓ₁', ℓ₂', hpiU', hE₀U'⟩ := Inf.pi_univ hpi'
      exact (ProofsAgree.lam hE hS hL hJ ihb hΓ hD hes hes' hees hDD₀ hX hpiU hE₀U hobs hDe hbe
        hb' hAA' (RuleSet.DefEq.instRevAt hCpi' es' 0) hpiU' hE₀U' hobsW hpar).trans hk₀
    | chkSing _ _ _ hC hs _ _ _ => exact (hNs hs hC).elim
    | chkJoin _ _ _ hC hj _ _ _ _ _ => exact (hNj hj hC).elim

/-- An observation of a record literal `⟨k = a, r⟩` at a record type that starts with the
projection at `l` continues as an observation of `a`, when `k = l` is the head label of the
type, or as an observation of `r` at the same projection, at the tail of the type instantiated
by `a`, or at the type itself when `k` is not one of its labels. -/
private theorem ObsProof.rvalCons_step (hS : S.Stable) (hL : S.LevelCompat) {Γ₀ : Ctx}
    {es : List Term} {k l : Name} {a r C R A₀ : Term} {w : Level} {P : List ObsStep}
    {k₀ : Level}
    (hobs : ObsProof E S U k1 Γ₀ (instRevAt (rvalCons k a r) es 0) (instRevAt C es 0)
      (.proj l :: P) k₀)
    (hCR : S.DefEq C R) (hRs : R.IsRecTy w) :
    ∀ {R_tail : Term} (_ : (R = recCons k A₀ R_tail) ∨ (k ∉ R.recLabels)),
      (k = l → R = recCons k A₀ R_tail →
        ObsProof E S U k1 Γ₀ (instRevAt a es 0) (instRevAt A₀ es 0) P k₀) ∧
      (k ≠ l → ∀ (R_next : Term),
        (R = recCons k A₀ R_tail → R_next = R_tail.inst (ann a A₀)) →
        (k ∉ R.recLabels → R_next = R) →
        ObsProof E S U k1 Γ₀ (instRevAt r es 0) (instRevAt R_next es 0) (.proj l :: P) k₀) := by
  intro R_tail hcase
  have hCσ : S.DefEq (instRevAt C es 0) (instRevAt R es 0) := RuleSet.DefEq.instRevAt hCR es 0
  have hRσ : (instRevAt R es 0).IsRecTy w := Term.IsRecTy.instRevAt es hRs 0
  rcases hobs.recTy_inv hS hL hCσ hRσ with ⟨hP, -⟩ | ⟨l', A_r, P₁, hP, hf_r, hrest⟩
  · cases hP
  · obtain ⟨hl', rfl⟩ := List.cons.inj hP
    cases hl'
    rw [Term.instRevAt_rvalCons] at hf_r hrest
    refine ⟨fun hkl hReq ↦ ?_, fun hkl R_next hhit hextra ↦ ?_⟩
    · subst hkl hReq
      rw [Term.instRevAt_recCons] at hf_r
      simp only [Term.recFieldType?, Term.recFieldTypeAux, ↓reduceIte, Term.instList] at hf_r
      obtain rfl := Option.some.inj hf_r
      exact hrest.congr hS hL (RuleSet.DefEq.of_red (.projHit k _ _)) (RuleSet.DefEq.refl _)
    · rcases hcase with hReq | hnot
      · have hRn := hhit hReq
        subst hReq hRn
        have hRt_s : R_tail.IsRecTy w := by cases hRs with | cons _ _ _ h _ => exact h
        have hnot_tail : k ∉ R_tail.recLabels := by cases hRs with | cons _ _ _ _ h => exact h
        rw [Term.instRevAt_recCons] at hf_r
        have hRtσ : (instRevAt R_tail es 1).IsRecTy w := Term.IsRecTy.instRevAt es hRt_s 1
        rw [Term.recFieldType?_cons _ l k _ _ hRtσ, ite_eq_right hkl] at hf_r
        have hproj_k : S.DefEq (Term.proj (rvalCons k (instRevAt a es 0) (instRevAt r es 0)) k)
            (ann (instRevAt a es 0) (instRevAt A₀ es 0)) :=
          (RuleSet.DefEq.of_red (.projHit k _ _)).trans hS hL
            (RuleSet.DefEq.of_red (.annE _ _)).symm
        have hR₁_eq : instRevAt (R_tail.inst (ann a A₀)) es 0 =
            (instRevAt R_tail es 1).inst (ann (instRevAt a es 0) (instRevAt A₀ es 0)) 0 := by
          simp only [instRevAt_inst₀, Term.instRevAt_ann]
        have hR₁_s : (instRevAt (R_tail.inst (ann a A₀)) es 0).IsRecTy w :=
          hR₁_eq ▸ hRtσ.inst _ 0
        have hinst_eq : S.DefEq ((instRevAt R_tail es 1).inst
            (Term.proj (rvalCons k (instRevAt a es 0) (instRevAt r es 0)) k) 0)
            (instRevAt (R_tail.inst (ann a A₀)) es 0) :=
          hR₁_eq ▸ RuleSet.DefEq.inst (RuleSet.DefEq.refl _) hproj_k 0
        obtain ⟨A₁, hf₁, hA_eq1⟩ := RuleSet.DefEq.recFieldType?_exists
          (RuleSet.DefEq.refl _) (hRtσ.inst _ 0) hR₁_s hinst_eq hf_r
        have hnot1 : k ∉ (instRevAt (R_tail.inst (ann a A₀)) es 0).recLabels := by
          rw [hR₁_eq, hRtσ.recLabels_inst, Term.IsRecTy.recLabels_instRevAt es hRt_s 1]
          exact hnot_tail
        obtain ⟨A₂, hf₂, hA₁A₂⟩ :=
          defEq_recFieldType?_rvalCons_miss hS hL hnot1 (es₁ := []) (es₂ := [])
            ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩ hf₁
        exact .proj (RuleSet.DefEq.refl _) hR₁_s hf₂
          (hrest.congr hS hL (RuleSet.DefEq.of_red (.projMiss hkl _ _))
            (hA_eq1.trans hS hL hA₁A₂))
      · have hRn := hextra hnot
        rw [hRn]
        have hnotσ : k ∉ (instRevAt R es 0).recLabels := by
          rw [Term.IsRecTy.recLabels_instRevAt es hRs 0]
          exact hnot
        obtain ⟨A₂, hf₂, hA_eq2⟩ :=
          defEq_recFieldType?_rvalCons_miss hS hL hnotσ (es₁ := []) (es₂ := [])
            ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩ hf_r
        exact .proj (RuleSet.DefEq.refl _) hRσ hf₂
          (hrest.congr hS hL (RuleSet.DefEq.of_red (.projMiss hkl _ _)) hA_eq2)

/-- The case of a record literal `⟨k = a, r⟩`, covering `Rec-I` at the head field and at an
extra field on either side. An observation that ends at once compares the universes of the two
record types, neither of which is `Prop`. -/
private theorem ProofsAgree.rvalCons_core (hE : E.ClosedTypes) (hK : E.KTyped S k1)
    (hS : S.Stable) (hL : S.LevelCompat) (hJ : SortJoin E S U k1) {Θ Γ₀ : Ctx}
    {es es' : List Term} {k : Name} {a r C R A₀ R_tail R_next t' T' : Term} {w : Level}
    {P P' : List ObsStep} {k₀ k' : Level}
    (iha : R = recCons k A₀ R_tail → ProofsAgree E S U k1 (Θ ++ Γ₀) a A₀)
    (ihr : ProofsAgree E S U k1 (Θ ++ Γ₀) r R_next)
    (hΓ : KWfCtx E S U k1 (Θ ++ Γ₀))
    (hes : KArgsInf E S U k1 Γ₀ Θ es) (hes' : KArgsInf E S U k1 Γ₀ Θ es')
    (hees : List.Forall₂ S.DefEq es es')
    (hCR : S.DefEq C R) (hRs : R.IsRecTy w)
    (hRty : Inf E S U k1 (Θ ++ Γ₀) R (sort (.succ (.succ w))))
    (hcase : R = recCons k A₀ R_tail ∨ k ∉ R.recLabels)
    (hhit : R = recCons k A₀ R_tail → R_next = R_tail.inst (ann a A₀))
    (hextra : k ∉ R.recLabels → R_next = R)
    (hobs : ObsProof E S U k1 Γ₀ (instRevAt (rvalCons k a r) es 0) (instRevAt C es 0) P k₀)
    (ht' : LEquiv t'.erase (rvalCons k a r).erase) (hchk' : Chk E S U k1 (Θ ++ Γ₀) t' T')
    (hobs' : ObsProof E S U k1 Γ₀ (instRevAt t' es' 0) (instRevAt T' es' 0) P' k')
    (hpar : List.Forall₂ (ObsStep.Par S) P P') : k₀.ZEq k' := by
  have hΓ₀ : KWfCtx E S U k1 Γ₀ := hΓ.of_append
  have hCσ : S.DefEq (instRevAt C es 0) (instRevAt R es 0) := RuleSet.DefEq.instRevAt hCR es 0
  have hRσ : (instRevAt R es 0).IsRecTy w := Term.IsRecTy.instRevAt es hRs 0
  obtain ⟨W₀, k₁₀, hW₀, hobsW₀, hk₁₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
  obtain ⟨a', r', hcore, hae, hre⟩ := Term.stripAnn_rvalCons_of_lequiv ht'
  rw [hcore] at hW₀ hobsW₀
  obtain ⟨W, k₂, hW, hobsW, hk₂, hcaseW⟩ := ObsProof.strip hE hK hS hL hJ hΓ₀ hes' hW₀ hobsW₀
  suffices h : k₀.ZEq k₂ from h.trans (hk₂.trans hk₁₀)
  obtain ⟨hNs, hNj⟩ : NotSingJoin E S W := by
    rcases hcaseW with ⟨A, hinf, -⟩ | h
    · cases hinf
    · exact h
  -- the record type of the other literal, with the rule by which it checks
  obtain ⟨R', w', A₀', R_tail', R_next', hCR', hR's, hR'ty, hcase', ha', hr', hhit', hextra'⟩ :
      ∃ R' w' A₀' R_tail' R_next', S.DefEq W R' ∧ R'.IsRecTy w' ∧
        Inf E S U k1 (Θ ++ Γ₀) R' (sort (.succ (.succ w'))) ∧
        (R' = recCons k A₀' R_tail' ∨ k ∉ R'.recLabels) ∧
        (R' = recCons k A₀' R_tail' → Chk E S U k1 (Θ ++ Γ₀) a' A₀') ∧
        Chk E S U k1 (Θ ++ Γ₀) r' R_next' ∧
        (R' = recCons k A₀' R_tail' → R_next' = R_tail'.inst (ann a' A₀')) ∧
        (k ∉ R'.recLabels → R_next' = R') := by
    cases hW with
    | chkSub _ _ hinf _ => cases hinf
    | chkSing _ _ _ hC hs _ _ _ => exact (hNs hs hC).elim
    | chkJoin _ _ _ hC hj _ _ _ _ _ => exact (hNj hj hC).elim
    | @chkRvalConsHit _ _ _ _ _ _ A' Rt' _ w' _ _ _ hCR' hR' ha' hr' =>
      obtain ⟨_, w'', _, hTeq, _, _, _, _, hRt', hfresh'⟩ := Inf.recCons_inv hR'
      cases hTeq
      exact ⟨_, w', A', Rt', _, hCR', .cons _ _ _ hRt' hfresh', hR', Or.inl rfl, fun _ ↦ ha',
        hr', fun _ ↦ rfl, fun h ↦ (h (by simp [Term.recLabels])).elim⟩
    | @chkRvalConsExtra _ _ _ _ _ _ _ _ _ R' _ _ w' _ _ _ hCR' hR' hR's hnot' _ _ _ _ _ hr' =>
      exact ⟨R', w', Term.sort .zero, recEmpty .zero, R', hCR', hR's, hR', Or.inr hnot',
        fun h ↦ (hnot' (by rw [h]; simp [Term.recLabels])).elim, hr',
        fun h ↦ (hnot' (by rw [h]; simp [Term.recLabels])).elim, fun _ ↦ rfl⟩
  have hCσ' : S.DefEq (instRevAt W es' 0) (instRevAt R' es' 0) :=
    RuleSet.DefEq.instRevAt hCR' es' 0
  have hRσ' : (instRevAt R' es' 0).IsRecTy w' := Term.IsRecTy.instRevAt es' hR's 0
  rcases hobs.recTy_inv hS hL hCσ hRσ with ⟨rfl, hU⟩ | ⟨l, A₁, P₁, rfl, -, -⟩
  · cases hpar
    rcases hobsW.recTy_inv hS hL hCσ' hRσ' with ⟨-, hU'⟩ | ⟨_, _, _, hP, -, -⟩
    · have hz := hU.zeq hS hL hJ hΓ₀
        ((UnivOf.of_inf hRty (RuleSet.DefEq.refl _)).instRev₀ hE hes) hCσ
      have hz' := hU'.zeq hS hL hJ hΓ₀
        ((UnivOf.of_inf hR'ty (RuleSet.DefEq.refl _)).instRev₀ hE hes') hCσ'
      exact hz.trans ((Level.ZEq.succ _ _).trans hz'.symm)
    · cases hP
  · cases hpar with
    | @cons _ s' _ Q hpl hpar₁ =>
      cases s' with
      | app _ | fst | snd => exact (hpl : False).elim
      | proj l' =>
        have hll : l = l' := hpl
        subst hll
        obtain ⟨hstep_hit, hstep_miss⟩ := ObsProof.rvalCons_step hS hL hobs hCR hRs hcase
        obtain ⟨hstep_hit', hstep_miss'⟩ :=
          ObsProof.rvalCons_step hS hL hobsW hCR' hR's hcase'
        by_cases hkl : k = l
        · rcases hcase with hReq | hnot
          · rcases hcase' with hReq' | hnot'
            · exact iha hReq hΓ rfl hes hes' hees hae (ha' hReq') (hstep_hit hkl hReq)
                (hstep_hit' hkl hReq') hpar₁
            · have hmem := hobsW.proj_label hS hL hCσ' hRσ'
              rw [Term.IsRecTy.recLabels_instRevAt es' hR's 0, ← hkl] at hmem
              exact (hnot' hmem).elim
          · have hmem := hobs.proj_label hS hL hCσ hRσ
            rw [Term.IsRecTy.recLabels_instRevAt es hRs 0, ← hkl] at hmem
            exact (hnot hmem).elim
        · exact ihr hΓ rfl hes hes' hees hre hr' (hstep_miss hkl R_next hhit hextra)
            (hstep_miss' hkl R_next' hhit' hextra') (.cons rfl hpar₁)

/-- Proof agreement by judgment shape. -/
def KJudgment.ProofsMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .inf Γ t T => ProofsAgree E S U k1 Γ t T
  | .chk Γ t T => ProofsAgree E S U k1 Γ t T
  | .sub _ _ _ => True

/-- Proof agreement, by induction on the derivation of the first term. The other term is peeled
to its core, whose rule is that of the first term or `Chk-Sub`, across which the observation
passes (`ObsProof.sub`). -/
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
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun nofun nofun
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
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | sort _ =>
      have hℓ'' : ℓ' ≈ _ := hℓ'
      exact (ObsProof.zeq_of_erase hS hL hJ hΓ₀ hobs hobs₁ (.sort hℓ')
        (RuleSet.DefEq.of_lequiv (.sort (Level.succ_congr
          (Level.equiv_def.mpr fun ρ ↦ (Level.equiv_def.mp hℓ'' ρ).symm)))) hees hpar).trans
        (hk₁.trans hk₀)
  | @const Γ c ls m A hc hlen hls =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨ls', hcore, hls'⟩ := Term.stripAnn_const_of_lequiv ht'
    rw [hcore] at hW hobsW
    have hsymm : Pointwise (· ≈ ·) _ ls' := Pointwise.symm
      (fun {a b} (h : a ≈ b) ↦ Level.equiv_def.mpr fun ρ ↦ (Level.equiv_def.mp h ρ).symm) hls'
    -- the other constant infers its type, or is a declared class checked against `Class`
    obtain ⟨W₁, k₂, hW₁, hobsW₁, hk₂, hcase⟩ := ObsProof.strip hE hK hS hL hJ hΓ₀ hes' hW hobsW
    have hinfCase : ∀ {A : Term}, Inf E S U k1 (Θ ++ Γ₀) (Term.const c ls') A →
        SubK E S U k1 (Θ ++ Γ₀) A W₁ → k.ZEq k' := by
      intro A hinf hsub
      obtain ⟨k₁, hobs₁, hk₁⟩ := ObsProof.sub hS hL hE hK hJ hΓ₀ (SubK.instRev₀ hE hes' hsub)
        (Inf.instRev₀ hE hes' hinf) hobsW₁
      cases hinf with
      | const hc' _ _ =>
        rw [hc] at hc'
        cases hc'
        exact (ObsProof.zeq_of_erase hS hL hJ hΓ₀ hobs hobs₁ (.const _ hls')
          (RuleSet.DefEq.of_lequiv (LEquiv.instL_congr (LEquiv.refl _) hsymm)) hees hpar).trans
          (hk₁.trans (hk₂.trans hk₀))
    rcases hcase with ⟨A, hinf, hsub⟩ | ⟨hNs, hNj⟩
    · exact hinfCase hinf hsub
    · cases hW₁ with
      | chkSub _ _ hinf hsub => exact hinfCase hinf hsub
      | chkSing _ _ _ hC hs _ _ _ => exact (hNs hs hC).elim
      | chkJoin _ _ _ hC hj _ _ _ _ _ => exact (hNj hj hC).elim
      | chkClassMem _ _ _ hC' hc' =>
        -- the first constant is the same declared class, which infers `Set`
        have hC'σ := RuleSet.DefEq.instRevAt hC' es' 0
        rw [instRevAt_const] at hC'σ
        obtain ⟨rfl, hk₁⟩ := hobsW₁.cls_inv hS hL hJ hΓ₀ hC'σ hc'.kgCls
        cases hpar
        rw [hc'.type?_class] at hc
        cases hc
        have hls_nil : ∀ ls : List Level, ls.length = 0 → ls = [] :=
          fun _ ↦ List.eq_nil_of_length_eq_zero
        obtain rfl := hls_nil _ hlen
        have hwf : (Level.succ Level.zero).WF U := trivial
        simp only [Term.instL, instRevAt_sort] at hobs
        exact (hobs.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _) hwf).trans
          (hk₁.symm.trans (hk₂.trans hk₀))
  | piF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨A', B', hcore, -, -⟩ := Term.stripAnn_pi_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | piF _ hC₁' _ hC₂' =>
      rw [instRevAt_sort] at hobs hobs₁
      exact ((hobs.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _)
          ⟨hC₁.levelWF, hC₂.levelWF⟩).trans ((Level.ZEq.succ _ _).trans
          (hobs₁.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _)
            ⟨hC₁'.levelWF, hC₂'.levelWF⟩).symm)).trans (hk₁.trans hk₀)
  | infLam hA hC hb ihA ihb =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨C₂, ℓ₂, hB, hC₂⟩ := Inf.valid hE hK hS hL (.cons hΓ ⟨_, _, hA, hC⟩) hb
    exact ProofsAgree.lam_core hE hK hS hL hJ ihb hΓ ⟨_, _, hA, hC⟩ hes hes' hees
      (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
      (.of_inf (.piF hA hC hB hC₂) (RuleSet.DefEq.refl _)) (.of_typeSort hB hC₂)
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
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun nofun nofun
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
  | sigmaF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨A', B', hcore, -, -⟩ := Term.stripAnn_sigma_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | sigmaF _ hC₁' _ hC₂' =>
      rw [instRevAt_sort] at hobs hobs₁
      exact ((hobs.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _)
          ⟨hC₁.levelWF, hC₂.levelWF⟩).trans ((Level.ZEq.succ _ _).trans
          (hobs₁.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _)
            ⟨hC₁'.levelWF, hC₂'.levelWF⟩).symm)).trans (hk₁.trans hk₀)
  | infFst hp hC hsig ihp ihsig =>
    rename_i p C A B ℓ
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨p', hcore, hpe⟩ := Term.stripAnn_fst_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun nofun nofun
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
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | infSnd hp' hC' hsig' =>
      rw [instRevAt_snd, instRevAt_inst₀, instRevAt_fst] at hobs hobs₁
      have hCσ := RuleSet.DefEq.instRevAt hC es 0
      rw [instRevAt_sigma, Nat.zero_add] at hCσ
      have hCσ' := RuleSet.DefEq.instRevAt hC' es' 0
      rw [instRevAt_sigma, Nat.zero_add] at hCσ'
      exact (ihp hΓ rfl hes hes' hees hpe (Inf.chk_self hp' (Inf.valid hE hK hS hL hΓ hp'))
        (.snd hCσ hobs) (.snd hCσ' hobs₁) (.cons trivial hpar)).trans (hk₁.trans hk₀)
  | idF hA hC ha hb ihA iha ihb =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨A', a', b', hcore, hAe, hae, hbe⟩ := Term.stripAnn_ident_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | idF _ _ _ _ =>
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
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | infJ _ _ _ _ _ _ _ =>
      exact (ObsProof.zeq_of_erase hS hL hJ hΓ₀ hobs hobs₁ (.jelim hae hCe hde hbe hpe)
        (RuleSet.DefEq.of_lequiv_erase hS hL (a := app (app C' b') p') (b := app (app Cm bm) pm)
          (.app (.app hCe hbe) hpe)).symm hees hpar).trans
        (hk₁.trans hk₀)
  | infAnn hA hC ha ihA iha =>
    rename_i a A _ _
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hobs₁ := hobs.congr hS hL (u' := instRevAt a es 0)
      (by rw [instRevAt_ann]; exact RuleSet.DefEq.of_red (.annE _ _)) (RuleSet.DefEq.refl _)
    exact iha hΓ rfl hes hes' hees ht' hchk' hobs₁ hobs' hpar
  | recEmptyF _ hw =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨w', hcore, hw'⟩ := Term.stripAnn_recEmpty_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | recEmptyF _ hw'wf =>
      rw [instRevAt_sort] at hobs hobs₁
      exact ((hobs.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _) hw).trans
        ((Level.ZEq.succ _ _).trans
          (hobs₁.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _) hw'wf).symm)).trans
        (hk₁.trans hk₀)
  | recConsF _ _ _ _ hR hRt _ _ _ =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨A', R', hcore, _, _⟩ := Term.stripAnn_recCons_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | recConsF _ _ _ _ hR' hRt' _ =>
      rw [instRevAt_sort] at hobs hobs₁
      have hwf := Inf.recTy_wf hRt hR
      have hwf' := Inf.recTy_wf hRt' hR'
      exact ((hobs.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _) hwf).trans
        ((Level.ZEq.succ _ _).trans
          (hobs₁.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _) hwf').symm)).trans
        (hk₁.trans hk₀)
  | @infProj Γ r C R A l w _ hr hCR _ hRs hf ihr _ =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨r', hcore, hre⟩ := Term.stripAnn_proj_of_lequiv ht'
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | @infProj _ _ C' R' _ _ _ _ hr' hCR' _ hR's hf' =>
      rw [instRevAt_proj] at hobs hobs₁
      have hCσ := RuleSet.DefEq.instRevAt hCR es 0
      have hRσ := Term.IsRecTy.instRevAt es hRs 0
      have hfσ : recFieldType? (instRevAt r es 0) l (instRevAt R es 0) =
          some (instRevAt A es 0) := by
        rw [Term.recFieldType?_instRevAt es r l hRs 0, hf]; rfl
      have hCσ' := RuleSet.DefEq.instRevAt hCR' es' 0
      have hRσ' := Term.IsRecTy.instRevAt es' hR's 0
      have hfσ' : recFieldType? (instRevAt r' es' 0) l (instRevAt R' es' 0) =
          some (instRevAt A₀ es' 0) := by
        rw [Term.recFieldType?_instRevAt es' r' l hR's 0, hf']; rfl
      exact (ihr hΓ rfl hes hes' hees hre (Inf.chk_self hr' (Inf.valid hE hK hS hL hΓ hr'))
        (.proj hCσ hRσ hfσ hobs) (.proj hCσ' hRσ' hfσ' hobs₁) (.cons rfl hpar)).trans
        (hk₁.trans hk₀)
  | chkLam hC hD hCpi hpi hA hC' hAA' hb ihC ihpi ihA ihb =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨ℓ₁, ℓ₂, hpiU, hE₀U⟩ := Inf.pi_univ hpi
    exact ProofsAgree.lam_core hE hK hS hL hJ ihb hΓ ⟨_, _, hA, hC'⟩ hes hes' hees hAA'
      (RuleSet.DefEq.instRevAt hCpi es 0) hpiU hE₀U hobs ht' hchk' hobs' hpar
  | chkPair hC hD hCsig hsig ha hb ihC ihsig iha ihb =>
    rename_i a b C D A B ℓ₀ ℓ
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W₀, k₀₀, hW₀, hobsW₀, hk₀₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨a', b', hcore, hae, hbe⟩ := Term.stripAnn_pair_of_lequiv ht'
    rw [hcore] at hW₀ hobsW₀
    obtain ⟨W, k₂, hW, hobsW, hk₂, hcase⟩ := ObsProof.strip hE hK hS hL hJ hΓ₀ hes' hW₀ hobsW₀
    have hk₀ := hk₂.trans hk₀₀
    obtain ⟨hNs, hNj⟩ : NotSingJoin E S W := by
      rcases hcase with ⟨A, hinf, -⟩ | h
      · cases hinf
      · exact h
    cases hW with
    | chkSub _ _ hinf _ => cases hinf
    | chkSing _ _ _ hC hs _ _ _ => exact (hNs hs hC).elim
    | chkJoin _ _ _ hC hj _ _ _ _ _ => exact (hNj hj hC).elim
    | @chkPair _ _ _ _ _ A' B' _ _ _ _ hCsig' hsig' ha' hb' =>
      rw [instRevAt_pair] at hobs hobsW
      have hCσ := RuleSet.DefEq.instRevAt hCsig es 0
      have hWσ := RuleSet.DefEq.instRevAt hCsig' es' 0
      obtain ⟨ℓ₁, ℓ₂, hσU, hAU, hBU⟩ := Inf.sigma_univ hsig
      obtain ⟨ℓ₁', ℓ₂', hσU', hAU', hBU'⟩ := Inf.sigma_univ hsig'
      have hU₀ := hσU.instRev₀ hE hes
      have hU₀' := hσU'.instRev₀ hE hes'
      rw [instRevAt_sigma, Nat.zero_add] at hCσ hWσ hU₀ hU₀'
      rcases hobs.sigma_inv hS hL hCσ with ⟨rfl, hU⟩ | ⟨P₁, rfl, hrest⟩ | ⟨P₁, rfl, hrest⟩
      · cases hpar
        rcases hobsW.sigma_inv hS hL hWσ with ⟨-, hU'⟩ | ⟨_, hP, -⟩ | ⟨_, hP, -⟩
        · have hz₁ := iha hΓ (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil hae ha'
            (.nil hAU) (.nil hAU') .nil
          have hz₂ := ihb hΓ (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil hbe hb'
            (.nil (hBU.subst_ann hE ha)) (.nil (hBU'.subst_ann hE ha')) .nil
          exact ((hU.zeq hS hL hJ hΓ₀ hU₀ hCσ).trans ((Level.ZEq.max hz₁ hz₂).trans
            (hU'.zeq hS hL hJ hΓ₀ hU₀' hWσ).symm)).trans hk₀
        · cases hP
        · cases hP
      · cases hpar with
        | @cons _ s' _ Q hpc hpar₁ =>
          rcases hobsW.sigma_inv hS hL hWσ with ⟨hP, -⟩ | ⟨Q', hP, hrest'⟩ | ⟨Q', hP, -⟩
          · cases hP
          · obtain ⟨rfl, rfl⟩ := List.cons.inj hP
            exact (iha hΓ rfl hes hes' hees hae ha'
              (hrest.congr hS hL (RuleSet.DefEq.of_red (.fstPair _ _)) (RuleSet.DefEq.refl _))
              (hrest'.congr hS hL (RuleSet.DefEq.of_red (.fstPair _ _)) (RuleSet.DefEq.refl _))
              hpar₁).trans hk₀
          · obtain ⟨rfl, rfl⟩ := List.cons.inj hP
            exact (hpc : False).elim
      · cases hpar with
        | @cons _ s' _ Q hpc hpar₁ =>
          rcases hobsW.sigma_inv hS hL hWσ with ⟨hP, -⟩ | ⟨Q', hP, -⟩ | ⟨Q', hP, hrest'⟩
          · cases hP
          · obtain ⟨rfl, rfl⟩ := List.cons.inj hP
            exact (hpc : False).elim
          · obtain ⟨rfl, rfl⟩ := List.cons.inj hP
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
                (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) hfa 0)
            have hobsb' : ObsProof E S U k1 Γ₀ (instRevAt b' es' 0)
                (instRevAt (B'.inst (ann a' A')) es' 0) Q k₂ := by
              rw [instRevAt_inst₀, instRevAt_ann]
              exact hrest'.congr hS hL (RuleSet.DefEq.of_red (.sndPair _ _))
                (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) hfa' 0)
            exact (ihb hΓ rfl hes hes' hees hbe hb' hobsb hobsb' hpar₁).trans hk₀
  | chkRefl hC hD hCid hid ha hxa hay ihC ihid iha =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    obtain ⟨W₀, k₀₀, hW₀, hobsW₀, hk₀₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨a', hcore, -⟩ := Term.stripAnn_refl_of_lequiv ht'
    rw [hcore] at hW₀ hobsW₀
    obtain ⟨W, k₂, hW, hobsW, hk₂, hcase⟩ := ObsProof.strip hE hK hS hL hJ hΓ₀ hes' hW₀ hobsW₀
    have hk₀ := hk₂.trans hk₀₀
    obtain ⟨hNs, hNj⟩ : NotSingJoin E S W := by
      rcases hcase with ⟨A, hinf, -⟩ | h
      · cases hinf
      · exact h
    cases hW with
    | chkSub _ _ hinf _ => cases hinf
    | chkSing _ _ _ hC hs _ _ _ => exact (hNs hs hC).elim
    | chkJoin _ _ _ hC hj _ _ _ _ _ => exact (hNj hj hC).elim
    | chkRefl _ _ hCid' hid' _ _ _ =>
      have hCσ := RuleSet.DefEq.instRevAt hCid es 0
      have hU := (Inf.ident_univ hid).instRev₀ hE hes
      have hWσ := RuleSet.DefEq.instRevAt hCid' es' 0
      have hU' := (Inf.ident_univ hid').instRev₀ hE hes'
      rw [instRevAt_ident] at hCσ hU hWσ hU'
      exact ((hobs.ident_zeq hS hL hJ hΓ₀ hCσ hU).trans
        (hobsW.ident_zeq hS hL hJ hΓ₀ hWσ hU').symm).trans hk₀
  | chkRvalEmpty hk _ _ hCe hw _ =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    have hCσ := RuleSet.DefEq.instRevAt hCe es 0
    rw [instRevAt_recEmpty] at hCσ
    have hz := hobs.recEmpty_zeq hS hL hJ hΓ₀ hk hCσ hw
    obtain ⟨W₀, k₀₀, hW₀, hobsW₀, hk₀₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    rw [Term.stripAnn_rvalEmpty_of_lequiv ht'] at hW₀ hobsW₀
    obtain ⟨W, k₂, hW, hobsW, hk₂, hcase⟩ := ObsProof.strip hE hK hS hL hJ hΓ₀ hes' hW₀ hobsW₀
    have hk₀ := hk₂.trans hk₀₀
    obtain ⟨hNs, hNj⟩ : NotSingJoin E S W := by
      rcases hcase with ⟨A, hinf, -⟩ | h
      · cases hinf
      · exact h
    cases hW with
    | chkSub _ _ hinf _ => cases hinf
    | chkSing _ _ _ hC hs _ _ _ => exact (hNs hs hC).elim
    | chkJoin _ _ _ hC hj _ _ _ _ _ => exact (hNj hj hC).elim
    | chkRvalEmpty hk' _ _ hCe' hw' =>
      have hWσ := RuleSet.DefEq.instRevAt hCe' es' 0
      rw [instRevAt_recEmpty] at hWσ
      exact (hz.trans ((Level.ZEq.succ _ _).trans
        (hobsW.recEmpty_zeq hS hL hJ hΓ₀ hk' hWσ hw').symm)).trans hk₀
  | @chkRvalConsHit Γ l a r C D A R ℓ₀ w _ _ _ hCR hR _ _ _ _ iha ihr =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨_, w', _, hTeq, _, _, _, _, hRt, hfresh⟩ := Inf.recCons_inv hR
    cases hTeq
    exact ProofsAgree.rvalCons_core hE hK hS hL hJ (fun _ ↦ iha) ihr hΓ hes hes' hees hCR
      (.cons l A R hRt hfresh) hR (Or.inl rfl) (fun _ ↦ rfl)
      (fun h ↦ (h (by simp [Term.recLabels])).elim) hobs ht' hchk' hobs' hpar
  | @chkRvalConsExtra Γ l a r C D T T₀ UT R ℓ₀ u w _ _ _ hCR hR hRs hnot _ _ _ _ _ _ _ _ _ _
      ihr =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    exact ProofsAgree.rvalCons_core hE hK hS hL hJ (A₀ := Term.sort .zero)
      (R_tail := recEmpty w) (fun h ↦ (hnot (by rw [h]; simp [Term.recLabels])).elim) ihr hΓ
      hes hes' hees hCR hRs hR (Or.inr hnot)
      (fun h ↦ (hnot (by rw [h]; simp [Term.recLabels])).elim) (fun _ ↦ rfl)
      hobs ht' hchk' hobs' hpar
  | chkClassMem _ _ _ hC hc _ =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hΓ₀ := hΓ.of_append
    have hCσ := RuleSet.DefEq.instRevAt hC es 0
    rw [instRevAt_const] at hCσ
    obtain ⟨rfl, hk_cls⟩ := hobs.cls_inv hS hL hJ hΓ₀ hCσ hc.kgCls
    cases hpar
    obtain ⟨W, k₀, hW, hobsW, hk₀⟩ := ObsProof.peel hE hK hS hL hJ hΓ₀ hes' hchk' hobs'
    obtain ⟨ls', hcore, hls'⟩ := Term.stripAnn_const_of_lequiv ht'
    have hls_nil : ls' = [] := List.eq_nil_of_length_eq_zero hls'.1
    subst hls_nil
    rw [hcore] at hW hobsW
    obtain ⟨A₀, k₁, hinf, hobs₁, hk₁⟩ :=
      ObsProof.core_inf hE hK hS hL hJ hΓ₀ hes' hW hobsW nofun nofun nofun nofun nofun
    cases hinf with
    | const hc' _ _ =>
      rw [hc.type?_class] at hc'
      cases hc'
      have hwf : (Level.succ Level.zero).WF U := trivial
      simp only [Term.instL, instRevAt_sort] at hobs₁
      exact (hk_cls.trans
        (hobs₁.sort_zeq hS hL hJ hΓ₀ (RuleSet.DefEq.refl _) hwf).symm).trans (hk₁.trans hk₀)
  | chkSub hB hD ha hsub ihB iha ihsub =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    obtain ⟨k₁, hobs₁, hk₁⟩ := ObsProof.sub hS hL hE hK hJ hΓ.of_append
      (SubK.instRev₀ hE hes hsub) (Inf.instRev₀ hE hes ha) hobs
    exact hk₁.symm.trans (iha hΓ rfl hes hes' hees ht' hchk' hobs₁ hobs' hpar)
  | chkSing _ _ _ hC hs hl hX ha _ _ iha =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hC' := RuleSet.DefEq.instRevAt hC es 0
    rw [instRevAt_mkSing] at hC'
    have hX' := Chk.instRev₀ hE hes hX
    rw [instRevAt_sort] at hX'
    obtain ⟨m, hobsX, hm⟩ :=
      hobs.sing_inv hS hL hJ hΓ.of_append hC' hs hl hX' (Chk.instRev₀ hE hes ha)
    exact hm.symm.trans (iha hΓ rfl hes hes' hees ht' hchk' hobsX hobs' hpar)
  | chkJoin hk _ _ hC hj hl hT₁ hT₂ hT ha _ _ _ iha =>
    intro hΓ Θ Γ₀ es es' t' T' P P' k k' hctx hes hes' hees ht' hchk' hobs hobs' hpar
    subst hctx
    have hC' := RuleSet.DefEq.instRevAt hC es 0
    rw [instRevAt_mkJoin] at hC'
    have hT₁' := Chk.instRev₀ hE hes hT₁
    have hT₂' := Chk.instRev₀ hE hes hT₂
    rw [instRevAt_sort] at hT₁' hT₂'
    have hT' := hT.imp (congrArg (instRevAt · es 0)) (congrArg (instRevAt · es 0))
    beta_reduce at hT'
    obtain ⟨m, hobsX, hm⟩ :=
      hobs.join_inv hS hL hE hK hJ hΓ.of_append hk hC' hj hl hT₁' hT₂' hT'
        (Chk.instRev₀ hE hes ha)
    exact hm.symm.trans (iha hΓ rfl hes hes' hees ht' hchk' hobsX hobs' hpar)
  | subConv _ => trivial
  | subCum _ _ _ _ _ => trivial
  | subPi _ _ _ _ _ _ _ _ _ _ => trivial
  | subRec => trivial
  | subClassSet => trivial
  | subClassEnt _ _ _ _ => trivial
  | subClassSub _ _ _ _ => trivial
  | subClassVar => trivial
  | subRef => trivial
  | subJoinI => trivial
  | subJoinL => trivial
  | subSing => trivial

/-! ### Corollaries -/

/-- Two terms of K₀ or K₁ whose erasures are equal up to level equivalence, checked against
types, check against types formed at universes that are zero together: one is a proof exactly
when the other is (`lem:mltt-k0-sorts` (2)). -/
theorem Chk.proof_zeq (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) (hJ : SortJoin E S U k1) {Γ : Ctx} {t t' T T' D D' : Term}
    {m m' : Level} (hΓ : KWfCtx E S U k1 Γ) (h : Chk E S U k1 Γ t T)
    (h' : Chk E S U k1 Γ t' T') (he : LEquiv t'.erase t.erase)
    (hT : Inf E S U k1 Γ T D) (hD : ObsTypeSort E S k1 D m)
    (hT' : Inf E S U k1 Γ T' D') (hD' : ObsTypeSort E S k1 D' m') : m.ZEq m' :=
  Bidir.proofsMotive hE hK hS hL hJ h hΓ (Θ := []) rfl KArgsInf.nil' KArgsInf.nil' .nil he h'
    (.nil ⟨T, D, RuleSet.DefEq.refl _, hT, hD⟩) (.nil ⟨T', D', RuleSet.DefEq.refl _, hT', hD'⟩)
    .nil

end Eigenius
