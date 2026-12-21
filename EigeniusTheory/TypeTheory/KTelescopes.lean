module

public import EigeniusTheory.TypeTheory.KValidity
public import EigeniusTheory.TypeTheory.Telescopes

/-!
# Telescopes in K₀ and K₁

Chapter 2, Section 2.9.3 (the kernel's checks of `def:mltt-recursor`).

The counterparts in K₀ and K₁ of the telescope lemmas: `Π` over a telescope is a type exactly
when the telescope is well formed and its body is a type; weakening by a telescope inserted in
the middle of a context; a term whose inferred type erases to `Π Θ. T` applied to the variables
of `Θ` infers a type that erases to `T`; arguments checked against a telescope, each against
its entry instantiated by the earlier ones (`KArgsTyped`), and the application to them, whose
inferred type erases to the instance of the result. The inferred types are known up to erasure
because Rule `Inf-App` substitutes the annotated argument `(a : A)`; a checking judgment at the
unannotated type follows by conversion when that type is a type.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-! ### Well-formed contexts -/

theorem KWfCtx.entry' : ∀ {Δ Γ : Ctx} {A : Term}, KWfCtx E S U k1 (Δ ++ A :: Γ) →
    KType E S U k1 Γ A
  | [], _, _, h => by cases h with | cons _ hA => exact hA
  | _ :: Δ, Γ, A, h => KWfCtx.entry' (Δ := Δ) h.tail

theorem KWfCtx.drop {Γ : Ctx} (h : KWfCtx E S U k1 Γ) : ∀ n, KWfCtx E S U k1 (Γ.drop n) := by
  intro n
  induction n generalizing Γ with
  | zero => simpa using h
  | succ n ih =>
    cases h with
    | nil => exact .nil
    | cons hΓ _ => simpa using ih hΓ

/-- `Π` over a well-formed telescope with a type as its body is a type. -/
theorem KType.pis_sort : ∀ {Θ : List Term} {Γ : Ctx} {T : Term}, KWfCtx E S U k1 (Θ ++ Γ) →
    KType E S U k1 (Θ ++ Γ) T → KType E S U k1 Γ (Term.pis Θ T)
  | [], _, _, _, h => h
  | A :: Θ, Γ, T, hΓ, h => by
    rw [List.cons_append] at hΓ h
    cases hΓ with
    | cons hΓ hA => exact KType.pis_sort (Θ := Θ) (T := Term.pi A T) hΓ (hA.pi h)

/-- `Π` over a telescope is a type only if the telescope is well formed and the body is a
type under it. -/
theorem KType.pis_inv : ∀ {Θ : List Term} {Γ : Ctx} {T : Term}, KWfCtx E S U k1 Γ →
    KType E S U k1 Γ (Term.pis Θ T) → KWfCtx E S U k1 (Θ ++ Γ) ∧ KType E S U k1 (Θ ++ Γ) T
  | [], _, _, hΓ, h => ⟨hΓ, h⟩
  | A :: Θ, Γ, T, hΓ, h => by
    rw [pis_cons] at h
    obtain ⟨hΘΓ, hpi⟩ := KType.pis_inv hΓ h
    obtain ⟨D, _, hD, _⟩ := hpi
    obtain ⟨hA, hT, _⟩ := hD.pi_inv
    exact ⟨.cons hΘΓ hA, hT⟩

private theorem Env.TypeSort.monoU {U' : Nat} (hU : U ≤ U') {D : Term} {ℓ : Level}
    (h : E.TypeSort S U k1 D ℓ) : E.TypeSort S U' k1 D ℓ := by
  rcases h with ⟨hD, hℓ⟩ | ⟨hk, hℓ, cls, hc, hD⟩
  · exact Or.inl ⟨hD, hℓ.mono hU⟩
  · exact Or.inr ⟨hk, hℓ, cls, hc, hD⟩

/-- Judgments of K₀ and K₁ are monotone in the number of level parameters in scope. -/
theorem Bidir.monoU {U' : Nat} (hU : U ≤ U') {j : KJudgment} (h : Bidir E S U k1 j) :
    Bidir E S U' k1 j := by
  induction h with
  | var hi => exact .var hi
  | sort hℓ => exact .sort (hℓ.mono hU)
  | const hc hlen hls => exact .const hc hlen (fun l hl ↦ (hls l hl).mono hU)
  | piF _ hC₁ _ hC₂ ih₁ ih₂ =>
    exact .piF ih₁ (Env.TypeSort.monoU hU hC₁) ih₂ (Env.TypeSort.monoU hU hC₂)
  | infLam _ hC _ ih₁ ih₂ => exact .infLam ih₁ (Env.TypeSort.monoU hU hC) ih₂
  | infApp _ hC _ _ ih₁ ih₂ ih₃ => exact .infApp ih₁ hC ih₂ ih₃
  | sigmaF _ hC₁ _ hC₂ ih₁ ih₂ =>
    exact .sigmaF ih₁ (Env.TypeSort.monoU hU hC₁) ih₂ (Env.TypeSort.monoU hU hC₂)
  | infFst _ hC _ ih₁ ih₂ => exact .infFst ih₁ hC ih₂
  | infSnd _ hC _ ih₁ ih₂ => exact .infSnd ih₁ hC ih₂
  | idF _ hC _ _ ih₁ ih₂ ih₃ => exact .idF ih₁ (Env.TypeSort.monoU hU hC) ih₂ ih₃
  | infJ _ hT' _ _ _ _ _ ih₁ ih₂ ihA ih₃ ih₄ ih₅ => exact .infJ ih₁ hT' ih₂ ihA ih₃ ih₄ ih₅
  | infAnn _ hC _ ih₁ ih₂ => exact .infAnn ih₁ (Env.TypeSort.monoU hU hC) ih₂
  | chkLam _ hD hC _ _ hC' hAA' _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkLam ih₁ (Env.TypeSort.monoU hU hD) hC ih₂ ih₃ (Env.TypeSort.monoU hU hC') hAA' ih₄
  | chkPair _ hD hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkPair ih₁ (Env.TypeSort.monoU hU hD) hC ih₂ ih₃ ih₄
  | chkRefl _ hD hC _ _ hxa hay ih₁ ih₂ ih₃ =>
    exact .chkRefl ih₁ (Env.TypeSort.monoU hU hD) hC ih₂ ih₃ hxa hay
  | chkSub _ hD _ _ ih₁ ih₂ ih₃ => exact .chkSub ih₁ (Env.TypeSort.monoU hU hD) ih₂ ih₃
  | subConv hAB => exact .subConv hAB
  | subCum hAm hBn hmn hm hn => exact .subCum hAm hBn hmn (hm.mono hU) (hn.mono hU)
  | subPi hk hA hB _ _ hAA _ ih₁ ih₂ ih₃ => exact .subPi hk hA hB ih₁ ih₂ hAA ih₃
  | subClassEnt hk hA hB hC => exact .subClassEnt hk hA hB hC
  | subClassSub hk hA hB hC => exact .subClassSub hk hA hB hC
  | chkSing hk _ hD hC hs hl _ _ ih₁ ih₂ ih₃ =>
    exact .chkSing hk ih₁ (Env.TypeSort.monoU hU hD) hC hs (hl.mono hU) ih₂ ih₃
  | chkJoin hk _ hD hC hj hl _ _ hT _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkJoin hk ih₁ (Env.TypeSort.monoU hU hD) hC hj (hl.mono hU) ih₂ ih₃ hT ih₄
  | subJoinI hk hB hj hl _ _ hT _ ih₁ ih₂ ih₃ =>
    exact .subJoinI hk hB hj (hl.mono hU) ih₁ ih₂ hT ih₃
  | subJoinL hk hA hj hl _ _ hB _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact .subJoinL hk hA hj (hl.mono hU) ih₁ ih₂ hB ih₃ ih₄
  | subSing hk hA hs hl _ _ hB _ ih₁ ih₂ ih₃ =>
    exact .subSing hk hA hs (hl.mono hU) ih₁ ih₂ hB ih₃
  | recEmptyF hk hw => exact .recEmptyF hk (hw.mono hU)
  | recConsF hk _ hC₁ hu _ hRt hfr ih₁ ih₂ =>
    exact .recConsF hk ih₁ (Env.TypeSort.monoU hU hC₁) hu ih₂ hRt hfr
  | infProj hk _ hC _ hRt hf ih₁ ih₂ => exact .infProj hk ih₁ hC ih₂ hRt hf
  | chkRvalEmpty hk _ hD hC hw ih =>
    exact .chkRvalEmpty hk ih (Env.TypeSort.monoU hU hD) hC (hw.mono hU)
  | chkRvalConsHit hk _ hD hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkRvalConsHit hk ih₁ (Env.TypeSort.monoU hU hD) hC ih₂ ih₃ ih₄
  | chkRvalConsExtra hk _ hD hC _ hRt hfr _ hTT₀ _ hUT hu _ ih₁ ih₂ ih₃ ih₄ ih₅ =>
    exact .chkRvalConsExtra hk ih₁ (Env.TypeSort.monoU hU hD) hC ih₂ hRt hfr ih₃ hTT₀ ih₄
      (Env.TypeSort.monoU hU hUT) hu ih₅
  | subRec hk hA hB _ _ hw hsub _ ih₁ ih₂ ih₃ =>
    exact .subRec hk hA hB ih₁ ih₂ hw hsub ih₃
  | chkClassMem hk _ hD hT hc ih => exact .chkClassMem hk ih (Env.TypeSort.monoU hU hD) hT hc
  | subClassSet hk hA hB hc hcum hℓ => exact .subClassSet hk hA hB hc hcum (hℓ.mono hU)
  | subClassVar hk hc _ _ hD hB ih₁ ih₂ => exact .subClassVar hk hc ih₁ ih₂ hD hB
  | subRef hk hr hl hl' hA hB hR hR' hcs hcs' hC hC' _ _ _ hanc ih₁ ih₂ ih₃ =>
    exact .subRef hk hr (hl.mono hU) (hl'.mono hU) hA hB hR hR' hcs hcs' hC hC' ih₁ ih₂ ih₃ hanc

theorem KType.monoU {U' : Nat} (hU : U ≤ U') {Γ : Ctx} {A : Term} (h : KType E S U k1 Γ A) :
    KType E S U' k1 Γ A := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := h
  exact ⟨D, ℓ, hD.monoU hU, Env.TypeSort.monoU hU hDℓ⟩

theorem KWfCtx.monoU {U' : Nat} (hU : U ≤ U') {Γ : Ctx} (h : KWfCtx E S U k1 Γ) :
    KWfCtx E S U' k1 Γ := by
  induction h with
  | nil => exact .nil
  | cons _ hA ih => exact .cons ih (hA.monoU hU)

/-! ### Weakening by a telescope in the middle of a context -/

/-- The judgment `j` lifted by `n` at depth `k`, in the context `Γ'`. -/
def KJudgment.liftTo (n k : Nat) (Γ' : Ctx) : KJudgment → KJudgment
  | .inf _ a A => .inf Γ' (a.liftN n k) (A.liftN n k)
  | .chk _ a A => .chk Γ' (a.liftN n k) (A.liftN n k)
  | .sub _ A B => .sub Γ' (A.liftN n k) (B.liftN n k)

@[simp] theorem KJudgment.ctxOf_liftTo (n k : Nat) (Γ' : Ctx) (j : KJudgment) :
    (j.liftTo n k Γ').ctxOf = Γ' := by
  cases j <;> rfl

theorem KJudgment.weakenTo_liftTo (n k : Nat) (Γ₁ Γ₂ : Ctx) (j : KJudgment) :
    (j.liftTo n k Γ₁).weakenTo k Γ₂ = j.liftTo (n + 1) k Γ₂ := by
  cases j <;> simp only [KJudgment.liftTo, KJudgment.weakenTo,
    liftN'_liftN' (Nat.le_refl _) (Nat.le_add_left _ _)]

theorem KJudgment.liftTo_zero (k : Nat) (j : KJudgment) : j.liftTo 0 k j.ctxOf = j := by
  cases j <;> simp [KJudgment.liftTo, KJudgment.ctxOf]

/-- Weakening by a telescope `Δ` inserted below `Θ`. -/
theorem Bidir.weakenMid (hE : E.ClosedTypes) {j : KJudgment} (h : Bidir E S U k1 j)
    {Θ Γ : Ctx} (hj : j.ctxOf = Θ ++ Γ) : ∀ (Δ : Ctx),
    Bidir E S U k1 (j.liftTo Δ.length Θ.length (liftTele Δ.length 0 Θ ++ Δ ++ Γ))
  | [] => by
    simp only [List.length_nil, liftTele_zero, List.append_nil]
    rw [← hj, KJudgment.liftTo_zero]
    exact h
  | B :: Δ => by
    have ih := Bidir.weakenMid hE h hj Δ
    have hins : Ctx.InsertAt B (Δ ++ Γ) Θ.length
        (j.liftTo Δ.length Θ.length (liftTele Δ.length 0 Θ ++ Δ ++ Γ)).ctxOf
        (liftTele 1 0 (liftTele Δ.length 0 Θ) ++ B :: (Δ ++ Γ)) := by
      rw [KJudgment.ctxOf_liftTo, List.append_assoc]
      have := Ctx.InsertAt.tele B (Δ ++ Γ) (liftTele Δ.length 0 Θ)
      rwa [liftTele_length] at this
    have := ih.weakenAt hE hins
    rw [KJudgment.weakenTo_liftTo, liftTele_liftTele] at this
    simpa [List.length_cons, List.append_assoc] using this

theorem Inf.weakenMid (hE : E.ClosedTypes) {Θ Γ : Ctx} {a A : Term}
    (h : Inf E S U k1 (Θ ++ Γ) a A) (Δ : Ctx) :
    Inf E S U k1 (liftTele Δ.length 0 Θ ++ Δ ++ Γ) (a.liftN Δ.length Θ.length)
      (A.liftN Δ.length Θ.length) :=
  Bidir.weakenMid hE h rfl Δ

theorem Chk.weakenMid (hE : E.ClosedTypes) {Θ Γ : Ctx} {a A : Term}
    (h : Chk E S U k1 (Θ ++ Γ) a A) (Δ : Ctx) :
    Chk E S U k1 (liftTele Δ.length 0 Θ ++ Δ ++ Γ) (a.liftN Δ.length Θ.length)
      (A.liftN Δ.length Θ.length) :=
  Bidir.weakenMid hE h rfl Δ

theorem KType.weakenMid (hE : E.ClosedTypes) {Θ Γ : Ctx} {A : Term}
    (h : KType E S U k1 (Θ ++ Γ) A) (Δ : Ctx) :
    KType E S U k1 (liftTele Δ.length 0 Θ ++ Δ ++ Γ) (A.liftN Δ.length Θ.length) := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := h
  exact ⟨_, _, hD.weakenMid hE Δ, hDℓ.liftN Δ.length Θ.length⟩

/-- A well-formed context stays well formed under a telescope inserted below a part of it. -/
theorem KWfCtx.weakenMid (hE : E.ClosedTypes) {Γ Δ : Ctx} (hΔ : KWfCtx E S U k1 (Δ ++ Γ)) :
    ∀ {Θ : Ctx}, KWfCtx E S U k1 (Θ ++ Γ) → KWfCtx E S U k1 (liftTele Δ.length 0 Θ ++ Δ ++ Γ)
  | [], _ => by simpa using hΔ
  | A :: Θ, h => by
    rw [List.cons_append] at h
    cases h with
    | cons hΘ hA =>
      have ih := KWfCtx.weakenMid hE hΔ hΘ
      have hA' := hA.weakenMid hE Δ
      simpa [List.append_assoc] using ih.cons hA'

/-! ### Application to the variables of a telescope -/

/-- A term whose inferred type is a type that erases to `Π Θ. T`, applied to the variables of
`Θ` in the context extended by `Θ`, infers a type that erases to `T`; the inferred types stay
types, by the instantiation of the codomains. -/
theorem Inf.app_vars (hE : E.ClosedTypes) :
    ∀ {Θ Γ : Ctx} {f P T : Term}, Inf E S U k1 Γ f P → KType E S U k1 Γ P →
    P.erase = (Term.pis Θ T).erase →
    ∃ T', Inf E S U k1 (Θ ++ Γ) (mkApp (f.liftN Θ.length) (varsFrom 0 Θ.length)) T' ∧
      KType E S U k1 (Θ ++ Γ) T' ∧ T'.erase = T.erase := by
  intro Θ
  induction Θ using List.reverseRecOn with
  | nil =>
    intro Γ f P T hf hP he
    exact ⟨P, by simpa [varsFrom] using hf, by simpa using hP, by simpa using he⟩
  | append_singleton Θ A ih =>
    intro Γ f P T hf hP he
    rw [pis_append_singleton] at he
    rw [List.append_assoc, List.singleton_append]
    have hf' := Inf.weakenMany hE [A] hf
    simp only [List.length_singleton, List.singleton_append] at hf'
    have he' : P.lift.erase = Term.pi (A.erase.liftN 1) ((Term.pis Θ T).erase.liftN 1 1) := by
      rw [erase_liftN, he]; rfl
    obtain ⟨A₀, B₀, hs, hA₀, hB₀⟩ := stripAnn_eq_pi_of_erase he'
    have hPK : KType E S U k1 (A :: Γ) P.lift := hP.weaken₀ hE A
    obtain ⟨ℓ, hpi⟩ := hPK.pi_of_stripAnn hs
    obtain ⟨hA₀K, hB₀K, -⟩ := hpi.pi_inv
    have hx : Chk E S U k1 (A :: Γ) (bvar 0) A₀ :=
      hA₀K.chkSub (.var .zero) (.subConv (RuleSet.DefEq.of_erase_eq (by rw [hA₀, erase_liftN])))
    have hg := Bidir.infApp hf' (hs ▸ RuleSet.DefEq.stripAnn P.lift) hpi hx
    have hgK : KType E S U k1 (A :: Γ) (B₀.inst (ann (bvar 0) A₀)) :=
      hB₀K.subst₀ hE hx.inf_ann
    have hge : (B₀.inst (ann (bvar 0) A₀)).erase = (Term.pis Θ T).erase := by
      rw [erase_inst, erase_ann, hB₀]
      exact instN_bvar0 _ 0
    obtain ⟨T', hT', hT'K, hTe⟩ := ih hg hgK hge
    refine ⟨T', ?_, hT'K, hTe⟩
    have hlift : (app f.lift (bvar 0)).liftN Θ.length =
        app (f.liftN (Θ.length + 1)) (bvar Θ.length) := by
      simp [Term.liftN, liftN_liftN, Nat.add_comm]
    rw [hlift] at hT'
    rw [List.length_append, List.length_singleton, varsFrom_succ, Nat.add_zero, mkApp]
    exact hT'

/-- The same, in a context in which a telescope `Δ` is inserted between the two halves of the
telescope. -/
theorem Inf.app_vars_mid (hE : E.ClosedTypes)
    {Θ₂ Θ₁ Γ : Ctx} (Δ : Ctx) {f P T : Term} (hf : Inf E S U k1 Γ f P) (hP : KType E S U k1 Γ P)
    (he : P.erase = (Term.pis (Θ₂ ++ Θ₁) T).erase) :
    ∃ T', Inf E S U k1 (liftTele Δ.length 0 Θ₂ ++ Δ ++ Θ₁ ++ Γ)
      (mkApp (f.liftN (Θ₂.length + Θ₁.length + Δ.length))
        (varsFrom (Θ₂.length + Δ.length) Θ₁.length ++ varsFrom 0 Θ₂.length)) T' ∧
      KType E S U k1 (liftTele Δ.length 0 Θ₂ ++ Δ ++ Θ₁ ++ Γ) T' ∧
      T'.erase = (T.liftN Δ.length Θ₂.length).erase := by
  obtain ⟨T', hT', hT'K, hTe⟩ := Inf.app_vars hE (Θ := Θ₂ ++ Θ₁) hf hP he
  rw [List.append_assoc] at hT' hT'K
  have h' := hT'.weakenMid hE Δ
  have h'K := hT'K.weakenMid hE Δ
  rw [liftN_mkApp, List.length_append, Nat.add_comm Θ₂.length Θ₁.length, varsFrom_add,
    List.map_append, map_liftN_varsFrom_of_le (Nat.le_of_eq (Nat.zero_add _).symm),
    map_liftN_varsFrom_of_ge (by simp), Nat.zero_add,
    liftN'_liftN' (Nat.zero_le _) (by omega)] at h'
  refine ⟨_, by simpa [List.append_assoc, Nat.add_comm, Nat.add_left_comm] using h',
    by simpa [List.append_assoc] using h'K, ?_⟩
  rw [erase_liftN, erase_liftN, hTe]

/-! ### Arguments checked against a telescope -/

/-- `as`, in application order, are checked against the telescope `Θ`, innermost first: each
against a type whose erasure is that of its entry instantiated by the earlier ones. The
expected type is fixed up to erasure only, since Rule `Inf-App` substitutes the annotated
argument, and the translation of `prop:mltt-k1-complete` delivers the types up to erasure. -/
structure KArgsTyped (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (Θ : List Term)
    (as : List Term) : Prop where
  len : as.length ≤ Θ.length
  typed : ∀ (i : Nat) (hi : i < as.length), ∃ A,
    A.erase = ((Θ[Θ.length - 1 - i]'(by omega)).instRev (as.take i)).erase ∧
    Chk E S U k1 Γ as[i] A

/-- A term whose inferred type erases to `Π Θ. R`, applied to arguments checked against `Θ`,
infers a type that erases to the instance of `R`. -/
theorem Inf.mkApp_of_kargsTyped (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) :
    ∀ (as : List Term) {Γ : Ctx} {Θ : List Term} {R f P : Term},
    as.length = Θ.length → Inf E S U k1 Γ f P → KType E S U k1 Γ P →
    P.erase = (Term.pis Θ R).erase → KArgsTyped E S U k1 Γ Θ as →
    ∃ T', Inf E S U k1 Γ (mkApp f as) T' ∧ KType E S U k1 Γ T' ∧ T'.erase = (R.instRev as).erase
  | [], Γ, Θ, R, f, P, hlen, hf, hP, he, _ => by
    cases Θ with
    | nil => exact ⟨P, hf, hP, by simpa using he⟩
    | cons => simp at hlen
  | a :: as, Γ, Θ, R, f, P, hlen, hf, hP, he, hargs => by
    rcases Θ.eq_nil_or_concat with rfl | ⟨Θ', A, rfl⟩
    · simp at hlen
    rw [List.concat_eq_append] at hlen he hargs
    rw [pis_append_singleton] at he
    rw [List.length_cons, List.length_append, List.length_singleton] at hlen
    obtain ⟨A', hA'e, ha⟩ : ∃ A', A'.erase = A.erase ∧ Chk E S U k1 Γ a A' := by
      obtain ⟨A', hA'e, hA'⟩ := hargs.typed 0 (by simp)
      have hidx : (Θ' ++ [A]).length - 1 - 0 = Θ'.length := by simp
      simp only [List.take_zero, instRev_nil, hidx,
        List.getElem_append_right (Nat.le_refl _), Nat.sub_self] at hA'e
      exact ⟨A', hA'e, by simpa using hA'⟩
    obtain ⟨A₀, B₀, hs, hA₀, hB₀⟩ := stripAnn_eq_pi_of_erase he
    obtain ⟨ℓ, hpi⟩ := hP.pi_of_stripAnn hs
    obtain ⟨hA₀K, hB₀K, -⟩ := hpi.pi_inv
    have ha' : Chk E S U k1 Γ a A₀ :=
      ha.conv' hS hL (RuleSet.DefEq.of_erase_eq (hA'e.trans hA₀.symm)) hA₀K
    have hg := Bidir.infApp hf (hs ▸ RuleSet.DefEq.stripAnn P) hpi ha'
    have hgK : KType E S U k1 Γ (B₀.inst (ann a A₀)) := hB₀K.subst₀ hE ha'.inf_ann
    have hge : (B₀.inst (ann a A₀)).erase =
        (Term.pis (instTele a Θ') (R.inst a Θ'.length)).erase := by
      rw [← inst_pis, erase_inst, erase_ann, hB₀, erase_inst]
    have hlen' : as.length = (instTele a Θ').length := by rw [instTele_length]; omega
    have hargs' : KArgsTyped E S U k1 Γ (instTele a Θ') as := by
      refine ⟨Nat.le_of_eq hlen', fun i hi ↦ ?_⟩
      obtain ⟨A', hA'e, hA'⟩ := hargs.typed (i + 1) (by simpa using hi)
      have hidx : (Θ' ++ [A]).length - 1 - (i + 1) = Θ'.length - 1 - i := by simp; omega
      simp only [List.take_succ_cons, instRev_cons, hidx] at hA'e
      rw [List.getElem_append_left (by omega)] at hA'e
      have hti : (as.take i).length = i := List.length_take_of_le (by omega)
      rw [hti] at hA'e
      refine ⟨A', ?_, by simpa using hA'⟩
      have hidx' : (instTele a Θ').length - 1 - i = Θ'.length - 1 - i := by
        rw [instTele_length]
      rw [getElem_congr_idx hidx', instTele_getElem a Θ' _ (by omega)]
      have heq : Θ'.length - 1 - (Θ'.length - 1 - i) = i := by omega
      rw [heq]
      exact hA'e
    obtain ⟨T', hT', hT'K, hTe⟩ := Inf.mkApp_of_kargsTyped hE hS hL as hlen' hg hgK hge hargs'
    refine ⟨T', by rwa [mkApp], hT'K, ?_⟩
    rw [hTe, instRev_cons]
    have hl : as.length = Θ'.length := by omega
    rw [hl]

/-- Checked arguments under weakening at the top of the context. -/
theorem KArgsTyped.weakenMany (hE : E.ClosedTypes) {Γ₁ : Ctx} {Θ as : List Term}
    (h : KArgsTyped E S U k1 Γ₁ Θ as) (Γ₂ : Ctx) :
    KArgsTyped E S U k1 (Γ₂ ++ Γ₁) (liftTele Γ₂.length 0 Θ) (as.map (liftN Γ₂.length · 0)) := by
  refine ⟨by simpa using h.len, fun i hi ↦ ?_⟩
  rw [List.length_map] at hi
  have hlen := h.len
  obtain ⟨A, hAe, hA⟩ := h.typed i hi
  refine ⟨A.liftN Γ₂.length, ?_, by rw [List.getElem_map]; exact Chk.weakenMany hE Γ₂ hA⟩
  rw [erase_liftN, hAe, ← erase_liftN]
  congr 1
  rw [instRev_liftN, List.length_take_of_le (by omega), Nat.zero_add]
  have hidx : (liftTele Γ₂.length 0 Θ).length - 1 - i = Θ.length - 1 - i := by
    rw [liftTele_length]
  rw [← List.map_take, getElem_congr_idx hidx, liftTele_getElem _ _ Θ _ (by omega), Nat.zero_add]
  have heq : Θ.length - 1 - (Θ.length - 1 - i) = i := by omega
  rw [heq]

theorem KArgsTyped.monoU {U' : Nat} (hU : U ≤ U') {Γ : Ctx} {Θ as : List Term}
    (h : KArgsTyped E S U k1 Γ Θ as) : KArgsTyped E S U' k1 Γ Θ as :=
  ⟨h.len, fun i hi ↦
    let ⟨A, hAe, hA⟩ := h.typed i hi
    ⟨A, hAe, hA.monoU hU⟩⟩

/-- Checked arguments under weakening by a telescope inserted below `Θ₀`. -/
theorem KArgsTyped.weakenMid (hE : E.ClosedTypes) {Θ₀ Γ : Ctx} {Θ as : List Term}
    (h : KArgsTyped E S U k1 (Θ₀ ++ Γ) Θ as) (Δ : Ctx) :
    KArgsTyped E S U k1 (liftTele Δ.length 0 Θ₀ ++ Δ ++ Γ) (liftTele Δ.length Θ₀.length Θ)
      (as.map (liftN Δ.length · Θ₀.length)) := by
  refine ⟨by simpa using h.len, fun i hi ↦ ?_⟩
  rw [List.length_map] at hi
  have hlen := h.len
  obtain ⟨A, hAe, hA⟩ := h.typed i hi
  refine ⟨A.liftN Δ.length Θ₀.length, ?_, by rw [List.getElem_map]; exact hA.weakenMid hE Δ⟩
  rw [erase_liftN, hAe, ← erase_liftN]
  congr 1
  rw [instRev_liftN, List.length_take_of_le (by omega)]
  have hidx : (liftTele Δ.length Θ₀.length Θ).length - 1 - i = Θ.length - 1 - i := by
    rw [liftTele_length]
  rw [← List.map_take, getElem_congr_idx hidx, liftTele_getElem _ _ Θ _ (by omega)]
  have heq : Θ.length - 1 - (Θ.length - 1 - i) = i := by omega
  rw [heq]

/-- The variables of a telescope `Θ`, lifted over `a` entries below it and seen from under
`Δ`, are checked against `Θ` lifted over everything above the base. -/
theorem KArgsTyped.vars_liftTele (hE : E.ClosedTypes) {Δ Θ Γ' : Ctx} {a : Nat}
    (hΓ : KWfCtx E S U k1 (Δ ++ liftTele a 0 Θ ++ Γ')) :
    KArgsTyped E S U k1 (Δ ++ liftTele a 0 Θ ++ Γ') (liftTele (Δ.length + Θ.length + a) 0 Θ)
      (varsFrom Δ.length Θ.length) := by
  refine ⟨by simp, fun i hi ↦ ?_⟩
  have hi' : i < Θ.length := by simpa using hi
  have hpos : Θ.length - 1 - i + Δ.length < (Δ ++ liftTele a 0 Θ ++ Γ').length := by
    simp; omega
  have hent : (Δ ++ liftTele a 0 Θ ++ Γ')[Θ.length - 1 - i + Δ.length]'hpos =
      Θ[Θ.length - 1 - i].liftN a i := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
      getElem_congr_idx (Nat.add_sub_cancel _ _), liftTele_getElem _ _ _ _ (by omega)]
    congr 2
    omega
  have hlook := hent ▸ Ctx.Lookup.of_getElem _ _ hpos
  have hvar : Inf E S U k1 (Δ ++ liftTele a 0 Θ ++ Γ') (bvar (Θ.length - 1 - i + Δ.length))
      ((Θ[Θ.length - 1 - i].liftN a i).liftN (Θ.length - 1 - i + Δ.length + 1)) :=
    .var hlook
  have hvar' := hvar.chk_self (hΓ.lookup hE hlook)
  rw [varsFrom_getElem _ _ _ hi', varsFrom_take _ (by omega),
    getElem_congr_idx (show (liftTele (Δ.length + Θ.length + a) 0 Θ).length - 1 - i =
      Θ.length - 1 - i by simp),
    liftTele_getElem _ _ _ _ (by omega), instRev_eq_instRevAt,
    show 0 + (Θ.length - 1 - (Θ.length - 1 - i)) = 0 + i by omega,
    show Δ.length + Θ.length + a = a + (Δ.length + (Θ.length - i)) + i by omega,
    instRevAt_liftN_varsFrom, Nat.zero_add,
    show Δ.length + (Θ.length - i) = Θ.length - 1 - i + Δ.length + 1 by omega]
  exact ⟨_, rfl, hvar'⟩

end Eigenius
