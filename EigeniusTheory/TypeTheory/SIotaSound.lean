module

public import EigeniusTheory.TypeTheory.SIota

/-!
# The soundness of the rules `ι` in the set-theoretic model

Chapter 2, Section 2.6 (`def:mltt-recursor`, Rule `ι`) and Section 2.9.3 (the inductive families
of the stratified model).

A typed redex of the annotated Rule `ι` with a defined value, read in an extension of the
environment of the recursor at any environment, has the value of its reduct there
(`RecSetting.iota_sound`). A redex that is a proof has a reduct that is a proof. Otherwise the
recursor denotes the curried code of the function the graph defines, applied to the values of
the arguments. In a family of data the major premise denotes the code of a constructor
application, which determines the values of the fields; in a family of propositions the
declaration is a subsingleton whose data arguments Rule `ι` reads off the indices
(`IndDecl.KForcedSubsingleton`), so that a field that is not forced is a proof and denotes `∅`.
A forced field is an index argument, whose value is that of the field's result index at the
argument values (`RecSetting.index_val`): the field's value, which the redex fixes. The reduct
denotes the template at the values of the arguments (`RecSetting.reduct_val`), which the
`ι`-equation of the graph equates with the value of the redex.
-/

@[expose] public section

namespace Eigenius

universe u

open Term

namespace Term

/-- The lift of a telescope without its `j` innermost entries is the lifted telescope without
them. -/
theorem liftTele_drop (n k : Nat) : ∀ (Θ : List Term) (j : Nat),
    (liftTele n k Θ).drop j = liftTele n k (Θ.drop j)
  | [], j => by cases j <;> rfl
  | _ :: _, 0 => rfl
  | _ :: Θ, j + 1 => liftTele_drop n k Θ j

/-- A closed telescope without its `j` innermost entries is closed. -/
theorem TeleClosed.drop : ∀ {Θ : List Term} {k : Nat} (j : Nat), TeleClosed Θ k →
    TeleClosed (Θ.drop j) k
  | [], _, j, _ => by cases j <;> trivial
  | _ :: _, _, 0, h => h
  | _ :: _, _, j + 1, h => TeleClosed.drop j h.2

end Term

/-- The first `i` terms inferring the entries of a telescope infer its `i` outermost entries. -/
theorem KArgsInf.take {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool} {Γ : Ctx}
    {Θ es : List Term} (h : KArgsInf E S U k1 Γ Θ es) {i : Nat} (hi : i ≤ es.length) :
    KArgsInf E S U k1 Γ (Θ.drop (Θ.length - i)) (es.take i) := by
  have hlen := h.len
  refine ⟨by simp; omega, fun j hj ↦ ?_⟩
  have hj' : j < i := by simp at hj; omega
  have h₁ := h.inf j (by omega)
  simp only [List.getElem_take, List.take_take, Nat.min_eq_left hj'.le, List.getElem_drop]
  rw [getElem_congr_idx (show Θ.length - i + ((Θ.drop (Θ.length - i)).length - 1 - j) =
    Θ.length - 1 - j by simp; omega)]
  exact h₁

/-- Reading a valuation through the levels `ls` and then through the parameters of their number
gives the valuation through `ls`. -/
theorem ModelStructure.levelsVal_levelsVal_params (lv : Nat → Nat) (ls : List Level) :
    ModelStructure.levelsVal (ModelStructure.levelsVal lv ls) (Level.params ls.length) =
      ModelStructure.levelsVal lv ls := by
  funext i
  by_cases hi : i < ls.length
  · simp [ModelStructure.levelsVal, Level.params, List.getElem?_map, List.getElem?_range hi,
      Level.eval]
  · have h₁ : ls[i]? = none := List.getElem?_eq_none (by omega)
    have h₂ : (Level.params ls.length)[i]? = none := List.getElem?_eq_none (by simp; omega)
    simp only [ModelStructure.levelsVal, h₁, h₂]
    rfl

/-- Levels `ls'` of length `n` whose valuation agrees with that of `ls` below `n` are valued as
the parameters at the valuation through `ls`. -/
theorem ModelStructure.levelsVal_eq_params {lv : Nat → Nat} {ls ls' : List Level} {n : Nat}
    (hlen : ls'.length = n)
    (h : ∀ i, i < n → ModelStructure.levelsVal lv ls i = ModelStructure.levelsVal lv ls' i) :
    ModelStructure.levelsVal lv ls' =
      ModelStructure.levelsVal (ModelStructure.levelsVal lv ls) (Level.params n) := by
  funext i
  by_cases hi : i < n
  · rw [← h i hi]
    simp [ModelStructure.levelsVal, Level.params, List.getElem?_map, List.getElem?_range hi,
      Level.eval]
  · have h₁ : ls'[i]? = none := List.getElem?_eq_none (by omega)
    have h₂ : (Level.params n)[i]? = none := List.getElem?_eq_none (by simp; omega)
    simp only [ModelStructure.levelsVal, h₁, h₂]
    rfl

/-- The argument of a constructor at the position `p` of its arguments `A`, innermost first, is
a proof, as the kernel checks it: its type, after the earlier arguments, infers a universe of
level `0`. -/
def IndDecl.KProofAt (d : IndDecl) (E : Env) (A : List CtorArg) (p : Nat) (hp : p < A.length) :
    Prop :=
  ∃ D ℓ, Inf E E.rules d.nlevels true (d.argTypes (A.drop (p + 1)) ++ d.params)
    (d.argType (A.length - 1 - p) A[p]) D ∧ E.rules.DefEq D (sort ℓ) ∧ ℓ ≈ Level.zero

/-- A subsingleton declaration as Rule `ι` reads it, as the kernel checks it
(`def:mltt-subsingleton`): there is at most one constructor, and each of its arguments is a proof
or a field that the rule reads off an index argument (`IndDecl.forcedIndex`), one of the result
indices at the type of that index. -/
def IndDecl.KForcedSubsingleton (d : IndDecl) (E : Env) : Prop :=
  d.ctors.length ≤ 1 ∧ ∀ c ∈ d.ctors, ∀ (p : Nat) (hp : p < c.args.length),
    d.KProofAt E c.args p hp ∨ (d.forcedIndex c (c.args.length - 1 - p)).isSome

namespace IndDecl

variable {d : IndDecl} {E : Env}

/-- The conditions of `KArgsProofOrIndex`, position by position. -/
theorem KArgsProofOrIndex.of_at {idx : List Term} {m : Nat} : ∀ {A : List CtorArg},
    (∀ (p : Nat) (hp : p < A.length), d.KProofAt E A p hp ∨
      ∃ t ∈ idx, t.erase = bvar (m - 1 - (A.length - 1 - p))) →
    d.KArgsProofOrIndex E idx m A
  | [], _ => trivial
  | a :: rest, h => by
    refine ⟨?_, KArgsProofOrIndex.of_at fun p hp ↦ ?_⟩
    · have h0 := h 0 (by simp)
      have e : (a :: rest).length - 1 - 0 = rest.length := by simp
      simp only [KProofAt, e, List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] at h0
      exact h0
    · have h1 := h (p + 1) (by simp; omega)
      have e : (a :: rest).length - 1 - (p + 1) = rest.length - 1 - p := by simp; omega
      simp only [KProofAt, e, List.drop_succ_cons, List.getElem_cons_succ] at h1
      exact h1

/-- A subsingleton as Rule `ι` reads it is a subsingleton. -/
theorem KForcedSubsingleton.subsingleton (h : d.KForcedSubsingleton E) : d.KSubsingleton E := by
  refine ⟨h.1, fun c hc ↦ KArgsProofOrIndex.of_at fun p hp ↦ ?_⟩
  rcases h.2 c hc p hp with hP | hF
  · exact Or.inl hP
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hF
    obtain ⟨hiLen, hvar, -⟩ := d.forcedIndex_spec hi
    refine Or.inr ⟨c.indices[i], List.getElem_mem hiLen, ?_⟩
    rw [← List.getD_eq_getElem _ (sort .zero) hiLen]
    exact hvar

end IndDecl

namespace SModel

variable {M : SModel.{u}} {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}
  {cv : Name → (Nat → Nat) → M.Val} {lv : Nat → Nat}

/-- Lists of terms with the same erasures have the same values. -/
theorem interpList_eq_of_map_erase (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {ρ : Nat → M.Val} : ∀ {es es' : List Term}, es.map erase = es'.map erase →
      interpList M E S U k1 cv lv Γ ρ es = interpList M E S U k1 cv lv Γ ρ es'
  | [], [], _ => rfl
  | e :: es, e' :: es', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [interpList]
    rw [← interp_erase M cv lv hS hL e, h.1, interp_erase M cv lv hS hL e',
      interpList_eq_of_map_erase hS hL h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- A list of proofs denotes a list of `∅`. -/
theorem interpList_of_proofs (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
    (hL : S.LevelCompat) (hJ : SortJoin E S U k1) {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {es : List Term}, (∀ e ∈ es, KIsProof E S U k1 lv Γ e) →
      interpList M E S U k1 cv lv Γ ρ es = some (List.replicate es.length M.empty)
  | [], _ => rfl
  | e :: es, h => by
    simp only [interpList, interp_proof_eq hE hK hS hL hJ e (h e List.mem_cons_self),
      Option.bind_some, interpList_of_proofs hE hK hS hL hJ fun e' he' ↦
        h e' (List.mem_cons_of_mem _ he'), Option.map_some, List.length_cons,
      List.replicate_succ]

/-- The values of a list of terms, position by position. -/
theorem interpList_getElem {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {ts : List Term} {vs : List M.Val}, interpList M E S U k1 cv lv Γ ρ ts = some vs →
      ∀ (i : Nat) (hi : i < ts.length), ∃ hv : i < vs.length,
        M.interp E S U k1 cv lv Γ ts[i] ρ = some vs[i]
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | t :: ts, vs, h, i, hi => by
    simp only [interpList] at h
    obtain ⟨v, hv, h'⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.1 h'
    cases i with
    | zero => exact ⟨by simp, by simpa using hv⟩
    | succ i =>
      obtain ⟨hi', hw⟩ := interpList_getElem hws i (by simpa using hi)
      exact ⟨by simpa using hi', by simpa using hw⟩

/-- A list of terms whose terms have values, position by position, has the list of them as its
value. -/
theorem interpList_of_getElem {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {ts : List Term} {vs : List M.Val} (hlen : ts.length = vs.length),
      (∀ (i : Nat) (hi : i < ts.length),
        M.interp E S U k1 cv lv Γ ts[i] ρ = some (vs[i]'(hlen ▸ hi))) →
      interpList M E S U k1 cv lv Γ ρ ts = some vs
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | t :: ts, v :: vs, hlen, h => by
    have hlen' : ts.length = vs.length := by simpa using hlen
    have h0 : M.interp E S U k1 cv lv Γ t ρ = some v := h 0 (by simp)
    have hrest : interpList M E S U k1 cv lv Γ ρ ts = some vs :=
      interpList_of_getElem hlen' fun i hi ↦ by
        have := h (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        exact this
    simp only [interpList, h0, Option.bind_some, hrest, Option.map_some]

end SModel

namespace SSet

variable (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n)) (hVV : ∀ n, V n ∈ V (n + 1))

local notation "𝕄" => model V hV hVV

section Sound

variable {V hV hVV} {H ER : Env} {d : IndDecl} {cv cvR : Name → (Nat → Nat) → ZFSet.{u}}
  {lvR : Nat → Nat}

/-- The reduct of a typed redex of the annotated Rule `ι` for the `k`-th constructor at levels
`ls`, read in an extension `E'` of `ER` at an environment, has the value of the template read in
`ER` at the valuation through `ls` and at the values of the annotated arguments. -/
theorem RecSetting.reduct_val (R : RecSetting V hV hVV H ER d cv cvR lvR) {E' : Env} {U : Nat}
    {cv' : Name → (Nat → Nat) → ZFSet.{u}} (hE' : E'.ClosedTypes) (hK' : E'.KTyped E'.rules true)
    (hJ' : SortJoin E' E'.rules U true) (hJR' : SortJoin E' E'.rules d.recLevels true)
    (hT' : ∀ c x, ER.type? c = some x → E'.type? c = some x)
    (hR' : ∀ {t u}, ER.rules.R t u → E'.rules.R t u) (hG' : ER.KGLe E' E'.rules)
    (hcv' : ∀ c x, ER.type? c = some x → cvR c = cv' c) {lv : Nat → Nat} {ls : List Level}
    (hlv : lvR = ModelStructure.levelsVal lv ls) (hls : ∀ l ∈ ls, l.WF U) {k : Nat}
    (hk : k < d.ctors.length) {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U true Γ) {σ : List Term}
    (hσ : KArgsInf E' E'.rules U true Γ (Ctx.instL ls (d.patTele d.ctors[k])) σ)
    {ρ : Nat → ZFSet.{u}} {vals : List ZFSet.{u}}
    (hvals : (𝕄).interpList E' E'.rules U true cv' lv Γ ρ σ = some vals) :
    (𝕄).interp E' E'.rules U true cv' lv Γ (((d.template d.ctors[k] k).instL ls).instRev σ) ρ =
      (𝕄).interp ER ER.rules d.recLevels true cvR lvR (d.patTele d.ctors[k])
        (d.template d.ctors[k] k) (SModel.pushAll (M := 𝕄) ρ₀ vals.reverse) := by
  subst hlv
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hcmem : d.ctors[k] ∈ d.ctors := List.getElem_mem hk
  -- the template's typing in `ER`
  have hctorK : KType ER ER.rules d.nlevels true [] (d.ctorType d.ctors[k]) :=
    (R.ctorK k hk).mono' R.typeLe R.rulesLe R.kgLe
  have hpat : KWfCtx ER ER.rules d.recLevels true (d.patTele d.ctors[k]) :=
    d.patTele_wf R.closedR R.recK hctorK
  have hidx : ∀ (i : Nat) (hi : i < (d.ctors[k]).args.length) {Θ idx : List Term},
      (d.ctors[k]).args[i] = .recur Θ idx → idx.length = d.indices.length := fun i hi _ _ hai ↦
    (IndDecl.KArgsRecurTyped.get d (R.ctors k hk).recur i hi hai).2
  obtain ⟨T, hT, -, -⟩ := d.template_inf R.closedR hSR hLR R.closed R.rtyR R.dtyR R.recLW R.famLW
    R.recK hk (R.argsR hk) hpat hidx
  -- in `E'`, at the levels `ls`, over `Γ`
  have hpat' : KWfCtx E' E'.rules d.recLevels true (d.patTele d.ctors[k]) :=
    KWfCtx.mono' hT' hR' hG' hpat
  have hT'' : Inf E' E'.rules d.recLevels true (d.patTele d.ctors[k]) (d.template d.ctors[k] k)
      T := Bidir.mono hT' hR' hG' hT
  have hpatL : KWfCtx E' E'.rules U true (Ctx.instL ls (d.patTele d.ctors[k])) := hpat'.instL hls
  have hTL : Inf E' E'.rules U true (Ctx.instL ls (d.patTele d.ctors[k]))
      ((d.template d.ctors[k] k).instL ls) (T.instL ls) := by
    have := Bidir.instL hls hT''
    dsimp only [KJudgment.instL] at this
    exact this
  have hpatCl : TeleClosed (Ctx.instL ls (d.patTele d.ctors[k])) 0 :=
    (d.patTele_closed R.closed hcmem).map_instL ls
  have htCl : ((d.template d.ctors[k] k).instL ls).ClosedN
      (Ctx.instL ls (d.patTele d.ctors[k])).length := by
    have hlen : (Ctx.instL ls (d.patTele d.ctors[k])).length = d.patternLength d.ctors[k] := by
      simp [Ctx.instL]
    rw [hlen]
    exact d.template_instL_closed R.closed hk ls
  have hΘΓ : KWfCtx E' E'.rules U true (Ctx.instL ls (d.patTele d.ctors[k]) ++ Γ) := by
    have := KWfCtx.weakenMid hE' (Δ := Γ) (Γ := []) (by simpa using hΓ) (by simpa using hpatL)
    rwa [liftTele_eq_of_closed hpatCl _ (Nat.le_refl 0), List.append_nil] at this
  have hTΓ : Inf E' E'.rules U true (Ctx.instL ls (d.patTele d.ctors[k]) ++ Γ)
      ((d.template d.ctors[k] k).instL ls)
      ((T.instL ls).liftN Γ.length (Ctx.instL ls (d.patTele d.ctors[k])).length) := by
    have := Inf.weakenMid hE' (Θ := Ctx.instL ls (d.patTele d.ctors[k])) (Γ := [])
      (by simpa using hTL) Γ
    rwa [liftTele_eq_of_closed hpatCl _ (Nat.le_refl 0), List.append_nil,
      htCl.liftN_eq (Nat.le_refl _)] at this
  -- the substitution of the annotated arguments
  have hvlen : vals.reverse.length = (Ctx.instL ls (d.patTele d.ctors[k])).length := by
    rw [List.length_reverse, SModel.interpList_length hvals, hσ.len]
  rw [SModel.interp_instRev hE' hK' hS' hL' hJ' hσ hΘΓ
    (Inf.chk_self hTΓ (Inf.valid hE' hK' hS' hL' hΘΓ hTΓ)) hvals]
  -- the template does not read `Γ`
  have hagree : ∀ i < (Ctx.instL ls (d.patTele d.ctors[k])).length,
      SModel.pushAll (M := 𝕄) ρ vals.reverse i =
        SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ (List.replicate Γ.length ∅))
          vals.reverse i := fun i hi ↦ by
    rw [SModel.pushAll_lt _ (by omega), SModel.pushAll_lt _ (by omega)]
  rw [SModel.interp_closedN_congr _ htCl _ hagree]
  have hw := SModel.interp_weakenMid (M := 𝕄) (cv := cv') (lv := lv) hE' hK' hS' hL' hJ'
    (Θ := Ctx.instL ls (d.patTele d.ctors[k])) (Γ := [])
    (by simpa using Inf.chk_self hTL (Inf.valid hE' hK' hS' hL' hpatL hTL))
    (by simpa using hpatL) Γ (by simpa using hΓ) ρ₀ (List.replicate Γ.length ∅) vals.reverse
    (by simp) hvlen
  rw [liftTele_eq_of_closed hpatCl _ (Nat.le_refl 0), List.append_nil,
    htCl.liftN_eq (Nat.le_refl _), List.append_nil] at hw
  rw [hw]
  -- the levels and the environment
  have hI := Bidir.sInstL (M := 𝕄) (cv := cv') hE' hK' hS' hL' hJ' hJR' hls lv hT''
  have hW := Bidir.sEnvWeak R.closedR R.ktR hSR hLR hT' hR' hG' hE' hK' hS' hL' hJR' (M := 𝕄) hcv'
    (ModelStructure.levelsVal lv ls) hT
  exact (hI hpat' _).trans (hW hpat _).symm

/-- The annotated field of a typed redex of the annotated Rule `ι` for the `k`-th constructor, at
a position whose argument is a proof, is a proof: its type infers a universe of level `0`, by the
constructor's typing in `H` under the minor premises and the motive, at the levels of the redex,
instantiated by the annotated arguments before it. -/
theorem RecSetting.field_proof (R : RecSetting V hV hVV H ER d cv cvR lvR) {E' : Env} {U : Nat}
    (hE' : E'.ClosedTypes) (hK' : E'.KTyped E'.rules true) (hJ' : SortJoin E' E'.rules U true)
    (hT' : ∀ c x, ER.type? c = some x → E'.type? c = some x)
    (hR' : ∀ {t u}, ER.rules.R t u → E'.rules.R t u) (hG' : ER.KGLe E' E'.rules)
    {lv : Nat → Nat} {ls : List Level} (hls : ∀ l ∈ ls, l.WF U) {k : Nat}
    (hk : k < d.ctors.length) {Γ : Ctx}
    (hΓ : KWfCtx E' E'.rules U true Γ) {σ : List Term}
    (hσ : KArgsInf E' E'.rules U true Γ (Ctx.instL ls (d.patTele d.ctors[k])) σ) {p : Nat}
    (hp : p < (d.ctors[k]).args.length) (hargP : d.KProofAt H (d.ctors[k]).args p hp) (j : Nat)
    (hpdef : p = (d.ctors[k]).args.length - 1 - j)
    (hj : d.params.length + 1 + d.ctors.length + j < σ.length) :
    KIsProof E' E'.rules U true lv Γ σ[d.params.length + 1 + d.ctors.length + j] := by
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hcmem : d.ctors[k] ∈ d.ctors := List.getElem_mem hk
  have hσlen := hσ.len
  have hΘlen : (Ctx.instL ls (d.patTele d.ctors[k])).length =
      d.params.length + 1 + d.ctors.length + (d.ctors[k]).args.length := by
    simp [Ctx.instL, IndDecl.patternLength]
  have hjm : j < (d.ctors[k]).args.length := by omega
  have hpA : p < (d.argTypes (d.ctors[k]).args).length := by simpa using hp
  -- the field's type in `H` infers a universe of level `0`
  obtain ⟨D, ℓ, hD, hDℓ, hℓ⟩ := hargP
  rw [← IndDecl.argTypes_getElem _ _ _ hp, ← IndDecl.argTypes_drop] at hD
  -- in `ER`, under the minor premises and the motive: an entry of the pattern context
  have hD₁ : Inf ER ER.rules d.recLevels true
      ((d.argTypes (d.ctors[k]).args).drop (p + 1) ++ d.params)
      ((d.argTypes (d.ctors[k]).args)[p]'hpA) D :=
    Bidir.monoU (Nat.le_add_right _ _) (Bidir.mono R.typeLe R.rulesLe R.kgLe hD)
  have hD₂ := Inf.weakenMid R.closedR (Θ := (d.argTypes (d.ctors[k]).args).drop (p + 1))
    (Γ := d.params) hD₁ (d.minorsFrom d.ctors 0 ++ [d.motiveType])
  have hΔ : (d.minorsFrom d.ctors 0 ++ [d.motiveType]).length = d.ctors.length + 1 := by
    simp [IndDecl.minorsFrom_length]
  have hdl : ((d.argTypes (d.ctors[k]).args).drop (p + 1)).length =
      (d.ctors[k]).args.length - 1 - p := by
    simp; omega
  rw [hΔ, hdl, ← Term.liftTele_drop] at hD₂
  have hpatdrop : (d.patTele d.ctors[k]).drop (p + 1) =
      (liftTele (d.ctors.length + 1) 0 (d.argTypes (d.ctors[k]).args)).drop (p + 1) ++
        (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params := by
    rw [IndDecl.patTele, List.drop_append_of_le_length (by simp; omega), IndDecl.baseTele]
    simp only [List.append_assoc]
  have hpP : p < (d.patTele d.ctors[k]).length := by simp [IndDecl.patternLength]; omega
  have hpatget : (d.patTele d.ctors[k])[p]'hpP =
      ((d.argTypes (d.ctors[k]).args)[p]'hpA).liftN (d.ctors.length + 1)
        ((d.ctors[k]).args.length - 1 - p) := by
    simp only [IndDecl.patTele]
    rw [List.getElem_append_left (by simp; omega), liftTele_getElem _ _ _ _ hpA]
    simp
  rw [← hpatdrop, ← hpatget] at hD₂
  have hDℓ₂ : ER.rules.DefEq (D.liftN (d.ctors.length + 1) ((d.ctors[k]).args.length - 1 - p))
      (sort ℓ) := by
    simpa [liftN] using RuleSet.DefEq.liftN (RuleSet.DefEq.mono R.rulesLe hDℓ)
      (d.ctors.length + 1) ((d.ctors[k]).args.length - 1 - p)
  -- at the levels `ls`, in `E'`
  have hD₃ := Bidir.mono hT' hR' hG' (Bidir.instL hls hD₂)
  dsimp only [KJudgment.instL] at hD₃
  have hdrop : Ctx.instL ls ((d.patTele d.ctors[k]).drop (p + 1)) =
      (Ctx.instL ls (d.patTele d.ctors[k])).drop (p + 1) := by
    simp [Ctx.instL, List.map_drop]
  have hpΘ : p < (Ctx.instL ls (d.patTele d.ctors[k])).length := by omega
  have hget : ((d.patTele d.ctors[k])[p]'hpP).instL ls =
      (Ctx.instL ls (d.patTele d.ctors[k]))[p]'hpΘ := by
    simp [Ctx.instL]
  rw [hdrop, hget] at hD₃
  have hDℓ₃ : E'.rules.DefEq
      ((D.liftN (d.ctors.length + 1) ((d.ctors[k]).args.length - 1 - p)).instL ls)
      (sort (ℓ.inst ls)) := by
    simpa [Term.instL] using RuleSet.DefEq.mono hR' (RuleSet.DefEq.instL hDℓ₂ ls)
  -- over `Γ`
  have hpatCl : TeleClosed (Ctx.instL ls (d.patTele d.ctors[k])) 0 :=
    (d.patTele_closed R.closed hcmem).map_instL ls
  have hD₄ := Inf.weakenMid hE' (Θ := (Ctx.instL ls (d.patTele d.ctors[k])).drop (p + 1))
    (Γ := []) (by rw [List.append_nil]; exact hD₃) Γ
  rw [liftTele_eq_of_closed (hpatCl.drop (p + 1)) _ (Nat.le_refl 0), List.append_nil,
    ((hpatCl.getElem p hpΘ).liftN_eq (by simp; omega))] at hD₄
  -- instantiated by the annotated arguments before the field
  have hes := hσ.take (i := d.params.length + 1 + d.ctors.length + j) (by omega)
  rw [show (Ctx.instL ls (d.patTele d.ctors[k])).length -
      (d.params.length + 1 + d.ctors.length + j) = p + 1 by omega] at hes
  have hD₅ := Inf.instRevTele hE' (Δ := []) hes (by rw [List.nil_append]; exact hD₄)
  rw [instRevTele_nil, List.nil_append, List.length_nil] at hD₅
  have hDℓ₅ : E'.rules.DefEq
      (instRevAt (((D.liftN (d.ctors.length + 1) ((d.ctors[k]).args.length - 1 - p)).instL
        ls).liftN Γ.length ((Ctx.instL ls (d.patTele d.ctors[k])).drop (p + 1)).length)
        (σ.take (d.params.length + 1 + d.ctors.length + j)) 0) (sort (ℓ.inst ls)) := by
    have h₁ := RuleSet.DefEq.instRevAt (RuleSet.DefEq.liftN hDℓ₃ Γ.length
      ((Ctx.instL ls (d.patTele d.ctors[k])).drop (p + 1)).length)
      (σ.take (d.params.length + 1 + d.ctors.length + j)) 0
    rwa [show (sort (ℓ.inst ls)).liftN Γ.length
        ((Ctx.instL ls (d.patTele d.ctors[k])).drop (p + 1)).length = sort (ℓ.inst ls) from rfl,
      instRevAt_sort] at h₁
  -- the annotated field infers that type
  have hinf := hσ.inf (d.params.length + 1 + d.ctors.length + j) (by omega)
  rw [getElem_congr_idx (show (Ctx.instL ls (d.patTele d.ctors[k])).length - 1 -
    (d.params.length + 1 + d.ctors.length + j) = p by omega), instRev_eq_instRevAt] at hinf
  rw [KIsProof.iff_isProp hE' hK' hS' hL' hJ' hΓ
      (Inf.chk_self hinf (Inf.valid hE' hK' hS' hL' hΓ hinf)),
    KIsProp.iff_inf hE' hK' hS' hL' hΓ hD₅ hDℓ₅, Level.eval_inst, Level.equiv_def.mp hℓ]
  rfl

/-- The argument value of a constructor at a position whose argument is a proof is `∅`. -/
theorem RecSetting.argVal_proof (R : RecSetting V hV hVV H ER d cv cvR lvR) {k : Nat}
    (hk : k < d.ctors.length) {ps vs : List ZFSet.{u}}
    (hps : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps)
    (hvs : ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs)
    {p : Nat} (hpA : p < (d.ctors[k]).args.length) (hargP : d.KProofAt H (d.ctors[k]).args p hpA)
    (hp : p < vs.length) : vs[p] = ∅ := by
  have hE := R.closedH
  have hS : H.rules.Stable := Env.rules_stable H
  have hL : H.rules.LevelCompat := Env.rules_levelCompat H
  have hcmem : d.ctors[k] ∈ d.ctors := List.getElem_mem hk
  have hlvn := levelsVal_params_idem lvR d.nlevels
  have hvslen := ArgVals.length hvs
  have hTV := teleVals_of_argVals R.wfH R.ktH R.kbH R.kiH R.EM R.cv_ne R.cv_D R.dty hlvn R.defI
    R.fibSet R.paramsH hps _ _ (R.ctors k hk).args (R.pos _ hcmem).1 (R.nondep _ hcmem)
    (R.ctors k hk).recur hvs
  obtain ⟨D, ℓ, hinf, hDℓ, hℓ⟩ := hargP
  have hprop : KIsProp H H.rules d.nlevels true
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params)
      (d.argType ((d.ctors[k]).args.length - 1 - p) (d.ctors[k]).args[p]) := by
    rw [KIsProp.iff_inf hE R.ktH hS hL (argsDrop_wf (R.ctors k hk).args (j := p + 1) (by omega))
      hinf hDℓ, Level.equiv_def.mp hℓ]
    rfl
  have hent : (d.argTypes (d.ctors[k]).args)[p]'(by simpa using hpA) =
      d.argType ((d.ctors[k]).args.length - 1 - p) (d.ctors[k]).args[p] :=
    IndDecl.argTypes_getElem _ _ _ hpA
  have hsplit : d.argTypes (d.ctors[k]).args = (d.argTypes (d.ctors[k]).args).take p ++
      d.argType ((d.ctors[k]).args.length - 1 - p) (d.ctors[k]).args[p] ::
        d.argTypes ((d.ctors[k]).args.drop (p + 1)) := by
    rw [← hent, ← IndDecl.argTypes_drop, ← List.drop_eq_getElem_cons, List.take_append_drop]
  rw [hsplit] at hTV
  obtain ⟨hlt, W, -, hmem, hpW⟩ := SModel.TeleVals.entry _ hTV
  have hx : ((d.argTypes (d.ctors[k]).args).take p).length = p := by simp; omega
  exact (getElem_congr_idx hx.symm).trans ((𝕄).eq_empty_of_isProp W (hpW hprop) _ hmem)

/-- At the argument values of a constructor application, a result index that erases to the
variable of a field denotes the value of the field. -/
theorem RecSetting.index_val (R : RecSetting V hV hVV H ER d cv cvR lvR) {k : Nat}
    (hk : k < d.ctors.length) {ps vs : List ZFSet.{u}}
    (hps : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps)
    (hvs : ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs)
    {t : Term} {q : Nat} (ht : t.erase = bvar q) (hq : q < vs.length) :
    (𝕄).interp H H.rules d.nlevels true cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes (d.ctors[k]).args ++ d.params) t
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) = some vs[q] := by
  have hE := R.closedH
  have hS : H.rules.Stable := Env.rules_stable H
  have hL : H.rules.LevelCompat := Env.rules_levelCompat H
  have hcmem : d.ctors[k] ∈ d.ctors := List.getElem_mem hk
  have hlvn := levelsVal_params_idem lvR d.nlevels
  have hJ : SortJoin H H.rules d.nlevels true :=
    SortJoin.env R.wfH (Env.AnnotatedBy.refl R.wfH R.ktH) R.ktH R.kbH R.kiH
  have hTV := teleVals_of_argVals R.wfH R.ktH R.kbH R.kiH R.EM R.cv_ne R.cv_D R.dty hlvn R.defI
    R.fibSet R.paramsH hps _ _ (R.ctors k hk).args (R.pos _ hcmem).1 (R.nondep _ hcmem)
    (R.ctors k hk).recur hvs
  have hρP : R.EM.EnvOf (ModelStructure.levelsVal lvR (Level.params d.nlevels)) d.params
      (SModel.pushAll (M := 𝕄) ρ₀ ps) := by
    have := SEnvModel.envOf_pushAll hE R.ktH hJ R.EM _ (R.EM.envOf_nil _ ρ₀)
      (Δ := d.params) (by simpa using R.paramsH) hps
    simpa using this
  have hρ := SEnvModel.envOf_pushAll hE R.ktH hJ R.EM _ hρP (R.ctors k hk).args hTV
  have hlen : q < (d.argTypes (d.ctors[k]).args ++ d.params).length := by
    have := ArgVals.length hvs
    simp; omega
  rw [← SModel.interp_erase (𝕄) cv _ hS hL t, ht]
  have hbv := SEnvModel.interp_bvar_of_envOf hE R.ktH hJ R.EM _ (R.ctors k hk).args hρ hlen
  rw [SModel.pushAll_lt _ hq] at hbv
  exact hbv

/-- The rules `ι` keep the defined values of typed redexes (`SEnvModel.iota_sound`), for a
declaration whose recursor eliminates into every universe only if the result level is at least
`1` or the declaration is a subsingleton as Rule `ι` reads it: in an
extension `E'` of `ER` in which the declaration is in force, under a valuation of the constants
that agrees with `cvR` on the constants of `ER`, where the recursor denotes its value at every
valuation of its levels, a typed redex with a defined value at an environment has the value of its
reduct there. -/
theorem RecSetting.iota_sound (R : ∀ lvR, RecSetting V hV hVV H ER d cv cvR lvR)
    (hTDR : ∀ lvR, (𝕄).TeleDefined ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.recTele)
    (hrecV : ∀ lvR, cvR d.recName lvR = recVal V hV hVV H ER d cv cvR lvR)
    (helim : d.largeElim = true → Level.succ Level.zero ≤ d.level ∨ d.KForcedSubsingleton H)
    {E' : Env} {U : Nat} {cv' : Name → (Nat → Nat) → ZFSet.{u}} (hE' : E'.ClosedTypes)
    (hK' : E'.KTyped E'.rules true) (hI' : E'.KIndWf) (hJ' : SortJoin E' E'.rules U true)
    (hJR' : SortJoin E' E'.rules d.recLevels true)
    (hT' : ∀ c x, ER.type? c = some x → E'.type? c = some x)
    (hR' : ∀ {t u}, ER.rules.R t u → E'.rules.R t u) (hG' : ER.KGLe E' E'.rules)
    (hcv' : ∀ c x, ER.type? c = some x → cvR c = cv' c) (hin : E'.InForce d)
    (hdist : d.NamesDistinct) {lv : Nat → Nat} {Γ : Ctx} {t u T : Term} {ρ : Nat → ZFSet.{u}}
    {w : ZFSet.{u}} (hΓ : KWfCtx E' E'.rules U true Γ) (hι : d.iotaRA t u)
    (ht : Inf E' E'.rules U true Γ t T)
    (hw : (𝕄).interp E' E'.rules U true cv' lv Γ t ρ = some w) :
    (𝕄).interp E' E'.rules U true cv' lv Γ u ρ = some w := by
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have hcl : d.Closed := (R fun _ ↦ 0).closed
  -- a redex that is a proof has a reduct that is a proof
  by_cases hpt : KIsProof E' E'.rules U true lv Γ t
  · obtain ⟨T', hu, hTT'⟩ := Env.IotaRA.inf hE' hK' hI' hΓ ⟨d, hin, hcl, hdist, hι⟩ ht
    have hTK := Inf.valid hE' hK' hS' hL' hΓ ht
    have hT'K := Inf.valid hE' hK' hS' hL' hΓ hu
    have hpu : KIsProof E' E'.rules U true lv Γ u := by
      rw [KIsProof.iff_isProp hE' hK' hS' hL' hJ' hΓ (Inf.chk_self ht hTK)] at hpt
      rw [KIsProof.iff_isProp hE' hK' hS' hL' hJ' hΓ (Inf.chk_self hu hT'K),
        KIsProp.iff_of_defEq hE' hK' hS' hL' hJ' hΓ hT'K hTK hTT']
      exact hpt
    obtain rfl := SModel.interp_proof hE' hK' hS' hL' hJ' _ hpt hw
    exact SModel.interp_proof_eq hE' hK' hS' hL' hJ' u hpu
  obtain ⟨ls, k, hk, ps, C, ms, is, ls', ps', as, hlsLen, hps, hms, his, hps', has, rfl, rfl⟩ :=
    hι
  obtain ⟨hFlw, hRlw, hclw, hidx⟩ := hI' d hin hcl hdist
  obtain ⟨-, hlsWF, hls'Len, hlvAgree, ⟨T₀, hT₀⟩, -, hσ, -⟩ := d.iotaRA_facts hE' hS' hL' hin
    hdist hcl (Env.arity_name hin hdist) (hK' _ _ _ (Env.type?_rec_of_inForce hin hdist)) hRlw
    hFlw (fun c hc ↦ hK' _ _ _ (Env.type?_ctor_of_inForce hin hdist hc)) hclw hidx hΓ hk hps hms
    his hps' has ht
  obtain ⟨lvR, hlvR⟩ : ∃ lvR, ModelStructure.levelsVal lv ls = lvR := ⟨_, rfl⟩
  have R' := R lvR
  -- the recursor is not a proof, and the redex denotes its value applied to the arguments
  have hhead : ¬ KIsProof E' E'.rules U true lv Γ (const d.recName ls) := fun h ↦
    hpt ((KIsProof.mkApp_iff hE' hK' hS' hL' hJ' hΓ ht).mpr h)
  rw [SModel.interp_mkApp fun i _ _ ↦
    KIsProof.not_mkApp_take hE' hK' hS' hL' hJ' hΓ ht hhead i] at hw
  have hc : (𝕄).interp E' E'.rules U true cv' lv Γ (const d.recName ls) ρ =
      some (recVal V hV hVV H ER d cv cvR lvR) := by
    simp only [SModel.interp, SModel.ifProof_neg hhead, hlvR, ← hcv' _ _ R'.rtyR, hrecV]
  rw [hc, Option.bind_some] at hw
  obtain ⟨vals, hvals, happ⟩ := Option.bind_eq_some_iff.1 hw
  -- the recursor's type is not a proposition: the code `∅` applies to nothing
  have hvalsne : vals ≠ [] := by
    intro h
    have := SModel.interpList_length hvals
    simp [h, IndDecl.redexArgs] at this
  have hnpT : ¬ KIsProp ER ER.rules d.recLevels true lvR [] d.recType := by
    intro hp
    unfold recVal at happ
    rw [ite_eq_left hp] at happ
    obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil hvalsne
    have h0 : (𝕄).app (∅ : ZFSet.{u}) v = none := by
      show SSet.app ∅ v = none
      unfold SSet.app
      exact dite_eq_right fun ⟨y, hy⟩ ↦ ZFSet.notMem_empty _ hy
    rw [SModel.appList, h0] at happ
    simp at happ
  have hrecK := R'.recK
  rw [IndDecl.recType_eq] at hrecK
  have hel : d.elimLevel.eval lvR ≠ 0 := fun h0 ↦ hnpT (by
    rw [IndDecl.recType_eq]
    exact (KIsProp.pis_iff R'.closedR R'.ktR hSR hLR (lv := lvR) .nil hrecK).mpr
      (by simpa using R'.recBody_prop_iff.mpr h0))
  -- the values of the arguments form a value list of the recursor's telescope
  unfold recVal at happ
  rw [ite_eq_right hnpT, SModel.appList_eq_appVals] at happ
  have hvlen : vals.reverse.length = d.recTele.length := by
    rw [List.length_reverse, SModel.interpList_length hvals]
    simp only [IndDecl.redexArgs_length, IndDecl.recTele_length, IndDecl.recArity, hps, hms,
      his]
  obtain ⟨hTV, hwF⟩ := SModel.appVals_lamTele_inv _ (hTDR lvR) hvlen happ
  obtain ⟨x, isv, msv, Cv, psv, hvrev, hisvlen, hmsvlen, hpsH, hxF, -, -, hB, hmin⟩ :=
    R'.recTele_vals hTV
  have hw' : w = recFun V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      psv msv isv.reverse x := by
    rw [hwF, hvrev]
    have hacc₁ : ((x :: isv) ++ ((msv ++ [Cv]) ++ psv)).drop
        (d.indices.length + d.ctors.length + 2) = psv := by
      rw [show d.indices.length + d.ctors.length + 2 = (x :: isv).length +
        (msv ++ [Cv]).length by simp [hisvlen, hmsvlen]; omega, ← List.drop_drop, List.drop_left,
        List.drop_left]
    have hacc₂ : (((x :: isv) ++ ((msv ++ [Cv]) ++ psv)).drop (d.indices.length + 1)).take
        d.ctors.length = msv := by
      rw [show d.indices.length + 1 = (x :: isv).length by simp [hisvlen], List.drop_left,
        List.append_assoc, List.take_left' hmsvlen]
    have hacc₃ : ((((x :: isv) ++ ((msv ++ [Cv]) ++ psv)).drop 1).take
        d.indices.length) = isv := by
      simp only [List.cons_append, List.drop_succ_cons, List.drop_zero]
      exact List.take_left' hisvlen
    rw [hacc₁, hacc₂, hacc₃]
    rfl
  -- the arguments' values: parameters, motive, and minor premises; indices; major premise
  rw [IndDecl.redexArgs] at hvals
  obtain ⟨vPI, vX, hvPI, hvX, rfl⟩ := SModel.interpList_append_eq_some hvals
  obtain ⟨vP, vI, hvP, hvI, rfl⟩ := SModel.interpList_append_eq_some hvPI
  simp only [SModel.interpList] at hvX
  obtain ⟨vx, hvx, hvX'⟩ := Option.bind_eq_some_iff.1 hvX
  simp only [Option.map_some, Option.some.injEq] at hvX'
  subst hvX'
  have hvIlen : isv.length = vI.reverse.length := by
    rw [List.length_reverse, SModel.interpList_length hvI, his, hisvlen]
  have e : (vP ++ vI ++ [vx]).reverse = vx :: (vI.reverse ++ vP.reverse) := by simp
  rw [e, List.cons_append] at hvrev
  obtain ⟨rfl, hvrev'⟩ := List.cons.inj hvrev.symm
  obtain ⟨hvIrev, hvPrev⟩ := List.append_inj hvrev' hvIlen
  -- in a family of propositions, the declaration is a subsingleton as Rule `ι` reads it
  have hsubP : d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 →
      d.KForcedSubsingleton H := fun hlev ↦ by
    have hlarge : d.largeElim = true := by
      by_contra h
      apply hel
      simp [IndDecl.elimLevel, h, Level.eval]
    rcases helim hlarge with hle | hsub
    · have := Level.le_def.mp hle (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      simp only [Level.eval] at this
      omega
    · exact hsub
  -- the fields as Rule `ι` reads them denote the argument values at the major premise: a forced
  -- field is an index argument, whose value is that of the field's result index
  have hbuild : ∀ vsF : List ZFSet.{u},
      ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (SModel.pushAll (M := 𝕄) ρ₀ psv)) (SModel.pushAll (M := 𝕄) ρ₀ psv)
        (d.ctors[k]).args vsF →
      (𝕄).interpList H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (d.argTypes (d.ctors[k]).args ++ d.params)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ psv) vsF) (d.ctors[k]).indices =
        some isv.reverse →
      (∀ (l : Nat) (hl : l < as.length), d.forcedIndex d.ctors[k] l = none →
        ∃ hlv : l < vsF.reverse.length,
          (𝕄).interp E' E'.rules U true cv' lv Γ as[l] ρ = some vsF.reverse[l]) →
      (𝕄).interpList E' E'.rules U true cv' lv Γ ρ
        (annotateArgs (Ctx.instL ls (d.patTele d.ctors[k]))
          (ps ++ C :: ms ++ d.forceFields d.ctors[k] is as)) = some (vP ++ vsF.reverse) := by
    intro vsF hvsF hisF hpl
    have hvsFlen : vsF.length = (d.ctors[k]).args.length := ArgVals.length hvsF
    have hciLen : (d.ctors[k]).indices.length = is.length := by
      rw [← SModel.interpList_length hisF, List.length_reverse, hisvlen, his]
    have hfsv : (𝕄).interpList E' E'.rules U true cv' lv Γ ρ (d.forceFields d.ctors[k] is as) =
        some vsF.reverse := by
      refine SModel.interpList_of_getElem (by simp [has, hvsFlen]) fun l hl ↦ ?_
      have hl' : l < as.length := by simpa using hl
      rw [d.forceFields_getElem _ is as l hl']
      unfold IndDecl.forceField
      split
      · rename_i i hi
        obtain ⟨hiLen, hvar, -⟩ := d.forcedIndex_spec hi
        rw [List.getD_eq_getElem is _ (hciLen ▸ hiLen)]
        obtain ⟨hvi, hvIi⟩ := SModel.interpList_getElem hvI i (hciLen ▸ hiLen)
        rw [hvIi]
        -- the index argument's value is that of the result index at the argument values
        obtain ⟨hri, hrv⟩ := SModel.interpList_getElem hisF i hiLen
        have hci : ((d.ctors[k]).indices[i]).erase =
            bvar ((d.ctors[k]).args.length - 1 - l) := by
          rw [← List.getD_eq_getElem _ (sort .zero) hiLen]; exact hvar
        rw [R'.index_val hk hpsH hvsF hci (by omega)] at hrv
        have e1 : vI[i] = isv.reverse[i]'hri := by
          simp only [hvIrev, List.reverse_reverse]
        rw [e1, ← Option.some.inj hrv, List.getElem_reverse,
          getElem_congr_idx (show vsF.length - 1 - l = (d.ctors[k]).args.length - 1 - l by omega)]
      · rename_i hnf
        obtain ⟨hlv, hv⟩ := hpl l hl' hnf
        exact hv
    rw [SModel.interpList_eq_of_map_erase hS' hL' (map_erase_annotateArgs _ _),
      SModel.interpList_append, hvP, Option.bind_some, hfsv, Option.map_some]
  obtain ⟨vs, hσv, hvs, hisv, hxv⟩ : ∃ vs : List ZFSet.{u},
      (𝕄).interpList E' E'.rules U true cv' lv Γ ρ
        (annotateArgs (Ctx.instL ls (d.patTele d.ctors[k]))
          (ps ++ C :: ms ++ d.forceFields d.ctors[k] is as)) = some (vP ++ vs.reverse) ∧
      ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (SModel.pushAll (M := 𝕄) ρ₀ psv)) (SModel.pushAll (M := 𝕄) ρ₀ psv)
        (d.ctors[k]).args vs ∧
      (𝕄).interpList H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (d.argTypes (d.ctors[k]).args ++ d.params)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ psv) vs) (d.ctors[k]).indices =
        some isv.reverse ∧
      x = if d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 then ∅
        else ctorCode k vs := by
    rw [← indFam_fix] at hxF
    obtain ⟨k', hk', vs', hvs', his', hx'⟩ := hxF
    by_cases hlev : d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0
    · -- a family of propositions: a field that is not forced is a proof, of value `∅`
      have hsub := hsubP hlev
      obtain rfl : k = k' := by have := hsub.1; omega
      refine ⟨vs', hbuild vs' hvs' his' fun l hl hnf ↦ ?_, hvs', his', hx'⟩
      have hvs'len : vs'.length = (d.ctors[k]).args.length := ArgVals.length hvs'
      have hpm : (d.ctors[k]).args.length - 1 - l < (d.ctors[k]).args.length := by omega
      have hP : d.KProofAt H (d.ctors[k]).args _ hpm := by
        rcases hsub.2 _ (List.getElem_mem hk) _ hpm with hP | hF
        · exact hP
        · rw [show (d.ctors[k]).args.length - 1 - ((d.ctors[k]).args.length - 1 - l) = l by
            omega, hnf] at hF
          simp at hF
      have hσlen := hσ.len
      have hΘlen : (Ctx.instL ls (d.patTele d.ctors[k])).length =
          d.params.length + 1 + d.ctors.length + (d.ctors[k]).args.length := by
        simp [Ctx.instL, IndDecl.patternLength]
      have hLlen : (ps ++ C :: ms ++ d.forceFields d.ctors[k] is as).length =
          d.params.length + 1 + d.ctors.length + (d.ctors[k]).args.length := by
        simp [hps, hms, has]; omega
      have hpf := R'.field_proof (lv := lv) hE' hK' hJ' hT' hR' hG' hlsWF hk hΓ hσ hpm hP l
        (by omega) (by rw [annotateArgs_length, hLlen]; omega)
      rw [annotateArgs_getElem _ _ _ (by rw [hLlen]; omega) (by omega)] at hpf
      have hfl : (ps ++ C :: ms ++ d.forceFields d.ctors[k] is as)[
          d.params.length + 1 + d.ctors.length + l]'(by rw [hLlen]; omega) = as[l] := by
        rw [List.getElem_append_right (by simp [hps, hms]; omega)]
        rw [getElem_congr_idx (show d.params.length + 1 + d.ctors.length + l -
          (ps ++ C :: ms).length = l by simp [hps, hms]; omega), d.forceFields_getElem _ is as l hl]
        unfold IndDecl.forceField
        rw [hnf]
      rw [hfl] at hpf
      have hpa : KIsProof E' E'.rules U true lv Γ as[l] :=
        KIsProof.congr hS' hL' (CtxJoin.refl _) (by rw [erase_ann]; exact LEquiv.refl _) hpf
      refine ⟨by simp [hvs'len]; omega, ?_⟩
      rw [SModel.interp_proof_eq hE' hK' hS' hL' hJ' _ hpa, List.getElem_reverse,
        getElem_congr_idx (show vs'.length - 1 - l = (d.ctors[k]).args.length - 1 - l by omega),
        R'.argVal_proof hk hpsH hvs' hpm hP (by omega)]
    · -- a family of data: the major premise is an application of the `k`-th constructor
      rw [ite_eq_right hlev] at hx'
      have hxne : x ≠ ∅ := by rw [hx']; exact pair_ne_empty _ _
      have hmaj : ¬ KIsProof E' E'.rules U true lv Γ
          (mkApp (const (d.ctors[k]).name ls') (ps' ++ as)) := fun h ↦
        hxne (Option.some.inj (hvx.symm.trans (SModel.interp_proof_eq hE' hK' hS' hL' hJ' _ h)))
      have hchead : ¬ KIsProof E' E'.rules U true lv Γ (const (d.ctors[k]).name ls') := fun h ↦
        hmaj ((KIsProof.mkApp_iff hE' hK' hS' hL' hJ' hΓ hT₀).mpr h)
      have hlv' : ModelStructure.levelsVal lv ls' =
          ModelStructure.levelsVal lvR (Level.params d.nlevels) := by
        rw [← hlvR]
        exact ModelStructure.levelsVal_eq_params hls'Len (hlvAgree lv)
      rw [SModel.interp_mkApp fun i _ _ ↦
        KIsProof.not_mkApp_take hE' hK' hS' hL' hJ' hΓ hT₀ hchead i] at hvx
      have hcc : (𝕄).interp E' E'.rules U true cv' lv Γ (const (d.ctors[k]).name ls') ρ =
          some (ctorVal V hV hVV H d (ModelStructure.levelsVal lvR (Level.params d.nlevels))
            R'.EM.cv k d.ctors[k]) := by
        simp only [SModel.interp, SModel.ifProof_neg hchead, hlv', ← hcv' _ _ (R'.ctyR k hk),
          R'.cv_c k hk]
      rw [hcc, Option.bind_some] at hvx
      obtain ⟨vm, hvm, happm⟩ := Option.bind_eq_some_iff.1 hvx
      rw [ctorVal, ite_eq_right hlev, SModel.appList_eq_appVals] at happm
      have hTDc := SEnvModel.teleDefined R'.wfH (Env.AnnotatedBy.refl R'.wfH R'.ktH) R'.ktH
        R'.kbH R'.kiH R'.EM (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (R'.EM.envOf_nil (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ρ₀)
        (Δ := d.argTypes (d.ctors[k]).args ++ d.params) (by simpa using (R'.ctors k hk).args)
      have hvmlen : vm.reverse.length = (d.argTypes (d.ctors[k]).args ++ d.params).length := by
        rw [List.length_reverse, SModel.interpList_length hvm]
        simp [hps', has]
        omega
      obtain ⟨-, hxeq⟩ := SModel.appVals_lamTele_inv _ hTDc hvmlen happm
      obtain ⟨vps', vas, -, hvas, rfl⟩ := SModel.interpList_append_eq_some hvm
      have hvaslen : vas.reverse.length = (d.ctors[k]).args.length := by
        rw [List.length_reverse, SModel.interpList_length hvas, has]
      rw [List.reverse_append, List.take_left' hvaslen, hx', ctorCode_inj] at hxeq
      obtain ⟨hkk, rfl⟩ := hxeq
      obtain rfl := hkk.symm
      refine ⟨vas.reverse, hbuild _ hvs' his' fun l hl _ ↦ ?_, hvs', his',
        by rw [ite_eq_right hlev]; exact hx'⟩
      obtain ⟨hlv, hv⟩ := SModel.interpList_getElem hvas l hl
      exact ⟨by simpa using hlv, by simpa using hv⟩
  -- the reduct denotes the template at the values of the arguments, the `ι`-equation
  have hrecV' : cvR d.recName (ModelStructure.levelsVal lvR (Level.params d.recLevels)) =
      recVal V hV hVV H ER d cv cvR lvR := by
    rw [← hlvR, ← hlsLen, ModelStructure.levelsVal_levelsVal_params, hlvR, hrecV]
  have hge := R'.graph_eq (fun ps₁ hps₁ hlev ↦
    R'.det_of_subsingleton (hsubP hlev).subsingleton hps₁) hel hmsvlen hpsH hmin hk hvs hisv
  rw [R'.reduct_val hE' hK' hJ' hJR' hT' hR' hG' hcv' hlvR.symm hlsWF hk hΓ hσ hσv,
    List.reverse_append, List.reverse_reverse, ← hvPrev,
    R'.template_val hel hrecV' hk hmsvlen hB hpsH hvs, hge, ← hxv, ← hw']

end Sound

end SSet

end Eigenius
