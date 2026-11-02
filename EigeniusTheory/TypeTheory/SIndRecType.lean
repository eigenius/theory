module

public import EigeniusTheory.TypeTheory.SIndRec

/-!
# The type of the recursor in the set-theoretic model

Chapter 2, Section 2.6 (`def:mltt-recursor`) and Section 2.9.3 (the inductive families of the
stratified model).

The recursor's type is read in an environment `ER` that extends the environment `H` of the family
and declares the constructors (`RecSetting`): the family denotes its code there and in a model of
`H`, and each constructor its value. At values of the recursor's telescope, each minor premise,
applied to the argument values of its constructor and to values of the induction hypotheses in
their types, has its body at the motive's value at the constructor's application (`minor_app`):
its fields correspond to the constructor's telescope in `H` (`fields_corr`), the values lie in
the types of the hypotheses (`ihType_mem`, `teleVals_ihTypesFrom`), and the body denotes the
motive's value there (`minorBody_val`). Where the motive is not into propositions, the minor
premise maps the codes of induction hypotheses in the motive's fibers into the motive's fiber
(`minor_spec`); where it is, the fiber at the constructor's application has `∅` when the fibers
along the recursive arguments have it (`minor_spec_prop`).

The recursor's value (`recVal`) is `∅` where its type is a proposition, and otherwise the curried
code of the function the graph of its `ι`-equations defines. It lies in its type (`recVal_mem`):
where the motive is not into propositions, by totality of the graph on the family's fixed point
(`recVal_mem_data`); where it is, since the motive's fibers along the family have `∅`, by
induction on the fixed point (`recVal_mem_prop`). The graph is functional for a family of
propositions eliminated into every universe by the kernel's elimination restriction: the
declaration is then a subsingleton (`KSubsingleton`), and the argument values of a constructor
application are determined by the values of its indices (`det_of_subsingleton`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-- Each argument of a constructor with `m` arguments is a proof or is one of the result
indices `idx`, as the kernel checks it (`def:mltt-subsingleton`), innermost first: the type of
the argument after `rest` earlier ones infers a universe of level `0`, or an index erases to the
argument's variable `m - 1 - rest.length`. -/
def IndDecl.KArgsProofOrIndex (d : IndDecl) (E : Env) (idx : List Term) (m : Nat) :
    List CtorArg → Prop
  | [] => True
  | a :: rest =>
      ((∃ D ℓ, Inf E E.rules d.nlevels true (d.argTypes rest ++ d.params)
          (d.argType rest.length a) D ∧ E.rules.DefEq D (sort ℓ) ∧ ℓ ≈ Level.zero) ∨
        ∃ t ∈ idx, t.erase = bvar (m - 1 - rest.length)) ∧
      d.KArgsProofOrIndex E idx m rest

/-- A subsingleton declaration as the kernel checks it (`def:mltt-subsingleton`): there is at
most one constructor, and each of its arguments is a proof or one of its result indices. -/
def IndDecl.KSubsingleton (d : IndDecl) (E : Env) : Prop :=
  d.ctors.length ≤ 1 ∧ ∀ c ∈ d.ctors, d.KArgsProofOrIndex E c.indices c.args.length c.args

/-- The condition of `KArgsProofOrIndex` at a position. -/
theorem IndDecl.KArgsProofOrIndex.at {d : IndDecl} {E : Env} {idx : List Term} {m : Nat} :
    ∀ {A : List CtorArg}, d.KArgsProofOrIndex E idx m A → ∀ (p : Nat) (hp : p < A.length),
      (∃ D ℓ, Inf E E.rules d.nlevels true (d.argTypes (A.drop (p + 1)) ++ d.params)
        (d.argType (A.length - 1 - p) A[p]) D ∧ E.rules.DefEq D (sort ℓ) ∧ ℓ ≈ Level.zero) ∨
      ∃ t ∈ idx, t.erase = bvar (m - 1 - (A.length - 1 - p))
  | a :: rest, h, 0, _ => by
    have e : (a :: rest).length - 1 - 0 = rest.length := by simp
    rw [e]
    exact h.1
  | a :: rest, h, p + 1, hp => by
    have e : (a :: rest).length - 1 - (p + 1) = rest.length - 1 - p := by simp; omega
    rw [e]
    exact KArgsProofOrIndex.at h.2 p (by simpa using hp)

namespace SModel

variable {M : SModel.{u}} {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}
  {cv : Name → (Nat → Nat) → M.Val} {lv : Nat → Nat}

/-- Terms in a list with the same values at two environments have the same value there. -/
theorem interp_eq_of_interpList_eq {Γ : Ctx} {ρ ρ' : Nat → M.Val} :
    ∀ {ts : List Term} {vs : List M.Val}, interpList M E S U k1 cv lv Γ ρ ts = some vs →
      interpList M E S U k1 cv lv Γ ρ' ts = some vs → ∀ t ∈ ts,
        M.interp E S U k1 cv lv Γ t ρ = M.interp E S U k1 cv lv Γ t ρ'
  | t :: ts, vs, h, h', s, hs => by
    simp only [interpList] at h h'
    obtain ⟨v, hv, h₁⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.1 h₁
    obtain ⟨v', hv', h₁'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨ws', hws', hvs'⟩ := Option.map_eq_some_iff.1 h₁'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hvs'
    rcases List.mem_cons.1 hs with rfl | hs
    · rw [hv, hv']
    · exact interp_eq_of_interpList_eq hws hws' s hs

end SModel

namespace SSet

variable (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n)) (hVV : ∀ n, V n ∈ V (n + 1))

local notation "𝕄" => model V hV hVV

/-- The setting of a recursor's semantics: a model `EM` of the environment `H` of the family in
which the family denotes its code, an environment `ER` that extends `H` and declares the
constructors at their values under the valuation `cvR`, the kernel's checks of the declaration,
and the level valuation `lvR` of the recursor's parameters, read by the family through its own
parameters. The family's indices and parameters do not mention the family (`famFree`). -/
structure RecSetting (H ER : Env) (d : IndDecl) (cv cvR : Name → (Nat → Nat) → ZFSet.{u})
    (lvR : Nat → Nat) where
  EM : SEnvModel H d.nlevels true (𝕄)
  wfH : H.WF
  ktH : H.KTyped H.rules true
  kbH : H.KTypedBodies H.rules true
  kiH : H.KIndWf
  cv_ne : ∀ c, c ≠ d.name → EM.cv c = cv c
  cv_D : EM.cv d.name (ModelStructure.levelsVal lvR (Level.params d.nlevels)) =
    famCode V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
  dty : H.type? d.name = some (d.nlevels, d.familyType)
  famFree : ∀ T ∈ d.indices ++ d.params, ¬ Mentions d.name T.erase
  defI : (𝕄).TeleDefined H H.rules d.nlevels true cv
    (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ (d.indices ++ d.params)
  fibSet : ∀ ps, (𝕄).TeleVals H H.rules d.nlevels true EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps → ∀ is,
    ∃ Z : ZFSet.{u}, (Z : Set ZFSet.{u}) =
      indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps) is
  pos : d.Positive
  nondep : d.Nondep
  ctors : ∀ (k : Nat) (hk : k < d.ctors.length), d.KCtorTyped H d.ctors[k]
  ctorK : ∀ (k : Nat) (hk : k < d.ctors.length),
    KType H H.rules d.nlevels true [] (d.ctorType d.ctors[k])
  ctorLW : ∀ (k : Nat) (hk : k < d.ctors.length), (d.ctorType d.ctors[k]).LevelWF d.nlevels
  paramsH : KWfCtx H H.rules d.nlevels true d.params
  closedR : ER.ClosedTypes
  ktR : ER.KTyped ER.rules true
  joinU : SortJoin ER ER.rules d.recLevels true
  joinN : SortJoin ER ER.rules d.nlevels true
  typeLe : ∀ c x, H.type? c = some x → ER.type? c = some x
  rulesLe : ∀ {t u}, H.rules.R t u → ER.rules.R t u
  kgLe : H.KGLe ER ER.rules
  cv_R : ∀ c x, H.type? c = some x → EM.cv c = cvR c
  dtyR : ER.type? d.name = some (d.nlevels, d.familyType)
  rtyR : ER.type? d.recName = some (d.recLevels, d.recType)
  closed : d.Closed
  recLW : d.recType.LevelWF d.recLevels
  famLW : d.familyType.LevelWF d.nlevels
  ctyR : ∀ (k : Nat) (hk : k < d.ctors.length),
    ER.type? (d.ctors[k]).name = some (d.nlevels, d.ctorType d.ctors[k])
  cv_c : ∀ (k : Nat) (hk : k < d.ctors.length),
    cvR (d.ctors[k]).name (ModelStructure.levelsVal lvR (Level.params d.nlevels)) =
      ctorVal V hV hVV H d (ModelStructure.levelsVal lvR (Level.params d.nlevels)) EM.cv k
        d.ctors[k]
  recK : KType ER ER.rules d.recLevels true [] d.recType

omit V hV hVV in
/-- Reading the valuation of the parameters through the parameters again does not change it. -/
theorem levelsVal_params_idem (lv : Nat → Nat) (n : Nat) :
    ModelStructure.levelsVal (ModelStructure.levelsVal lv (Level.params n)) (Level.params n) =
      ModelStructure.levelsVal lv (Level.params n) := by
  funext i
  by_cases hi : i < n
  · simp [ModelStructure.levelsVal, Level.params, List.getElem?_map, List.getElem?_range hi,
      Level.eval]
  · have hn : (Level.params n)[i]? = none := List.getElem?_eq_none (by simp; omega)
    simp only [ModelStructure.levelsVal, hn]
    rfl

namespace RecSetting

variable {V hV hVV} {H ER : Env} {d : IndDecl} {cv cvR : Name → (Nat → Nat) → ZFSet.{u}}
  {lvR : Nat → Nat} (R : RecSetting V hV hVV H ER d cv cvR lvR)
include R

theorem closedH : H.ClosedTypes := R.wfH.closedTypes

theorem joinH : SortJoin H H.rules d.nlevels true :=
  SortJoin.env R.wfH (Env.AnnotatedBy.refl R.wfH R.ktH) R.ktH R.kbH R.kiH

/-- The constructor's telescope, read in `ER` with the recursor's level parameters. -/
theorem argsR {k : Nat} (hk : k < d.ctors.length) :
    KWfCtx ER ER.rules d.recLevels true (d.argTypes (d.ctors[k]).args ++ d.params) :=
  (KWfCtx.mono' R.typeLe R.rulesLe R.kgLe (R.ctors k hk).args).monoU (Nat.le_add_right _ _)

/-- The indices of the recursive arguments, read in `ER` with the recursor's level
parameters. -/
theorem recurR {k : Nat} (hk : k < d.ctors.length) :
    d.KRecurTyped ER d.recLevels (d.ctors[k]).args := by
  intro i hi Θ idx hai
  obtain ⟨h₁, h₂⟩ := IndDecl.KArgsRecurTyped.get d (IndDecl.KArgsRecurTyped.mono d R.typeLe
    R.rulesLe R.kgLe (R.ctors k hk).recur) i hi hai
  exact ⟨h₁.monoU (Nat.le_add_right _ _), h₂⟩

end RecSetting

/-- The value lists of the arguments' types give those of a suffix of the arguments. -/
theorem teleVals_argTypes_drop {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}
    {cv : Name → (Nat → Nat) → ZFSet.{u}} {lv : Nat → Nat} {d : IndDecl} {Γ : Ctx}
    {ρ : Nat → ZFSet.{u}} {A : List CtorArg} {vs : List ZFSet.{u}} (j : Nat)
    (h : (model V hV hVV).TeleVals E S U k1 cv lv Γ ρ (d.argTypes A) vs) :
    (model V hV hVV).TeleVals E S U k1 cv lv Γ ρ (d.argTypes (A.drop j)) (vs.drop j) := by
  have hlen := h.length
  rw [IndDecl.argTypes_length] at hlen
  have hsplit : d.argTypes A = (d.argTypes A).take j ++ d.argTypes (A.drop j) := by
    rw [← IndDecl.argTypes_drop, List.take_append_drop]
  rw [hsplit, ← List.take_append_drop j vs] at h
  have hl : (vs.take j).length = ((d.argTypes A).take j).length := by
    simp [hlen]
  exact ((SModel.teleVals_append _ _ hl).1 h).1

/-- Non-dependence at a recursive position: the telescope of the argument there does not depend
on the recursive arguments outside it. -/
theorem argsNondep_at : ∀ {A : List CtorArg}, IndDecl.argsNondep A →
    ∀ (p : Nat) (hp : p < A.length) {Θ idx : List Term}, A[p] = .recur Θ idx →
    ∀ (j : Nat) (hj : j < (A.drop (p + 1)).length), (A.drop (p + 1))[j].IsRecur → TeleFree j Θ
  | .recur _ _ :: _, h, 0, _, _, _, hap => by
    cases hap
    exact h.1
  | .plain _ :: _, _, 0, _, _, _, hap => by cases hap
  | _ :: A, h, p + 1, hp, _, _, hap =>
    argsNondep_at (A := A) h.2 p (by simpa using hp) hap

/-- Positivity at a recursive position. -/
theorem positive_at {D : Name} {A : List CtorArg} (h : ∀ a ∈ A, a.Positive D) {p : Nat}
    (hp : p < A.length) {Θ idx : List Term} (hap : A[p] = .recur Θ idx) :
    (∀ T ∈ Θ, ¬ Mentions D T.erase) ∧ ∀ s ∈ idx, ¬ Mentions D s.erase := by
  have := h _ (List.getElem_mem hp)
  rw [hap] at this
  exact this

/-- The telescope of the recursive argument at a position is well formed over the arguments
outside it. -/
theorem recTele_wf {E : Env} {U : Nat} {d : IndDecl} {A : List CtorArg}
    (hargs : KWfCtx E E.rules U true (d.argTypes A ++ d.params)) {p : Nat} (hp : p < A.length)
    {Θ idx : List Term} (hap : A[p] = .recur Θ idx) :
    KWfCtx E E.rules U true (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params)) := by
  have hent : (d.argTypes A)[p]'(by rw [IndDecl.argTypes_length]; exact hp) =
      pis Θ (mkApp d.self (varsFrom (Θ.length + (A.length - 1 - p)) d.params.length ++ idx)) := by
    rw [IndDecl.argTypes_getElem _ _ _ hp, hap]; rfl
  have hsplit : d.argTypes A = (d.argTypes A).take p ++ (d.argTypes A)[p]'(by
      rw [IndDecl.argTypes_length]; exact hp) :: d.argTypes (A.drop (p + 1)) := by
    rw [← IndDecl.argTypes_drop, ← List.drop_eq_getElem_cons, List.take_append_drop]
  rw [hsplit, List.append_assoc, List.cons_append, hent] at hargs
  have hK := KWfCtx.entry' hargs
  have hΓ : KWfCtx E E.rules U true (d.argTypes (A.drop (p + 1)) ++ d.params) := by
    have := hargs.drop ((d.argTypes A).take p).length
    rw [List.drop_left] at this
    exact this.tail
  exact (KType.pis_inv hΓ hK).1

open Classical in
/-- The value of the recursor at the valuation `lvR` of its level parameters, read in `ER`
under `cvR`: `∅` where its type is a proposition, and otherwise the curried code on its
telescope of the function the graph defines, at the values of the parameters, the minor
premises, the indices, and the major premise. -/
noncomputable def recVal (H ER : Env) (d : IndDecl) (cv cvR : Name → (Nat → Nat) → ZFSet.{u})
    (lvR : Nat → Nat) : ZFSet.{u} :=
  if KIsProp ER ER.rules d.recLevels true lvR [] d.recType then ∅ else
    (𝕄).lamTele ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.recTele fun vs ↦
      recFun V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (vs.drop (d.indices.length + d.ctors.length + 2))
        ((vs.drop (d.indices.length + 1)).take d.ctors.length)
        ((vs.drop 1).take d.indices.length).reverse (vs.headD ∅)

section Spec

variable {V hV hVV} {H ER : Env} {d : IndDecl} {cv cvR : Name → (Nat → Nat) → ZFSet.{u}}
  {lvR : Nat → Nat}

/-- In an environment `E'` in which the family's constant denotes its code read in `H`, a typed
application of the family to the variables of the parameters and to indices denotes, at an
environment of its context, the fiber at the values of the parameters and of the indices
(`interp_famApp_vars` without a model of `E'`). -/
theorem interp_famApp_varsC {E' : Env} {U' : Nat} (hE' : E'.ClosedTypes)
    (hK' : E'.KTyped E'.rules true) (hJ' : SortJoin E' E'.rules U' true)
    {cv' : Name → (Nat → Nat) → ZFSet.{u}} {lv' : Nat → Nat}
    (hD : cv' d.name (ModelStructure.levelsVal lv' (Level.params d.nlevels)) =
      famCode V hV hVV H d cv (ModelStructure.levelsVal lv' (Level.params d.nlevels)))
    (hDty' : E'.type? d.name = some (d.nlevels, d.familyType))
    (hls : ∀ l ∈ Level.params d.nlevels, l.WF U')
    (hdefI : (𝕄).TeleDefined H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lv' (Level.params d.nlevels)) [] ρ₀ (d.indices ++ d.params))
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U' true Γ) {k : Nat} {idx : List Term}
    (hidxlen : idx.length = d.indices.length) {T : Term}
    (hinf : Inf E' E'.rules U' true Γ (mkApp d.self (varsFrom k d.params.length ++ idx)) T)
    (hk : k + d.params.length ≤ Γ.length) {ρ : Nat → ZFSet.{u}}
    (hρ : SModel.EnvOfC (𝕄) E' U' true cv' lv' Γ ρ)
    {ps : List ZFSet.{u}} (hpslen : ps.length = d.params.length)
    (hps : ∀ i, ρ (i + k) = SModel.pushAll (M := 𝕄) ρ₀ ps i) {W : ZFSet.{u}}
    (hW : (𝕄).interp E' E'.rules U' true cv' lv' Γ
      (mkApp d.self (varsFrom k d.params.length ++ idx)) ρ = some W) :
    ∃ is, (𝕄).interpList E' E'.rules U' true cv' lv' Γ ρ idx = some is ∧
      is.length = d.indices.length ∧
      (𝕄).TeleVals H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lv' (Level.params d.nlevels)) [] ρ₀ (d.indices ++ d.params)
        (is.reverse ++ ps) ∧
      W = famSet V hV hVV H d cv (ModelStructure.levelsVal lv' (Level.params d.nlevels)) ps is := by
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hargslen : (varsFrom k d.params.length ++ idx).length =
      d.indices.length + d.params.length := by
    simp only [List.length_append, varsFrom_length, hidxlen]
    omega
  have hhead := KIsProof.not_famConst hE' hK' hS hL hJ' hDty' hΓ (Level.params_length _) hls lv'
  have hspine : ∀ i, 1 ≤ i → i ≤ (varsFrom k d.params.length ++ idx).length →
      ¬ KIsProof E' E'.rules U' true lv' Γ (mkApp (const d.name (Level.params d.nlevels))
        ((varsFrom k d.params.length ++ idx).take i)) :=
    fun i _ _ ↦ KIsProof.not_mkApp_take hE' hK' hS hL hJ' hΓ hinf hhead i
  obtain ⟨ps', is, hargs, his, htele, rfl⟩ :=
    interp_famApp_inv hspine hhead hD hdefI hargslen hW
  obtain ⟨as, bs, has, hbs, hab⟩ := SModel.interpList_append_eq_some hargs
  have hvars := SModel.interpList_varsFrom_of_envOfC hE' hK' hJ' lv' hΓ hρ (k := k)
    (n := d.params.length) hk
  rw [has] at hvars
  simp only [hps] at hvars
  have hrev : (List.range d.params.length).reverse.map
      (fun i ↦ SModel.pushAll (M := 𝕄) ρ₀ ps i) = ps.reverse := by
    rw [← hpslen]
    exact SModel.map_range_reverse_pushAll (M := 𝕄) ρ₀ ps
  rw [hrev] at hvars
  obtain rfl := Option.some.inj hvars
  have hps'len : ps'.reverse.length = ps.reverse.length := by
    have h₁ := htele.length
    simp only [List.length_append, List.length_reverse, his] at h₁ ⊢
    omega
  obtain ⟨hps', rfl⟩ := List.append_inj hab hps'len
  obtain rfl := List.reverse_inj.1 hps'
  exact ⟨is, hbs, his, htele, rfl⟩

/-- Definedness of the telescopes at each recursive position gives `RecTeleDefined`. -/
theorem recTeleDefined_of_pos {E : Env} {lv : Nat → Nat} {ρP : Nat → ZFSet.{u}} :
    ∀ {A : List CtorArg} {vs : List ZFSet.{u}},
      (∀ (p : Nat) (hp : p < A.length) {Θ idx : List Term}, A[p] = .recur Θ idx →
        (model V hV hVV).TeleDefined E E.rules d.nlevels true cv lv
          (d.argTypes (A.drop (p + 1)) ++ d.params)
          (SModel.pushAll (M := model V hV hVV) ρP (projRec (A.drop (p + 1)) (vs.drop (p + 1))))
          Θ) →
      RecTeleDefined V hV hVV E d cv lv ρP A vs
  | .plain _ :: A, _ :: vs, h => recTeleDefined_of_pos (A := A) (vs := vs) fun p hp _ _ hap ↦
      h (p + 1) (by simp; omega) hap
  | .recur _ _ :: A, _ :: vs, h =>
    ⟨recTeleDefined_of_pos (A := A) (vs := vs) fun p hp _ _ hap ↦ h (p + 1) (by simp; omega) hap,
      h 0 (by simp) rfl⟩
  | [], _, _ => trivial
  | .plain _ :: _, [], _ => trivial
  | .recur _ _ :: _, [], _ => trivial

/-- The arguments outside a position, in the constructor's telescope in `H`. -/
theorem argsDrop_wf {E : Env} {U : Nat} {A : List CtorArg}
    (hargs : KWfCtx E E.rules U true (d.argTypes A ++ d.params)) {j : Nat} (hj : j ≤ A.length) :
    KWfCtx E E.rules U true (d.argTypes (A.drop j) ++ d.params) := by
  have := hargs.drop j
  rwa [List.drop_append_of_le_length (by simp; omega), IndDecl.argTypes_drop] at this

/-- The telescope of a recursive argument is defined at the argument values outside it, read
through their projection, by validity in the model of `H`. -/
theorem RecSetting.teleDefined_at (R : RecSetting V hV hVV H ER d cv cvR lvR) {k : Nat}
    (hk : k < d.ctors.length) {ps : List ZFSet.{u}}
    (hps : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps)
    {vs : List ZFSet.{u}}
    (hTVH : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) d.params
      (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.argTypes (d.ctors[k]).args) vs)
    {p : Nat} (hp : p < (d.ctors[k]).args.length) {Θ idx : List Term}
    (hap : (d.ctors[k]).args[p] = .recur Θ idx) :
    (𝕄).TeleDefined H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
        (projRec ((d.ctors[k]).args.drop (p + 1)) (vs.drop (p + 1)))) Θ := by
  have hE := R.closedH
  have hS : H.rules.Stable := Env.rules_stable H
  have hL : H.rules.LevelCompat := Env.rules_levelCompat H
  have h₀ : H.AnnotatedBy H := Env.AnnotatedBy.refl R.wfH R.ktH
  have hJ : SortJoin H H.rules d.nlevels true := R.joinH
  have hcmem : d.ctors[k] ∈ d.ctors := List.getElem_mem hk
  have hTVo := teleVals_argTypes_drop V hV hVV (p + 1) hTVH
  have hρP : R.EM.EnvOf (ModelStructure.levelsVal lvR (Level.params d.nlevels)) d.params
      (SModel.pushAll (M := 𝕄) ρ₀ ps) := by
    have := SEnvModel.envOf_pushAll hE R.ktH hJ R.EM _ (R.EM.envOf_nil _ ρ₀) (Δ := d.params)
      (by simpa using R.paramsH) hps
    simpa using this
  have hρo := SEnvModel.envOf_pushAll hE R.ktH hJ R.EM _ hρP
    (argsDrop_wf (R.ctors k hk).args (j := p + 1) (by omega)) hTVo
  have hΘH := recTele_wf (R.ctors k hk).args hp hap
  have hTD := SEnvModel.teleDefined R.wfH h₀ R.ktH R.kbH R.kiH R.EM _ hρo hΘH
  have hposΘ := (positive_at (R.pos _ hcmem).1 hp hap).1
  have hsame : SModel.TeleSame (𝕄) H H.rules d.nlevels R.EM.cv H H.rules d.nlevels cv true
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params) Θ :=
    SModel.teleSame_cv hS hL fun B hB c hc ↦ R.cv_ne c fun h ↦ hposΘ B hB (h ▸ hc)
  have hTD' := (hsame.teleDefined).1 hTD
  have hagree : SModel.TeleAgree (𝕄) H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) (vs.drop (p + 1)))
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
        (projRec ((d.ctors[k]).args.drop (p + 1)) (vs.drop (p + 1)))) Θ :=
    teleAgree_projRec hS hL (by rw [hTVo.length, IndDecl.argTypes_length])
      (argsNondep_at (R.nondep _ hcmem) p hp hap)
  exact (hagree.teleCorr.teleDefined).1 hTD'

/-- The recursor's telescope is well formed. -/
theorem RecSetting.recTele_ctx (R : RecSetting V hV hVV H ER d cv cvR lvR) :
    KWfCtx ER ER.rules d.recLevels true d.recTele := by
  have hrecK := R.recK
  rw [IndDecl.recType_eq] at hrecK
  obtain ⟨hctxT, -⟩ := KType.pis_inv .nil hrecK
  simpa using hctxT

/-- The parameters, read in `ER` with the recursor's level parameters. -/
theorem RecSetting.paramsR (R : RecSetting V hV hVV H ER d cv cvR lvR) :
    KWfCtx ER ER.rules d.recLevels true d.params := by
  have heq : d.recTele = ([d.majorType] ++ liftTele (d.ctors.length + 1) 0 d.indices ++
      (d.minorsFrom d.ctors 0 ++ [d.motiveType])) ++ d.params := by
    simp only [IndDecl.recTele, IndDecl.baseTele, List.append_assoc]
  have := R.recTele_ctx.drop ([d.majorType] ++ liftTele (d.ctors.length + 1) 0 d.indices ++
    (d.minorsFrom d.ctors 0 ++ [d.motiveType])).length
  rwa [heq, List.drop_left] at this

/-- The type of the motive is a type over the parameters. -/
theorem RecSetting.motiveK (R : RecSetting V hV hVV H ER d cv cvR lvR) :
    KType ER ER.rules d.recLevels true d.params d.motiveType := by
  have heq : d.recTele = ([d.majorType] ++ liftTele (d.ctors.length + 1) 0 d.indices ++
      d.minorsFrom d.ctors 0) ++ d.motiveType :: d.params := by
    simp only [IndDecl.recTele, IndDecl.baseTele, List.append_assoc, List.cons_append,
      List.nil_append]
  have := R.recTele_ctx
  rw [heq] at this
  exact KWfCtx.entry' this

/-- The context of the `k`-th constructor's minor premise, the minor premises before it, the
motive, and the parameters, is well formed. -/
theorem RecSetting.minorCtx_wf (R : RecSetting V hV hVV H ER d cv cvR lvR) {k : Nat}
    (hk : k < d.ctors.length) :
    KWfCtx ER ER.rules d.recLevels true
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params) := by
  have heq : d.recTele = ([d.majorType] ++ liftTele (d.ctors.length + 1) 0 d.indices ++
      (d.minorsFrom (d.ctors.drop (k + 1)) (k + 1) ++ [d.minorType d.ctors[k] k])) ++
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params) := by
    rw [IndDecl.recTele, IndDecl.baseTele, IndDecl.minorsFrom_split d hk]
    simp only [List.append_assoc]
  have := R.recTele_ctx.drop ([d.majorType] ++ liftTele (d.ctors.length + 1) 0 d.indices ++
    (d.minorsFrom (d.ctors.drop (k + 1)) (k + 1) ++ [d.minorType d.ctors[k] k])).length
  rwa [heq, List.drop_left] at this

/-- The minor premise of the `k`-th constructor is a type over the minor premises before it, the
motive, and the parameters. -/
theorem RecSetting.minorType_k (R : RecSetting V hV hVV H ER d cv cvR lvR) {k : Nat}
    (hk : k < d.ctors.length) :
    KType ER ER.rules d.recLevels true
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params)
      (d.minorType d.ctors[k] k) := by
  have hcKR : KType ER ER.rules d.recLevels true [] (d.ctorType d.ctors[k]) :=
    ((R.ctorK k hk).mono' R.typeLe R.rulesLe R.kgLe).monoU (Nat.le_add_right _ _)
  have hCtR := IndDecl.KCtorTyped.mono d R.typeLe R.rulesLe R.kgLe (R.ctors k hk) (E' := ER)
  have hls : ∀ l ∈ Level.params d.nlevels, l.WF d.recLevels :=
    fun l hl ↦ (Level.params_wf _ l hl).mono (Nat.le_add_right _ _)
  have hΔ : (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]).length = k + 1 := by
    simp [IndDecl.minorsFrom_length, List.length_take, Nat.min_eq_left hk.le]
  have hmot : (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType])[k]'(by rw [hΔ]; omega) =
      d.motiveType := by
    rw [List.getElem_append_right (by simp [IndDecl.minorsFrom_length, Nat.min_eq_left hk.le])]
    simp
  exact IndDecl.kminorType_sort R.closedR (R.ctyR k hk) (R.ctorLW k hk) d.elimLevel_wf hcKR
    (R.argsR hk) (hCtR.indices.monoU (Nat.le_add_right _ _)) (R.ctors k hk).indices_length
    (R.recurR hk) hΔ hmot (R.minorCtx_wf hk) hls

/-- The values of the minor premises before the `k`-th constructor's and of the motive, among
the values `msv` of the `n` minor premises, innermost first: `k + 1` of them, the last the
motive's. -/
theorem minorVals_length {msv : List ZFSet.{u}} {C : ZFSet.{u}} {n k : Nat}
    (hlen : msv.length = n) (hk : k < n) :
    (msv.drop (n - k) ++ [C]).length = k + 1 ∧ (msv.drop (n - k) ++ [C]).getD k ∅ = C := by
  have hl : (msv.drop (n - k)).length = k := by
    simp [hlen]
    omega
  refine ⟨by simp [hl], ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hl.le, hl, Nat.sub_self]
  rfl

/-- The minor premise of the `k`-th constructor as a `Π`-type over its fields and induction
hypotheses, at values of the parameters, of the minor premises before it, and of the motive: the
argument values of the constructor, after values `hf p` of the induction hypotheses in their
types, by position, form a value list of its telescope; its body is a proposition exactly where
the motive is into propositions, and denotes there the motive's value at the result indices and
the constructor's application. -/
theorem RecSetting.minor_app (R : RecSetting V hV hVV H ER d cv cvR lvR) {k : Nat}
    (hk : k < d.ctors.length) {ps us : List ZFSet.{u}} (hus : us.length = k + 1)
    (hps : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps)
    (hρk : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us))
    {vs is : List ZFSet.{u}}
    (hvs : ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs)
    (his : (𝕄).interpList H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes (d.ctors[k]).args ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) (d.ctors[k]).indices = some is)
    (hCprop : d.elimLevel.eval lvR = 0 → ∀ (xs : List ZFSet.{u}) (W : ZFSet.{u}),
      xs.length = d.indices.length + 1 → (𝕄).appVals (us.getD k ∅) xs = some W →
      (𝕄).IsProp W)
    (hf : Nat → ZFSet.{u})
    (hIH : ∀ (p : Nat) (hp : p < (d.ctors[k]).args.length) {Θ idx : List Term},
      (d.ctors[k]).args[p] = .recur Θ idx →
      (d.elimLevel.eval lvR = 0 → hf p = ∅ ∧
        ∀ θs, (𝕄).TeleVals H H.rules d.nlevels true cv
          (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
            (projRec ((d.ctors[k]).args.drop (p + 1)) (vs.drop (p + 1)))) Θ θs →
        ∃ is, (𝕄).interpList H H.rules d.nlevels true cv
            (ModelStructure.levelsVal lvR (Level.params d.nlevels))
            (Θ ++ (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params))
            (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
              (vs.drop (p + 1))) θs) idx = some is ∧
          ∃ W, (𝕄).appVals (us.getD k ∅)
              (recApp V hV hVV d (ModelStructure.levelsVal lvR (Level.params d.nlevels))
                (vs.getD p ∅) θs :: is.reverse) = some W ∧ (∅ : ZFSet.{u}) ∈ (𝕄).El W) ∧
      (d.elimLevel.eval lvR ≠ 0 → ∃ f, hf p = (𝕄).lamTele H H.rules d.nlevels true cv
          (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
            (projRec ((d.ctors[k]).args.drop (p + 1)) (vs.drop (p + 1)))) Θ f ∧
        ∀ θs, (𝕄).TeleVals H H.rules d.nlevels true cv
          (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
            (projRec ((d.ctors[k]).args.drop (p + 1)) (vs.drop (p + 1)))) Θ θs →
        ∃ is, (𝕄).interpList H H.rules d.nlevels true cv
            (ModelStructure.levelsVal lvR (Level.params d.nlevels))
            (Θ ++ (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params))
            (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
              (vs.drop (p + 1))) θs) idx = some is ∧
          ∃ W, (𝕄).appVals (us.getD k ∅)
              (recApp V hV hVV d (ModelStructure.levelsVal lvR (Level.params d.nlevels))
                (vs.getD p ∅) θs :: is.reverse) = some W ∧ f θs ∈ (𝕄).El W)) :
    (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us)
      (IndDecl.ihTele d.ctors[k] k ++ liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args))
      (ihListRev hf (d.ctors[k]).args.reverse ++ vs) ∧
    (KIsProp ER ER.rules d.recLevels true lvR
      (IndDecl.ihTele d.ctors[k] k ++ liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params))
      (d.minorBody d.ctors[k] k) ↔ d.elimLevel.eval lvR = 0) ∧
    (𝕄).interp ER ER.rules d.recLevels true cvR lvR
      (IndDecl.ihTele d.ctors[k] k ++ liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params))
      (d.minorBody d.ctors[k] k)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us)
        (ihListRev hf (d.ctors[k]).args.reverse ++ vs)) =
      (𝕄).appVals (us.getD k ∅)
        ((if d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 then ∅
          else ctorCode k vs) :: is.reverse) := by
  have hSH : H.rules.Stable := Env.rules_stable H
  have hLH : H.rules.LevelCompat := Env.rules_levelCompat H
  have hΔR := R.minorCtx_wf hk
  have hcmem : d.ctors[k] ∈ d.ctors := List.getElem_mem hk
  have hlvn := levelsVal_params_idem lvR d.nlevels
  have hΔ : (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]).length = k + 1 := by
    simp [IndDecl.minorsFrom_length, List.length_take, Nat.min_eq_left hk.le]
  have hmot : (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType])[k]'(by rw [hΔ]; omega) =
      d.motiveType := by
    rw [List.getElem_append_right (by simp [IndDecl.minorsFrom_length, Nat.min_eq_left hk.le])]
    simp
  have hvslen := ArgVals.length hvs
  -- the fields, in `H` and in `ER`
  have hTVH := teleVals_of_argVals R.wfH R.ktH R.kbH R.kiH R.EM R.cv_ne R.cv_D R.dty hlvn R.defI
    R.fibSet R.paramsH hps _ _ (R.ctors k hk).args (R.pos _ hcmem).1 (R.nondep _ hcmem)
    (R.ctors k hk).recur hvs
  have hcorrF := fields_corr V hV hVV R.closedH R.ktH R.closedR R.ktR R.typeLe R.rulesLe R.kgLe
    R.joinU R.joinN R.cv_R (R.ctors k hk).args (R.argsR hk) hΔ hΔR (ps := ps) hus (lvR := lvR)
  have hTVF := (hcorrF.teleVals vs).2 hTVH
  have hctxR : KWfCtx ER ER.rules d.recLevels true
      (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) ++ d.params) := by
    have := KWfCtx.weakenMid R.closedR hΔR (R.argsR hk)
    rw [hΔ] at this
    simpa [List.append_assoc] using this
  have hρF₀ := SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR hρk
    (by simpa [List.append_assoc] using hctxR) hTVF
  have hρF : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR
      (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us)
        vs) := by
    simpa only [List.append_assoc] using hρF₀
  -- the values of the induction hypotheses in their types
  have hIHpos : ∀ (p : Nat) (hpA : p < (d.ctors[k]).args.length) {Θ idx : List Term},
      (d.ctors[k]).args[p] = .recur Θ idx →
      ∃ W, (𝕄).interp ER ER.rules d.recLevels true cvR lvR
          (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
            (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) ++ d.params)
          (IndDecl.ihType (k + 1) Θ idx ((d.ctors[k]).args.length - 1 - p) p 0)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us)
            vs) = some W ∧ hf p ∈ (𝕄).El W ∧
        (KIsProp ER ER.rules d.recLevels true lvR
          (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
            (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) ++ d.params)
          (IndDecl.ihType (k + 1) Θ idx ((d.ctors[k]).args.length - 1 - p) p 0) →
          (𝕄).IsProp W) := by
    intro p hp Θ idx hap
    obtain ⟨hposΘ, hposidx⟩ := positive_at (R.pos _ hcmem).1 hp hap
    have hΘH := recTele_wf (R.ctors k hk).args hp hap
    obtain ⟨hrecT, -⟩ := IndDecl.KArgsRecurTyped.get d (R.ctors k hk).recur p hp hap
    have hidxH : ∀ s ∈ idx, ∃ T, Chk H H.rules d.nlevels true
        (Θ ++ (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params)) s T := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
      obtain ⟨A', -, hA'⟩ := hrecT.typed i hi
      exact ⟨A', by simpa [List.append_assoc] using hA'⟩
    have hval : d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ≠ 0 →
        ∃ g, vs.getD p ∅ = (𝕄).lamTele H H.rules d.nlevels true cv
          (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
            (projRec ((d.ctors[k]).args.drop (p + 1)) (vs.drop (p + 1)))) Θ g := by
      intro hlev
      have hrv := ArgVals.at hvs p hp hap
      unfold RecVals at hrv
      rw [ite_eq_right hlev] at hrv
      obtain ⟨g, hg, -⟩ := hrv
      exact ⟨g, hg⟩
    exact ihType_mem V hV hVV R.closedH R.ktH R.closedR R.ktR R.typeLe R.rulesLe R.kgLe R.joinU
      R.joinN R.cv_R R.cv_ne R.dtyR d.elimLevel_wf (R.argsR hk) (R.recurR hk) hp hap hposΘ hposidx
      (argsNondep_at (R.nondep _ hcmem) p hp hap) hΘH hidxH hΔ hmot hΔR hctxR
      ((KWfCtx.mono' R.typeLe R.rulesLe R.kgLe hΘH).monoU (Nat.le_add_right _ _)) hus hvslen hρF
      (R.teleDefined_at hk hps hTVH hp hap) hval hCprop (hIH p hp hap)
  have hIHs := teleVals_ihTypesFrom V hV hVV R.closedR R.ktR R.joinU d.elimLevel_wf (R.argsR hk)
    (R.recurR hk) hΔ hmot (cvR := cvR) (lv := lvR)
    (ρf := SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us)
      vs) hf hIHpos (d.ctors[k]).args.reverse 0 [] [] (by simp) rfl (by simpa using hctxR)
  simp only [List.nil_append, List.length_nil, SModel.pushAll_nil (M := 𝕄)] at hIHs
  change (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR _ _ (IndDecl.ihTele d.ctors[k] k) _
    at hIHs
  -- the body of the minor premise's type
  have hcKR : KType ER ER.rules d.recLevels true [] (d.ctorType d.ctors[k]) :=
    ((R.ctorK k hk).mono' R.typeLe R.rulesLe R.kgLe).monoU (Nat.le_add_right _ _)
  have hminK := R.minorType_k hk
  rw [IndDecl.minorType_eq, ← pis_append] at hminK
  obtain ⟨hctxB, Db, mb, hbinf, hDb, hmb⟩ := KType.pis_inv hΔR hminK
  have hQlen : (ihListRev hf (d.ctors[k]).args.reverse).length =
      (IndDecl.ihTele d.ctors[k] k).length := hIHs.length
  have hctx : KWfCtx ER ER.rules d.recLevels true (IndDecl.ihTele d.ctors[k] k ++
      (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) ++ d.params)) := by
    simpa only [List.append_assoc] using hctxB
  have hbinf' : Inf ER ER.rules d.recLevels true (IndDecl.ihTele d.ctors[k] k ++
      (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) ++ d.params))
      (d.minorBody d.ctors[k] k) Db := by
    simpa only [List.append_assoc] using hbinf
  -- the body is a proposition exactly where the motive is into propositions
  have hmotpos : (IndDecl.ihTele d.ctors[k] k).length + (d.ctors[k]).args.length + k <
      (IndDecl.ihTele d.ctors[k] k ++ (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) ++ d.params)).length := by
    simp; omega
  have hmot' : (IndDecl.ihTele d.ctors[k] k ++ (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) ++ d.params))[
        (IndDecl.ihTele d.ctors[k] k).length + (d.ctors[k]).args.length + k]'hmotpos =
      d.motiveType := by
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [hΔ]; omega),
      List.getElem_append_right (by simp; omega)]
    simp only [liftTele_length, IndDecl.argTypes_length]
    rw [getElem_congr_idx (show (IndDecl.ihTele d.ctors[k] k).length + (d.ctors[k]).args.length +
      k - (IndDecl.ihTele d.ctors[k] k).length - (d.ctors[k]).args.length = k by omega)]
    exact hmot
  have hPiff : KIsProp ER ER.rules d.recLevels true lvR
      (IndDecl.ihTele d.ctors[k] k ++ liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params))
      (d.minorBody d.ctors[k] k) ↔ d.elimLevel.eval lvR = 0 := by
    rw [show IndDecl.ihTele d.ctors[k] k ++ liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params) =
        IndDecl.ihTele d.ctors[k] k ++ (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
          (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) ++ d.params) by
      simp only [List.append_assoc]]
    exact KIsProp.motiveApp_iff R.closedR R.ktR hctx hmotpos hmot' hbinf'
      (by simp [(R.ctors k hk).indices_length]) lvR
  -- the value list of the telescope
  have hTVall : (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us)
      (IndDecl.ihTele d.ctors[k] k ++ liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args))
      (ihListRev hf (d.ctors[k]).args.reverse ++ vs) := by
    rw [SModel.teleVals_append _ _ hQlen]
    exact ⟨hTVF, by simpa only [List.append_assoc] using hIHs⟩
  -- the body's value
  have hρB₀ := SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR hρF₀ (by
    simpa only [List.append_assoc] using hctx) (by simpa only [List.append_assoc] using hIHs)
  have hρB : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR (IndDecl.ihTele d.ctors[k] k ++
      (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) ++ d.params))
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs)
        (ihListRev hf (d.ctors[k]).args.reverse)) := by
    simpa only [List.append_assoc] using hρB₀
  have hTV : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀
      (d.argTypes (d.ctors[k]).args ++ d.params) (vs ++ ps) := by
    rw [SModel.teleVals_append _ _ (by rw [hvslen, IndDecl.argTypes_length])]
    exact ⟨hps, by simpa using hTVH⟩
  have his' : (𝕄).interpList H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes (d.ctors[k]).args ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) (d.ctors[k]).indices =
      some is := by
    rw [← SModel.interpList_cv_congr_erase (M := 𝕄) (U := d.nlevels) (k1 := true) hSH hLH _
      (fun t ht c hc ↦ (R.cv_ne c fun h ↦ (R.pos _ hcmem).2 t ht (h ▸ hc)).symm)]
    exact his
  have hidxH : ∀ t ∈ (d.ctors[k]).indices, ∃ T,
      Chk H H.rules d.nlevels true (d.argTypes (d.ctors[k]).args ++ d.params) t T := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    obtain ⟨A', -, hA'⟩ := (R.ctors k hk).indices.typed i hi
    exact ⟨A', hA'⟩
  have hbody := minorBody_val V hV hVV R.closedH R.ktH R.closedR R.ktR R.typeLe R.rulesLe R.kgLe
    R.joinU R.joinN R.cv_R R.dtyR hk (R.ctyR k hk) (R.ctorLW k hk) hcKR (R.cv_c k hk)
    (R.ctors k hk).args hidxH (R.ctors k hk).indices_length hΔ hΔR hctx ⟨Db, mb, hbinf', hDb, hmb⟩
      hus hvslen hQlen
    hρB hps.length hTV his'
  refine ⟨hTVall, hPiff, ?_⟩
  rw [SModel.pushAll_append (M := 𝕄), ← hbody]
  simp only [List.append_assoc]

/-- The minor premise of the `k`-th constructor, at values of the parameters, of the minor
premises before it, and of the motive, where the motive is not into propositions: applied to
the argument values of the constructor and to the codes of induction hypotheses in the motive's
fibers, it is defined, with its value in the motive's fiber at the constructor's application. -/
theorem RecSetting.minor_spec (R : RecSetting V hV hVV H ER d cv cvR lvR) {k : Nat}
    (hk : k < d.ctors.length) {ps us : List ZFSet.{u}} (hus : us.length = k + 1)
    (hps : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps)
    (hρk : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us))
    {mk W : ZFSet.{u}}
    (hW : (𝕄).interp ER ER.rules d.recLevels true cvR lvR
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params) (d.minorType d.ctors[k] k)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) = some W)
    (hm : mk ∈ (𝕄).El W) (hel : d.elimLevel.eval lvR ≠ 0)
    {vs is : List ZFSet.{u}} {r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hvs : ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs)
    (his : (𝕄).interpList H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes (d.ctors[k]).args ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) (d.ctors[k]).indices = some is)
    (hih : RecIHs V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (fun is x y ↦ ∃ W, (𝕄).appVals (us.getD k ∅) (x :: is.reverse) = some W ∧ y ∈ (𝕄).El W) r
      (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs) :
    ∃ y, (𝕄).appVals mk (ihCodes V hV hVV H d cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels)) r
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs ++ vs) = some y ∧
      ∃ W', (𝕄).appVals (us.getD k ∅)
          ((if d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 then ∅
            else ctorCode k vs) :: is.reverse) = some W' ∧ y ∈ (𝕄).El W' := by
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have hvslen := ArgVals.length hvs
  obtain ⟨hTVall, hPiff, hbody⟩ := R.minor_app hk hus hps hρk hvs his (fun h ↦ absurd h hel)
    (ihCodeAt V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) r
      (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs)
    fun p hp Θ idx hap ↦ ⟨fun h ↦ absurd h hel, fun _ ↦ ⟨_, ihCodeAt_eq r _ hp hap,
      fun θs hθs ↦ by
        obtain ⟨is', his', hQ⟩ := RecIHs.at hvslen hih p hp hap θs hθs
        refine ⟨is', his', ?_⟩
        simp only [his', Option.getD_some]
        exact hQ⟩⟩
  rw [← ihCodes_eq_ihListRev _ _ _ _ hvslen] at hTVall hbody
  have hminK := R.minorType_k hk
  rw [IndDecl.minorType_eq, ← pis_append] at hminK hW
  obtain ⟨y, W', hy, hW', hyW'⟩ := SModel.appVals_mem_pis R.closedR R.ktR hSR hLR
    (R.minorCtx_wf hk) hminK (mt hPiff.mp hel) hW hm hTVall
  exact ⟨y, hy, W', by rw [← hbody]; exact hW', hyW'⟩

/-- The minor premise of the `k`-th constructor, at values of the parameters, of the minor
premises before it, and of the motive, where the motive is into propositions: at the argument
values of the constructor, where the motive's fibers along its recursive arguments have `∅`, the
motive's fiber at the constructor's application has `∅`. -/
theorem RecSetting.minor_spec_prop (R : RecSetting V hV hVV H ER d cv cvR lvR) {k : Nat}
    (hk : k < d.ctors.length) {ps us : List ZFSet.{u}} (hus : us.length = k + 1)
    (hps : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps)
    (hρk : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us))
    {mk W : ZFSet.{u}}
    (hW : (𝕄).interp ER ER.rules d.recLevels true cvR lvR
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params) (d.minorType d.ctors[k] k)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) = some W)
    (hm : mk ∈ (𝕄).El W)
    (hpW : KIsProp ER ER.rules d.recLevels true lvR
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params)
      (d.minorType d.ctors[k] k) → (𝕄).IsProp W)
    (hel : d.elimLevel.eval lvR = 0)
    (hCprop : ∀ (xs : List ZFSet.{u}) (W : ZFSet.{u}), xs.length = d.indices.length + 1 →
      (𝕄).appVals (us.getD k ∅) xs = some W → (𝕄).IsProp W)
    {vs is : List ZFSet.{u}} {r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hvs : ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs)
    (his : (𝕄).interpList H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes (d.ctors[k]).args ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) (d.ctors[k]).indices = some is)
    (hih : RecIHs V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (fun is x _ ↦ ∃ W, (𝕄).appVals (us.getD k ∅) (x :: is.reverse) = some W ∧
        (∅ : ZFSet.{u}) ∈ (𝕄).El W) r (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs) :
    ∃ W', (𝕄).appVals (us.getD k ∅)
        ((if d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 then ∅
          else ctorCode k vs) :: is.reverse) = some W' ∧ (∅ : ZFSet.{u}) ∈ (𝕄).El W' := by
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have hvslen := ArgVals.length hvs
  obtain ⟨hTVall, hPiff, hbody⟩ := R.minor_app hk hus hps hρk hvs his (fun _ ↦ hCprop)
    (fun _ ↦ ∅) fun p hp Θ idx hap ↦
      ⟨fun _ ↦ ⟨rfl, fun θs hθs ↦ RecIHs.at hvslen hih p hp hap θs hθs⟩, fun h ↦ absurd hel h⟩
  have hminK := R.minorType_k hk
  rw [IndDecl.minorType_eq, ← pis_append] at hminK hW hpW
  obtain ⟨-, hall⟩ := SModel.mem_pis_prop R.closedR R.ktR hSR hLR (R.minorCtx_wf hk) hminK
    (hPiff.mpr hel) hW hm hpW
  obtain ⟨W', hW', h0⟩ := hall _ hTVall
  exact ⟨W', by rw [← hbody]; exact hW', h0⟩

/-- Where the motive is into propositions, an element of the motive's type applied to a value
list of the length of the motive's telescope has a proposition as its value. -/
theorem motive_appVals_isProp {E' : Env} {U' : Nat} (hE' : E'.ClosedTypes)
    (hK' : E'.KTyped E'.rules true) {cv' : Name → (Nat → Nat) → ZFSet.{u}} {lv' : Nat → Nat}
    (hel : d.elimLevel.eval lv' = 0) {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U' true Γ)
    (hmK : KType E' E'.rules U' true Γ d.motiveType) {ρ : Nat → ZFSet.{u}} {WC C : ZFSet.{u}}
    (hWC : (𝕄).interp E' E'.rules U' true cv' lv' Γ d.motiveType ρ = some WC)
    (hC : C ∈ (𝕄).El WC) {xs : List ZFSet.{u}} {W : ZFSet.{u}}
    (hxs : xs.length = d.indices.length + 1) (happ : (𝕄).appVals C xs = some W) :
    (𝕄).IsProp W := by
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hmot : d.motiveType = pis (mkApp d.self (varsFrom d.indices.length d.params.length ++
      varsFrom 0 d.indices.length) :: d.indices) (sort d.elimLevel) := by
    rw [pis_cons]
    rfl
  rw [hmot] at hmK hWC
  obtain ⟨hctx, D, m, hD, -, -⟩ := KType.pis_inv hΓ hmK
  have hnp := KIsProp.not_sort hE' hK' hS hL (lv := lv') hctx (Inf.sort_inv hD).1
  obtain ⟨W', hW', hmem⟩ := SModel.appVals_mem_pis_inv hE' hK' hS hL hΓ hmK hnp hWC hC
    (by simpa using hxs) happ
  simp only [SModel.interp, Option.some.injEq] at hW'
  rw [← hW', hel] at hmem
  exact (𝕄).isProp_of_mem_sort_zero W hmem

/-- The body of the recursor's type is a proposition exactly where the motive is into
propositions. -/
theorem RecSetting.recBody_prop_iff (R : RecSetting V hV hVV H ER d cv cvR lvR) :
    KIsProp ER ER.rules d.recLevels true lvR d.recTele d.recBody ↔ d.elimLevel.eval lvR = 0 := by
  have hrecK := R.recK
  rw [IndDecl.recType_eq] at hrecK
  obtain ⟨hctxT, Db, mb, hbinf, -, -⟩ := KType.pis_inv .nil hrecK
  rw [List.append_nil] at hctxT hbinf
  have hlenT : d.recTele.length = d.indices.length + d.ctors.length + 2 + d.params.length := by
    rw [IndDecl.recTele_length, IndDecl.recArity]; omega
  have hpos1 : 1 + d.indices.length + d.ctors.length < d.recTele.length := by omega
  have hmotT : d.recTele[1 + d.indices.length + d.ctors.length]'hpos1 = d.motiveType := by
    simp only [IndDecl.recTele, IndDecl.baseTele]
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega)]
    simp
  exact KIsProp.motiveApp_iff R.closedR R.ktR hctxT hpos1 hmotT hbinf (by simp) lvR

variable (V hV hVV) in
/-- The values `msv` of the minor premises, innermost first, at a value `C` of the motive and values
`ps` of the parameters: each lies in its type, a proposition where the type is one, over the values
of the minor premises before it, the motive, and the parameters, which form an environment of
their context. -/
def MinorVals (ER : Env) (d : IndDecl) (cvR : Name → (Nat → Nat) → ZFSet.{u}) (lvR : Nat → Nat)
    (msv : List ZFSet.{u}) (C : ZFSet.{u}) (ps : List ZFSet.{u}) : Prop :=
  ∀ (k : Nat) (hk : k < d.ctors.length),
    SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
        (msv.drop (d.ctors.length - k) ++ [C])) ∧
    ∃ W, (𝕄).interp ER ER.rules d.recLevels true cvR lvR
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params)
        (d.minorType d.ctors[k] k)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
          (msv.drop (d.ctors.length - k) ++ [C])) = some W ∧
      msv.getD (d.ctors.length - 1 - k) ∅ ∈ (𝕄).El W ∧
      (KIsProp ER ER.rules d.recLevels true lvR
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params)
        (d.minorType d.ctors[k] k) → (𝕄).IsProp W)

/-- A value list of the recursor's telescope splits into the major premise, the indices, the
minor premises, the motive, and the parameters. The major premise lies in the fiber at the
indices, the motive in its type, and each minor premise in its type over the minor premises
before it, the motive, and the parameters; the body denotes the motive's value at the indices
and the major premise. -/
theorem RecSetting.recTele_vals (R : RecSetting V hV hVV H ER d cv cvR lvR)
    {vs : List ZFSet.{u}}
    (hvs : (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.recTele vs) :
    ∃ (x : ZFSet.{u}) (isv msv : List ZFSet.{u}) (C : ZFSet.{u}) (ps : List ZFSet.{u}),
      vs = (x :: isv) ++ ((msv ++ [C]) ++ ps) ∧ isv.length = d.indices.length ∧
      msv.length = d.ctors.length ∧
      (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps ∧
      x ∈ indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps) isv.reverse ∧
      (𝕄).interp ER ER.rules d.recLevels true cvR lvR d.recTele d.recBody
        (SModel.pushAll (M := 𝕄) ρ₀ vs) = (𝕄).appVals C (x :: isv) ∧
      (∃ WC, (𝕄).interp ER ER.rules d.recLevels true cvR lvR d.params d.motiveType
        (SModel.pushAll (M := 𝕄) ρ₀ ps) = some WC ∧ C ∈ (𝕄).El WC) ∧
      (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.baseTele ((msv ++ [C]) ++ ps) ∧
      MinorVals V hV hVV ER d cvR lvR msv C ps := by
  have hrecK := R.recK
  rw [IndDecl.recType_eq] at hrecK
  obtain ⟨-, Db, mb, hbinf, hDb, hmb⟩ := KType.pis_inv .nil hrecK
  rw [List.append_nil] at hbinf
  have hctxT := R.recTele_ctx
  have hlenT : d.recTele.length = d.indices.length + d.ctors.length + 2 + d.params.length := by
    rw [IndDecl.recTele_length, IndDecl.recArity]; omega
  -- the parts of the value list
  have hvlen : vs.length = d.indices.length + d.ctors.length + 2 + d.params.length := by
    rw [hvs.length, hlenT]
  obtain ⟨v₁, vB, rfl, hv₁len⟩ : ∃ a b, vs = a ++ b ∧ a.length = 1 + d.indices.length :=
    ⟨vs.take (1 + d.indices.length), vs.drop (1 + d.indices.length),
      (List.take_append_drop _ _).symm, by simp; omega⟩
  obtain ⟨x, isv, rfl⟩ : ∃ x isv, v₁ = x :: isv := by
    cases v₁ with
    | nil => simp only [List.length_nil] at hv₁len; omega
    | cons x isv => exact ⟨x, isv, rfl⟩
  have hisvlen : isv.length = d.indices.length := by simp at hv₁len; omega
  have hvBlen : vB.length = d.ctors.length + 1 + d.params.length := by
    simp [hisvlen] at hvlen; omega
  obtain ⟨vM, ps, rfl, hvMlen⟩ : ∃ a b, vB = a ++ b ∧ a.length = d.ctors.length + 1 :=
    ⟨vB.take (d.ctors.length + 1), vB.drop (d.ctors.length + 1),
      (List.take_append_drop _ _).symm, by simp; omega⟩
  obtain ⟨msv, C, rfl⟩ : ∃ msv C, vM = msv ++ [C] := by
    have hne : vM ≠ [] := by intro h; simp [h] at hvMlen
    exact ⟨vM.dropLast, vM.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hmsvlen : msv.length = d.ctors.length := by simp at hvMlen; omega
  have hpslen : ps.length = d.params.length := by simp [hmsvlen] at hvBlen; omega
  -- the parts of the telescope and their environments
  have hTlen₁ : (x :: isv).length =
      ([d.majorType] ++ liftTele (d.ctors.length + 1) 0 d.indices).length := by
    simp [hisvlen]
  have hTlen₂ : (msv ++ [C]).length = (d.minorsFrom d.ctors 0 ++ [d.motiveType]).length := by
    simp [hmsvlen]
  have hρT : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR d.recTele
      (SModel.pushAll (M := 𝕄) ρ₀ ((x :: isv) ++ ((msv ++ [C]) ++ ps))) := by
    have := SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR
      (SModel.envOfC_nil (M := 𝕄) (E := ER) (U := d.recLevels) (k1 := true) cvR lvR ρ₀)
      (Δ := d.recTele) (by simpa using hctxT) hvs
    simpa using this
  have hvs' := hvs
  rw [IndDecl.recTele, SModel.teleVals_append _ _ hTlen₁] at hvs'
  obtain ⟨hvB₀, hv₁⟩ := hvs'
  have hvB := hvB₀
  rw [IndDecl.baseTele, SModel.teleVals_append _ _ hTlen₂] at hvB
  obtain ⟨hpsR, hMC⟩ := hvB
  rw [List.singleton_append] at hv₁
  obtain ⟨hisvT, Wx, hWx, hxW, -⟩ := hv₁
  rw [List.append_nil] at hWx
  have hrecT : d.recTele =
      d.majorType :: (liftTele (d.ctors.length + 1) 0 d.indices ++ d.baseTele) := rfl
  obtain ⟨hctxI, hmajK⟩ : KWfCtx ER ER.rules d.recLevels true
        (liftTele (d.ctors.length + 1) 0 d.indices ++ d.baseTele) ∧
      KType ER ER.rules d.recLevels true (liftTele (d.ctors.length + 1) 0 d.indices ++ d.baseTele)
        d.majorType := by
    rw [hrecT] at hctxT
    cases hctxT with
    | cons h₁ h₂ => exact ⟨h₁, h₂⟩
  have hbase : KWfCtx ER ER.rules d.recLevels true d.baseTele := by
    have := hctxI.drop (liftTele (d.ctors.length + 1) 0 d.indices).length
    rwa [List.drop_left] at this
  have hρP : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR d.params
      (SModel.pushAll (M := 𝕄) ρ₀ ps) := by
    have := SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR
      (SModel.envOfC_nil (M := 𝕄) (E := ER) (U := d.recLevels) (k1 := true) cvR lvR ρ₀)
      (Δ := d.params) (by simpa using R.paramsR) hpsR
    simpa using this
  have hρB : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR d.baseTele
      (SModel.pushAll (M := 𝕄) ρ₀ ((msv ++ [C]) ++ ps)) := by
    have := SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR
      (SModel.envOfC_nil (M := 𝕄) (E := ER) (U := d.recLevels) (k1 := true) cvR lvR ρ₀)
      (Δ := d.baseTele) (by simpa using hbase) hvB₀
    simpa using this
  have hρI : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR
      (liftTele (d.ctors.length + 1) 0 d.indices ++ d.baseTele)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ((msv ++ [C]) ++ ps)) isv) :=
    SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR hρB hctxI (by simpa using hisvT)
  -- the major premise lies in the fiber at the indices
  have hDR : cvR d.name (ModelStructure.levelsVal lvR (Level.params d.nlevels)) =
      famCode V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) := by
    rw [← R.cv_R _ _ R.dty]
    exact R.cv_D
  have hls : ∀ l ∈ Level.params d.nlevels, l.WF d.recLevels :=
    fun l hl ↦ (Level.params_wf _ l hl).mono (Nat.le_add_right _ _)
  have hpsk : ∀ i, SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ((msv ++ [C]) ++ ps)) isv
      (i + (d.indices.length + d.ctors.length + 1)) = SModel.pushAll (M := 𝕄) ρ₀ ps i := by
    intro i
    rw [SModel.pushAll_ge (M := 𝕄) _ (vs := isv) (i := i + (d.indices.length + d.ctors.length + 1))
      (by omega), SModel.pushAll_append (M := 𝕄),
      SModel.pushAll_ge (M := 𝕄) _ (vs := msv ++ [C])
        (i := i + (d.indices.length + d.ctors.length + 1) - isv.length) (by simp [hmsvlen]; omega)]
    congr 1
    simp [hisvlen, hmsvlen]
    omega
  obtain ⟨Dm, ℓm, hmajinf, -, -⟩ := hmajK
  obtain ⟨is', his', -, -, hWxeq⟩ := interp_famApp_varsC R.closedR R.ktR R.joinU hDR R.dtyR hls
    R.defI hctxI (k := d.indices.length + d.ctors.length + 1) (idx := varsFrom 0 d.indices.length)
    (by simp) hmajinf (by simp; omega) hρI hpslen hpsk hWx
  have hidxv := SModel.interpList_varsFrom_of_envOfC R.closedR R.ktR R.joinU lvR hctxI hρI
    (k := 0) (n := d.indices.length) (by simp)
  rw [his'] at hidxv
  have his'eq : is' = isv.reverse := by
    rw [Option.some.inj hidxv]
    simp only [Nat.add_zero]
    rw [← hisvlen]
    exact SModel.map_range_reverse_pushAll (M := 𝕄) _ isv
  have hxF : x ∈ indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (SModel.pushAll (M := 𝕄) ρ₀ ps) isv.reverse := by
    rw [hWxeq, his'eq] at hxW
    exact mem_of_mem_toZF hxW
  -- the motive applied to the indices and the major premise
  have hbodyK : KType ER ER.rules d.recLevels true d.recTele d.recBody := ⟨Db, mb, hbinf, hDb, hmb⟩
  have hvalsB : (𝕄).interpList ER ER.rules d.recLevels true cvR lvR d.recTele
      (SModel.pushAll (M := 𝕄) ρ₀ ((x :: isv) ++ ((msv ++ [C]) ++ ps)))
      (varsFrom 1 d.indices.length ++ [bvar 0]) = some (isv.reverse ++ [x]) := by
    rw [show varsFrom 1 d.indices.length ++ [bvar 0] = varsFrom 0 (d.indices.length + 1) from
      (varsFrom_succ' 0 _).symm, SModel.interpList_varsFrom_of_envOfC R.closedR R.ktR R.joinU lvR
        hctxT hρT (k := 0) (n := d.indices.length + 1) (by omega)]
    congr 1
    simp only [Nat.add_zero]
    rw [SModel.pushAll_append (M := 𝕄), show d.indices.length + 1 = (x :: isv).length by
      simp [hisvlen], SModel.map_range_reverse_pushAll (M := 𝕄)]
    simp
  have hCpos : SModel.pushAll (M := 𝕄) ρ₀ ((x :: isv) ++ ((msv ++ [C]) ++ ps))
      (1 + d.indices.length + d.ctors.length) = C := by
    rw [SModel.pushAll_append (M := 𝕄), SModel.pushAll_ge (M := 𝕄) _ (vs := x :: isv)
      (i := 1 + d.indices.length + d.ctors.length) (by simp [hisvlen]; omega),
      SModel.pushAll_append (M := 𝕄), SModel.pushAll_lt (M := 𝕄) _ (vs := msv ++ [C])
        (i := 1 + d.indices.length + d.ctors.length - (x :: isv).length)
        (by simp [hisvlen, hmsvlen]; omega)]
    exact List.getElem_concat_length (by simp [hisvlen, hmsvlen]; omega) _
  have hbody : (𝕄).interp ER ER.rules d.recLevels true cvR lvR d.recTele d.recBody
      (SModel.pushAll (M := 𝕄) ρ₀ ((x :: isv) ++ ((msv ++ [C]) ++ ps))) =
      (𝕄).appVals C (x :: isv) := by
    have := SModel.interp_bvarApp_of_type R.closedR R.ktR R.joinU lvR hctxT hρT
      (j := 1 + d.indices.length + d.ctors.length) (args := varsFrom 1 d.indices.length ++ [bvar 0])
      (by omega) hbodyK hvalsB
    rw [hCpos, SModel.appList_eq_appVals, List.reverse_append, List.reverse_singleton,
      List.reverse_reverse, List.singleton_append] at this
    exact this
  -- the parameters in `H`
  have hpsH : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps :=
    ((SModel.teleCorr_transfer R.closedH R.ktH R.closedR R.ktR R.typeLe R.rulesLe R.kgLe R.joinU
      R.joinN (Nat.le_add_right _ _) R.cv_R lvR (Γ := []) (ρ := ρ₀)
      (by simpa using R.paramsH)).teleVals ps).1 hpsR
  -- the motive in its type
  obtain ⟨hltC, WC, hWC, hCm, -⟩ := SModel.TeleVals.entry [] hMC
  have hdC : (msv ++ [C]).drop ((d.minorsFrom d.ctors 0).length + 1) = [] :=
    List.drop_eq_nil_of_le (by simp [hmsvlen])
  rw [hdC, SModel.pushAll_nil, List.nil_append, List.append_nil] at hWC
  have hCeq : (msv ++ [C])[(d.minorsFrom d.ctors 0).length]'hltC = C :=
    List.getElem_concat_length (by simp [hmsvlen]) _
  rw [hCeq] at hCm
  refine ⟨x, isv, msv, C, ps, rfl, hisvlen, hmsvlen, hpsH, hxF, hbody, ⟨WC, hWC, hCm⟩, hvB₀,
    fun k hk ↦ ?_⟩
  -- the minor premise of the `k`-th constructor and the telescope below it
  have hsplitM : d.minorsFrom d.ctors 0 ++ [d.motiveType] =
      (d.minorsFrom (d.ctors.drop (k + 1)) (k + 1) ++ [d.minorType d.ctors[k] k]) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) := by
    rw [IndDecl.minorsFrom_split d hk]
    simp only [List.append_assoc]
  have hsplitV : msv ++ [C] =
      msv.take (d.ctors.length - k) ++ (msv.drop (d.ctors.length - k) ++ [C]) := by
    rw [← List.append_assoc, List.take_append_drop]
  have hlenk : (msv.take (d.ctors.length - k)).length =
      (d.minorsFrom (d.ctors.drop (k + 1)) (k + 1) ++ [d.minorType d.ctors[k] k]).length := by
    simp [hmsvlen]
    omega
  have hMCk := hMC
  rw [hsplitM, hsplitV, SModel.teleVals_append _ _ hlenk] at hMCk
  obtain ⟨hUs, hMk⟩ := hMCk
  obtain ⟨hlt, Wk, hWk, hmk, hpWk⟩ := SModel.TeleVals.entry [] hMk
  have hdrop : (msv.take (d.ctors.length - k)).drop
      ((d.minorsFrom (d.ctors.drop (k + 1)) (k + 1)).length + 1) = [] :=
    List.drop_eq_nil_of_le (by simp [hmsvlen]; omega)
  rw [hdrop, SModel.pushAll_nil, List.nil_append, List.append_nil] at hWk
  rw [List.nil_append, List.append_nil] at hpWk
  have hlt' : d.ctors.length - 1 - k < msv.length := by omega
  have hmkeq : msv.getD (d.ctors.length - 1 - k) ∅ = (msv.take (d.ctors.length - k))[
      (d.minorsFrom (d.ctors.drop (k + 1)) (k + 1)).length]'hlt := by
    rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt',
      Option.getD_some]
    exact getElem_congr_idx (by simp; omega)
  refine ⟨SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR hρP (R.minorCtx_wf hk)
    (by simpa using hUs), Wk, hWk, by rw [hmkeq]; exact hmk, hpWk⟩

/-- At values of the parameters, the minor premises, and the motive, where the motive is not into
propositions, the graph of the recursor is functional and relates each element of the family's
fixed point to the value of the function it defines, which lies in the motive's fiber
(`recGraph_functional`, `recFun_spec`, with the minor premises as `minor_spec` reads them). -/
theorem RecSetting.recFun_graph (R : RecSetting V hV hVV H ER d cv cvR lvR)
    (hdet : ∀ ps : List ZFSet.{u}, (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps →
      d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 →
      ∀ (k k' : Nat) (hk : k < d.ctors.length) (hk' : k' < d.ctors.length)
        (vs vs' is : List ZFSet.{u}),
      ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs →
      ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k']).args vs' →
      (𝕄).interpList H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (d.argTypes (d.ctors[k]).args ++ d.params)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) (d.ctors[k]).indices =
        some is →
      (𝕄).interpList H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (d.argTypes (d.ctors[k']).args ++ d.params)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs') (d.ctors[k']).indices =
        some is →
      k = k' ∧ vs = vs')
    (hel : d.elimLevel.eval lvR ≠ 0) {msv ps : List ZFSet.{u}} {C : ZFSet.{u}}
    (hmsvlen : msv.length = d.ctors.length)
    (hpsH : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps)
    (hmin : MinorVals V hV hVV ER d cvR lvR msv C ps) :
    (∀ t ∈ recGraph V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps
      msv, ∀ y', (t.1, t.2.1, y') ∈ recGraph V hV hVV H d cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps msv → t.2.2 = y') ∧
    ∀ (is : List ZFSet.{u}) (x : ZFSet.{u}),
      x ∈ indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps) is →
      (is, x, recFun V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps
        msv is x) ∈ recGraph V hV hVV H d cv
          (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps msv ∧
      ∃ W, (𝕄).appVals C (x :: is.reverse) = some W ∧
        recFun V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps msv is
          x ∈ (𝕄).El W := by
  have hlvn := levelsVal_params_idem lvR d.nlevels
  have hfun := recGraph_functional (E := H) (d := d) (cv := cv)
    (lv := ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps msv
    (fun k hk vs' hvs' ↦ recTeleDefined_of_pos fun p hp Θ idx hap ↦ R.teleDefined_at hk hpsH
      (teleVals_of_argVals R.wfH R.ktH R.kbH R.kiH R.EM R.cv_ne R.cv_D R.dty hlvn R.defI R.fibSet
        R.paramsH hpsH _ _ (R.ctors k hk).args (R.pos _ (List.getElem_mem hk)).1
        (R.nondep _ (List.getElem_mem hk)) (R.ctors k hk).recur hvs') hp hap) (hdet ps hpsH)
  refine ⟨hfun, fun is x hx ↦ ?_⟩
  obtain ⟨hg, W, hW, hmem⟩ := recFun_spec (E := H) (d := d) (cv := cv)
    (lv := ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps msv hfun
    (fun is x ↦ {y | ∃ W, (𝕄).appVals C (x :: is.reverse) = some W ∧ y ∈ (𝕄).El W})
    (fun k hk vs' is r hvs' his hih ↦ by
      obtain ⟨hρk, Wk, hWk, hmk, -⟩ := hmin k hk
      obtain ⟨hus, hgetC⟩ := minorVals_length (C := C) hmsvlen hk
      obtain ⟨y, hy, W', hW', hyW'⟩ := R.minor_spec hk hus hpsH hρk hWk hmk hel hvs' his
        (by rw [hgetC]; exact hih)
      rw [hgetC] at hW'
      exact ⟨y, hy, W', hW', hyW'⟩) hx
  exact ⟨hg, W, hW, hmem⟩

/-- Where the motive is not into propositions, the recursor's value lies in its type: at a value
list of the recursor's telescope, the function the graph defines has its result in the motive's
fiber at the indices and the major premise, by totality on the fixed point (`recFun_spec`), with
the graph functional (`recGraph_functional`) and the minor premises as `minor_spec` reads them. -/
theorem RecSetting.recVal_mem_data (R : RecSetting V hV hVV H ER d cv cvR lvR)
    (hTDR : (𝕄).TeleDefined ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.recTele)
    (hdet : ∀ ps : List ZFSet.{u}, (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps →
      d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 →
      ∀ (k k' : Nat) (hk : k < d.ctors.length) (hk' : k' < d.ctors.length)
        (vs vs' is : List ZFSet.{u}),
      ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs →
      ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k']).args vs' →
      (𝕄).interpList H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (d.argTypes (d.ctors[k]).args ++ d.params)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) (d.ctors[k]).indices =
        some is →
      (𝕄).interpList H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (d.argTypes (d.ctors[k']).args ++ d.params)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs') (d.ctors[k']).indices =
        some is →
      k = k' ∧ vs = vs')
    (hel : d.elimLevel.eval lvR ≠ 0) :
    ∃ w, (𝕄).interp ER ER.rules d.recLevels true cvR lvR [] d.recType ρ₀ = some w ∧
      recVal V hV hVV H ER d cv cvR lvR ∈ (𝕄).El w := by
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have hrecK := R.recK
  rw [IndDecl.recType_eq] at hrecK
  have hnp : ¬ KIsProp ER ER.rules d.recLevels true lvR d.recTele d.recBody :=
    mt R.recBody_prop_iff.mp hel
  have hnpT : ¬ KIsProp ER ER.rules d.recLevels true lvR [] (pis d.recTele d.recBody) := fun hp ↦
    hnp (by simpa using (KIsProp.pis_iff R.closedR R.ktR hSR hLR (lv := lvR) .nil hrecK).mp hp)
  unfold recVal
  rw [IndDecl.recType_eq, ite_eq_right hnpT]
  refine SModel.pis_mem_lamTele R.closedR R.ktR hSR hLR .nil _ hrecK (by simpa using hnp) hTDR
    fun vs hvs ↦ ?_
  obtain ⟨x, isv, msv, C, ps, rfl, hisvlen, hmsvlen, hpsH, hxF, hbody, -, -, hmin⟩ :=
    R.recTele_vals hvs
  -- the accessors of the recursor's function
  have hacc₁ : ((x :: isv) ++ ((msv ++ [C]) ++ ps)).drop
      (d.indices.length + d.ctors.length + 2) = ps := by
    rw [show d.indices.length + d.ctors.length + 2 = (x :: isv).length + (msv ++ [C]).length by
      simp [hisvlen, hmsvlen]; omega, ← List.drop_drop, List.drop_left, List.drop_left]
  have hacc₂ : (((x :: isv) ++ ((msv ++ [C]) ++ ps)).drop (d.indices.length + 1)).take
      d.ctors.length = msv := by
    rw [show d.indices.length + 1 = (x :: isv).length by simp [hisvlen], List.drop_left,
      List.append_assoc, List.take_left' hmsvlen]
  have hacc₃ : ((((x :: isv) ++ ((msv ++ [C]) ++ ps)).drop 1).take d.indices.length) = isv := by
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero]
    exact List.take_left' hisvlen
  rw [hacc₁, hacc₂, hacc₃, show ((x :: isv) ++ ((msv ++ [C]) ++ ps)).headD ∅ = x from rfl,
    List.append_nil]
  -- totality of the graph on the fiber
  obtain ⟨-, W, hW, hmem⟩ := (R.recFun_graph hdet hel hmsvlen hpsH hmin).2 _ x hxF
  rw [List.reverse_reverse] at hW
  exact ⟨W, by rw [hbody]; exact hW, hmem⟩

/-- Where the motive is into propositions, the recursor's type is a proposition with `∅` as an
element: at a value list of its telescope, the motive's fiber at the indices and the major premise
has `∅`, by induction on the fixed point, with the minor premises as `minor_spec_prop` reads
them. -/
theorem RecSetting.recVal_mem_prop (R : RecSetting V hV hVV H ER d cv cvR lvR)
    (hTDR : (𝕄).TeleDefined ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.recTele)
    (hel : d.elimLevel.eval lvR = 0) :
    ∃ w, (𝕄).interp ER ER.rules d.recLevels true cvR lvR [] d.recType ρ₀ = some w ∧
      recVal V hV hVV H ER d cv cvR lvR ∈ (𝕄).El w := by
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have hrecK := R.recK
  rw [IndDecl.recType_eq] at hrecK
  have hp : KIsProp ER ER.rules d.recLevels true lvR d.recTele d.recBody :=
    R.recBody_prop_iff.mpr hel
  have hpT : KIsProp ER ER.rules d.recLevels true lvR [] (pis d.recTele d.recBody) :=
    (KIsProp.pis_iff R.closedR R.ktR hSR hLR (lv := lvR) .nil hrecK).mpr (by simpa using hp)
  unfold recVal
  rw [IndDecl.recType_eq, ite_eq_left hpT]
  refine SModel.pis_mem_empty R.closedR R.ktR hSR hLR .nil hrecK (by simpa using hp) hTDR
    fun vs hvs ↦ ?_
  obtain ⟨x, isv, msv, C, ps, rfl, hisvlen, hmsvlen, hpsH, hxF, hbody, ⟨WC, hWC, hCWC⟩, -,
    hmin⟩ := R.recTele_vals hvs
  rw [List.append_nil, hbody]
  have hCprop : ∀ (xs : List ZFSet.{u}) (W : ZFSet.{u}), xs.length = d.indices.length + 1 →
      (𝕄).appVals C xs = some W → (𝕄).IsProp W := fun xs W hxs happ ↦
    motive_appVals_isProp R.closedR R.ktR hel R.paramsR R.motiveK hWC hCWC hxs happ
  -- the motive's fibers along the family have `∅`, by induction on the fixed point
  have hall : ∀ (is : List ZFSet.{u}) (y : ZFSet.{u}),
      y ∈ indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps) is →
      ∃ W, (𝕄).appVals C (y :: is.reverse) = some W ∧ (∅ : ZFSet.{u}) ∈ (𝕄).El W := by
    let F := indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (SModel.pushAll (M := 𝕄) ρ₀ ps)
    let A : List ZFSet.{u} → Set ZFSet.{u} := fun is ↦
      {y | y ∈ F is ∧ ∃ W, (𝕄).appVals C (y :: is.reverse) = some W ∧
        (∅ : ZFSet.{u}) ∈ (𝕄).El W}
    have hAF : A ≤ F := fun _ _ h ↦ h.1
    suffices hFA : F ≤ A from fun is y hy ↦ (hFA is hy).2
    refine OrderHom.lfp_le (indOpHom V hV hVV H d cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) (SModel.pushAll (M := 𝕄) ρ₀ ps))
      fun is y hy ↦ ?_
    have hyF : y ∈ F is := by
      show y ∈ indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps) is
      rw [← indFam_fix]
      exact indOp_mono _ hAF is hy
    obtain ⟨k, hk, vs, hvs, his, rfl⟩ := hy
    obtain ⟨hρk, Wk, hWk, hmk, hpWk⟩ := hmin k hk
    obtain ⟨hus, hgetC⟩ := minorVals_length (C := C) hmsvlen hk
    have hih := RecIHs.of_argVals (r := fun _ _ ↦ (∅ : ZFSet.{u}))
      (Q := fun is x (_ : ZFSet.{u}) ↦ ∃ W, (𝕄).appVals C (x :: is.reverse) = some W ∧
        (∅ : ZFSet.{u}) ∈ (𝕄).El W) (fun _ _ hx ↦ hx.2) hvs
    have := R.minor_spec_prop hk hus hpsH hρk hWk hmk hpWk hel (by rw [hgetC]; exact hCprop)
      (ArgVals.mono hAF hvs) his (by rw [hgetC]; exact hih)
    rw [hgetC] at this
    exact ⟨hyF, this⟩
  obtain ⟨W, hW, h0⟩ := hall isv.reverse x hxF
  rw [List.reverse_reverse] at hW
  exact ⟨W, hW, h0⟩

/-- For a family of propositions whose declaration is a subsingleton as the kernel checks it, the
argument values of a constructor application are determined by the values of its indices: the
arguments that are proofs denote `∅`, and the others are among the indices. -/
theorem RecSetting.det_of_subsingleton (R : RecSetting V hV hVV H ER d cv cvR lvR)
    (hsub : d.KSubsingleton H) {ps : List ZFSet.{u}}
    (hps : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps)
    (k k' : Nat) (hk : k < d.ctors.length) (hk' : k' < d.ctors.length)
    (vs vs' is : List ZFSet.{u})
    (hvs : ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs)
    (hvs' : ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k']).args vs')
    (his : (𝕄).interpList H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes (d.ctors[k]).args ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) (d.ctors[k]).indices = some is)
    (his' : (𝕄).interpList H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes (d.ctors[k']).args ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs') (d.ctors[k']).indices =
        some is) :
    k = k' ∧ vs = vs' := by
  obtain rfl : k = k' := by have := hsub.1; omega
  refine ⟨rfl, ?_⟩
  have hE := R.closedH
  have hS : H.rules.Stable := Env.rules_stable H
  have hL : H.rules.LevelCompat := Env.rules_levelCompat H
  have hJ : SortJoin H H.rules d.nlevels true := R.joinH
  have hcmem : d.ctors[k] ∈ d.ctors := List.getElem_mem hk
  have hlvn := levelsVal_params_idem lvR d.nlevels
  have hvslen := ArgVals.length hvs
  have hvs'len := ArgVals.length hvs'
  have hTV := teleVals_of_argVals R.wfH R.ktH R.kbH R.kiH R.EM R.cv_ne R.cv_D R.dty hlvn R.defI
    R.fibSet R.paramsH hps _ _ (R.ctors k hk).args (R.pos _ hcmem).1 (R.nondep _ hcmem)
    (R.ctors k hk).recur hvs
  have hTV' := teleVals_of_argVals R.wfH R.ktH R.kbH R.kiH R.EM R.cv_ne R.cv_D R.dty hlvn R.defI
    R.fibSet R.paramsH hps _ _ (R.ctors k hk).args (R.pos _ hcmem).1 (R.nondep _ hcmem)
    (R.ctors k hk).recur hvs'
  -- the environments of the constructor's telescope
  have hρP : R.EM.EnvOf (ModelStructure.levelsVal lvR (Level.params d.nlevels)) d.params
      (SModel.pushAll (M := 𝕄) ρ₀ ps) := by
    have := SEnvModel.envOf_pushAll hE R.ktH hJ R.EM _ (R.EM.envOf_nil _ ρ₀) (Δ := d.params)
      (by simpa using R.paramsH) hps
    simpa using this
  have hρ := SEnvModel.envOf_pushAll hE R.ktH hJ R.EM _ hρP (R.ctors k hk).args hTV
  have hρ' := SEnvModel.envOf_pushAll hE R.ktH hJ R.EM _ hρP (R.ctors k hk).args hTV'
  -- the values of the indices, at the valuation of the model of `H`
  have hcvI : ∀ t ∈ (d.ctors[k]).indices, ∀ c, Mentions c t.erase → cv c = R.EM.cv c :=
    fun t ht c hc ↦ (R.cv_ne c fun h ↦ (R.pos _ hcmem).2 t ht (h ▸ hc)).symm
  rw [SModel.interpList_cv_congr_erase (M := 𝕄) (U := d.nlevels) (k1 := true) hS hL _ hcvI]
    at his his'
  -- the argument values agree position by position
  refine List.ext_getElem (by rw [hvslen, hvs'len]) fun p hp hp' ↦ ?_
  have hpA : p < (d.ctors[k]).args.length := by rw [← hvslen]; exact hp
  rcases (hsub.2 _ hcmem).at p hpA with ⟨D, ℓ, hinf, hDℓ, hℓ⟩ | ⟨t, ht, hte⟩
  · -- a proof denotes `∅`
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
    have hzero : ∀ {ws : List ZFSet.{u}}, (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels)) d.params
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.argTypes (d.ctors[k]).args) ws →
        ∀ (hw : p < ws.length), ws[p] = ∅ := by
      intro ws hws hw
      rw [hsplit] at hws
      obtain ⟨hlt, W, -, hmem, hpW⟩ := SModel.TeleVals.entry _ hws
      have hx : ((d.argTypes (d.ctors[k]).args).take p).length = p := by simp; omega
      exact (getElem_congr_idx hx.symm).trans ((𝕄).eq_empty_of_isProp W (hpW hprop) _ hmem)
    rw [hzero hTV hp, hzero hTV' hp']
  · -- an index denotes the argument
    have hte' : t.erase = bvar p := by
      rw [hte]
      congr 1
      omega
    have hpΓ : p < (d.argTypes (d.ctors[k]).args ++ d.params).length := by simp; omega
    have h₁ := SModel.interp_eq_of_interpList_eq (M := 𝕄) his his' t ht
    rw [← SModel.interp_erase (𝕄) _ _ hS hL t _ (SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) ρ₀ ps) vs), ← SModel.interp_erase (𝕄) _ _ hS hL t _
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs'), hte',
      SEnvModel.interp_bvar_of_envOf hE R.ktH hJ R.EM _ (R.ctors k hk).args hρ hpΓ,
      SEnvModel.interp_bvar_of_envOf hE R.ktH hJ R.EM _ (R.ctors k hk).args hρ' hpΓ,
      SModel.pushAll_lt _ hp, SModel.pushAll_lt _ hp'] at h₁
    exact Option.some.inj h₁

/-- The recursor's value lies in its type, where the declaration passes the kernel's elimination
restriction: the recursor eliminates into every universe only if the result level is at least
`1` or the declaration is a subsingleton. -/
theorem RecSetting.recVal_mem (R : RecSetting V hV hVV H ER d cv cvR lvR)
    (hTDR : (𝕄).TeleDefined ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.recTele)
    (helim : d.largeElim = true → Level.succ Level.zero ≤ d.level ∨ d.KSubsingleton H) :
    ∃ w, (𝕄).interp ER ER.rules d.recLevels true cvR lvR [] d.recType ρ₀ = some w ∧
      recVal V hV hVV H ER d cv cvR lvR ∈ (𝕄).El w := by
  by_cases hel : d.elimLevel.eval lvR = 0
  · exact R.recVal_mem_prop hTDR hel
  · refine R.recVal_mem_data hTDR (fun ps hps hlev ↦ ?_) hel
    have hlarge : d.largeElim = true := by
      by_contra h
      apply hel
      simp [IndDecl.elimLevel, h, Level.eval]
    rcases helim hlarge with hle | hsub
    · have := Level.le_def.mp hle (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      simp only [Level.eval] at this
      omega
    · exact R.det_of_subsingleton hsub hps

end Spec

end SSet

end Eigenius
