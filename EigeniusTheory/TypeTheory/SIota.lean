module

public import EigeniusTheory.TypeTheory.SIndRecType

/-!
# The rules `ι` in the set-theoretic model

Chapter 2, Section 2.6 (`def:mltt-recursor`, Rule `ι`) and Section 2.9.3 (the inductive families
of the stratified model).

The value of a term instantiated by terms inferring the entries of a telescope is its value at
their values (`SModel.interp_instRev`, the semantic form of `Bidir.instRevTele`), and an
abstraction over a telescope denotes the curried code of its body's values
(`SModel.interp_lams`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

namespace IndDecl

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool} (d : IndDecl)

/-- The facts of a typed redex of the annotated Rule `ι` that the model reads, from the proof of
`iotaRA_inf`: the levels of the recursor and of the constructor, which agree at the family's
parameters; the typing of the major premise; and the annotated arguments, which infer the
entries of the pattern context at the redex's levels, over which the template is typed. -/
theorem iotaRA_facts (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    (hin : E.InForce d) (hdist : d.NamesDistinct) (hcl : d.Closed) (harN : S.arity d.name = none)
    (hrec : KType E S d.recLevels k1 [] d.recType) (hRlw : d.recType.LevelWF d.recLevels)
    (hFlw : d.familyType.LevelWF d.nlevels)
    (hctor : ∀ c ∈ d.ctors, KType E S d.nlevels k1 [] (d.ctorType c))
    (hclw : ∀ c ∈ d.ctors, (d.ctorType c).LevelWF d.nlevels)
    (hidx : ∀ c ∈ d.ctors, ∀ (i : Nat) (hi : i < c.args.length) {Θ idx : List Term},
      c.args[i] = .recur Θ idx → idx.length = d.indices.length)
    {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {ls : List Level} {k : Nat} (hk : k < d.ctors.length)
    {ps : List Term} {C : Term} {ms is : List Term} {ls' : List Level} {ps' as : List Term}
    (hps : ps.length = d.params.length) (hms : ms.length = d.ctors.length)
    (his : is.length = d.indices.length) (hps' : ps'.length = d.params.length)
    (has : as.length = (d.ctors[k]).args.length) {T : Term}
    (h : Inf E S U k1 Γ (mkApp (const d.recName ls)
      (redexArgs ps C ms is (mkApp (const (d.ctors[k]).name ls') (ps' ++ as)))) T) :
    ls.length = d.recLevels ∧ (∀ l ∈ ls, l.WF U) ∧ ls'.length = d.nlevels ∧
    (∀ (lv : Nat → Nat) (i : Nat), i < d.nlevels →
      ModelStructure.levelsVal lv ls i = ModelStructure.levelsVal lv ls' i) ∧
    (∃ T₀, Inf E S U k1 Γ (mkApp (const (d.ctors[k]).name ls') (ps' ++ as)) T₀) ∧
    KWfCtx E S U k1 (Ctx.instL ls (d.patTele (d.ctors[k])) ++ Γ) ∧
    KArgsInf E S U k1 Γ (Ctx.instL ls (d.patTele (d.ctors[k])))
      (annotateArgs (Ctx.instL ls (d.patTele (d.ctors[k])))
        (ps ++ C :: ms ++ d.forceFields (d.ctors[k]) is as)) ∧
    ∃ T₃, Inf E S U k1 (Ctx.instL ls (d.patTele (d.ctors[k])) ++ Γ)
      ((d.template (d.ctors[k]) k).instL ls) T₃ := by
  have hcmem : d.ctors[k] ∈ d.ctors := List.getElem_mem hk
  have hrecT := Env.type?_rec_of_inForce hin hdist
  have hnameT := Env.type?_name_of_inForce hin
  have hctorT := Env.type?_ctor_of_inForce hin hdist hcmem
  -- the levels of the recursor
  obtain ⟨n₀, A₀, hc₀, hlsLen, hls⟩ := Inf.mkApp_const_levels h
  rw [hrecT] at hc₀
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc₀)
  -- the arguments of the redex, against the recursor's telescope
  have hA : d.recType.instL ls = pis (d.recTele.map (instL ls)) (d.recBody.instL ls) := by
    rw [recType_eq, instL_pis]
  have hargsLen : (redexArgs ps C ms is (mkApp (const (d.ctors[k]).name ls') (ps' ++ as))).length
      = (d.recTele.map (instL ls)).length := by
    simp only [redexArgs_length, List.length_map, recTele_length, recArity, hps, hms, his]
  obtain ⟨hargs, -⟩ := Inf.const_spine_inv hS hL hrecT hA h (Nat.le_of_eq hargsLen)
  -- the major premise, against the family at the parameters and the indices
  have hargs' := hargs
  rw [redexArgs] at hargs'
  obtain ⟨Bx, hBx, hBxe⟩ := KArgsDefEq.last hargs' (by rw [← redexArgs, hargsLen])
  have hentry0 : (d.recTele.map (instL ls))[0]'(by simp [recArity]) = d.majorType.instL ls := by
    simp [recTele]
  rw [hentry0, List.append_cons ps C ms, d.majorType_instL_instRev ls ps C ms is hps hms his]
    at hBxe
  have hkgN : ∀ k, E.find? d.name ≠ some (.kg k) := fun k h ↦ by rw [hin.1] at h; cases h
  obtain ⟨T₀, hT₀, hsub⟩ := Chk.mkApp_const_inv hBx
    (RuleSet.DefEq.not_mkSing_of_mkApp hS hL hBxe harN hkgN)
    (RuleSet.DefEq.not_mkJoin_of_mkApp hS hL hBxe harN hkgN)
  obtain ⟨n₁, A₁, hc₁, hls'Len, -⟩ := Inf.mkApp_const_levels hT₀
  rw [hctorT] at hc₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc₁)
  have hA' : (d.ctorType (d.ctors[k])).instL ls' =
      pis ((d.ctorTele (d.ctors[k])).map (instL ls')) ((d.ctorBody (d.ctors[k])).instL ls') := by
    rw [ctorType_eq, instL_pis]
  have hargsLen' : (ps' ++ as).length = ((d.ctorTele (d.ctors[k])).map (instL ls')).length := by
    simp only [List.length_append, List.length_map, ctorTele, argTypes_length, hps', has]
    omega
  obtain ⟨hargsC, hT₀e⟩ := Inf.const_spine_inv hS hL hctorT hA' hT₀ (Nat.le_of_eq hargsLen')
  rw [← hargsLen', Nat.sub_self, List.take_zero, pis_nil,
    d.ctorBody_instL_instRev _ ls' ps' as hps' has] at hT₀e
  -- subsumption at the major premise is conversion
  have hT₀Bx : S.DefEq T₀ Bx :=
    hsub.rigid_left hS hL (head?_mkApp_const _ _ _) nofun nofun
      (fun c hc ↦ by cases hc; exact harN) (fun c hc _ h ↦ by cases hc; rw [hin.1] at h; cases h)
      hT₀e (RuleSet.DefEq.not_mkJoin_of_mkApp hS hL hBxe harN hkgN)
  -- the injectivity of the applied family
  have hfam : S.DefEq
      (mkApp (const d.name ((Level.params d.nlevels).map (Level.inst ls))) (ps ++ is))
      (mkApp (const d.name ((Level.params d.nlevels).map (Level.inst ls')))
        (ps' ++ ((d.ctors[k]).indices.map (instL ls')).map (instRev · (ps' ++ as)))) :=
    hBxe.symm.trans hS hL (hT₀Bx.symm.trans hS hL hT₀e)
  obtain ⟨-, hlev, -⟩ := RuleSet.DefEq.mkApp_const_inj harN harN hfam
  -- the pattern context at the levels of the redex, over `Γ`
  have hpat : KWfCtx E S d.recLevels k1 (d.patTele (d.ctors[k])) :=
    d.patTele_wf hE hrec (hctor _ hcmem)
  have hpat' : KWfCtx E S U k1 (Ctx.instL ls (d.patTele (d.ctors[k]))) := hpat.instL hls
  have hpatCl : TeleClosed (Ctx.instL ls (d.patTele (d.ctors[k]))) 0 :=
    (d.patTele_closed hcl hcmem).map_instL ls
  have hpatLen : (Ctx.instL ls (d.patTele (d.ctors[k]))).length =
      d.params.length + 1 + d.ctors.length + (d.ctors[k]).args.length := by
    show (List.map _ _).length = _
    rw [List.length_map, patTele_length]
    rfl
  have hΘΓ : KWfCtx E S U k1 (Ctx.instL ls (d.patTele (d.ctors[k])) ++ Γ) := by
    have := KWfCtx.weakenMid hE (Δ := Γ) (Γ := []) (by simpa using hΓ) (by simpa using hpat')
    rwa [liftTele_eq_of_closed hpatCl _ (Nat.le_refl 0), List.append_nil] at this
  -- the annotated arguments, the fields as Rule `ι` reads them, infer the pattern context
  have hσ := (d.iotaRA_inf_args hE hS hL hin hdist hcl harN hrec hRlw hFlw hctor hclw hidx hΓ hk
    hps hms his hps' has h).2
  -- the template, instantiated
  have hctorΓ : KWfCtx E S d.recLevels k1 (d.argTypes (d.ctors[k]).args ++ d.params) := by
    have hU : d.nlevels ≤ d.recLevels := Nat.le_add_right _ _
    have hcK := hctor _ hcmem
    rw [ctorType_eq] at hcK
    obtain ⟨hΓc, -⟩ := KType.pis_inv .nil hcK
    rw [List.append_nil, ctorTele] at hΓc
    exact hΓc.monoU hU
  obtain ⟨T₁, hT₁, -, -⟩ := d.template_inf hE hS hL hcl hrecT hnameT hRlw hFlw hrec hk
    hctorΓ hpat (hidx _ hcmem)
  have hT₂ := Bidir.instL hls hT₁
  dsimp only [KJudgment.instL] at hT₂
  have hT₃ := Inf.weakenMid hE (Θ := Ctx.instL ls (d.patTele (d.ctors[k]))) (Γ := [])
    (by simpa using hT₂) Γ
  rw [liftTele_eq_of_closed hpatCl _ (Nat.le_refl 0), List.append_nil,
    (d.template_instL_closed hcl hk ls).liftN_eq (by rw [hpatLen]; exact Nat.le_of_eq rfl)] at hT₃
  refine ⟨hlsLen, hls, hls'Len, fun lv i hi ↦ ?_, ⟨T₀, hT₀⟩, hΘΓ, hσ, _, hT₃⟩
  obtain ⟨hlen, hpt⟩ := hlev
  have h1 := hpt i (by simp [hi])
  simp only [List.getElem_map, Level.params, List.getElem_range] at h1
  have h2 := Level.equiv_def.mp h1 lv
  simp only [Level.inst] at h2
  exact h2

end IndDecl

namespace SModel

variable {M : SModel.{u}}

/-- Inserting a value below the values `xs` extends them by it. -/
theorem instEnv_pushAll (ρ : Nat → M.Val) (xs : List M.Val) (w : M.Val) :
    SemEnv.instEnv (pushAll ρ xs) xs.length w = pushAll ρ (xs ++ [w]) := by
  funext i
  simp only [SemEnv.instEnv]
  split_ifs with h₁ h₂
  · rw [pushAll_lt _ h₁, pushAll_lt _ (by simp; omega), List.getElem_append_left h₁]
  · subst h₂
    rw [pushAll_append, pushAll_ge _ (Nat.le_refl _), Nat.sub_self]
    rfl
  · rw [pushAll_ge _ (by omega), pushAll_append, pushAll_ge _ (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, i - xs.length = j + 1 := ⟨i - xs.length - 1, by omega⟩
    rw [hj]
    show ρ (i - 1 - xs.length) = ρ j
    congr 1
    omega

section Inst

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool} {cv : Name → (Nat → Nat) → M.Val}
  {lv : Nat → Nat} (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable)
  (hL : S.LevelCompat) (hJ : SortJoin E S U k1)
include hE hK hS hL hJ

/-- A term checked under a telescope, instantiated by terms inferring the entries of the
telescope, has the value of the term at the values of the terms (the semantic form of
`Bidir.instRevTele`). -/
theorem interp_instRev {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {es Θ : List Term} {t T : Term} {vals : List M.Val}, KArgsInf E S U k1 Γ Θ es →
      KWfCtx E S U k1 (Θ ++ Γ) → Chk E S U k1 (Θ ++ Γ) t T →
      interpList M E S U k1 cv lv Γ ρ es = some vals →
      M.interp E S U k1 cv lv Γ (t.instRev es) ρ =
        M.interp E S U k1 cv lv (Θ ++ Γ) t (pushAll ρ vals.reverse)
  | [], Θ, t, T, vals, hes, _, _, hvals => by
    cases Θ with
    | nil =>
      simp only [interpList, Option.some.injEq] at hvals
      subst hvals
      simp
    | cons => have := hes.len; simp at this
  | e :: es, Θ, t, T, vals, hes, hΘΓ, ht, hvals => by
    rcases Θ.eq_nil_or_concat with rfl | ⟨Θ', A, rfl⟩
    · have := hes.len; simp at this
    have hlen := hes.len
    rw [List.concat_eq_append] at hlen hes hΘΓ ht ⊢
    rw [List.length_cons, List.length_append, List.length_singleton] at hlen
    have hlen₀ : es.length = Θ'.length := by omega
    have he : Inf E S U k1 Γ e A := by
      have := hes.inf 0 (by simp)
      have hidx : (Θ' ++ [A]).length - 1 - 0 = Θ'.length := by simp
      simp only [List.take_zero, instRev_nil, hidx, List.getElem_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem_cons_zero] at this
      exact this
    have hes' : KArgsInf E S U k1 Γ (instTele e Θ') es := by
      refine ⟨by rw [instTele_length]; exact hlen₀, fun i hi ↦ ?_⟩
      have := hes.inf (i + 1) (by simpa using hi)
      have hidx : (Θ' ++ [A]).length - 1 - (i + 1) = Θ'.length - 1 - i := by simp; omega
      simp only [List.take_succ_cons, instRev_cons, hidx, List.getElem_cons_succ] at this
      rw [List.getElem_append_left (by omega)] at this
      have hti : (es.take i).length = i := List.length_take_of_le (by omega)
      rw [hti] at this
      have hidx' : (instTele e Θ').length - 1 - i = Θ'.length - 1 - i := by
        rw [instTele_length]
      rw [getElem_congr_idx hidx', instTele_getElem e Θ' _ (by omega)]
      have heq : Θ'.length - 1 - (Θ'.length - 1 - i) = i := by omega
      rw [heq]
      exact this
    -- the values of the arguments
    simp only [interpList] at hvals
    obtain ⟨w, hw, hvals'⟩ := Option.bind_eq_some_iff.1 hvals
    obtain ⟨vals', hvals'', rfl⟩ := Option.map_eq_some_iff.1 hvals'
    have hvlen : vals'.reverse.length = Θ'.length := by
      rw [List.length_reverse, interpList_length hvals'', hlen₀]
    -- the substitution of the outermost entry
    have hctx : Θ' ++ [A] ++ Γ = Θ' ++ A :: Γ := by simp
    rw [hctx] at hΘΓ ht
    have hsub := Ctx.SubstAt.tele e A Γ Θ'
    have ht' : Chk E S U k1 (instTele e Θ' ++ Γ) (t.inst e Θ'.length) (T.inst e Θ'.length) :=
      Bidir.substAt hE ht hsub he
    have hΘΓ' := KWfCtx.substAt hE he hsub hΘΓ
    have ih := interp_instRev hes' hΘΓ' ht' hvals''
    have hsS := Bidir.sSubst (M := M) (cv := cv) (lv := lv) hE hK hS hL hJ ht hΘΓ hsub he
      (pushAll ρ vals'.reverse) w (by rw [← hvlen, dropEnv_pushAll]; exact hw)
    rw [instRev_cons, hlen₀, ih, hsS, ← hvlen, instEnv_pushAll, List.reverse_cons, hctx]

/-- An abstraction over a telescope whose body is not a proof denotes the curried code of the
body's values, where the telescope's entries are defined. -/
theorem interp_lams {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {Θ : List Term} {b B : Term} {F : List M.Val → M.Val},
      KWfCtx E S U k1 (Θ ++ Γ) → Chk E S U k1 (Θ ++ Γ) b B → KType E S U k1 (Θ ++ Γ) B →
      ¬ KIsProp E S U k1 lv (Θ ++ Γ) B → TeleDefined M E S U k1 cv lv Γ ρ Θ →
      (∀ vs, TeleVals M E S U k1 cv lv Γ ρ Θ vs →
        M.interp E S U k1 cv lv (Θ ++ Γ) b (pushAll ρ vs) = some (F vs)) →
      M.interp E S U k1 cv lv Γ (lams Θ b) ρ = some (lamTele M E S U k1 cv lv Γ ρ Θ F)
  | [], b, B, F, _, _, _, _, _, hF => by
    simpa [lamTele] using hF [] trivial
  | A :: Θ, b, B, F, hΘΓ, hb, hB, hnp, hD, hF => by
    rw [List.cons_append] at hΘΓ hb hB hnp
    have hΘΓ' : KWfCtx E S U k1 (Θ ++ Γ) := hΘΓ.tail
    have hA : KType E S U k1 (Θ ++ Γ) A := by
      cases hΘΓ with
      | cons _ h => exact h
    have hlam : Chk E S U k1 (Θ ++ Γ) (Term.lam A b) (pi A B) := by
      have := Chk.lams (Θ := [A]) (Γ := Θ ++ Γ) (by simpa using hΘΓ) (by simpa using hB)
        (by simpa using hb)
      simpa using this
    obtain ⟨D₀, ℓ₀, hpiD, -, -⟩ := hA.pi hB
    have hnp' : ¬ KIsProp E S U k1 lv (Θ ++ Γ) (pi A B) := by
      rw [KIsProp.pi_iff hE hK hS hL hΘΓ' hpiD]
      exact hnp
    simp only [lams_cons, lamTele]
    refine interp_lams hΘΓ' hlam (hA.pi hB) hnp' hD.1 fun vs hvs ↦ ?_
    obtain ⟨a, ha, hpa⟩ := hD.2 vs hvs
    have hnpf : ¬ KIsProof E S U k1 lv (Θ ++ Γ) (Term.lam A b) := by
      rw [KIsProof.iff_isProp hE hK hS hL hJ hΘΓ' hlam]
      exact hnp'
    have hcod : ∀ v ∈ M.El a, ∃ y, M.interp E S U k1 cv lv (A :: (Θ ++ Γ)) b
        (SemEnv.push (pushAll ρ vs) v) = some y ∧ y = F (v :: vs) := by
      intro v hv
      refine ⟨F (v :: vs), ?_, rfl⟩
      have := hF (v :: vs) ⟨hvs, a, ha, hv, hpa⟩
      simpa [List.cons_append] using this
    obtain ⟨G, hG, hGF⟩ := fam_of hcod
    have hval : M.interp E S U k1 cv lv (Θ ++ Γ) (Term.lam A b) (pushAll ρ vs) =
        some (M.lam a G) := by
      simp only [interp, ifProof_neg hnpf, ha, Option.bind_some, hG, Option.map_some]
    rw [hval, ha, Option.getD_some]
    exact congrArg some (M.lam_ext a _ _ fun v hv ↦ (hGF v hv).2)

end Inst

end SModel


namespace SSet

variable (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n)) (hVV : ∀ n, V n ∈ V (n + 1))

local notation "𝕄" => model V hV hVV

section Recursor

variable {V hV hVV} {H ER : Env} {d : IndDecl} {cv cvR : Name → (Nat → Nat) → ZFSet.{u}}
  {lvR : Nat → Nat}

/-- The base of the recursor's telescope, the minor premises, the motive, and the parameters, is
well formed. -/
theorem RecSetting.baseTele_ctx (R : RecSetting V hV hVV H ER d cv cvR lvR) :
    KWfCtx ER ER.rules d.recLevels true d.baseTele := by
  have := R.recTele_ctx.drop ([d.majorType] ++ liftTele (d.ctors.length + 1) 0 d.indices).length
  rwa [IndDecl.recTele, List.drop_left] at this

/-- The family's telescope, its indices over its parameters, is well formed in `H`. -/
theorem RecSetting.famTele_ctx (R : RecSetting V hV hVV H ER d cv cvR lvR) :
    KWfCtx H H.rules d.nlevels true (d.indices ++ d.params) := by
  have hK := R.ktH _ _ _ R.dty
  rw [IndDecl.familyType, ← pis_append] at hK
  obtain ⟨h, -⟩ := KType.pis_inv .nil hK
  simpa using h

/-- Values of the indices in the family's telescope, read in `H`, are values of the indices in
the recursor's telescope over values of the minor premises, the motive, and the parameters. -/
theorem RecSetting.idx_teleVals (R : RecSetting V hV hVV H ER d cv cvR lvR)
    {msv ps is : List ZFSet.{u}} {C : ZFSet.{u}} (hmsvlen : msv.length = d.ctors.length)
    (hB : (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.baseTele
      ((msv ++ [C]) ++ ps))
    (hI : (𝕄).TeleVals H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ (d.indices ++ d.params)
      (is.reverse ++ ps)) :
    (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR [] ρ₀
      (liftTele (d.ctors.length + 1) 0 d.indices ++ d.baseTele)
      (is.reverse ++ ((msv ++ [C]) ++ ps)) := by
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have hSH : H.rules.Stable := Env.rules_stable H
  have hLH : H.rules.LevelCompat := Env.rules_levelCompat H
  have hpslen : ps.length = d.params.length := by
    have := hB.length
    simp [IndDecl.baseTele_length, hmsvlen] at this
    omega
  have hislen : is.reverse.length = d.indices.length := by
    have := hI.length
    simp [hpslen] at this ⊢
    omega
  rw [SModel.teleVals_append _ _ hislen] at hI
  have hIdx := hI.2
  rw [List.append_nil] at hIdx
  -- the valuation of the family, which its indices do not mention
  have hsame : SModel.TeleSame (𝕄) H H.rules d.nlevels cv H H.rules d.nlevels R.EM.cv true
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) d.params d.indices :=
    SModel.teleSame_cv hSH hLH fun B hB c hc ↦
      (R.cv_ne c fun h ↦ R.famFree B (List.mem_append_left _ hB) (h ▸ hc)).symm
  have hIdx' := (hsame.teleVals is.reverse).1 hIdx
  -- the transfer to `ER`
  have hIP := R.famTele_ctx
  have hC := SModel.teleCorr_transfer (M := 𝕄) R.closedH R.ktH R.closedR R.ktR R.typeLe
    R.rulesLe R.kgLe R.joinU R.joinN (Nat.le_add_right _ _) R.cv_R lvR
    (ρ := SModel.pushAll (M := 𝕄) ρ₀ ps) hIP
  have hIdxR := (hC.teleVals is.reverse).2 hIdx'
  -- the minor premises and the motive, inserted below the indices
  have hΔR : KWfCtx ER ER.rules d.recLevels true
      ((d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params) := R.baseTele_ctx
  have hIR : KWfCtx ER ER.rules d.recLevels true (d.indices ++ d.params) :=
    (KWfCtx.mono' R.typeLe R.rulesLe R.kgLe hIP).monoU (Nat.le_add_right _ _)
  have hW := SModel.teleCorr_weakenMid (M := 𝕄) (cv := cvR) (lv := lvR) R.closedR R.ktR hSR hLR
    R.joinU hΔR (ρ := SModel.pushAll (M := 𝕄) ρ₀ ps) (us := msv ++ [C])
    (by simp [hmsvlen, IndDecl.minorsFrom_length]) hIR
  have hlenΔ : (d.minorsFrom d.ctors 0 ++ [d.motiveType]).length = d.ctors.length + 1 := by
    simp [IndDecl.minorsFrom_length]
  rw [hlenΔ] at hW
  have hIdxB := (hW.teleVals is.reverse).2 hIdxR
  rw [SModel.teleVals_append _ _ (by rw [liftTele_length, hislen])]
  refine ⟨hB, ?_⟩
  rw [List.append_nil, SModel.pushAll_append (M := 𝕄)]
  exact hIdxB

/-- The recursor's value, where the motive is not into propositions, applied to the values of
the parameters, the motive, and the minor premises, values of the indices in the family's
telescope, and an element of the fiber at them, is the function the graph defines there. -/
theorem RecSetting.recVal_app (R : RecSetting V hV hVV H ER d cv cvR lvR)
    (hel : d.elimLevel.eval lvR ≠ 0) {msv ps is : List ZFSet.{u}} {C x : ZFSet.{u}}
    (hmsvlen : msv.length = d.ctors.length)
    (hB : (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.baseTele
      ((msv ++ [C]) ++ ps))
    (hI : (𝕄).TeleVals H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ (d.indices ++ d.params)
      (is.reverse ++ ps))
    (hx : x ∈ indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (SModel.pushAll (M := 𝕄) ρ₀ ps) is) :
    (𝕄).appVals (recVal V hV hVV H ER d cv cvR lvR) ((x :: is.reverse) ++ ((msv ++ [C]) ++ ps)) =
      some (recFun V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps
        msv is x) := by
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have hrecK := R.recK
  rw [IndDecl.recType_eq] at hrecK
  have hnp : ¬ KIsProp ER ER.rules d.recLevels true lvR d.recTele d.recBody :=
    mt R.recBody_prop_iff.mp hel
  have hnpT : ¬ KIsProp ER ER.rules d.recLevels true lvR [] (pis d.recTele d.recBody) := fun hp ↦
    hnp (by simpa using (KIsProp.pis_iff R.closedR R.ktR hSR hLR (lv := lvR) .nil hrecK).mp hp)
  have hpslen : ps.length = d.params.length := by
    have := hB.length
    simp [IndDecl.baseTele_length, hmsvlen] at this
    omega
  have hislen : is.length = d.indices.length := by
    have := hI.length
    simp [hpslen] at this
    omega
  have hisvlen : is.reverse.length = d.indices.length := by rw [List.length_reverse, hislen]
  -- the indices and the base of the telescope
  have hIB := R.idx_teleVals hmsvlen hB hI
  rw [SModel.teleVals_append _ _ (by rw [liftTele_length, hisvlen])] at hIB
  have hIdxB := hIB.2
  rw [List.append_nil] at hIdxB
  have hrecT : d.recTele =
      d.majorType :: (liftTele (d.ctors.length + 1) 0 d.indices ++ d.baseTele) := rfl
  obtain ⟨hctxI, hmajK⟩ : KWfCtx ER ER.rules d.recLevels true
        (liftTele (d.ctors.length + 1) 0 d.indices ++ d.baseTele) ∧
      KType ER ER.rules d.recLevels true (liftTele (d.ctors.length + 1) 0 d.indices ++ d.baseTele)
        d.majorType := by
    have hctxT := R.recTele_ctx
    rw [hrecT] at hctxT
    cases hctxT with
    | cons h₁ h₂ => exact ⟨h₁, h₂⟩
  have hρB : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR d.baseTele
      (SModel.pushAll (M := 𝕄) ρ₀ ((msv ++ [C]) ++ ps)) := by
    have := SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR
      (SModel.envOfC_nil (M := 𝕄) (E := ER) (U := d.recLevels) (k1 := true) cvR lvR ρ₀)
      (Δ := d.baseTele) (by simpa using R.baseTele_ctx) hB
    simpa using this
  have hρI : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR
      (liftTele (d.ctors.length + 1) 0 d.indices ++ d.baseTele)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ((msv ++ [C]) ++ ps)) is.reverse) :=
    SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR hρB hctxI hIdxB
  -- the major premise's type denotes the fiber
  obtain ⟨Dm, ℓm, hmajinf, -, -⟩ := hmajK
  have hDR : cvR d.name (ModelStructure.levelsVal lvR (Level.params d.nlevels)) =
      famCode V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) := by
    rw [← R.cv_R _ _ R.dty]
    exact R.cv_D
  have hls : ∀ l ∈ Level.params d.nlevels, l.WF d.recLevels :=
    fun l hl ↦ (Level.params_wf _ l hl).mono (Nat.le_add_right _ _)
  have hhead := KIsProof.not_famConst R.closedR R.ktR hSR hLR R.joinU R.dtyR hctxI
    (Level.params_length _) hls lvR
  have hspine : ∀ i, 1 ≤ i → i ≤ (varsFrom (d.indices.length + d.ctors.length + 1)
      d.params.length ++ varsFrom 0 d.indices.length).length →
      ¬ KIsProof ER ER.rules d.recLevels true lvR
        (liftTele (d.ctors.length + 1) 0 d.indices ++ d.baseTele)
        (mkApp (const d.name (Level.params d.nlevels))
          ((varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
            varsFrom 0 d.indices.length).take i)) :=
    fun i _ _ ↦ KIsProof.not_mkApp_take R.closedR R.ktR hSR hLR R.joinU hctxI hmajinf hhead i
  have hpsk : ∀ i, SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ((msv ++ [C]) ++ ps))
      is.reverse (i + (d.indices.length + d.ctors.length + 1)) =
      SModel.pushAll (M := 𝕄) ρ₀ ps i := by
    intro i
    rw [SModel.pushAll_ge (M := 𝕄) _ (vs := is.reverse)
      (i := i + (d.indices.length + d.ctors.length + 1)) (by omega), SModel.pushAll_append (M := 𝕄),
      SModel.pushAll_ge (M := 𝕄) _ (vs := msv ++ [C])
        (i := i + (d.indices.length + d.ctors.length + 1) - is.reverse.length)
        (by simp [hmsvlen, hislen]; omega)]
    congr 1
    simp [hislen, hmsvlen]
    omega
  have hargs : (𝕄).interpList ER ER.rules d.recLevels true cvR lvR
      (liftTele (d.ctors.length + 1) 0 d.indices ++ d.baseTele)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ((msv ++ [C]) ++ ps)) is.reverse)
      (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
        varsFrom 0 d.indices.length) = some (ps.reverse ++ is) := by
    rw [SModel.interpList_append, SModel.interpList_varsFrom_of_envOfC R.closedR R.ktR R.joinU lvR
        hctxI hρI (k := d.indices.length + d.ctors.length + 1) (n := d.params.length)
        (by simp; omega), Option.bind_some, SModel.interpList_varsFrom_of_envOfC R.closedR R.ktR
        R.joinU lvR hctxI hρI (k := 0) (n := d.indices.length) (by simp), Option.map_some]
    simp only [hpsk, Nat.add_zero]
    rw [← hpslen, SModel.map_range_reverse_pushAll (M := 𝕄), ← hisvlen,
      SModel.map_range_reverse_pushAll (M := 𝕄), List.reverse_reverse]
  have hmaj : (𝕄).interp ER ER.rules d.recLevels true cvR lvR
      (liftTele (d.ctors.length + 1) 0 d.indices ++ d.baseTele) d.majorType
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ((msv ++ [C]) ++ ps)) is.reverse) =
      some (famSet V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps
        is) :=
    interp_famApp hspine hhead hDR hargs hislen hI
  have hpsH : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps := by
    have hI' := hI
    rw [SModel.teleVals_append _ _ hisvlen] at hI'
    have hsame : SModel.TeleSame (𝕄) H H.rules d.nlevels cv H H.rules d.nlevels R.EM.cv true
        (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] d.params :=
      SModel.teleSame_cv (Env.rules_stable H) (Env.rules_levelCompat H) fun B hB c hc ↦
        (R.cv_ne c fun h ↦ R.famFree B (List.mem_append_right _ hB) (h ▸ hc)).symm
    exact (hsame.teleVals ps).1 hI'.1
  have hxW : x ∈ (𝕄).El (famSet V hV hVV H d cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps is) := by
    obtain ⟨Z, hZ⟩ := R.fibSet ps hpsH is
    show x ∈ toZF _
    rw [toZF_eq_of hZ]
    show x ∈ (Z : Set ZFSet.{u})
    rw [hZ]
    exact hx
  have hpW : KIsProp ER ER.rules d.recLevels true lvR
      (liftTele (d.ctors.length + 1) 0 d.indices ++ d.baseTele) d.majorType →
      (𝕄).IsProp (famSet V hV hVV H d cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps is) := by
    intro hp
    have hlev := (KIsProp.famApp_iff R.closedR R.ktR hSR hLR R.dtyR hctxI hmajinf
      (by simp; omega) lvR).mp hp
    exact (𝕄).isProp_of_mem_sort_zero _ (famSet_mem_prop hlev ps is)
  -- the value list of the recursor's telescope
  have hTV : (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.recTele
      ((x :: is.reverse) ++ ((msv ++ [C]) ++ ps)) := by
    rw [IndDecl.recTele, SModel.teleVals_append _ _ (by simp [hislen])]
    refine ⟨hB, ?_⟩
    rw [List.singleton_append]
    exact ⟨by simpa using hIdxB, _, by simpa using hmaj, hxW, by simpa using hpW⟩
  unfold recVal
  rw [IndDecl.recType_eq, ite_eq_right hnpT, SModel.appVals_lamTele _ hTV]
  -- the accessors of the function
  have hacc₁ : ((x :: is.reverse) ++ ((msv ++ [C]) ++ ps)).drop
      (d.indices.length + d.ctors.length + 2) = ps := by
    rw [show d.indices.length + d.ctors.length + 2 = (x :: is.reverse).length +
      (msv ++ [C]).length by simp [hislen, hmsvlen]; omega, ← List.drop_drop, List.drop_left,
      List.drop_left]
  have hacc₂ : (((x :: is.reverse) ++ ((msv ++ [C]) ++ ps)).drop (d.indices.length + 1)).take
      d.ctors.length = msv := by
    rw [show d.indices.length + 1 = (x :: is.reverse).length by simp [hislen], List.drop_left,
      List.append_assoc, List.take_left' hmsvlen]
  have hacc₃ : ((((x :: is.reverse) ++ ((msv ++ [C]) ++ ps)).drop 1).take
      d.indices.length) = is.reverse := by
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero]
    exact List.take_left' hisvlen
  rw [hacc₁, hacc₂, hacc₃, List.reverse_reverse]
  rfl

/-- At a value list of the telescope of a recursive argument, read at the projection of the outer
argument values, the values of the argument's indices lie with the values of the parameters in
the family's telescope. -/
theorem RecSetting.recArg_idx (R : RecSetting V hV hVV H ER d cv cvR lvR) {k : Nat}
    (hk : k < d.ctors.length) {ps vs : List ZFSet.{u}}
    (hps : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps)
    (hTVH : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) d.params
      (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.argTypes (d.ctors[k]).args) vs)
    {p : Nat} (hp : p < (d.ctors[k]).args.length) {Θ idx : List Term}
    (hap : (d.ctors[k]).args[p] = .recur Θ idx) {θs : List ZFSet.{u}}
    (hθs : (𝕄).TeleVals H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
        (projRec ((d.ctors[k]).args.drop (p + 1)) (vs.drop (p + 1)))) Θ θs) :
    ∃ is, (𝕄).interpList H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (Θ ++ (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params))
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
          (vs.drop (p + 1))) θs) idx = some is ∧
      (𝕄).TeleVals H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ (d.indices ++ d.params)
        (is.reverse ++ ps) := by
  have hE := R.closedH
  have hS : H.rules.Stable := Env.rules_stable H
  have hL : H.rules.LevelCompat := Env.rules_levelCompat H
  have h₀ : H.AnnotatedBy H := Env.AnnotatedBy.refl R.wfH R.ktH
  have hJ : SortJoin H H.rules d.nlevels true := R.joinH
  have hcmem : d.ctors[k] ∈ d.ctors := List.getElem_mem hk
  have hlvn := levelsVal_params_idem lvR d.nlevels
  obtain ⟨hposΘ, hposidx⟩ := positive_at (R.pos _ hcmem).1 hp hap
  have hnd := argsNondep_at (R.nondep _ hcmem) p hp hap
  obtain ⟨-, hidxlen⟩ := IndDecl.KArgsRecurTyped.get d (R.ctors k hk).recur p hp hap
  have hpslen : ps.length = d.params.length := hps.length
  have hvslen : vs.length = (d.ctors[k]).args.length := by
    rw [hTVH.length, IndDecl.argTypes_length]
  have hrestlen : ((d.ctors[k]).args.drop (p + 1)).length =
      (d.ctors[k]).args.length - 1 - p := by simp; omega
  have hdlen : (vs.drop (p + 1)).length = ((d.ctors[k]).args.drop (p + 1)).length := by
    simp [hvslen]
  -- the field's entry in the constructor's telescope
  have hent : (d.argTypes (d.ctors[k]).args)[p]'(by simpa using hp) =
      d.argType ((d.ctors[k]).args.drop (p + 1)).length (.recur Θ idx) := by
    rw [IndDecl.argTypes_getElem _ _ _ hp, hap, hrestlen]
  have hsplit : d.argTypes (d.ctors[k]).args = (d.argTypes (d.ctors[k]).args).take p ++
      d.argType ((d.ctors[k]).args.drop (p + 1)).length (.recur Θ idx) ::
        d.argTypes ((d.ctors[k]).args.drop (p + 1)) := by
    rw [← hent, ← IndDecl.argTypes_drop, ← List.drop_eq_getElem_cons, List.take_append_drop]
  have hTVs := hTVH
  rw [hsplit] at hTVs
  obtain ⟨hlt, W, hW', hv, hpW⟩ := SModel.TeleVals.entry _ hTVs
  have hx : ((d.argTypes (d.ctors[k]).args).take p).length = p := by simp; omega
  rw [hx] at hW'
  have hΓ : KWfCtx H H.rules d.nlevels true
      (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params) :=
    argsDrop_wf (R.ctors k hk).args (by omega)
  have hAK : KType H H.rules d.nlevels true
      (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params)
      (d.argType ((d.ctors[k]).args.drop (p + 1)).length (.recur Θ idx)) := by
    have hc := (R.ctors k hk).args
    rw [hsplit, List.append_assoc, List.cons_append] at hc
    exact KWfCtx.entry' hc
  -- the environment of the outer arguments
  have hρP : R.EM.EnvOf (ModelStructure.levelsVal lvR (Level.params d.nlevels)) d.params
      (SModel.pushAll (M := 𝕄) ρ₀ ps) := by
    have := SEnvModel.envOf_pushAll hE R.ktH hJ R.EM _ (R.EM.envOf_nil _ ρ₀) (Δ := d.params)
      (by simpa using R.paramsH) hps
    simpa using this
  have hρ := SEnvModel.envOf_pushAll hE R.ktH hJ R.EM _ hρP hΓ
    (teleVals_argTypes_drop V hV hVV (p + 1) hTVH)
  change KType H H.rules d.nlevels true _ (pis Θ (mkApp d.self
    (varsFrom (Θ.length + ((d.ctors[k]).args.drop (p + 1)).length) d.params.length ++ idx)))
    at hAK
  change (𝕄).interp H H.rules d.nlevels true R.EM.cv _ _ (pis Θ (mkApp d.self
    (varsFrom (Θ.length + ((d.ctors[k]).args.drop (p + 1)).length) d.params.length ++ idx)))
    _ = some W at hW'
  change KIsProp H H.rules d.nlevels true _ _ (pis Θ (mkApp d.self
    (varsFrom (Θ.length + ((d.ctors[k]).args.drop (p + 1)).length) d.params.length ++ idx)))
    → _ at hpW
  obtain ⟨hΘΓ, Tb, mb, hbinf, -, -⟩ := KType.pis_inv hΓ hAK
  have hTD := SEnvModel.teleDefined R.wfH h₀ R.ktH R.kbH R.kiH R.EM _ hρ hΘΓ
  have hagree : SModel.TeleAgree (𝕄) H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) (vs.drop (p + 1)))
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
        (projRec ((d.ctors[k]).args.drop (p + 1)) (vs.drop (p + 1)))) Θ :=
    teleAgree_projRec hS hL hdlen hnd
  have hΘcv : ∀ B ∈ Θ, ∀ (Γ' : Ctx) (ρ'' : Nat → ZFSet.{u}),
      (𝕄).interp H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels)) Γ' B ρ'' =
        (𝕄).interp H H.rules d.nlevels true R.EM.cv
          (ModelStructure.levelsVal lvR (Level.params d.nlevels)) Γ' B ρ'' := fun B hB Γ' ρ'' ↦
    SModel.interp_cv_congr_erase (M := 𝕄) (U := d.nlevels) (k1 := true) hS hL B
      (fun c hc ↦ (R.cv_ne c fun h ↦ hposΘ B hB (h ▸ hc)).symm) Γ' ρ''
  have hidxcv : ∀ (Γ' : Ctx) (ρ'' : Nat → ZFSet.{u}),
      (𝕄).interpList H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels)) Γ' ρ'' idx =
        (𝕄).interpList H H.rules d.nlevels true R.EM.cv
          (ModelStructure.levelsVal lvR (Level.params d.nlevels)) Γ' ρ'' idx := fun Γ' ρ'' ↦
    SModel.interpList_cv_congr_erase (M := 𝕄) (U := d.nlevels) (k1 := true) hS hL idx
      (fun s hs c hc ↦ (R.cv_ne c fun h ↦ hposidx s hs (h ▸ hc)).symm)
  have hargslen : (varsFrom (Θ.length + ((d.ctors[k]).args.drop (p + 1)).length)
      d.params.length ++ idx).length = d.indices.length + d.params.length := by
    simp only [List.length_append, varsFrom_length, hidxlen]
    omega
  have hprop : KIsProp H H.rules d.nlevels true
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (Θ ++ (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params))
      (mkApp d.self (varsFrom (Θ.length + ((d.ctors[k]).args.drop (p + 1)).length)
        d.params.length ++ idx)) ↔
      d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 := by
    rw [IndDecl.self, KIsProp.famApp_iff hE R.ktH hS hL R.dty hΘΓ hbinf hargslen _, hlvn]
  have hθs' := (hagree.teleVals θs).2 ((SModel.teleVals_cv_congr (M := 𝕄) hΘcv θs).1 hθs)
  -- the codomain at the value list is defined
  obtain ⟨W'', hW''⟩ : ∃ W'', (𝕄).interp H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (Θ ++ (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params))
      (mkApp d.self (varsFrom (Θ.length + ((d.ctors[k]).args.drop (p + 1)).length)
        d.params.length ++ idx))
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
        (vs.drop (p + 1))) θs) = some W'' := by
    by_cases hlev : d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0
    · obtain ⟨-, hall⟩ := SModel.mem_pis_prop hE R.ktH hS hL hΓ hAK (hprop.mpr hlev) hW' hv hpW
      obtain ⟨W'', hW'', -⟩ := hall θs hθs'
      exact ⟨W'', hW''⟩
    · obtain ⟨g, -, hg⟩ :=
        SModel.mem_pis_lamTele hE R.ktH hS hL hΓ hAK (mt hprop.mp hlev) hTD hW' hv
      obtain ⟨W'', hW'', -⟩ := hg θs hθs'
      exact ⟨W'', hW''⟩
  -- the fiber at the values of the indices
  have hρθ := SEnvModel.envOf_pushAll hE R.ktH hJ R.EM _ hρ hΘΓ hθs'
  have hθlen : θs.length = Θ.length := hθs.length
  obtain ⟨is, his, -, htele, -⟩ := interp_famApp_vars R.wfH R.ktH R.kbH R.kiH R.EM R.cv_D
    R.dty hlvn R.defI hΘΓ hidxlen hbinf
    (by simp only [List.length_append, IndDecl.argTypes_length]; omega) hρθ hpslen (fun i ↦ by
      rw [SModel.pushAll_ge _ (by omega), SModel.pushAll_ge _ (by omega)]
      congr 1
      omega) hW''
  exact ⟨is, by rw [hidxcv]; exact his, htele⟩

/-- The term of an induction hypothesis in the template of Rule `ι`, read in `ER` at the values of
the fields, the minor premises, the motive, and the parameters, where the motive is not into
propositions, denotes the code of the induction hypothesis for the function the graph defines. -/
theorem RecSetting.ihTerm_val (R : RecSetting V hV hVV H ER d cv cvR lvR)
    (hel : d.elimLevel.eval lvR ≠ 0)
    (hrecV : cvR d.recName (ModelStructure.levelsVal lvR (Level.params d.recLevels)) =
      recVal V hV hVV H ER d cv cvR lvR)
    {k : Nat} (hk : k < d.ctors.length) {msv ps vs : List ZFSet.{u}} {C : ZFSet.{u}}
    (hmsvlen : msv.length = d.ctors.length)
    (hB : (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.baseTele
      ((msv ++ [C]) ++ ps))
    (hpsH : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps)
    (hvs : ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs)
    {p : Nat} (hp : p < (d.ctors[k]).args.length) {Θ idx : List Term}
    (hap : (d.ctors[k]).args[p] = .recur Θ idx) :
    (𝕄).interp ER ER.rules d.recLevels true cvR lvR (d.patTele d.ctors[k])
      (d.ihTerm (d.ctors[k]).args.length Θ idx ((d.ctors[k]).args.length - 1 - p) p)
      (SModel.pushAll (M := 𝕄) ρ₀ (vs ++ ((msv ++ [C]) ++ ps))) =
      some (ihCodeAt V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (recFun V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps msv)
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs p) := by
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have hcmem : d.ctors[k] ∈ d.ctors := List.getElem_mem hk
  have hlvn := levelsVal_params_idem lvR d.nlevels
  have hvslen := ArgVals.length hvs
  have hpslen : ps.length = d.params.length := hpsH.length
  -- the pattern context and its environment
  have hctorK : KType ER ER.rules d.nlevels true [] (d.ctorType d.ctors[k]) :=
    (R.ctorK k hk).mono' R.typeLe R.rulesLe R.kgLe
  have hpat : KWfCtx ER ER.rules d.recLevels true (d.patTele d.ctors[k]) :=
    d.patTele_wf R.closedR R.recK hctorK
  have hΔ : (d.minorsFrom d.ctors 0 ++ [d.motiveType]).length = d.ctors.length + 1 := by
    simp [IndDecl.minorsFrom_length]
  have hmot : (d.minorsFrom d.ctors 0 ++ [d.motiveType])[d.ctors.length]'(by rw [hΔ]; omega) =
      d.motiveType := by
    rw [List.getElem_append_right (by simp [IndDecl.minorsFrom_length])]
    simp
  have hΔR : KWfCtx ER ER.rules d.recLevels true
      (d.minorsFrom d.ctors 0 ++ [d.motiveType] ++ d.params) := R.baseTele_ctx
  have hpatEq : d.patTele d.ctors[k] = liftTele (d.ctors.length + 1) 0
      (d.argTypes (d.ctors[k]).args) ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params := by
    simp only [IndDecl.patTele, IndDecl.baseTele, List.append_assoc]
  have hctxR : KWfCtx ER ER.rules d.recLevels true
      (liftTele (d.ctors.length + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params) := by
    rw [← hpatEq]
    exact hpat
  have hTVH := teleVals_of_argVals R.wfH R.ktH R.kbH R.kiH R.EM R.cv_ne R.cv_D R.dty hlvn R.defI
    R.fibSet R.paramsH hpsH _ _ (R.ctors k hk).args (R.pos _ hcmem).1 (R.nondep _ hcmem)
    (R.ctors k hk).recur hvs
  have hus : (msv ++ [C]).length = d.ctors.length + 1 := by simp [hmsvlen]
  have hcorrF := fields_corr V hV hVV R.closedH R.ktH R.closedR R.ktR R.typeLe R.rulesLe R.kgLe
    R.joinU R.joinN R.cv_R (R.ctors k hk).args (R.argsR hk) hΔ hΔR (ps := ps) hus (lvR := lvR)
  have hTVF := (hcorrF.teleVals vs).2 hTVH
  have hρB : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR
      (d.minorsFrom d.ctors 0 ++ [d.motiveType] ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) (msv ++ [C])) := by
    have := SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR
      (SModel.envOfC_nil (M := 𝕄) (E := ER) (U := d.recLevels) (k1 := true) cvR lvR ρ₀)
      (Δ := d.baseTele) (by rw [List.append_nil]; exact R.baseTele_ctx) hB
    rw [List.append_nil, SModel.pushAll_append (M := 𝕄)] at this
    exact this
  have hρF : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR
      (liftTele (d.ctors.length + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
        (msv ++ [C])) vs) := by
    have := SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR hρB
      (by simpa only [List.append_assoc] using hctxR) hTVF
    simpa only [List.append_assoc] using this
  rw [SModel.pushAll_append (M := 𝕄) ρ₀ ((msv ++ [C]) ++ ps) vs,
    SModel.pushAll_append (M := 𝕄) ρ₀ ps (msv ++ [C]), hpatEq]
  -- the telescope of the hypothesis, against the recursive argument's in `H`
  obtain ⟨hposΘ, hposidx⟩ := positive_at (R.pos _ hcmem).1 hp hap
  have hnd := argsNondep_at (R.nondep _ hcmem) p hp hap
  have hΘH := recTele_wf (R.ctors k hk).args hp hap
  have hΘR : KWfCtx ER ER.rules d.recLevels true
      (Θ ++ (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params)) :=
    (KWfCtx.mono' R.typeLe R.rulesLe R.kgLe hΘH).monoU (Nat.le_add_right _ _)
  obtain ⟨hrecT, hidxlen⟩ := IndDecl.KArgsRecurTyped.get d (R.ctors k hk).recur p hp hap
  have hcorr := ihTele_corr V hV hVV R.closedH R.ktH R.closedR R.ktR R.typeLe R.rulesLe R.kgLe
    R.joinU R.joinN R.joinU R.cv_R R.cv_ne hp hposΘ hnd hΘH hΔ hΔR hctxR hΘR (ps := ps) hus hvslen
    (lvR := lvR)
  have hTDH := R.teleDefined_at hk hpsH hTVH hp hap
  have hTD := (hcorr.teleDefined).2 hTDH
  -- the body of the hypothesis and its type
  have hne : (d.ctors[k]).args.length - 1 - p < (d.ctors[k]).args.length := by omega
  have hfield : (d.ctors[k]).args.reverse[(d.ctors[k]).args.length - 1 - p]'(by simpa using hne) =
      .recur Θ idx := by
    rw [List.getElem_reverse]
    rw [getElem_congr_idx (show (d.ctors[k]).args.length - 1 -
      ((d.ctors[k]).args.length - 1 - p) = p by omega)]
    exact hap
  obtain ⟨T, hT, hTK, -⟩ := d.ihBody_inf R.closedR hSR hLR R.closed R.rtyR R.dtyR R.recLW R.famLW
    R.recK (R.argsR hk) hpat hne hfield hidxlen
  have hΘ''Γ := d.ihTele_wf R.closedR (R.argsR hk) R.baseTele_ctx hne hfield
  have hpe : (d.ctors[k]).args.length - 1 - ((d.ctors[k]).args.length - 1 - p) = p := by omega
  rw [hpe, hpatEq] at hT hTK hΘ''Γ
  have hΘ''len : (liftTele (p + 1) 0 (liftTele (d.ctors.length + 1)
      ((d.ctors[k]).args.length - 1 - p) Θ)).length = Θ.length := by
    rw [liftTele_length, liftTele_length]
  -- the recursor is not a proof, and neither is the body
  have hf : Inf ER ER.rules d.recLevels true (liftTele (p + 1) 0 (liftTele (d.ctors.length + 1)
      ((d.ctors[k]).args.length - 1 - p) Θ) ++ (liftTele (d.ctors.length + 1) 0
        (d.argTypes (d.ctors[k]).args) ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params))
      (const d.recName (Level.params d.recLevels)) d.recType := by
    have := Bidir.const (E := ER) (S := ER.rules) (U := d.recLevels) (k1 := true)
      (Γ := liftTele (p + 1) 0 (liftTele (d.ctors.length + 1) ((d.ctors[k]).args.length - 1 - p) Θ)
        ++ (liftTele (d.ctors.length + 1) 0 (d.argTypes (d.ctors[k]).args) ++
          (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params)) R.rtyR (by simp)
      (Level.params_wf _)
    rwa [instL_params R.recLW] at this
  have hrecKΓ : KType ER ER.rules d.recLevels true (liftTele (p + 1) 0 (liftTele
      (d.ctors.length + 1) ((d.ctors[k]).args.length - 1 - p) Θ) ++ (liftTele (d.ctors.length + 1)
        0 (d.argTypes (d.ctors[k]).args) ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++
          d.params)) d.recType := by
    have := KType.weakenMany R.closedR (liftTele (p + 1) 0 (liftTele (d.ctors.length + 1)
      ((d.ctors[k]).args.length - 1 - p) Θ) ++ (liftTele (d.ctors.length + 1) 0
        (d.argTypes (d.ctors[k]).args) ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params))
      R.recK
    rwa [List.append_nil, (d.recType_closed R.closed).liftN_eq (Nat.zero_le _)] at this
  have hhead : ¬ KIsProof ER ER.rules d.recLevels true lvR (liftTele (p + 1) 0 (liftTele
      (d.ctors.length + 1) ((d.ctors[k]).args.length - 1 - p) Θ) ++ (liftTele (d.ctors.length + 1)
        0 (d.argTypes (d.ctors[k]).args) ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++
          d.params)) (const d.recName (Level.params d.recLevels)) := by
    rw [KIsProof.iff_isProp R.closedR R.ktR hSR hLR R.joinU hΘ''Γ (Inf.chk_self hf hrecKΓ)]
    obtain ⟨Dr, mr, hrinf, hrD, -⟩ := R.recK
    rw [KIsProp.closed R.closedR R.ktR hSR hLR hrinf hrD (d.recType_closed R.closed) hΘ''Γ]
    have hrecK := R.recK
    rw [IndDecl.recType_eq] at hrecK ⊢
    rw [KIsProp.pis_iff R.closedR R.ktR hSR hLR .nil hrecK, List.append_nil]
    exact mt R.recBody_prop_iff.mp hel
  have hnpB := fun h ↦ hhead ((KIsProof.mkApp_iff R.closedR R.ktR hSR hLR R.joinU hΘ''Γ hT).mp h)
  have hnpT : ¬ KIsProp ER ER.rules d.recLevels true lvR _ T := fun h ↦
    hnpB ((KIsProof.iff_isProp R.closedR R.ktR hSR hLR R.joinU hΘ''Γ (Inf.chk_self hT hTK)).mpr h)
  -- the value of the body at a value list of the telescope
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
  have hidxH : ∀ s ∈ idx, ∃ T, Chk H H.rules d.nlevels true
      (Θ ++ (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params)) s T := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
    obtain ⟨A', -, hA'⟩ := hrecT.typed i hi
    exact ⟨A', by simpa [List.append_assoc] using hA'⟩
  unfold IndDecl.ihTerm
  rw [SModel.interp_lams R.closedR R.ktR hSR hLR R.joinU hΘ''Γ (Inf.chk_self hT hTK) hTK hnpT hTD
    (F := fun θs ↦ recFun V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      ps msv (((𝕄).interpList H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (Θ ++ (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params))
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
          (vs.drop (p + 1))) θs) idx).getD [])
      (recApp V hV hVV d (ModelStructure.levelsVal lvR (Level.params d.nlevels)) (vs.getD p ∅) θs))
    fun θs hθs ↦ ?_, hcorr.lamTele hTDH, ihCodeAt_eq _ _ hp hap]
  have hθH := (hcorr.teleVals θs).1 hθs
  have hθlen : θs.length = Θ.length := by rw [hθH.length]
  have hρθ := SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR hρF hΘ''Γ hθs
  -- the values of the indices and of the recursive argument
  obtain ⟨is, his, hI⟩ := R.recArg_idx hk hpsH hTVH hp hap hθH
  obtain ⟨is', his', hy⟩ : ∃ is', (𝕄).interpList H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (Θ ++ (d.argTypes ((d.ctors[k]).args.drop (p + 1)) ++ d.params))
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
        (vs.drop (p + 1))) θs) idx = some is' ∧
      recApp V hV hVV d (ModelStructure.levelsVal lvR (Level.params d.nlevels)) (vs.getD p ∅) θs ∈
        indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (SModel.pushAll (M := 𝕄) ρ₀ ps) is' := by
    have hrv := ArgVals.at hvs p hp hap
    unfold RecVals at hrv
    split_ifs at hrv with hlev
    · obtain ⟨-, hall⟩ := hrv
      obtain ⟨is', his', hmem⟩ := hall θs hθH
      refine ⟨is', his', ?_⟩
      rw [recApp, ite_eq_left hlev]
      exact hmem
    · obtain ⟨g, hg, hall⟩ := hrv
      obtain ⟨is', his', hmem⟩ := hall θs hθH
      refine ⟨is', his', ?_⟩
      rw [recApp, ite_eq_right hlev, hg, SModel.appVals_lamTele _ hθH, Option.getD_some]
      exact hmem
  rw [his] at his'
  obtain rfl := Option.some.inj his'
  rw [his, Option.getD_some]
  have happ := R.recVal_app hel hmsvlen hB hI hy
  -- the arguments of the recursor
  have hv1 := SModel.interpList_varsFrom_of_envOfC R.closedR R.ktR R.joinU lvR hΘ''Γ hρθ
    (k := Θ.length + (d.ctors[k]).args.length + d.ctors.length + 1) (n := d.params.length)
    (by simp [hΘ''len]; omega)
  have hp1 : ((List.range d.params.length).reverse.map fun i ↦
      SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (msv ++ [C])) vs) θs
        (i + (Θ.length + (d.ctors[k]).args.length + d.ctors.length + 1))) = ps.reverse := by
    rw [← hpslen, ← SModel.map_range_reverse_pushAll (M := 𝕄) ρ₀ ps]
    refine List.map_congr_left fun i _ ↦ ?_
    rw [SModel.pushAll_ge _ (by omega), SModel.pushAll_ge _ (by omega),
      SModel.pushAll_ge _ (by simp [hmsvlen]; omega)]
    congr 1
    simp [hmsvlen]
    omega
  rw [hp1] at hv1
  have hCv : SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
      (SModel.pushAll (M := 𝕄) ρ₀ ps) (msv ++ [C])) vs) θs
      (Θ.length + (d.ctors[k]).args.length + d.ctors.length) = C := by
    rw [SModel.pushAll_ge _ (by omega), SModel.pushAll_ge _ (by omega),
      SModel.pushAll_lt _ (by simp [hmsvlen]; omega)]
    exact List.getElem_concat_length (by simp [hmsvlen]; omega) _
  have hv2 : (𝕄).interpList ER ER.rules d.recLevels true cvR lvR
      (liftTele (p + 1) 0 (liftTele (d.ctors.length + 1)
        ((d.ctors[k]).args.length - 1 - p) Θ) ++ (liftTele (d.ctors.length + 1) 0
          (d.argTypes (d.ctors[k]).args) ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++
            d.params))
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (msv ++ [C])) vs) θs)
      [bvar (Θ.length + (d.ctors[k]).args.length + d.ctors.length)] = some [C] := by
    have hb := SModel.interp_bvar_of_envOfC R.closedR R.ktR R.joinU lvR hΘ''Γ hρθ
      (i := Θ.length + (d.ctors[k]).args.length + d.ctors.length) (by simp [hΘ''len]; omega)
    rw [hCv] at hb
    simp only [SModel.interpList, hb, Option.bind_some, Option.map_some]
  have hv3 := SModel.interpList_varsFrom_of_envOfC R.closedR R.ktR R.joinU lvR hΘ''Γ hρθ
    (k := Θ.length + (d.ctors[k]).args.length) (n := d.ctors.length) (by simp [hΘ''len]; omega)
  have hp3 : ((List.range d.ctors.length).reverse.map fun i ↦
      SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (msv ++ [C])) vs) θs
        (i + (Θ.length + (d.ctors[k]).args.length))) = msv.reverse := by
    rw [← hmsvlen, ← SModel.map_range_reverse_pushAll (M := 𝕄)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) [C]) msv]
    refine List.map_congr_left fun i _ ↦ ?_
    rw [SModel.pushAll_ge _ (by omega), SModel.pushAll_ge _ (by omega),
      SModel.pushAll_append (M := 𝕄)]
    congr 1
    omega
  rw [hp3] at hv3
  have hus' : (msv ++ [C]).length = d.ctors.length + 1 := hus
  have hv4 : (𝕄).interpList ER ER.rules d.recLevels true cvR lvR
      (liftTele (p + 1) 0 (liftTele (d.ctors.length + 1)
        ((d.ctors[k]).args.length - 1 - p) Θ) ++ (liftTele (d.ctors.length + 1) 0
          (d.argTypes (d.ctors[k]).args) ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++
            d.params))
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (msv ++ [C])) vs) θs)
      (idx.map fun s ↦ ((s.liftN (d.ctors.length + 1)
        (Θ.length + ((d.ctors[k]).args.length - 1 - p))).liftN (p + 1) Θ.length)) = some is := by
    rw [SModel.interpList_map_eq _ idx fun t ht ↦ by
      obtain ⟨Tt, htT⟩ := hidxH t ht
      exact ihTerm_transfer V hV hVV R.closedH R.ktH R.closedR R.ktR R.typeLe R.rulesLe R.kgLe
        R.joinU R.joinN R.cv_R R.cv_ne hp (hposidx t ht) htT hΘH hΔ hΔR hctxR hΘR hus' hvslen hθlen]
    exact his
  have hv5 : (𝕄).interpList ER ER.rules d.recLevels true cvR lvR
      (liftTele (p + 1) 0 (liftTele (d.ctors.length + 1)
        ((d.ctors[k]).args.length - 1 - p) Θ) ++ (liftTele (d.ctors.length + 1) 0
          (d.argTypes (d.ctors[k]).args) ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++
            d.params))
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (msv ++ [C])) vs) θs)
      [mkApp (bvar (Θ.length + p)) (varsFrom 0 Θ.length)] =
      some [recApp V hV hVV d (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (vs.getD p ∅) θs] := by
    obtain ⟨Ty, hyinf, hpf⟩ := IndDecl.kyApp_proof_iff R.closedR R.ktR R.joinU R.dtyR (R.argsR hk)
      hp hap hidxlen hΔ hctxR lvR
    have hyv : (𝕄).interp ER ER.rules d.recLevels true cvR lvR
        (liftTele (p + 1) 0 (liftTele (d.ctors.length + 1)
        ((d.ctors[k]).args.length - 1 - p) Θ) ++ (liftTele (d.ctors.length + 1) 0
          (d.argTypes (d.ctors[k]).args) ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++
            d.params))
        (mkApp (bvar (Θ.length + p)) (varsFrom 0 Θ.length))
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
          (SModel.pushAll (M := 𝕄) ρ₀ ps) (msv ++ [C])) vs) θs) =
        some (recApp V hV hVV d (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (vs.getD p ∅) θs) := by
      by_cases hlev : d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0
      · rw [recApp, ite_eq_left hlev]
        exact SModel.interp_proof_eq R.closedR R.ktR hSR hLR R.joinU _ (hpf.mpr hlev)
      · obtain ⟨g, hg⟩ := hval hlev
        have hjy : Θ.length + p < (liftTele (p + 1) 0 (liftTele (d.ctors.length + 1)
            ((d.ctors[k]).args.length - 1 - p) Θ) ++ (liftTele (d.ctors.length + 1) 0
              (d.argTypes (d.ctors[k]).args) ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++
                d.params)).length := by
          simp [hΘ''len]; omega
        have hvars := SModel.interpList_varsFrom_of_envOfC R.closedR R.ktR R.joinU lvR hΘ''Γ hρθ
          (k := 0) (n := Θ.length) (by simp [hΘ''len])
        simp only [Nat.add_zero] at hvars
        have hrev : (List.range Θ.length).reverse.map (fun i ↦ SModel.pushAll (M := 𝕄)
            (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
              (SModel.pushAll (M := 𝕄) ρ₀ ps) (msv ++ [C])) vs) θs i) = θs.reverse := by
          rw [← hθlen]
          exact SModel.map_range_reverse_pushAll (M := 𝕄) _ θs
        rw [hrev] at hvars
        rw [SModel.interp_bvarApp R.closedR R.ktR R.joinU lvR hΘ''Γ hρθ hjy hyinf (mt hpf.mp hlev)
          hvars, SModel.appList_eq_appVals, List.reverse_reverse]
        have hyv : SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
            (SModel.pushAll (M := 𝕄) ρ₀ ps) (msv ++ [C])) vs) θs (Θ.length + p) =
            vs.getD p ∅ := by
          rw [SModel.pushAll_ge _ (by omega), SModel.pushAll_lt _ (by omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          simp only [Option.getD_some]
          congr 1
          omega
        rw [hyv, hg, SModel.appVals_lamTele _ hθH, recApp, ite_eq_right hlev,
          SModel.appVals_lamTele _ hθH, Option.getD_some]
    simp only [SModel.interpList, hyv, Option.bind_some, Option.map_some]
  -- the recursor applied to them
  rw [SModel.interp_mkApp (fun i _ _ ↦ KIsProof.not_mkApp_take R.closedR R.ktR hSR hLR R.joinU
    hΘ''Γ hT hhead i)]
  simp only [SModel.interp, SModel.ifProof_neg hhead, hrecV, Option.bind_some,
    SModel.interpList_append, hv1, hv2, hv3, hv4, hv5, Option.map_some,
    SModel.appList_eq_appVals]
  rw [show (ps.reverse ++ [C] ++ msv.reverse ++ is ++
      [recApp V hV hVV d (ModelStructure.levelsVal lvR (Level.params d.nlevels)) (vs.getD p ∅)
        θs]).reverse = (recApp V hV hVV d (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (vs.getD p ∅) θs :: is.reverse) ++ ((msv ++ [C]) ++ ps) by simp]
  exact happ

/-- The minor premise of the `k`-th constructor is a proposition exactly where the motive is into
propositions. -/
theorem RecSetting.minorType_prop_iff (R : RecSetting V hV hVV H ER d cv cvR lvR) {k : Nat}
    (hk : k < d.ctors.length) :
    KIsProp ER ER.rules d.recLevels true lvR
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params) (d.minorType d.ctors[k] k) ↔
      d.elimLevel.eval lvR = 0 := by
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have hΔR := R.minorCtx_wf hk
  have hΔ : (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]).length = k + 1 := by
    simp [IndDecl.minorsFrom_length, List.length_take, Nat.min_eq_left hk.le]
  have hmot : (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType])[k]'(by rw [hΔ]; omega) =
      d.motiveType := by
    rw [List.getElem_append_right (by simp [IndDecl.minorsFrom_length, Nat.min_eq_left hk.le])]
    simp
  have hminK := R.minorType_k hk
  rw [IndDecl.minorType_eq, ← pis_append] at hminK ⊢
  rw [KIsProp.pis_iff R.closedR R.ktR hSR hLR hΔR hminK]
  obtain ⟨hctxB, Db, mb, hbinf, -, -⟩ := KType.pis_inv hΔR hminK
  have hctx : KWfCtx ER ER.rules d.recLevels true (IndDecl.ihTele d.ctors[k] k ++
      (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) ++ d.params)) := by
    simpa only [List.append_assoc] using hctxB
  have hbinf' : Inf ER ER.rules d.recLevels true (IndDecl.ihTele d.ctors[k] k ++
      (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) ++ d.params))
      (d.minorBody d.ctors[k] k) Db := by
    simpa only [List.append_assoc] using hbinf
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
  rw [show IndDecl.ihTele d.ctors[k] k ++ liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
      (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params) =
      IndDecl.ihTele d.ctors[k] k ++ (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType]) ++ d.params) by
    simp only [List.append_assoc]]
  exact KIsProp.motiveApp_iff R.closedR R.ktR hctx hmotpos hmot' hbinf'
    (by simp [(R.ctors k hk).indices_length]) lvR

/-- An environment of the pattern context of the `k`-th constructor: the values of the fields,
the minor premises, the motive, and the parameters. -/
theorem RecSetting.pat_envOfC (R : RecSetting V hV hVV H ER d cv cvR lvR) {k : Nat}
    (hk : k < d.ctors.length) {msv ps vs : List ZFSet.{u}} {C : ZFSet.{u}}
    (hmsvlen : msv.length = d.ctors.length)
    (hB : (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.baseTele
      ((msv ++ [C]) ++ ps))
    (hpsH : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps)
    (hvs : ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs) :
    SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR (d.patTele d.ctors[k])
      (SModel.pushAll (M := 𝕄) ρ₀ (vs ++ ((msv ++ [C]) ++ ps))) := by
  have hcmem : d.ctors[k] ∈ d.ctors := List.getElem_mem hk
  have hlvn := levelsVal_params_idem lvR d.nlevels
  have hctorK : KType ER ER.rules d.nlevels true [] (d.ctorType d.ctors[k]) :=
    (R.ctorK k hk).mono' R.typeLe R.rulesLe R.kgLe
  have hpat : KWfCtx ER ER.rules d.recLevels true (d.patTele d.ctors[k]) :=
    d.patTele_wf R.closedR R.recK hctorK
  have hΔ : (d.minorsFrom d.ctors 0 ++ [d.motiveType]).length = d.ctors.length + 1 := by
    simp [IndDecl.minorsFrom_length]
  have hΔR : KWfCtx ER ER.rules d.recLevels true
      (d.minorsFrom d.ctors 0 ++ [d.motiveType] ++ d.params) := R.baseTele_ctx
  have hTVH := teleVals_of_argVals R.wfH R.ktH R.kbH R.kiH R.EM R.cv_ne R.cv_D R.dty hlvn R.defI
    R.fibSet R.paramsH hpsH _ _ (R.ctors k hk).args (R.pos _ hcmem).1 (R.nondep _ hcmem)
    (R.ctors k hk).recur hvs
  have hus : (msv ++ [C]).length = d.ctors.length + 1 := by simp [hmsvlen]
  have hcorrF := fields_corr V hV hVV R.closedH R.ktH R.closedR R.ktR R.typeLe R.rulesLe R.kgLe
    R.joinU R.joinN R.cv_R (R.ctors k hk).args (R.argsR hk) hΔ hΔR (ps := ps) hus (lvR := lvR)
  have hTVF := (hcorrF.teleVals vs).2 hTVH
  have hρB : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR d.baseTele
      (SModel.pushAll (M := 𝕄) ρ₀ ((msv ++ [C]) ++ ps)) := by
    have := SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR
      (SModel.envOfC_nil (M := 𝕄) (E := ER) (U := d.recLevels) (k1 := true) cvR lvR ρ₀)
      (Δ := d.baseTele) (by rw [List.append_nil]; exact R.baseTele_ctx) hB
    rw [List.append_nil] at this
    exact this
  rw [SModel.pushAll_append (M := 𝕄) ρ₀ ((msv ++ [C]) ++ ps) vs,
    SModel.pushAll_append (M := 𝕄) ρ₀ ps (msv ++ [C])]
  rw [SModel.pushAll_append (M := 𝕄)] at hρB
  exact SModel.envOfC_pushAll R.closedR R.ktR R.joinU lvR hρB hpat hTVF

/-- The terms of the induction hypotheses in the template of Rule `ι`, in application order,
denote the codes of the induction hypotheses for the function the graph defines. -/
theorem RecSetting.ihTerms_val (R : RecSetting V hV hVV H ER d cv cvR lvR)
    (hel : d.elimLevel.eval lvR ≠ 0)
    (hrecV : cvR d.recName (ModelStructure.levelsVal lvR (Level.params d.recLevels)) =
      recVal V hV hVV H ER d cv cvR lvR)
    {k : Nat} (hk : k < d.ctors.length) {msv ps vs : List ZFSet.{u}} {C : ZFSet.{u}}
    (hmsvlen : msv.length = d.ctors.length)
    (hB : (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.baseTele
      ((msv ++ [C]) ++ ps))
    (hpsH : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps)
    (hvs : ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs) :
    ∀ (as : List CtorArg) (nl : Nat), as = (d.ctors[k]).args.reverse.drop nl →
      (𝕄).interpList ER ER.rules d.recLevels true cvR lvR (d.patTele d.ctors[k])
        (SModel.pushAll (M := 𝕄) ρ₀ (vs ++ ((msv ++ [C]) ++ ps)))
        (d.ihTermsFrom (d.ctors[k]).args.length as nl) =
        some (ihListRev (ihCodeAt V hV hVV H d cv
          (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (recFun V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps msv)
          (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs) as).reverse
  | [], _, _ => rfl
  | .plain _ :: rest, nl, has => by
    have has' : rest = (d.ctors[k]).args.reverse.drop (nl + 1) := by
      rw [← List.drop_drop, ← has]
      rfl
    exact R.ihTerms_val hel hrecV hk hmsvlen hB hpsH hvs rest (nl + 1) has'
  | .recur Θ idx :: rest, nl, has => by
    have has' : rest = (d.ctors[k]).args.reverse.drop (nl + 1) := by
      rw [← List.drop_drop, ← has]
      rfl
    have hlenA := congrArg List.length has
    simp only [List.length_cons, List.length_drop, List.length_reverse] at hlenA
    have hai : (d.ctors[k]).args[(d.ctors[k]).args.length - 1 - nl]'(by omega) = .recur Θ idx := by
      have h := List.getElem_drop (xs := (d.ctors[k]).args.reverse) (i := nl) (j := 0)
        (h := by rw [← has]; simp)
      simp only [← has, List.getElem_cons_zero, Nat.add_zero, List.getElem_reverse] at h
      exact h.symm
    have hpos : (d.ctors[k]).args.length - 1 - nl = rest.length := by omega
    have hai' : (d.ctors[k]).args[rest.length]'(by omega) = .recur Θ idx := by
      simp only [← hpos]
      exact hai
    have ht := R.ihTerm_val hel hrecV hk hmsvlen hB hpsH hvs (p := rest.length) (by omega) hai'
    rw [show (d.ctors[k]).args.length - 1 - rest.length = nl by omega] at ht
    rw [IndDecl.ihTermsFrom_recur, ihListRev, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    simp only [SModel.interpList, ht, Option.bind_some,
      R.ihTerms_val hel hrecV hk hmsvlen hB hpsH hvs rest (nl + 1) has', Option.map_some]

/-- The template of Rule `ι` for the `k`-th constructor, read in `ER` at the values of the fields,
the minor premises, the motive, and the parameters, where the motive is not into propositions,
denotes the minor premise applied to the codes of the induction hypotheses for the function the
graph defines and to the fields. -/
theorem RecSetting.template_val (R : RecSetting V hV hVV H ER d cv cvR lvR)
    (hel : d.elimLevel.eval lvR ≠ 0)
    (hrecV : cvR d.recName (ModelStructure.levelsVal lvR (Level.params d.recLevels)) =
      recVal V hV hVV H ER d cv cvR lvR)
    {k : Nat} (hk : k < d.ctors.length) {msv ps vs : List ZFSet.{u}} {C : ZFSet.{u}}
    (hmsvlen : msv.length = d.ctors.length)
    (hB : (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.baseTele
      ((msv ++ [C]) ++ ps))
    (hpsH : (𝕄).TeleVals H H.rules d.nlevels true R.EM.cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀ d.params ps)
    (hvs : ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs) :
    (𝕄).interp ER ER.rules d.recLevels true cvR lvR (d.patTele d.ctors[k])
      (d.template d.ctors[k] k) (SModel.pushAll (M := 𝕄) ρ₀ (vs ++ ((msv ++ [C]) ++ ps))) =
      (𝕄).appVals (msv.getD (d.ctors.length - 1 - k) ∅)
        (ihCodes V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (recFun V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps msv)
          (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs ++ vs) := by
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have hvslen := ArgVals.length hvs
  have hpslen : ps.length = d.params.length := hpsH.length
  have hctorK : KType ER ER.rules d.nlevels true [] (d.ctorType d.ctors[k]) :=
    (R.ctorK k hk).mono' R.typeLe R.rulesLe R.kgLe
  have hpat : KWfCtx ER ER.rules d.recLevels true (d.patTele d.ctors[k]) :=
    d.patTele_wf R.closedR R.recK hctorK
  have hρ := R.pat_envOfC hk hmsvlen hB hpsH hvs
  -- the template's typing
  have hidx : ∀ (i : Nat) (hi : i < (d.ctors[k]).args.length) {Θ idx : List Term},
      (d.ctors[k]).args[i] = .recur Θ idx → idx.length = d.indices.length := fun i hi _ _ hai ↦
    (IndDecl.KArgsRecurTyped.get d (R.ctors k hk).recur i hi hai).2
  obtain ⟨T, hT, -, -⟩ := d.template_inf R.closedR hSR hLR R.closed R.rtyR R.dtyR R.recLW R.famLW
    R.recK hk (R.argsR hk) hpat hidx
  -- the minor premise is not a proof
  have hj : (d.ctors[k]).args.length + (d.ctors.length - 1 - k) <
      (d.patTele d.ctors[k]).length := by
    simp [IndDecl.patternLength]; omega
  have hvar : Inf ER ER.rules d.recLevels true (d.patTele d.ctors[k])
      (bvar ((d.ctors[k]).args.length + (d.ctors.length - 1 - k)))
      (((d.patTele d.ctors[k])[(d.ctors[k]).args.length + (d.ctors.length - 1 - k)]'hj).liftN
        ((d.ctors[k]).args.length + (d.ctors.length - 1 - k) + 1)) :=
    .var (Ctx.Lookup.of_getElem _ _ hj)
  have hsplit : d.patTele d.ctors[k] =
      (d.patTele d.ctors[k]).take ((d.ctors[k]).args.length + (d.ctors.length - 1 - k) + 1) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params) := by
    have heq : d.patTele d.ctors[k] = (liftTele (d.ctors.length + 1) 0
        (d.argTypes (d.ctors[k]).args) ++ (d.minorsFrom (d.ctors.drop (k + 1)) (k + 1) ++
          [d.minorType d.ctors[k] k])) ++
        (d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params) := by
      rw [IndDecl.patTele, IndDecl.baseTele, IndDecl.minorsFrom_split d hk]
      simp only [List.append_assoc]
    have hlen : (liftTele (d.ctors.length + 1) 0 (d.argTypes (d.ctors[k]).args) ++
        (d.minorsFrom (d.ctors.drop (k + 1)) (k + 1) ++ [d.minorType d.ctors[k] k])).length =
        (d.ctors[k]).args.length + (d.ctors.length - 1 - k) + 1 := by
      simp [IndDecl.minorsFrom_length]
      omega
    conv_lhs => rw [heq]
    rw [heq, ← hlen, List.take_left]
  have hnpH : ¬ KIsProof ER ER.rules d.recLevels true lvR (d.patTele d.ctors[k])
      (bvar ((d.ctors[k]).args.length + (d.ctors.length - 1 - k))) := by
    rw [KIsProof.iff_isProp R.closedR R.ktR hSR hLR R.joinU hpat
      (Inf.chk_self hvar (Inf.valid R.closedR R.ktR hSR hLR hpat hvar)),
      getElem_congr_coll (show d.patTele d.ctors[k] = d.patTele d.ctors[k] from rfl),
      d.patTele_getElem_minor hk]
    obtain ⟨Dm, mm, hminf, hmD, -⟩ := R.minorType_k hk
    have hlenT : ((d.patTele d.ctors[k]).take ((d.ctors[k]).args.length +
        (d.ctors.length - 1 - k) + 1)).length =
        (d.ctors[k]).args.length + (d.ctors.length - 1 - k) + 1 := by
      rw [List.length_take_of_le (by omega)]
    have hw := SModel.KIsProp.weakenMid' R.closedR R.ktR hSR hLR (lv := lvR) (Θ := [])
      (Γ := d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params)
      ((d.patTele d.ctors[k]).take ((d.ctors[k]).args.length + (d.ctors.length - 1 - k) + 1))
      (by rw [List.nil_append]; exact R.minorCtx_wf hk) (by rw [← hsplit]; exact hpat)
      (by rw [List.nil_append]; exact hminf) hmD
    simp only [List.nil_append, liftTele_nil, List.length_nil, hlenT] at hw
    rw [← hsplit] at hw
    rw [← hw, R.minorType_prop_iff hk]
    exact hel
  have hnp : ¬ KIsProof ER ER.rules d.recLevels true lvR (d.patTele d.ctors[k])
      (d.template d.ctors[k] k) := fun h ↦ hnpH ((KIsProof.mkApp_iff R.closedR R.ktR hSR hLR
        R.joinU hpat (by unfold IndDecl.template at hT; exact hT)).mp
        (by unfold IndDecl.template at h; exact h))
  -- the values of the arguments
  have hvf := SModel.interpList_varsFrom_of_envOfC R.closedR R.ktR R.joinU lvR hpat hρ
    (k := 0) (n := (d.ctors[k]).args.length) (by simp [IndDecl.patternLength])
  have hpf : ((List.range (d.ctors[k]).args.length).reverse.map fun i ↦
      SModel.pushAll (M := 𝕄) ρ₀ (vs ++ ((msv ++ [C]) ++ ps)) (i + 0)) = vs.reverse := by
    simp only [Nat.add_zero]
    rw [SModel.pushAll_append (M := 𝕄), ← hvslen, SModel.map_range_reverse_pushAll (M := 𝕄)]
  rw [hpf] at hvf
  have hih := R.ihTerms_val hel hrecV hk hmsvlen hB hpsH hvs (d.ctors[k]).args.reverse 0 rfl
  rw [← ihCodes_eq_ihListRev _ _ _ _ hvslen] at hih
  have hvals : (𝕄).interpList ER ER.rules d.recLevels true cvR lvR (d.patTele d.ctors[k])
      (SModel.pushAll (M := 𝕄) ρ₀ (vs ++ ((msv ++ [C]) ++ ps)))
      (varsFrom 0 (d.ctors[k]).args.length ++
        d.ihTermsFrom (d.ctors[k]).args.length (d.ctors[k]).args.reverse 0) =
      some (vs.reverse ++ (ihCodes V hV hVV H d cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (recFun V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps msv)
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs).reverse) := by
    rw [SModel.interpList_append, hvf, Option.bind_some, hih, Option.map_some]
  -- the minor premise's value
  have hmv : SModel.pushAll (M := 𝕄) ρ₀ (vs ++ ((msv ++ [C]) ++ ps))
      ((d.ctors[k]).args.length + (d.ctors.length - 1 - k)) =
      msv.getD (d.ctors.length - 1 - k) ∅ := by
    rw [SModel.pushAll_lt _ (by simp [hvslen, hmsvlen]; omega),
      List.getElem_append_right (by omega), List.getElem_append_left (by simp [hmsvlen]; omega),
      List.getElem_append_left (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1
    omega
  unfold IndDecl.template
  rw [SModel.interp_bvarApp R.closedR R.ktR R.joinU lvR hpat hρ hj
    (by unfold IndDecl.template at hT; exact hT) (by unfold IndDecl.template at hnp; exact hnp)
    hvals, hmv, SModel.appList_eq_appVals, List.reverse_append, List.reverse_reverse,
    List.reverse_reverse]

/-- The `ι`-equation of the graph: at values of the parameters, the minor premises, and the motive,
where the motive is not into propositions, the function the graph defines at an application of
the `k`-th constructor to argument values is the `k`-th minor premise applied to the codes of the
induction hypotheses and to the argument values. -/
theorem RecSetting.graph_eq (R : RecSetting V hV hVV H ER d cv cvR lvR)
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
    (hmin : MinorVals V hV hVV ER d cvR lvR msv C ps)
    {k : Nat} (hk : k < d.ctors.length) {vs is : List ZFSet.{u}}
    (hvs : ArgVals V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (indFam V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (SModel.pushAll (M := 𝕄) ρ₀ ps)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs)
    (his : (𝕄).interpList H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes (d.ctors[k]).args ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) (d.ctors[k]).indices =
        some is) :
    (𝕄).appVals (msv.getD (d.ctors.length - 1 - k) ∅)
        (ihCodes V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (recFun V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps msv)
          (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs ++ vs) =
      some (recFun V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps msv
        is (if d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 then ∅
          else ctorCode k vs)) := by
  have hlvn := levelsVal_params_idem lvR d.nlevels
  obtain ⟨hfun, hgraph⟩ := R.recFun_graph hdet hel hmsvlen hpsH hmin
  have hx : (if d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 then ∅
      else ctorCode k vs) ∈ indFam V hV hVV H d cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels)) (SModel.pushAll (M := 𝕄) ρ₀ ps)
        is := by
    rw [← indFam_fix]
    exact ⟨k, hk, vs, hvs, his, rfl⟩
  have hg := (hgraph is _ hx).1
  rw [← recGraph_fix] at hg
  obtain ⟨k', hk', vs', r', hvs', his', hx', hih', hy'⟩ := hg
  have hkv : k' = k ∧ vs' = vs := by
    by_cases hlev : d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0
    · exact hdet ps hpsH hlev k' k hk' hk vs' vs is hvs' hvs his' his
    · rw [ite_eq_right hlev, ite_eq_right hlev] at hx'
      obtain ⟨h₁, h₂⟩ := ctorCode_inj.1 hx'
      exact ⟨h₁.symm, h₂.symm⟩
  obtain ⟨rfl, rfl⟩ := hkv
  have hTD : RecTeleDefined V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k']).args vs' :=
    recTeleDefined_of_pos fun p hp Θ idx hap ↦ R.teleDefined_at hk' hpsH
      (teleVals_of_argVals R.wfH R.ktH R.kbH R.kiH R.EM R.cv_ne R.cv_D R.dty hlvn R.defI R.fibSet
        R.paramsH hpsH _ _ (R.ctors k' hk').args (R.pos _ (List.getElem_mem hk')).1
        (R.nondep _ (List.getElem_mem hk')) (R.ctors k' hk').recur hvs') hp hap
  have hihR := RecIHs.of_argVals
    (Q := fun is x y ↦ (is, x, y) ∈ recGraph V hV hVV H d cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps msv)
    (r := recFun V hV hVV H d cv (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ps msv)
    (fun is x hx ↦ (hgraph is x hx).1) hvs'
  rw [ihCodes_congr hfun hTD hihR hih']
  exact hy'

end Recursor

end SSet

end Eigenius
