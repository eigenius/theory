module

public import EigeniusTheory.TypeTheory.SIndInterp
public import EigeniusTheory.TypeTheory.KIota

/-!
# The recursor of an inductive declaration in the set-theoretic model

Chapter 2, Section 2.6 (`def:mltt-recursor`) and Section 2.9.3 (the inductive families of the
stratified model).

At values of the parameters and of the minor premises, the graph of the recursor is the least
relation between values of the indices, elements of the fibers, and results that is closed under
the `ι`-equations (`recGraph`): an application of the `k`-th constructor to argument values is
related to the `k`-th minor premise applied to the argument values and to the codes of the
induction hypotheses, each the curried code on the telescope of a recursive argument of a
function into results related to its values (`ihCodes`, `RecIHs`). The graph is functional on
the fixed point, by induction on the graph: a data family's constructor applications are codes of
their constructor and arguments, and a subsingleton's arguments are determined by its indices
(`recGraph_functional`). It is total on the fixed point, with results in the motive's fibers,
when each minor premise maps argument values and induction hypotheses in the motive's fibers
into the motive's fiber at the constructor's application, by induction on the fixed point
(`recFun_spec`, for the function the graph defines, `recFun`).

A term typed in the environment `H` of the family has the same value in an extension `ER` read
with the recursor's level parameters (`interp_transfer`, `teleCorr_transfer`). The telescope of
induction hypotheses of a minor premise, which the kernel builds outermost first, takes its
values by position (`ihListRev`, `ihCodeAt`, `teleVals_ihTypesFrom`). The type of a hypothesis,
read in the minor premise, corresponds to the recursive argument's telescope in `H`
(`ihTele_corr`, `ihTerm_transfer`) and holds the hypothesis's value (`ihType_mem`); the fields
correspond to the constructor's telescope (`fields_corr`); and the body of the minor premise
denotes the motive's value at the constructor's application (`minorBody_val`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-- The entries of a well-formed context have their levels among the parameters in scope. -/
theorem KWfCtx.levelWF {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool} (hE : E.ClosedTypes)
    (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} (h : KWfCtx E S U k1 Γ) :
    ∀ A ∈ Γ, A.LevelWF U :=
  Derivable.levelWF (KWfCtx.sound hE hS hL h)

theorem Ctx.instL_params_of {U : Nat} : ∀ {Γ : Ctx}, (∀ A ∈ Γ, A.LevelWF U) →
    Γ.instL (Level.params U) = Γ
  | [], _ => rfl
  | A :: Γ, h => by
    rw [Ctx.instL_cons, Term.instL_params (h A List.mem_cons_self),
      Ctx.instL_params_of fun B hB ↦ h B (List.mem_cons_of_mem _ hB)]

/-- Inversion of an application spine whose head infers a type joinable with `Π Θ. R`: the
arguments check against the entries of `Θ` instantiated by the earlier arguments, and the spine
infers the rest of the telescope instantiated by the arguments, up to definitional equality
(`Inf.const_spine_inv` for any head). -/
theorem Inf.spine_inv {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool} (hS : S.Stable)
    (hL : S.LevelCompat) {Γ : Ctx} {f F : Term} (hf : Inf E S U k1 Γ f F) {Θ : List Term}
    {R : Term} (hF : S.DefEq F (pis Θ R)) :
    ∀ {args : List Term} {T : Term}, Inf E S U k1 Γ (mkApp f args) T →
    args.length ≤ Θ.length → KArgsDefEq E S U k1 Γ Θ args ∧
    S.DefEq T ((pis (Θ.take (Θ.length - args.length)) R).instRev args) := by
  intro args
  induction args using List.reverseRecOn with
  | nil =>
    intro T h hlen
    refine ⟨⟨hlen, fun i hi ↦ absurd hi (by simp)⟩, ?_⟩
    simp only [List.length_nil, Nat.sub_zero, List.take_length, instRev_nil]
    exact (Inf.unique hS hL h hf).trans hS hL hF
  | append_singleton args a ih =>
    intro T h hlen
    rw [mkApp_concat] at h
    obtain ⟨C, A', B', ℓ, hf', hCpi, hpi, ha, rfl⟩ := Inf.app_inv h
    have hlt : args.length < Θ.length := by
      rw [List.length_append, List.length_singleton] at hlen; omega
    obtain ⟨hargs, hC⟩ := ih hf' (Nat.le_of_lt hlt)
    have htake : Θ.take (Θ.length - args.length) =
        Θ.take (Θ.length - args.length - 1) ++ [Θ[Θ.length - args.length - 1]'(by omega)] := by
      have := List.take_succ_eq_append_getElem (l := Θ) (i := Θ.length - args.length - 1)
        (by omega)
      rwa [show Θ.length - args.length - 1 + 1 = Θ.length - args.length by omega] at this
    rw [htake, pis_append_singleton, instRev_pi] at hC
    obtain ⟨hA'E, hB'rest⟩ := RuleSet.DefEq.pi_inj (hCpi.symm.trans hS hL hC)
    have e : Θ.length - args.length - 1 = Θ.length - 1 - args.length := by omega
    rw [getElem_congr_idx e] at hA'E
    refine ⟨⟨hlen, fun i hi ↦ ?_⟩, ?_⟩
    · rcases Nat.lt_or_ge i args.length with hi' | hi'
      · obtain ⟨B, hB, hBe⟩ := hargs.typed i hi'
        refine ⟨B, ?_, ?_⟩
        · rw [List.getElem_append_left hi']; exact hB
        · rw [List.take_append_of_le_length (Nat.le_of_lt hi')]; exact hBe
      · have hi'' : i = args.length := by
          rw [List.length_append, List.length_singleton] at hi; omega
        subst hi''
        refine ⟨A', ?_, ?_⟩
        · simpa using ha
        · simpa only [List.take_left] using hA'E
    · rw [List.length_append, List.length_singleton]
      have e' : Θ.take (Θ.length - (args.length + 1)) =
          Θ.take (Θ.length - args.length - 1) := by
        congr 1
      rw [e', instRev_eq_instRevAt, instRevAt_append_singleton]
      exact RuleSet.DefEq.inst hB'rest (RuleSet.DefEq.of_red (.annE a A')) 0

/-- An application of the motive, at an entry of the context, to as many arguments as the
indices and the major premise is a proposition exactly when the elimination level vanishes. -/
theorem KIsProp.motiveApp_iff {E : Env} {U : Nat} (hE : E.ClosedTypes)
    (hK : E.KTyped E.rules true) {d : IndDecl} {Γ : Ctx} (hΓ : KWfCtx E E.rules U true Γ)
    {j : Nat} (hj : j < Γ.length) (hmot : Γ[j] = d.motiveType) {args : List Term} {T : Term}
    (h : Inf E E.rules U true Γ (mkApp (bvar j) args) T)
    (hlen : args.length = d.indices.length + 1) (lv : Nat → Nat) :
    KIsProp E E.rules U true lv Γ (mkApp (bvar j) args) ↔ d.elimLevel.eval lv = 0 := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hf : Inf E E.rules U true Γ (bvar j) (Γ[j].liftN (j + 1)) :=
    .var (Ctx.Lookup.of_getElem Γ j hj)
  have hF : Γ[j].liftN (j + 1) =
      pis ((mkApp d.self (varsFrom d.indices.length d.params.length ++
        varsFrom 0 d.indices.length)).liftN (j + 1) d.indices.length ::
          liftTele (j + 1) 0 d.indices) (sort d.elimLevel) := by
    rw [hmot, IndDecl.motiveType, liftN_pis, pis_cons, Nat.zero_add]
    rfl
  obtain ⟨-, hT⟩ := Inf.spine_inv hS hL hf (by rw [hF]; exact RuleSet.DefEq.refl _) h
    (by simp [hlen])
  have hlen' : (((mkApp d.self (varsFrom d.indices.length d.params.length ++
        varsFrom 0 d.indices.length)).liftN (j + 1) d.indices.length ::
          liftTele (j + 1) 0 d.indices)).length - args.length = 0 := by
    simp [hlen]
  rw [hlen', List.take_zero, pis_nil, instRev_sort] at hT
  exact KIsProp.iff_inf hE hK hS hL hΓ h hT

/-- In the telescope of the induction hypothesis of a recursive argument `y` at the position
`i`, in the minor premise of a constructor, the argument applied to the variables of its
telescope is typed, and is a proof exactly when the family is a proposition (from the typing of
`kih_sort`: its type and the lifted application of the family have one erasure). -/
theorem IndDecl.kyApp_proof_iff {E : Env} {U : Nat} (hE : E.ClosedTypes)
    (hK : E.KTyped E.rules true) (hJ : SortJoin E E.rules U true) {d : IndDecl}
    (hDty : E.type? d.name = some (d.nlevels, d.familyType)) {args : List CtorArg}
    (hargs : KWfCtx E E.rules U true (d.argTypes args ++ d.params))
    {i : Nat} (hi : i < args.length) {Θ idx : List Term} (hai : args[i] = .recur Θ idx)
    (hidx : idx.length = d.indices.length)
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1)
    (hΓ : KWfCtx E E.rules U true (liftTele (k₀ + 1) 0 (d.argTypes args) ++ Δ₁ ++ d.params))
    (lv : Nat → Nat) :
    ∃ Ty, Inf E E.rules U true
      (liftTele (i + 1) 0 (liftTele (k₀ + 1) (args.length - 1 - i) Θ) ++
        (liftTele (k₀ + 1) 0 (d.argTypes args) ++ Δ₁ ++ d.params))
      (mkApp (bvar (Θ.length + i)) (varsFrom 0 Θ.length)) Ty ∧
    (KIsProof E E.rules U true lv
      (liftTele (i + 1) 0 (liftTele (k₀ + 1) (args.length - 1 - i) Θ) ++
        (liftTele (k₀ + 1) 0 (d.argTypes args) ++ Δ₁ ++ d.params))
      (mkApp (bvar (Θ.length + i)) (varsFrom 0 Θ.length)) ↔
      d.level.eval (ModelStructure.levelsVal lv (Level.params d.nlevels)) = 0) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  set nC := k₀ + 1 with hnC
  set Pre := d.argTypes (args.drop (i + 1)) with hPre
  set X := mkApp d.self (varsFrom (Θ.length + (args.length - 1 - i)) d.params.length ++ idx)
    with hX
  have hent : (d.argTypes args)[i]'(by rw [IndDecl.argTypes_length]; exact hi) = pis Θ X := by
    rw [IndDecl.argTypes_getElem _ _ _ hi, hai]; rfl
  have hPreLen : Pre.length = args.length - 1 - i := by simp [hPre]; omega
  have hsplit : d.argTypes args = (d.argTypes args).take i ++ pis Θ X :: Pre := by
    rw [hPre, ← IndDecl.argTypes_drop, ← hent, ← List.drop_eq_getElem_cons,
      List.take_append_drop]
  have hsplit' : d.argTypes args = (d.argTypes args).take (i + 1) ++ Pre := by
    rw [hPre, ← IndDecl.argTypes_drop, List.take_append_drop]
  have hpiX : KType E E.rules U true (Pre ++ d.params) (pis Θ X) := by
    rw [hsplit, List.append_assoc, List.cons_append] at hargs
    exact KWfCtx.entry' hargs
  have hPreP : KWfCtx E E.rules U true (Pre ++ d.params) := by
    have := hargs.drop (i + 1)
    rwa [List.drop_append_of_le_length (by simp; omega), IndDecl.argTypes_drop] at this
  obtain ⟨hΘ, hXty⟩ := KType.pis_inv hPreP hpiX
  rw [← List.append_assoc] at hΘ hXty
  have hΔP : KWfCtx E E.rules U true (Δ₁ ++ d.params) := by
    have := hΓ.drop args.length
    rwa [List.append_assoc _ Δ₁, List.drop_left' (by simp)] at this
  have h₃ := hXty.weakenMid hE Δ₁
  have hΘ₃ := KWfCtx.weakenMid hE hΔP hΘ
  rw [hΔ, liftTele_append, Nat.zero_add, hPreLen, List.length_append, hPreLen] at h₃
  rw [hΔ, liftTele_append, Nat.zero_add, hPreLen] at hΘ₃
  simp only [List.append_assoc] at h₃ hΘ₃
  have hA_split : liftTele nC 0 (d.argTypes args) =
      liftTele nC (args.length - 1 - i) ((d.argTypes args).take (i + 1)) ++ liftTele nC 0 Pre := by
    conv_lhs => rw [hsplit']
    rw [liftTele_append, Nat.zero_add, hPreLen]
  have hΓ' : KWfCtx E E.rules U true (liftTele nC (args.length - 1 - i)
      ((d.argTypes args).take (i + 1)) ++ (liftTele nC 0 Pre ++ (Δ₁ ++ d.params))) := by
    rw [hA_split] at hΓ
    simpa only [List.append_assoc] using hΓ
  have hlen₂ : (liftTele nC (args.length - 1 - i) ((d.argTypes args).take (i + 1))).length =
      i + 1 := by
    rw [liftTele_length,
      List.length_take_of_le (show i + 1 ≤ (d.argTypes args).length by simp; omega)]
  have h₄ := h₃.weakenMid hE (liftTele nC (args.length - 1 - i) ((d.argTypes args).take (i + 1)))
  have hWf'' := KWfCtx.weakenMid hE hΓ' hΘ₃
  rw [hlen₂, liftTele_length] at h₄
  rw [hlen₂] at hWf''
  have hctx : liftTele (i + 1) 0 (liftTele nC (args.length - 1 - i) Θ) ++
      liftTele nC (args.length - 1 - i) ((d.argTypes args).take (i + 1)) ++
      (liftTele nC 0 Pre ++ (Δ₁ ++ d.params)) =
      liftTele (i + 1) 0 (liftTele nC (args.length - 1 - i) Θ) ++
      (liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params) := by
    simp only [hA_split, List.append_assoc]
  rw [hctx] at h₄ hWf''
  set idx'' := idx.map (fun s ↦ (s.liftN nC (Θ.length + (args.length - 1 - i))).liftN
    (i + 1) Θ.length) with hidx''
  have hXlift : (X.liftN nC (Θ.length + (args.length - 1 - i))).liftN (i + 1)
      Θ.length = mkApp d.self (varsFrom (Θ.length + (args.length - 1 - i) + nC +
        (i + 1)) d.params.length ++ idx'') := by
    rw [hX, liftN_mkApp, liftN_mkApp, List.map_append, List.map_append,
      map_liftN_varsFrom_of_le (Nat.le_refl _), map_liftN_varsFrom_of_le (by omega),
      List.map_map, hidx'']
    rfl
  rw [hXlift] at h₄
  have hposy : i < (liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params).length := by
    simp; omega
  have henty : (liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params)[i]'hposy =
      (pis Θ X).liftN nC (args.length - 1 - i) := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      liftTele_getElem _ _ _ _ (by simp; omega), hent]
    congr 2
    simp
  have hlooky := henty ▸ Ctx.Lookup.of_getElem _ i hposy
  have hvary : Inf E E.rules U true (liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params)
      (bvar i) (((pis Θ X).liftN nC (args.length - 1 - i)).liftN (i + 1)) := .var hlooky
  have hvaryK := hΓ.lookup hE hlooky
  rw [liftN_pis, liftN_pis, Nat.zero_add, liftTele_length, Nat.add_comm (args.length - 1 - i),
    hXlift] at hvary hvaryK
  obtain ⟨Ty, hyθ, hTyK, hye⟩ := Inf.app_vars hE
    (Θ := liftTele (i + 1) 0 (liftTele nC (args.length - 1 - i) Θ))
    (T := mkApp d.self (varsFrom (Θ.length + (args.length - 1 - i) + nC +
      (i + 1)) d.params.length ++ idx'')) hvary hvaryK rfl
  rw [liftTele_length, liftTele_length] at hyθ
  simp only [Term.liftN, liftVar_base'] at hyθ
  rw [show i + Θ.length = Θ.length + i by omega] at hyθ
  refine ⟨Ty, hyθ, ?_⟩
  rw [KIsProof.iff_isProp hE hK hS hL hJ hWf'' (Inf.chk_self hyθ hTyK),
    KIsProp.iff_of_defEq hE hK hS hL hJ hWf'' hTyK h₄ (RuleSet.DefEq.of_erase_eq hye)]
  obtain ⟨D₄, m₄, hD₄, -⟩ := h₄
  exact KIsProp.famApp_iff hE hK hS hL hDty hWf'' hD₄ (by simp [hidx'', hidx]; omega) lv

/-- In the minor premise of a constructor, under induction hypotheses `ihs`, the constructor
applied to the parameters and the arguments is typed, and is a proof exactly when the family is
a proposition (from the typing of `kminorType_sort`: its type and the lifted result of the
constructor's type have one erasure). -/
theorem IndDecl.kctorApp_facts {E : Env} {U : Nat} (hE : E.ClosedTypes)
    (hK : E.KTyped E.rules true) (hJ : SortJoin E E.rules U true) {d : IndDecl} {c : Ctor}
    (hDty : E.type? d.name = some (d.nlevels, d.familyType))
    (hc : E.type? c.name = some (d.nlevels, d.ctorType c))
    (hclw : (d.ctorType c).LevelWF d.nlevels) (hcK : KType E E.rules U true [] (d.ctorType c))
    (hidxlen : c.indices.length = d.indices.length)
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1) {ihs : Ctx}
    (hΓ : KWfCtx E E.rules U true
      (ihs ++ liftTele (k₀ + 1) 0 (d.argTypes c.args) ++ Δ₁ ++ d.params))
    (hls : ∀ l ∈ Level.params d.nlevels, l.WF U) (lv : Nat → Nat) :
    ∃ Tc, Inf E E.rules U true (ihs ++ liftTele (k₀ + 1) 0 (d.argTypes c.args) ++ Δ₁ ++ d.params)
      (mkApp (const c.name (Level.params d.nlevels))
        (varsFrom (c.args.length + (k₀ + 1) + ihs.length) d.params.length ++
          varsFrom ihs.length c.args.length)) Tc ∧
    (KIsProof E E.rules U true lv (ihs ++ liftTele (k₀ + 1) 0 (d.argTypes c.args) ++ Δ₁ ++ d.params)
      (mkApp (const c.name (Level.params d.nlevels))
        (varsFrom (c.args.length + (k₀ + 1) + ihs.length) d.params.length ++
          varsFrom ihs.length c.args.length)) ↔
      d.level.eval (ModelStructure.levelsVal lv (Level.params d.nlevels)) = 0) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  set nC := k₀ + 1 with hnC
  set A := d.argTypes c.args with hA
  set m := c.args.length with hm
  have hcT : Inf E E.rules U true [] (const c.name (Level.params d.nlevels))
      (pis (A ++ d.params) (mkApp d.self (varsFrom m d.params.length ++ c.indices))) := by
    have := Bidir.const (E := E) (S := E.rules) (U := U) (k1 := true) (Γ := []) hc
      (Level.params_length _) hls
    rwa [Term.instL_params hclw, IndDecl.ctorType, ← pis_append] at this
  have hcK' : KType E E.rules U true []
      (pis (A ++ d.params) (mkApp d.self (varsFrom m d.params.length ++ c.indices))) := by
    rwa [IndDecl.ctorType, ← pis_append] at hcK
  obtain ⟨Tc, hctor, -, hctore⟩ := Inf.app_vars_mid hE (Θ₂ := A) (Θ₁ := d.params) (Γ := [])
    Δ₁ hcT hcK' rfl
  simp only [List.append_nil, Term.liftN, hΔ] at hctor
  have hAlen : A.length = m := by simp [hA, hm]
  rw [hAlen] at hctor
  rw [hΔ, hAlen] at hctore
  have hctor' := Inf.weakenMany hE ihs hctor
  rw [liftN_mkApp, List.map_append, map_liftN_varsFrom_of_le (Nat.zero_le _),
    map_liftN_varsFrom_of_le (Nat.zero_le _)] at hctor'
  simp only [Term.liftN, Nat.zero_add] at hctor'
  have hctorInf : Inf E E.rules U true (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params)
      (mkApp (const c.name (Level.params d.nlevels))
        (varsFrom (m + nC + ihs.length) d.params.length ++ varsFrom ihs.length m))
      (Tc.liftN ihs.length) := by
    simpa only [List.append_assoc] using hctor'
  have hTe : (Tc.liftN ihs.length).erase = (mkApp d.self (varsFrom (m + nC + ihs.length)
      d.params.length ++ c.indices.map (fun t ↦ (t.liftN nC m).liftN ihs.length 0))).erase := by
    rw [erase_liftN, hctore, ← erase_liftN, liftN_mkApp, liftN_mkApp, List.map_append,
      List.map_append, map_liftN_varsFrom_of_le (Nat.le_refl _),
      map_liftN_varsFrom_of_le (Nat.zero_le _), List.map_map]
    simp only [Term.liftN, IndDecl.self, Function.comp_def]
  refine ⟨Tc.liftN ihs.length, hctorInf, ?_⟩
  -- the lifted result of the constructor's type is a type
  obtain ⟨hAP, hbodyK⟩ := KType.pis_inv .nil hcK'
  rw [List.append_nil] at hAP hbodyK
  have hbodyK₁ := hbodyK.weakenMid hE Δ₁
  rw [hΔ, hAlen] at hbodyK₁
  have hbodyK₂ := hbodyK₁.weakenMany hE ihs
  have hDapp : ((mkApp d.self (varsFrom m d.params.length ++ c.indices)).liftN nC m).liftN
      ihs.length = mkApp d.self (varsFrom (m + nC + ihs.length) d.params.length ++
        c.indices.map (fun t ↦ (t.liftN nC m).liftN ihs.length 0)) := by
    rw [liftN_mkApp, liftN_mkApp, List.map_append, List.map_append,
      map_liftN_varsFrom_of_le (Nat.le_refl _), map_liftN_varsFrom_of_le (Nat.zero_le _),
      List.map_map]
    simp only [Term.liftN, IndDecl.self, Function.comp_def]
  rw [hDapp] at hbodyK₂
  have hctx : KWfCtx E E.rules U true (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params) := hΓ
  have hbodyK₃ : KType E E.rules U true (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params)
      (mkApp d.self (varsFrom (m + nC + ihs.length) d.params.length ++
        c.indices.map (fun t ↦ (t.liftN nC m).liftN ihs.length 0))) := by
    simpa only [List.append_assoc] using hbodyK₂
  have hTcK := Inf.valid hE hK hS hL hctx hctorInf
  rw [KIsProof.iff_isProp hE hK hS hL hJ hctx (Inf.chk_self hctorInf hTcK),
    KIsProp.iff_of_defEq hE hK hS hL hJ hctx hTcK hbodyK₃ (RuleSet.DefEq.of_erase_eq hTe)]
  obtain ⟨D₄, m₄, hD₄, -⟩ := hbodyK₃
  exact KIsProp.famApp_iff hE hK hS hL hDty hctx hD₄ (by simp [hidxlen]; omega) lv

namespace SModel

variable {M : SModel.{u}}

section Transfer

variable {H ER : Env} {n U : Nat} (hEH : H.ClosedTypes) (hKH : H.KTyped H.rules true)
  (hER : ER.ClosedTypes) (hKR : ER.KTyped ER.rules true)
  (hT : ∀ c x, H.type? c = some x → ER.type? c = some x)
  (hR : ∀ {t u}, H.rules.R t u → ER.rules.R t u) (hG : H.KGLe ER ER.rules)
  (hJU : SortJoin ER ER.rules U true) (hJn : SortJoin ER ER.rules n true) (hnU : n ≤ U)
  {cvH cvR : Name → (Nat → Nat) → M.Val} (hcv : ∀ c x, H.type? c = some x → cvH c = cvR c)
  (lv : Nat → Nat)
include hEH hKH hER hKR hT hR hG hG hJU hJn hnU hcv

/-- A term typed in `H` with `n` level parameters has, in an extension `ER` read with `U ≥ n`
level parameters, the value it has in `H` at the valuation of the parameters. -/
theorem interp_transfer {Γ : Ctx} {t T : Term} (hΓ : KWfCtx H H.rules n true Γ)
    (h : Chk H H.rules n true Γ t T) (ρ : Nat → M.Val) :
    M.interp ER ER.rules U true cvR lv Γ t ρ =
      M.interp H H.rules n true cvH (ModelStructure.levelsVal lv (Level.params n)) Γ t ρ := by
  have hSH : H.rules.Stable := Env.rules_stable H
  have hLH : H.rules.LevelCompat := Env.rules_levelCompat H
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have hΓlw := KWfCtx.levelWF hEH hSH hLH hΓ
  have htlw : t.LevelWF n := by
    have := Chk.sound hEH hSH hLH (KWfCtx.sound hEH hSH hLH hΓ) h
    exact this.levelWF.1
  have h' : Chk ER ER.rules n true Γ t T := Bidir.mono hT hR hG h
  have hΓ' : KWfCtx ER ER.rules n true Γ := KWfCtx.mono' hT hR hG hΓ
  have hls : ∀ l ∈ Level.params n, l.WF U := fun l hl ↦ (Level.params_wf n l hl).mono hnU
  have hinst := Bidir.sInstL (M := M) (cv := cvR) hER hKR hSR hLR hJU hJn hls lv h' hΓ' ρ
  rw [Ctx.instL_params_of hΓlw, Term.instL_params htlw] at hinst
  rw [hinst]
  exact (Bidir.sEnvWeak hEH hKH hSH hLH hT hR hG hER hKR hSR hLR hJn hcv _ h hΓ ρ).symm

omit hKH hJU hJn hcv in
/-- A type typed in `H` is a proposition in an extension `ER` with `U ≥ n` level parameters
exactly when it is one in `H` at the valuation of the parameters. -/
theorem KIsProp.transfer {Γ : Ctx} {X D : Term} {ℓ : Level} (hΓ : KWfCtx H H.rules n true Γ)
    (h : Inf H H.rules n true Γ X D) (hD : H.TypeSort H.rules n true D ℓ) :
    KIsProp ER ER.rules U true lv Γ X ↔
      KIsProp H H.rules n true (ModelStructure.levelsVal lv (Level.params n)) Γ X := by
  have hSH : H.rules.Stable := Env.rules_stable H
  have hLH : H.rules.LevelCompat := Env.rules_levelCompat H
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have hΓlw := KWfCtx.levelWF hEH hSH hLH hΓ
  have hXlw : X.LevelWF n := by
    have := Inf.sound hEH hSH hLH (KWfCtx.sound hEH hSH hLH hΓ) h
    exact this.levelWF.1
  have h' : Inf ER ER.rules n true Γ X D := Bidir.mono hT hR hG h
  have hΓ' : KWfCtx ER ER.rules n true Γ := KWfCtx.mono' hT hR hG hΓ
  have hls : ∀ l ∈ Level.params n, l.WF U := fun l hl ↦ (Level.params_wf n l hl).mono hnU
  have := _root_.Eigenius.KIsProp.instL_obs hER hKR hSR hLR (lv := lv) hls hΓ' h'
    (Env.TypeSort.mono hR hG hD)
  rw [Ctx.instL_params_of hΓlw, Term.instL_params hXlw] at this
  rw [this]
  exact (KIsProp.env_iff_sort hT hR hG hER hKR hSR hLR hΓ h hD).symm

/-- A telescope well formed in `H` with `n` level parameters corresponds to itself read in an
extension `ER` with `U ≥ n` level parameters. -/
theorem teleCorr_transfer {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {Θ : List Term}, KWfCtx H H.rules n true (Θ ++ Γ) →
      TeleCorr M ER ER.rules U cvR lv Γ ρ H H.rules n cvH
        (ModelStructure.levelsVal lv (Level.params n)) Γ ρ true Θ Θ
  | [], _ => trivial
  | A :: Θ, h => by
    cases h with
    | cons hΘ hA =>
      obtain ⟨D, m, hAD, hDm⟩ := hA
      exact ⟨teleCorr_transfer hΘ,
        fun vs _ ↦ interp_transfer hEH hKH hER hKR hT hR hG hJU hJn hnU hcv lv hΘ
          (Inf.chk_self hAD (Inf.valid hEH hKH (Env.rules_stable H) (Env.rules_levelCompat H) hΘ
            hAD)) _,
        KIsProp.transfer hEH hER hKR hT hR hG hnU lv hΘ hAD hDm⟩

end Transfer

end SModel

namespace SSet

variable (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n)) (hVV : ∀ n, V n ∈ V (n + 1))

local notation "𝕄" => model V hV hVV

/-- A `Π`-type that is a proposition denotes a proposition. -/
theorem isProp_of_interp_pi {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}
    {cv : Name → (Nat → Nat) → ZFSet.{u}} {lv : Nat → Nat} {Γ : Ctx} {A B : Term}
    {ρ : Nat → ZFSet.{u}} {W : ZFSet.{u}}
    (h : (𝕄).interp E S U k1 cv lv Γ (pi A B) ρ = some W) (hp : KIsProp E S U k1 lv Γ (pi A B)) :
    (𝕄).IsProp W := by
  simp only [SModel.interp] at h
  obtain ⟨a, -, h'⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨G, -, rfl⟩ := Option.map_eq_some_iff.1 h'
  unfold SModel.piV
  rw [ite_eq_left hp]
  intro x hx
  change x ∈ piP a G at hx
  exact (ZFSet.mem_sep.1 hx).1

/-- A `Π`-type over a nonempty telescope that is a proposition denotes a proposition. -/
theorem isProp_of_interp_pis {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}
    {cv : Name → (Nat → Nat) → ZFSet.{u}} {lv : Nat → Nat} {Γ : Ctx} {Θ : List Term} {T : Term}
    (hΘ : Θ ≠ []) {ρ : Nat → ZFSet.{u}} {W : ZFSet.{u}}
    (h : (𝕄).interp E S U k1 cv lv Γ (pis Θ T) ρ = some W) (hp : KIsProp E S U k1 lv Γ (pis Θ T)) :
    (𝕄).IsProp W := by
  obtain ⟨Θ₀, B, rfl⟩ := List.eq_nil_or_concat Θ |>.resolve_left hΘ
  rw [List.concat_eq_append, pis_append, pis_cons, pis_nil] at h hp
  exact isProp_of_interp_pi V hV hVV h hp

section Defs

variable (E : Env) (d : IndDecl) (cv : Name → (Nat → Nat) → ZFSet.{u}) (lv : Nat → Nat)

omit V hV hVV in
/-- The value of a recursive argument `v` at a value list of its telescope: `∅` for a family of
propositions, whose elements are proofs, and otherwise the application of its code. -/
noncomputable def recApp (v : ZFSet.{u}) (θs : List ZFSet.{u}) : ZFSet.{u} :=
  if d.level.eval lv = 0 then ∅ else ((𝕄).appVals v θs).getD ∅

/-- The codes of the induction hypotheses of the recursive arguments among `as`, innermost first,
at the values `vs` of the arguments, for a candidate recursor `r` on the values of the indices and
the elements of the fibers: for a recursive argument `Π Θ. D p̄ s̄` with value `v`, the curried
code on `Θ` of `θ̄ ↦ r s̄(θ̄) v(θ̄)`. -/
noncomputable def ihCodes (r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (ρP : Nat → ZFSet.{u}) :
    List CtorArg → List ZFSet.{u} → List ZFSet.{u}
  | .plain _ :: rest, _ :: vs => ihCodes r ρP rest vs
  | .recur Θ idx :: rest, v :: vs =>
      (𝕄).lamTele E E.rules d.nlevels true cv lv (d.argTypes rest ++ d.params)
        (SModel.pushAll (M := 𝕄) ρP (projRec rest vs)) Θ
        (fun θs ↦ r (((𝕄).interpList E E.rules d.nlevels true cv lv
          (Θ ++ (d.argTypes rest ++ d.params))
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP vs) θs) idx).getD [])
          (recApp V hV hVV d lv v θs)) :: ihCodes r ρP rest vs
  | _, _ => []

/-- The induction hypotheses of the recursive arguments among `as`, at the values `vs` of the
arguments, hold of the candidate `r` for the property `Q` of index values, elements, and
results: at every value list of the telescope of a recursive argument, the values of its
indices, its value there, and the candidate's result have `Q`. -/
def RecIHs (Q : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (ρP : Nat → ZFSet.{u}) :
    List CtorArg → List ZFSet.{u} → Prop
  | .plain _ :: rest, _ :: vs => RecIHs Q r ρP rest vs
  | .recur Θ idx :: rest, v :: vs => RecIHs Q r ρP rest vs ∧
      ∀ θs, (𝕄).TeleVals E E.rules d.nlevels true cv lv (d.argTypes rest ++ d.params)
        (SModel.pushAll (M := 𝕄) ρP (projRec rest vs)) Θ θs →
        ∃ is, (𝕄).interpList E E.rules d.nlevels true cv lv (Θ ++ (d.argTypes rest ++ d.params))
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP vs) θs) idx = some is ∧
          Q is (recApp V hV hVV d lv v θs) (r is (recApp V hV hVV d lv v θs))
  | _, _ => True

/-- The telescopes of the recursive arguments among `as` are defined at the values of the
arguments before them, read through their projection. -/
def RecTeleDefined (ρP : Nat → ZFSet.{u}) : List CtorArg → List ZFSet.{u} → Prop
  | .plain _ :: rest, _ :: vs => RecTeleDefined ρP rest vs
  | .recur Θ _ :: rest, _ :: vs => RecTeleDefined ρP rest vs ∧
      (𝕄).TeleDefined E E.rules d.nlevels true cv lv (d.argTypes rest ++ d.params)
        (SModel.pushAll (M := 𝕄) ρP (projRec rest vs)) Θ
  | _, _ => True

/-- The operator of the `ι`-equations at values `ps` of the parameters and `ms` of the minor
premises, innermost first, so that the `k`-th constructor's minor premise is the entry
`n - 1 - k` for `n` constructors. -/
def recOp (ps ms : List ZFSet.{u}) (G : Set (List ZFSet.{u} × ZFSet.{u} × ZFSet.{u})) :
    Set (List ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) :=
  {t | ∃ (k : Nat) (hk : k < d.ctors.length) (vs : List ZFSet.{u})
    (r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}),
    ArgVals V hV hVV E d cv lv (indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps))
      (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs ∧
    (𝕄).interpList E E.rules d.nlevels true cv lv (d.argTypes (d.ctors[k]).args ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) (d.ctors[k]).indices =
      some t.1 ∧
    t.2.1 = (if d.level.eval lv = 0 then ∅ else ctorCode k vs) ∧
    RecIHs V hV hVV E d cv lv (fun is x y ↦ (is, x, y) ∈ G) r (SModel.pushAll (M := 𝕄) ρ₀ ps)
      (d.ctors[k]).args vs ∧
    (𝕄).appVals (ms.getD (d.ctors.length - 1 - k) ∅)
      (ihCodes V hV hVV E d cv lv r (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs ++ vs) =
      some t.2.2}

variable {V hV hVV E d cv lv}

theorem RecIHs.mono {Q Q' : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hQ : ∀ is x y, Q is x y → Q' is x y)
    {r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {ρP : Nat → ZFSet.{u}} :
    ∀ {as : List CtorArg} {vs : List ZFSet.{u}}, RecIHs V hV hVV E d cv lv Q r ρP as vs →
      RecIHs V hV hVV E d cv lv Q' r ρP as vs
  | .plain _ :: rest, _ :: vs, h => RecIHs.mono hQ (as := rest) (vs := vs) h
  | .recur _ _ :: rest, _ :: vs, h =>
    ⟨RecIHs.mono hQ (as := rest) (vs := vs) h.1,
      fun θs hθs ↦ (h.2 θs hθs).imp fun _ h ↦ ⟨h.1, hQ _ _ _ h.2⟩⟩
  | [], _, _ => trivial
  | .plain _ :: _, [], _ => trivial
  | .recur _ _ :: _, [], _ => trivial

theorem RecIHs.and {Q Q' : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {ρP : Nat → ZFSet.{u}} :
    ∀ {as : List CtorArg} {vs : List ZFSet.{u}}, RecIHs V hV hVV E d cv lv Q r ρP as vs →
      RecIHs V hV hVV E d cv lv Q' r ρP as vs →
      RecIHs V hV hVV E d cv lv (fun is x y ↦ Q is x y ∧ Q' is x y) r ρP as vs
  | .plain _ :: rest, _ :: vs, h, h' => RecIHs.and (as := rest) (vs := vs) h h'
  | .recur _ _ :: rest, _ :: vs, h, h' =>
    ⟨RecIHs.and (as := rest) (vs := vs) h.1 h'.1, fun θs hθs ↦ by
      obtain ⟨is, his, hQ⟩ := h.2 θs hθs
      obtain ⟨is', his', hQ'⟩ := h'.2 θs hθs
      rw [his] at his'
      obtain rfl := Option.some.inj his'
      exact ⟨is, his, hQ, hQ'⟩⟩
  | [], _, _, _ => trivial
  | .plain _ :: _, [], _, _ => trivial
  | .recur _ _ :: _, [], _, _ => trivial

theorem recOp_mono (ps ms : List ZFSet.{u}) : Monotone (recOp V hV hVV E d cv lv ps ms) := by
  intro G G' hG t ht
  obtain ⟨k, hk, vs, r, hvs, his, hx, hih, hy⟩ := ht
  exact ⟨k, hk, vs, r, hvs, his, hx, RecIHs.mono (fun _ _ _ h ↦ hG h) hih, hy⟩

variable (V hV hVV E d cv lv)

/-- The operator of the `ι`-equations as a monotone map. -/
def recOpHom (ps ms : List ZFSet.{u}) :
    Set (List ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) →o Set (List ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) :=
  ⟨recOp V hV hVV E d cv lv ps ms, recOp_mono ps ms⟩

/-- The graph of the recursor at values `ps` of the parameters and `ms` of the minor premises:
the least relation closed under the `ι`-equations. -/
noncomputable def recGraph (ps ms : List ZFSet.{u}) :
    Set (List ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) :=
  OrderHom.lfp (recOpHom V hV hVV E d cv lv ps ms)

theorem recGraph_fix (ps ms : List ZFSet.{u}) :
    recOp V hV hVV E d cv lv ps ms (recGraph V hV hVV E d cv lv ps ms) =
      recGraph V hV hVV E d cv lv ps ms :=
  OrderHom.map_lfp (recOpHom V hV hVV E d cv lv ps ms)

open Classical in
/-- The function the graph defines, at values of the indices and an element of the fiber: a
result related to them, and `∅` where there is none. -/
noncomputable def recFun (ps ms is : List ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ y, (is, x, y) ∈ recGraph V hV hVV E d cv lv ps ms then h.choose else ∅

end Defs

section Spec

variable {V hV hVV}
variable {E : Env} {d : IndDecl} {cv : Name → (Nat → Nat) → ZFSet.{u}} {lv : Nat → Nat}

/-- Two candidates whose induction hypotheses are the results of a functional relation have the
same codes of the induction hypotheses, where the telescopes are defined. -/
theorem ihCodes_congr {P G : Set (List ZFSet.{u} × ZFSet.{u} × ZFSet.{u})}
    (hP : ∀ t ∈ P, ∀ y', (t.1, t.2.1, y') ∈ G → t.2.2 = y')
    {r r' : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {ρP : Nat → ZFSet.{u}} :
    ∀ {as : List CtorArg} {vs : List ZFSet.{u}}, RecTeleDefined V hV hVV E d cv lv ρP as vs →
      RecIHs V hV hVV E d cv lv (fun is x y ↦ (is, x, y) ∈ P) r ρP as vs →
      RecIHs V hV hVV E d cv lv (fun is x y ↦ (is, x, y) ∈ G) r' ρP as vs →
      ihCodes V hV hVV E d cv lv r ρP as vs = ihCodes V hV hVV E d cv lv r' ρP as vs
  | .plain _ :: rest, _ :: vs, hD, h, h' => by
    simp only [ihCodes]
    exact ihCodes_congr hP (as := rest) (vs := vs) hD h h'
  | .recur Θ idx :: rest, v :: vs, hD, h, h' => by
    simp only [ihCodes]
    rw [ihCodes_congr hP (as := rest) (vs := vs) hD.1 h.1 h'.1]
    congr 1
    refine SModel.lamTele_congr hD.2 fun θs hθs ↦ ?_
    obtain ⟨is, his, hPis⟩ := h.2 θs hθs
    obtain ⟨is', his', hGis⟩ := h'.2 θs hθs
    rw [his] at his'
    obtain rfl := Option.some.inj his'
    simp only [his, Option.getD_some]
    exact hP _ hPis _ hGis
  | [], _, _, _, _ => rfl
  | .plain _ :: _, [], _, _, _ => rfl
  | .recur _ _ :: _, [], _, _, _ => rfl

/-- The graph of the recursor is functional, where the telescopes of the recursive arguments are
defined and, for a family of propositions, the arguments of a constructor application are
determined by the values of its indices. -/
theorem recGraph_functional (ps ms : List ZFSet.{u})
    (hTD : ∀ (k : Nat) (hk : k < d.ctors.length) (vs : List ZFSet.{u}),
      ArgVals V hV hVV E d cv lv (indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps))
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs →
      RecTeleDefined V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs)
    (hdet : d.level.eval lv = 0 → ∀ (k k' : Nat) (hk : k < d.ctors.length)
      (hk' : k' < d.ctors.length) (vs vs' is : List ZFSet.{u}),
      ArgVals V hV hVV E d cv lv (indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps))
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs →
      ArgVals V hV hVV E d cv lv (indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps))
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k']).args vs' →
      (𝕄).interpList E E.rules d.nlevels true cv lv (d.argTypes (d.ctors[k]).args ++ d.params)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) (d.ctors[k]).indices =
        some is →
      (𝕄).interpList E E.rules d.nlevels true cv lv (d.argTypes (d.ctors[k']).args ++ d.params)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs') (d.ctors[k']).indices =
        some is →
      k = k' ∧ vs = vs') :
    ∀ t ∈ recGraph V hV hVV E d cv lv ps ms, ∀ y',
      (t.1, t.2.1, y') ∈ recGraph V hV hVV E d cv lv ps ms → t.2.2 = y' := by
  let G := recGraph V hV hVV E d cv lv ps ms
  let P : Set (List ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) :=
    {t | t ∈ G ∧ ∀ y', (t.1, t.2.1, y') ∈ G → t.2.2 = y'}
  have hPG : P ⊆ G := fun _ h ↦ h.1
  suffices hGP : G ⊆ P from fun t ht ↦ (hGP ht).2
  refine OrderHom.lfp_le (recOpHom V hV hVV E d cv lv ps ms) fun t ht ↦ ?_
  have htG : t ∈ G := by
    show t ∈ recGraph V hV hVV E d cv lv ps ms
    rw [← recGraph_fix]
    exact recOp_mono ps ms hPG ht
  refine ⟨htG, fun y' hy' ↦ ?_⟩
  obtain ⟨k, hk, vs, r, hvs, his, hx, hih, hy⟩ := ht
  have hy'₂ : (t.1, t.2.1, y') ∈
      recOp V hV hVV E d cv lv ps ms (recGraph V hV hVV E d cv lv ps ms) := by
    rw [recGraph_fix]
    exact hy'
  obtain ⟨k', hk', vs', r', hvs', his', hx', hih', hy''⟩ := hy'₂
  have hkv : k = k' ∧ vs = vs' := by
    by_cases hlev : d.level.eval lv = 0
    · exact hdet hlev k k' hk hk' vs vs' t.1 hvs hvs' his his'
    · rw [ite_eq_right hlev] at hx hx'
      exact ctorCode_inj.1 (hx.symm.trans hx')
  obtain ⟨rfl, rfl⟩ := hkv
  have hP : ∀ t ∈ P, ∀ y', (t.1, t.2.1, y') ∈ G → t.2.2 = y' := fun t ht ↦ ht.2
  rw [ihCodes_congr hP (hTD k hk vs hvs) hih hih'] at hy
  rw [hy] at hy''
  exact Option.some.inj hy''

/-- The induction hypotheses of a constructor application in a family `X` hold of a candidate
that maps every element of `X` to a result with `Q`. -/
theorem RecIHs.of_argVals {X : List ZFSet.{u} → Set ZFSet.{u}}
    {Q : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (hr : ∀ is x, x ∈ X is → Q is x (r is x))
    {ρP : Nat → ZFSet.{u}} :
    ∀ {as : List CtorArg} {vs : List ZFSet.{u}}, ArgVals V hV hVV E d cv lv X ρP as vs →
      RecIHs V hV hVV E d cv lv Q r ρP as vs
  | .plain _ :: rest, _ :: vs, h => RecIHs.of_argVals hr (as := rest) (vs := vs) h.1
  | .recur Θ idx :: rest, v :: vs, h => by
    refine ⟨RecIHs.of_argVals hr (as := rest) (vs := vs) h.1, fun θs hθs ↦ ?_⟩
    have hrv := h.2
    unfold RecVals at hrv
    split_ifs at hrv with hlev
    · obtain ⟨-, hall⟩ := hrv
      obtain ⟨is, his, hmem⟩ := hall θs hθs
      refine ⟨is, his, ?_⟩
      have : recApp V hV hVV d lv v θs = ∅ := by rw [recApp, ite_eq_left hlev]
      rw [this]
      exact hr is ∅ hmem
    · obtain ⟨g, rfl, hall⟩ := hrv
      obtain ⟨is, his, hmem⟩ := hall θs hθs
      refine ⟨is, his, ?_⟩
      have : recApp V hV hVV d lv ((𝕄).lamTele E E.rules d.nlevels true cv lv
          (d.argTypes rest ++ d.params) (SModel.pushAll (M := 𝕄) ρP (projRec rest vs)) Θ g) θs =
          g θs := by
        rw [recApp, ite_eq_right hlev, SModel.appVals_lamTele _ hθs, Option.getD_some]
      rw [this]
      exact hr is _ hmem
  | [], _, _ => trivial
  | .plain _ :: _, [], h => h.elim
  | .recur _ _ :: _, [], h => h.elim

/-- The graph of the recursor is total on the fixed point, with results in the fibers of a motive
`Mot`, when it is functional and each minor premise maps the argument values of its constructor
and induction hypotheses in the motive's fibers to a result in the fiber at the constructor's
application. The function the graph defines then has its results there. -/
theorem recFun_spec (ps ms : List ZFSet.{u})
    (hfun : ∀ t ∈ recGraph V hV hVV E d cv lv ps ms, ∀ y',
      (t.1, t.2.1, y') ∈ recGraph V hV hVV E d cv lv ps ms → t.2.2 = y')
    (Mot : List ZFSet.{u} → ZFSet.{u} → Set ZFSet.{u})
    (hmin : ∀ (k : Nat) (hk : k < d.ctors.length) (vs is : List ZFSet.{u})
      (r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}),
      ArgVals V hV hVV E d cv lv (indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps))
        (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs →
      (𝕄).interpList E E.rules d.nlevels true cv lv (d.argTypes (d.ctors[k]).args ++ d.params)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) (d.ctors[k]).indices =
        some is →
      RecIHs V hV hVV E d cv lv (fun is x y ↦ y ∈ Mot is x) r (SModel.pushAll (M := 𝕄) ρ₀ ps)
        (d.ctors[k]).args vs →
      ∃ y, (𝕄).appVals (ms.getD (d.ctors.length - 1 - k) ∅)
          (ihCodes V hV hVV E d cv lv r (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args vs ++
            vs) = some y ∧
        y ∈ Mot is (if d.level.eval lv = 0 then ∅ else ctorCode k vs))
    {is : List ZFSet.{u}} {x : ZFSet.{u}}
    (hx : x ∈ indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps) is) :
    (is, x, recFun V hV hVV E d cv lv ps ms is x) ∈ recGraph V hV hVV E d cv lv ps ms ∧
      recFun V hV hVV E d cv lv ps ms is x ∈ Mot is x := by
  let G := recGraph V hV hVV E d cv lv ps ms
  let F := indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps)
  let A : List ZFSet.{u} → Set ZFSet.{u} := fun is ↦
    {x | x ∈ F is ∧ (is, x, recFun V hV hVV E d cv lv ps ms is x) ∈ G ∧
      recFun V hV hVV E d cv lv ps ms is x ∈ Mot is x}
  have hAF : A ≤ F := fun _ _ h ↦ h.1
  suffices hFA : F ≤ A from (hFA is hx).2
  refine OrderHom.lfp_le (indOpHom V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps))
    fun is x hx ↦ ?_
  have hxF : x ∈ F is := by
    show x ∈ indFam V hV hVV E d cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps) is
    rw [← indFam_fix]
    exact indOp_mono _ hAF is hx
  obtain ⟨k, hk, vs, hvs, his, rfl⟩ := hx
  have hvsF := ArgVals.mono hAF hvs
  have hih := RecIHs.of_argVals (Q := fun is x y ↦ (is, x, y) ∈ G ∧ y ∈ Mot is x)
    (r := recFun V hV hVV E d cv lv ps ms) (fun is x hx ↦ ⟨hx.2.1, hx.2.2⟩) hvs
  obtain ⟨y, hy, hyM⟩ := hmin k hk vs is _ hvsF his (RecIHs.mono (fun _ _ _ h ↦ h.2) hih)
  have hyG : (is, (if d.level.eval lv = 0 then ∅ else ctorCode k vs), y) ∈ G := by
    show _ ∈ recGraph V hV hVV E d cv lv ps ms
    rw [← recGraph_fix]
    exact ⟨k, hk, vs, _, hvsF, his, rfl, RecIHs.mono (fun _ _ _ h ↦ h.1) hih, hy⟩
  have hex : ∃ y, (is, (if d.level.eval lv = 0 then ∅ else ctorCode k vs), y) ∈ G := ⟨y, hyG⟩
  have hrf : recFun V hV hVV E d cv lv ps ms is
      (if d.level.eval lv = 0 then ∅ else ctorCode k vs) = hex.choose := by
    rw [recFun, dite_eq_left hex]
  have hch := hex.choose_spec
  have hcy : hex.choose = y := hfun _ hch y hyG
  refine ⟨hxF, ?_, ?_⟩
  · rw [hrf]
    exact hch
  · rw [hrf, hcy]
    exact hyM

end Spec

/-! ### The induction hypotheses by position -/

/-- The values `hp p` at the positions `p` of the recursive arguments among `as`, read outermost
first, as a list innermost first: the head of `as` sits at the position `as.length - 1`, counted
from the innermost argument. -/
def ihListRev (hp : Nat → ZFSet.{u}) : List CtorArg → List ZFSet.{u}
  | [] => []
  | .plain _ :: rest => ihListRev hp rest
  | .recur _ _ :: rest => ihListRev hp rest ++ [hp rest.length]

theorem ihListRev_append_singleton (a : CtorArg) : ∀ (hp : Nat → ZFSet.{u}) (l : List CtorArg),
    ihListRev hp (l ++ [a]) =
      (match a with | .plain _ => [] | .recur _ _ => [hp 0]) ++ ihListRev (fun p ↦ hp (p + 1)) l
  | hp, [] => by cases a <;> rfl
  | hp, .plain _ :: l => by
    simp only [List.cons_append, ihListRev]
    exact ihListRev_append_singleton a hp l
  | hp, .recur _ _ :: l => by
    simp only [List.cons_append, ihListRev, List.length_append, List.length_singleton]
    rw [ihListRev_append_singleton a hp l, List.append_assoc]

section ByPos

variable (E : Env) (d : IndDecl) (cv : Name → (Nat → Nat) → ZFSet.{u}) (lv : Nat → Nat)

/-- The code of the induction hypothesis at the position `p` of the arguments `A`, at their
values `vs`, for the candidate `r`. -/
noncomputable def ihCodeAt (r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (ρP : Nat → ZFSet.{u})
    (A : List CtorArg) (vs : List ZFSet.{u}) (p : Nat) : ZFSet.{u} :=
  match A[p]? with
  | some (.recur Θ idx) =>
    (𝕄).lamTele E E.rules d.nlevels true cv lv (d.argTypes (A.drop (p + 1)) ++ d.params)
      (SModel.pushAll (M := 𝕄) ρP (projRec (A.drop (p + 1)) (vs.drop (p + 1)))) Θ
      (fun θs ↦ r (((𝕄).interpList E E.rules d.nlevels true cv lv
        (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params))
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP (vs.drop (p + 1))) θs) idx).getD [])
        (recApp V hV hVV d lv (vs.getD p ∅) θs))
  | _ => ∅

variable {V hV hVV E d cv lv}

theorem ihCodeAt_succ (r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (ρP : Nat → ZFSet.{u})
    (a : CtorArg) (A : List CtorArg) (v : ZFSet.{u}) (vs : List ZFSet.{u}) (p : Nat) :
    ihCodeAt V hV hVV E d cv lv r ρP (a :: A) (v :: vs) (p + 1) =
      ihCodeAt V hV hVV E d cv lv r ρP A vs p := by
  simp only [ihCodeAt, List.getElem?_cons_succ, List.drop_succ_cons, List.getD_cons_succ]

/-- The codes of the induction hypotheses are their codes by position. -/
theorem ihCodes_eq_ihListRev (r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (ρP : Nat → ZFSet.{u}) :
    ∀ (A : List CtorArg) (vs : List ZFSet.{u}), vs.length = A.length →
      ihCodes V hV hVV E d cv lv r ρP A vs =
        ihListRev (ihCodeAt V hV hVV E d cv lv r ρP A vs) A.reverse
  | [], [], _ => rfl
  | a :: A, v :: vs, hlen => by
    have ih := ihCodes_eq_ihListRev r ρP A vs (by simpa using hlen)
    rw [List.reverse_cons, ihListRev_append_singleton]
    have hsh : (fun p ↦ ihCodeAt V hV hVV E d cv lv r ρP (a :: A) (v :: vs) (p + 1)) =
        ihCodeAt V hV hVV E d cv lv r ρP A vs := funext fun p ↦ ihCodeAt_succ r ρP a A v vs p
    rw [hsh, ← ih]
    cases a with
    | plain B => rfl
    | recur Θ idx => rfl
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

end ByPos

theorem ihListRev_length_eq (hp : Nat → ZFSet.{u}) (nC : Nat) : ∀ (as : List CtorArg) (nl q : Nat),
    (ihListRev hp as).length = (IndDecl.ihTypesFrom nC as nl q).length
  | [], _, _ => rfl
  | .plain _ :: rest, nl, q => ihListRev_length_eq hp nC rest (nl + 1) q
  | .recur _ _ :: rest, nl, q => by
    simp only [ihListRev, IndDecl.ihTypesFrom, List.length_append, List.length_singleton,
      ihListRev_length_eq hp nC rest (nl + 1) (q + 1)]

/-- The values `hp p` at the recursive positions of the arguments `A` are value lists of the
telescope of induction hypotheses of a minor premise, read outermost first as the kernel builds
it, when each lies in its hypothesis's type read without the earlier hypotheses
(`IndDecl.ihType_lift`). -/
theorem teleVals_ihTypesFrom {ER : Env} {U : Nat} {cvR : Name → (Nat → Nat) → ZFSet.{u}}
    {lv : Nat → Nat} (hE : ER.ClosedTypes) (hK : ER.KTyped ER.rules true)
    (hJ : SortJoin ER ER.rules U true) {d : IndDecl} (hv : d.elimLevel.WF U)
    {A : List CtorArg} (hargs : KWfCtx ER ER.rules U true (d.argTypes A ++ d.params))
    (hrec : d.KRecurTyped ER U A) {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1)
    (hmot : Δ₁[k₀]'(by omega) = d.motiveType) {ρf : Nat → ZFSet.{u}} (hp : Nat → ZFSet.{u})
    (hIH : ∀ (p : Nat) (hpA : p < A.length) {Θ idx : List Term}, A[p] = .recur Θ idx →
      ∃ W, (𝕄).interp ER ER.rules U true cvR lv
          (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)
          (IndDecl.ihType (k₀ + 1) Θ idx (A.length - 1 - p) p 0) ρf = some W ∧
        hp p ∈ (𝕄).El W ∧
        (KIsProp ER ER.rules U true lv (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)
          (IndDecl.ihType (k₀ + 1) Θ idx (A.length - 1 - p) p 0) → (𝕄).IsProp W)) :
    ∀ (as : List CtorArg) (nl : Nat) (ihsT : Ctx) (hs : List ZFSet.{u}),
      as = A.reverse.drop nl → hs.length = ihsT.length →
      KWfCtx ER ER.rules U true (ihsT ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)) →
      (𝕄).TeleVals ER ER.rules U true cvR lv
        (ihsT ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
        (SModel.pushAll (M := 𝕄) ρf hs) (IndDecl.ihTypesFrom (k₀ + 1) as nl ihsT.length)
        (ihListRev hp as)
  | [], _, _, _, _, _, _ => trivial
  | .plain _ :: rest, nl, ihsT, hs, has, hlen, hΓ => by
    have has' : rest = A.reverse.drop (nl + 1) := by
      rw [← List.drop_drop, ← has]
      rfl
    exact teleVals_ihTypesFrom hE hK hJ hv hargs hrec hΔ hmot hp hIH rest (nl + 1) ihsT hs has'
      hlen hΓ
  | .recur Θ idx :: rest, nl, ihsT, hs, has, hlen, hΓ => by
    have hS : ER.rules.Stable := Env.rules_stable ER
    have hL : ER.rules.LevelCompat := Env.rules_levelCompat ER
    have has' : rest = A.reverse.drop (nl + 1) := by
      rw [← List.drop_drop, ← has]
      rfl
    have hlenA := congrArg List.length has
    simp only [List.length_cons, List.length_drop, List.length_reverse] at hlenA
    have hai : A[A.length - 1 - nl]'(by omega) = .recur Θ idx := by
      have h := List.getElem_drop (xs := A.reverse) (i := nl) (j := 0)
        (h := by rw [← has]; simp)
      simp only [← has, List.getElem_cons_zero, Nat.add_zero, List.getElem_reverse] at h
      exact h.symm
    have hpos : A.length - 1 - nl = rest.length := by omega
    obtain ⟨hrecT, hidxlen⟩ := hrec _ (by omega) hai
    have hΓ' : KWfCtx ER ER.rules U true
        (ihsT ++ liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params) := by
      simpa [List.append_assoc] using hΓ
    have hbase : KWfCtx ER ER.rules U true (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params) :=
      by simpa using hΓ.drop ihsT.length
    have hih := IndDecl.kih_sort hE hv hargs (i := A.length - 1 - nl) (by omega) hai
      hrecT hidxlen hΔ hmot hΓ'
    have hih₀ := IndDecl.kih_sort hE hv hargs (i := A.length - 1 - nl) (by omega) hai
      hrecT hidxlen hΔ hmot (ihs := []) (by simpa using hbase)
    rw [show A.length - 1 - (A.length - 1 - nl) = nl by omega, hpos] at hih hih₀
    have hih' : KType ER ER.rules U true
        (ihsT ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
        (IndDecl.ihType (k₀ + 1) Θ idx nl rest.length ihsT.length) := by
      have := hih
      simp only [List.append_assoc] at this ⊢
      exact this
    have hih₀' : KType ER ER.rules U true (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)
        (IndDecl.ihType (k₀ + 1) Θ idx nl rest.length 0) := by
      have := hih₀
      simp only [List.nil_append, List.length_nil] at this
      exact this
    have hT : IndDecl.ihType (k₀ + 1) Θ idx nl rest.length ihsT.length =
        (IndDecl.ihType (k₀ + 1) Θ idx nl rest.length 0).liftN ihsT.length 0 :=
      IndDecl.ihType_lift _ _ _ _ _ _ (by omega)
    change (𝕄).TeleVals ER ER.rules U true cvR lv _ _
      (IndDecl.ihTypesFrom (k₀ + 1) rest (nl + 1) (ihsT.length + 1) ++
        [IndDecl.ihType (k₀ + 1) Θ idx nl rest.length ihsT.length])
      (ihListRev hp rest ++ [hp rest.length])
    rw [SModel.teleVals_append _ _ (ihListRev_length_eq hp (k₀ + 1) rest (nl + 1) _)]
    have hai' : A[rest.length]'(by omega) = .recur Θ idx := by
      simp only [← hpos]
      exact hai
    have hIH' := hIH rest.length (by omega) hai'
    rw [show A.length - 1 - rest.length = nl by omega] at hIH'
    obtain ⟨W, hW, hmem, hpW⟩ := hIH'
    obtain ⟨D₀, m₀, hD₀, hDm₀⟩ := hih₀'
    have hval : (𝕄).interp ER ER.rules U true cvR lv
        (ihsT ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
        (IndDecl.ihType (k₀ + 1) Θ idx nl rest.length ihsT.length)
        (SModel.pushAll (M := 𝕄) ρf hs) = some W := by
      rw [hT, SModel.interp_liftMany (M := 𝕄) hE hK hS hL hJ hD₀ ihsT hΓ, ← hlen,
        SModel.dropEnv_pushAll (M := 𝕄)]
      exact hW
    have hprop : KIsProp ER ER.rules U true lv
        (ihsT ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
        (IndDecl.ihType (k₀ + 1) Θ idx nl rest.length ihsT.length) → (𝕄).IsProp W := by
      intro hp'
      refine hpW ?_
      rw [hT] at hp'
      have := (SModel.KIsProp.weakenMid_obs' hE hK hS hL (lv := lv) (Θ := []) ihsT hbase hΓ hD₀
        hDm₀.toObs).mpr
      exact this (by simpa using hp')
    refine ⟨⟨trivial, W, hval, hmem, hprop⟩, ?_⟩
    exact teleVals_ihTypesFrom hE hK hJ hv hargs hrec hΔ hmot hp hIH rest (nl + 1)
      (IndDecl.ihType (k₀ + 1) Θ idx nl rest.length ihsT.length :: ihsT) (hp rest.length :: hs)
      has' (by simp [hlen]) (.cons hΓ hih')

/-! ### Facts at a position -/

section AtPos

variable {V hV hVV}
variable {E : Env} {d : IndDecl} {cv : Name → (Nat → Nat) → ZFSet.{u}} {lv : Nat → Nat}

/-- The argument values of the operator give, at a recursive position, a value among `RecVals`,
read at the arguments outside it. -/
theorem ArgVals.at {X : List ZFSet.{u} → Set ZFSet.{u}} {ρP : Nat → ZFSet.{u}} :
    ∀ {A : List CtorArg} {vs : List ZFSet.{u}}, ArgVals V hV hVV E d cv lv X ρP A vs →
      ∀ (p : Nat) (hp : p < A.length) {Θ idx : List Term}, A[p] = .recur Θ idx →
      RecVals V hV hVV E d cv lv X (d.argTypes (A.drop (p + 1)) ++ d.params)
        (SModel.pushAll (M := 𝕄) ρP (projRec (A.drop (p + 1)) (vs.drop (p + 1))))
        (SModel.pushAll (M := 𝕄) ρP (vs.drop (p + 1))) Θ idx (vs.getD p ∅)
  | .recur _ _ :: _, _ :: _, h, 0, _, _, _, hap => by
    cases hap
    exact h.2
  | .plain _ :: _, _ :: _, _, 0, _, _, _, hap => by cases hap
  | .plain _ :: A, _ :: vs, h, p + 1, hp, _, _, hap =>
    ArgVals.at (A := A) (vs := vs) h.1 p (by simpa using hp) hap
  | .recur _ _ :: A, _ :: vs, h, p + 1, hp, _, _, hap =>
    ArgVals.at (A := A) (vs := vs) h.1 p (by simpa using hp) hap
  | [], _, _, _, hp, _, _, _ => by simp at hp
  | _ :: _, [], h, _, _, _, _, _ => by cases ‹CtorArg› <;> exact h.elim

/-- The induction hypotheses at a recursive position. -/
theorem RecIHs.at {Q : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {ρP : Nat → ZFSet.{u}} :
    ∀ {A : List CtorArg} {vs : List ZFSet.{u}}, vs.length = A.length →
      RecIHs V hV hVV E d cv lv Q r ρP A vs →
      ∀ (p : Nat) (hp : p < A.length) {Θ idx : List Term}, A[p] = .recur Θ idx →
      ∀ θs, (𝕄).TeleVals E E.rules d.nlevels true cv lv (d.argTypes (A.drop (p + 1)) ++ d.params)
        (SModel.pushAll (M := 𝕄) ρP (projRec (A.drop (p + 1)) (vs.drop (p + 1)))) Θ θs →
      ∃ is, (𝕄).interpList E E.rules d.nlevels true cv lv
          (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params))
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP (vs.drop (p + 1))) θs) idx =
          some is ∧
        Q is (recApp V hV hVV d lv (vs.getD p ∅) θs) (r is (recApp V hV hVV d lv (vs.getD p ∅) θs))
  | .recur _ _ :: _, _ :: _, _, h, 0, _, _, _, hap => by
    cases hap
    exact h.2
  | .plain _ :: _, _ :: _, _, _, 0, _, _, _, hap => by cases hap
  | .plain _ :: A, _ :: vs, hlen, h, p + 1, hp, _, _, hap =>
    RecIHs.at (A := A) (vs := vs) (by simpa using hlen) h p (by simpa using hp) hap
  | .recur _ _ :: A, _ :: vs, hlen, h, p + 1, hp, _, _, hap =>
    RecIHs.at (A := A) (vs := vs) (by simpa using hlen) h.1 p (by simpa using hp) hap
  | [], _, _, _, _, hp, _, _, _ => by simp at hp
  | _ :: _, [], hlen, _, _, _, _, _, _ => by simp at hlen

theorem ArgVals.length {X : List ZFSet.{u} → Set ZFSet.{u}} {ρP : Nat → ZFSet.{u}} :
    ∀ {A : List CtorArg} {vs : List ZFSet.{u}}, ArgVals V hV hVV E d cv lv X ρP A vs →
      vs.length = A.length
  | [], [], _ => rfl
  | .plain _ :: _, _ :: _, h => by simp [ArgVals.length h.1]
  | .recur _ _ :: _, _ :: _, h => by simp [ArgVals.length h.1]
  | .plain _ :: _, [], h => h.elim
  | .recur _ _ :: _, [], h => h.elim

theorem ihCodeAt_eq (r : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (ρP : Nat → ZFSet.{u})
    {A : List CtorArg} {vs : List ZFSet.{u}} {p : Nat} (hp : p < A.length) {Θ idx : List Term}
    (hap : A[p] = .recur Θ idx) :
    ihCodeAt V hV hVV E d cv lv r ρP A vs p =
      (𝕄).lamTele E E.rules d.nlevels true cv lv (d.argTypes (A.drop (p + 1)) ++ d.params)
        (SModel.pushAll (M := 𝕄) ρP (projRec (A.drop (p + 1)) (vs.drop (p + 1)))) Θ
        (fun θs ↦ r (((𝕄).interpList E E.rules d.nlevels true cv lv
          (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params))
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP (vs.drop (p + 1))) θs)
          idx).getD []) (recApp V hV hVV d lv (vs.getD p ∅) θs)) := by
  simp only [ihCodeAt, List.getElem?_eq_getElem hp, hap]

end AtPos

/-! ### The telescopes of a minor premise -/

section Minor

variable {H ER : Env} {d : IndDecl} {cv cvH cvR : Name → (Nat → Nat) → ZFSet.{u}}
  {lvR : Nat → Nat}

/-- The telescope of a recursive argument at the position `p`, lifted into the context of the
minor premise of the `k`-th constructor, corresponds to the telescope itself read in the
environment `H` of the family at the values of the arguments outside it, through their
projection: by the insertion of the minor premises before it and the motive below the outer
arguments, and of the inner arguments and the argument itself below the telescope, by the
transfer from `H`, and by positivity and non-dependence. -/
theorem ihTele_corr (hEH : H.ClosedTypes) (hKH : H.KTyped H.rules true)
    (hER : ER.ClosedTypes) (hKR : ER.KTyped ER.rules true)
    (hT : ∀ c x, H.type? c = some x → ER.type? c = some x)
    (hR : ∀ {t u}, H.rules.R t u → ER.rules.R t u) (hG : H.KGLe ER ER.rules)
    (hJU : SortJoin ER ER.rules d.recLevels true) (hJn : SortJoin ER ER.rules d.nlevels true)
    (hJR : SortJoin ER ER.rules d.recLevels true)
    (hcvR : ∀ c x, H.type? c = some x → cvH c = cvR c)
    (hcv : ∀ c, c ≠ d.name → cvH c = cv c)
    {A : List CtorArg} {p : Nat} (hp : p < A.length) {Θ : List Term}
    (hposΘ : ∀ T ∈ Θ, ¬ Mentions d.name T.erase)
    (hnd : ∀ (j : Nat) (hj : j < (A.drop (p + 1)).length), (A.drop (p + 1))[j].IsRecur →
      TeleFree j Θ)
    (hΘH : KWfCtx H H.rules d.nlevels true (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params)))
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1)
    (hΔR : KWfCtx ER ER.rules d.recLevels true (Δ₁ ++ d.params))
    (hctxR : KWfCtx ER ER.rules d.recLevels true
      (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
    (hΘR : KWfCtx ER ER.rules d.recLevels true (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params)))
    {ps us vs : List ZFSet.{u}} (hus : us.length = k₀ + 1) (hvs : vs.length = A.length) :
    SModel.TeleCorr (𝕄) ER ER.rules d.recLevels cvR lvR
      (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs)
      H H.rules d.nlevels cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes (A.drop (p + 1)) ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
        (projRec (A.drop (p + 1)) (vs.drop (p + 1)))) true
      (liftTele (p + 1) 0 (liftTele (k₀ + 1) (A.length - 1 - p) Θ)) Θ := by
  have hSH : H.rules.Stable := Env.rules_stable H
  have hLH : H.rules.LevelCompat := Env.rules_levelCompat H
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  set oT := d.argTypes (A.drop (p + 1)) with hoT
  set iT := (d.argTypes A).take (p + 1) with hiT
  have hoTlen : oT.length = A.length - 1 - p := by
    rw [hoT, IndDecl.argTypes_length, List.length_drop]
    omega
  have hiTlen : iT.length = p + 1 := by
    rw [hiT, List.length_take_of_le (by rw [IndDecl.argTypes_length]; omega)]
  have hsplitT : d.argTypes A = iT ++ oT := by
    rw [hiT, hoT, ← IndDecl.argTypes_drop, List.take_append_drop]
  have hfields : liftTele (k₀ + 1) 0 (d.argTypes A) =
      liftTele (k₀ + 1) oT.length iT ++ liftTele (k₀ + 1) 0 oT := by
    rw [hsplitT, liftTele_append, Nat.zero_add]
  set ρP := SModel.pushAll (M := 𝕄) ρ₀ ps with hρP
  have hvsplit : vs = vs.take (p + 1) ++ vs.drop (p + 1) := (List.take_append_drop _ _).symm
  have hvolen : (vs.drop (p + 1)).length = oT.length := by
    rw [List.length_drop, hoTlen, hvs]
    omega
  have hvilen : (vs.take (p + 1)).length = (liftTele (k₀ + 1) oT.length iT).length := by
    rw [liftTele_length, hiTlen, List.length_take_of_le (by omega)]
  -- Step A: the inner arguments and the argument itself, inserted below the telescope
  have hΓA : KWfCtx ER ER.rules d.recLevels true
      (liftTele (k₀ + 1) oT.length iT ++ (liftTele (k₀ + 1) 0 oT ++ Δ₁ ++ d.params)) := by
    rw [hfields] at hctxR
    simpa [List.append_assoc] using hctxR
  have hΘ'R : KWfCtx ER ER.rules d.recLevels true
      (liftTele (k₀ + 1) oT.length Θ ++ (liftTele (k₀ + 1) 0 oT ++ Δ₁ ++ d.params)) := by
    have := KWfCtx.weakenMid hER hΔR (Θ := Θ ++ oT) (by simpa [List.append_assoc] using hΘR)
    rw [hΔ, liftTele_append, Nat.zero_add] at this
    simpa [List.append_assoc] using this
  have hA := SModel.teleCorr_weakenMid (M := 𝕄) (cv := cvR) (lv := lvR) hER hKR hSR hLR hJR
    hΓA (ρ := SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP us) (vs.drop (p + 1)))
    hvilen hΘ'R
  rw [liftTele_length, hiTlen] at hA
  -- Step B: the minor premises before it and the motive, inserted below the outer arguments
  have hB₀ := SModel.teleCorr_weakenMid (M := 𝕄) (cv := cvR) (lv := lvR) hER hKR hSR hLR hJR
    hΔR (ρ := ρP) (us := us) (by rw [hus, hΔ]) (Θ := Θ ++ oT)
    (by simpa [List.append_assoc] using hΘR)
  rw [hΔ, liftTele_append, Nat.zero_add] at hB₀
  have hB := SModel.TeleCorr.inner (hvs := hvolen.trans (liftTele_length _ _ _).symm)
    (hΔ := by rw [liftTele_length]) hB₀ (by rw [liftTele_length])
  -- Step C: the transfer from `H`
  have hC := SModel.teleCorr_transfer (M := 𝕄) hEH hKH hER hKR hT hR hG hJU hJn
    (Nat.le_add_right _ _) hcvR lvR (ρ := SModel.pushAll (M := 𝕄) ρP (vs.drop (p + 1))) hΘH
  -- Step D: the valuation of the family and the projection of the outer arguments
  have hD₁ : SModel.TeleSame (𝕄) H H.rules d.nlevels cvH H H.rules d.nlevels cv true
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) (oT ++ d.params) Θ :=
    SModel.teleSame_cv hSH hLH fun B hB c hc ↦ hcv c fun h ↦ hposΘ B hB (h ▸ hc)
  have hD₂ : SModel.TeleAgree (𝕄) H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) (oT ++ d.params)
      (SModel.pushAll (M := 𝕄) ρP (vs.drop (p + 1)))
      (SModel.pushAll (M := 𝕄) ρP (projRec (A.drop (p + 1)) (vs.drop (p + 1)))) Θ :=
    teleAgree_projRec hSH hLH (by rw [hvolen, hoT, IndDecl.argTypes_length]) hnd
  have hchain := hB.trans (hC.trans (hD₁.teleCorr.trans hD₂.teleCorr))
  have henv : SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP us) vs =
      SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP us) (vs.drop (p + 1)))
        (vs.take (p + 1)) := by
    conv_lhs => rw [hvsplit]
    rw [SModel.pushAll_append]
  rw [henv, hfields, ← hoTlen]
  simp only [List.append_assoc] at hA hchain ⊢
  exact hA.trans hchain

/-- A term over the telescope of a recursive argument at the position `p` and the arguments
outside it, lifted into the telescope of the argument's induction hypothesis in the minor premise
of the `k`-th constructor, has the value the term has in the environment `H` of the family at the
values of the arguments outside it. -/
theorem ihTerm_transfer (hEH : H.ClosedTypes) (hKH : H.KTyped H.rules true)
    (hER : ER.ClosedTypes) (hKR : ER.KTyped ER.rules true)
    (hT : ∀ c x, H.type? c = some x → ER.type? c = some x)
    (hR : ∀ {t u}, H.rules.R t u → ER.rules.R t u) (hG : H.KGLe ER ER.rules)
    (hJU : SortJoin ER ER.rules d.recLevels true) (hJn : SortJoin ER ER.rules d.nlevels true)
    (hcvR : ∀ c x, H.type? c = some x → cvH c = cvR c)
    (hcv : ∀ c, c ≠ d.name → cvH c = cv c)
    {A : List CtorArg} {p : Nat} (hp : p < A.length) {Θ : List Term} {t T : Term}
    (hpos : ¬ Mentions d.name t.erase)
    (htH : Chk H H.rules d.nlevels true (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params)) t T)
    (hΘH : KWfCtx H H.rules d.nlevels true (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params)))
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1)
    (hΔR : KWfCtx ER ER.rules d.recLevels true (Δ₁ ++ d.params))
    (hctxR : KWfCtx ER ER.rules d.recLevels true
      (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
    (hΘR : KWfCtx ER ER.rules d.recLevels true (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params)))
    {ps us vs θs : List ZFSet.{u}} (hus : us.length = k₀ + 1) (hvs : vs.length = A.length)
    (hθs : θs.length = Θ.length) :
    (𝕄).interp ER ER.rules d.recLevels true cvR lvR
      (liftTele (p + 1) 0 (liftTele (k₀ + 1) (A.length - 1 - p) Θ) ++
        (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
      ((t.liftN (k₀ + 1) (Θ.length + (A.length - 1 - p))).liftN (p + 1) Θ.length)
      (SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us)
          vs) θs) =
    (𝕄).interp H H.rules d.nlevels true cv (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params)) t
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
        (vs.drop (p + 1))) θs) := by
  have hSH : H.rules.Stable := Env.rules_stable H
  have hLH : H.rules.LevelCompat := Env.rules_levelCompat H
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  set oT := d.argTypes (A.drop (p + 1)) with hoT
  set iT := (d.argTypes A).take (p + 1) with hiT
  have hoTlen : oT.length = A.length - 1 - p := by
    rw [hoT, IndDecl.argTypes_length, List.length_drop]
    omega
  have hiTlen : iT.length = p + 1 := by
    rw [hiT, List.length_take_of_le (by rw [IndDecl.argTypes_length]; omega)]
  have hsplitT : d.argTypes A = iT ++ oT := by
    rw [hiT, hoT, ← IndDecl.argTypes_drop, List.take_append_drop]
  have hfields : liftTele (k₀ + 1) 0 (d.argTypes A) =
      liftTele (k₀ + 1) oT.length iT ++ liftTele (k₀ + 1) 0 oT := by
    rw [hsplitT, liftTele_append, Nat.zero_add]
  set ρP := SModel.pushAll (M := 𝕄) ρ₀ ps with hρP
  have hvsplit : vs = vs.take (p + 1) ++ vs.drop (p + 1) := (List.take_append_drop _ _).symm
  have hvolen : (vs.drop (p + 1)).length = oT.length := by
    rw [List.length_drop, hoTlen, hvs]
    omega
  have hvilen : (vs.take (p + 1)).length = (liftTele (k₀ + 1) oT.length iT).length := by
    rw [liftTele_length, hiTlen, List.length_take_of_le (by omega)]
  have htR : Chk ER ER.rules d.recLevels true (Θ ++ oT ++ d.params) t T := by
    have := (Bidir.mono hT hR hG htH).monoU (U' := d.recLevels) (Nat.le_add_right _ _)
    simpa [List.append_assoc] using this
  have hΘR' : KWfCtx ER ER.rules d.recLevels true (Θ ++ oT ++ d.params) := by
    simpa [List.append_assoc] using hΘR
  -- the first lift: the minor premises before it and the motive below the outer arguments
  have h₁ := SModel.interp_weakenMid (M := 𝕄) (cv := cvR) (lv := lvR) hER hKR hSR hLR hJU htR
    hΘR' Δ₁ hΔR ρP us (θs ++ vs.drop (p + 1)) (by rw [hus, hΔ])
    (by rw [List.length_append, hθs, hvolen, List.length_append])
  -- the second lift: the inner arguments and the argument itself below the telescope
  have ht₁ := Chk.weakenMid hER htR Δ₁
  rw [liftTele_append, hΔ, Nat.zero_add] at ht₁
  have hΓA : KWfCtx ER ER.rules d.recLevels true
      (liftTele (k₀ + 1) oT.length iT ++ (liftTele (k₀ + 1) 0 oT ++ Δ₁ ++ d.params)) := by
    rw [hfields] at hctxR
    simpa [List.append_assoc] using hctxR
  have hΘ'R : KWfCtx ER ER.rules d.recLevels true
      (liftTele (k₀ + 1) oT.length Θ ++ (liftTele (k₀ + 1) 0 oT ++ Δ₁ ++ d.params)) := by
    have := KWfCtx.weakenMid hER hΔR (Θ := Θ ++ oT) hΘR'
    rw [hΔ, liftTele_append, Nat.zero_add] at this
    simpa [List.append_assoc] using this
  have h₂ := SModel.interp_weakenMid (M := 𝕄) (cv := cvR) (lv := lvR) hER hKR hSR hLR hJU
    (by simpa [List.append_assoc] using ht₁) hΘ'R _ hΓA
    (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP us) (vs.drop (p + 1)))
    (vs.take (p + 1)) θs hvilen (by rw [liftTele_length, hθs])
  -- the transfer from `H` and the valuation of the family
  have h₃ := SModel.interp_transfer (M := 𝕄) hEH hKH hER hKR hT hR hG hJU hJn
    (Nat.le_add_right _ _) hcvR lvR hΘH htH (SModel.pushAll (M := 𝕄) ρP (θs ++ vs.drop (p + 1)))
  have h₄ := SModel.interp_cv_congr_erase (M := 𝕄) (E := H) (S := H.rules) (U := d.nlevels)
    (k1 := true) (lv := ModelStructure.levelsVal lvR (Level.params d.nlevels)) hSH hLH t
    (fun c hc ↦ hcv c fun h ↦ hpos (h ▸ hc)) (Θ ++ (oT ++ d.params))
    (SModel.pushAll (M := 𝕄) ρP (θs ++ vs.drop (p + 1)))
  have henv : SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP us) vs =
      SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρP us) (vs.drop (p + 1)))
        (vs.take (p + 1)) := by
    conv_lhs => rw [hvsplit]
    rw [SModel.pushAll_append]
  rw [henv, hfields, show A.length - 1 - p = oT.length from hoTlen.symm]
  simp only [liftTele_length, hiTlen] at h₂
  rw [hΔ, liftTele_append, Nat.zero_add, List.length_append] at h₁
  simp only [SModel.pushAll_append (M := 𝕄), List.append_assoc] at h₁ h₂ h₃ h₄ ⊢
  rw [h₂, h₁, h₃, h₄]

/-- The code of an induction hypothesis lies in its type in the minor premise of the `k`-th
constructor: where the motive is into propositions it is `∅` and the motive's fibers along the
recursive argument have `∅`; otherwise it is the curried code, on the argument's telescope read in
`H`, of a function into the motive's fibers along the argument. -/
theorem ihType_mem (hEH : H.ClosedTypes) (hKH : H.KTyped H.rules true)
    (hER : ER.ClosedTypes) (hKR : ER.KTyped ER.rules true)
    (hT : ∀ c x, H.type? c = some x → ER.type? c = some x)
    (hR : ∀ {t u}, H.rules.R t u → ER.rules.R t u) (hG : H.KGLe ER ER.rules)
    (hJU : SortJoin ER ER.rules d.recLevels true) (hJn : SortJoin ER ER.rules d.nlevels true)
    (hcvR : ∀ c x, H.type? c = some x → cvH c = cvR c)
    (hcv : ∀ c, c ≠ d.name → cvH c = cv c)
    (hDtyR : ER.type? d.name = some (d.nlevels, d.familyType)) (hv : d.elimLevel.WF d.recLevels)
    {A : List CtorArg} (hargsR : KWfCtx ER ER.rules d.recLevels true (d.argTypes A ++ d.params))
    (hrecR : d.KRecurTyped ER d.recLevels A)
    {p : Nat} (hp : p < A.length) {Θ idx : List Term} (hap : A[p] = .recur Θ idx)
    (hposΘ : ∀ T ∈ Θ, ¬ Mentions d.name T.erase) (hposidx : ∀ s ∈ idx, ¬ Mentions d.name s.erase)
    (hnd : ∀ (j : Nat) (hj : j < (A.drop (p + 1)).length), (A.drop (p + 1))[j].IsRecur →
      TeleFree j Θ)
    (hΘH : KWfCtx H H.rules d.nlevels true (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params)))
    (hidxH : ∀ s ∈ idx, ∃ T,
      Chk H H.rules d.nlevels true (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params)) s T)
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1) (hmot : Δ₁[k₀]'(by omega) = d.motiveType)
    (hΔR : KWfCtx ER ER.rules d.recLevels true (Δ₁ ++ d.params))
    (hctxR : KWfCtx ER ER.rules d.recLevels true
      (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
    (hΘR : KWfCtx ER ER.rules d.recLevels true (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params)))
    {ps us vs : List ZFSet.{u}} (hus : us.length = k₀ + 1) (hvs : vs.length = A.length)
    (hρ : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR
      (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs))
    (hTDH : (𝕄).TeleDefined H H.rules d.nlevels true cv
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes (A.drop (p + 1)) ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
        (projRec (A.drop (p + 1)) (vs.drop (p + 1)))) Θ)
    (hval : d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) ≠ 0 →
      ∃ g, vs.getD p ∅ = (𝕄).lamTele H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (d.argTypes (A.drop (p + 1)) ++ d.params)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
          (projRec (A.drop (p + 1)) (vs.drop (p + 1)))) Θ g)
    (hCprop : d.elimLevel.eval lvR = 0 → ∀ (xs : List ZFSet.{u}) (W : ZFSet.{u}),
      xs.length = d.indices.length + 1 → (𝕄).appVals (us.getD k₀ ∅) xs = some W →
      (𝕄).IsProp W)
    {h : ZFSet.{u}}
    (hIH : (d.elimLevel.eval lvR = 0 → h = ∅ ∧
        ∀ θs, (𝕄).TeleVals H H.rules d.nlevels true cv
          (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (d.argTypes (A.drop (p + 1)) ++ d.params)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
            (projRec (A.drop (p + 1)) (vs.drop (p + 1)))) Θ θs →
        ∃ is, (𝕄).interpList H H.rules d.nlevels true cv
            (ModelStructure.levelsVal lvR (Level.params d.nlevels))
            (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params))
            (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
              (vs.drop (p + 1))) θs) idx = some is ∧
          ∃ W, (𝕄).appVals (us.getD k₀ ∅)
              (recApp V hV hVV d (ModelStructure.levelsVal lvR (Level.params d.nlevels))
                (vs.getD p ∅) θs :: is.reverse) = some W ∧ (∅ : ZFSet.{u}) ∈ (𝕄).El W) ∧
      (d.elimLevel.eval lvR ≠ 0 → ∃ f, h = (𝕄).lamTele H H.rules d.nlevels true cv
          (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (d.argTypes (A.drop (p + 1)) ++ d.params)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
            (projRec (A.drop (p + 1)) (vs.drop (p + 1)))) Θ f ∧
        ∀ θs, (𝕄).TeleVals H H.rules d.nlevels true cv
          (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (d.argTypes (A.drop (p + 1)) ++ d.params)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
            (projRec (A.drop (p + 1)) (vs.drop (p + 1)))) Θ θs →
        ∃ is, (𝕄).interpList H H.rules d.nlevels true cv
            (ModelStructure.levelsVal lvR (Level.params d.nlevels))
            (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params))
            (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
              (vs.drop (p + 1))) θs) idx = some is ∧
          ∃ W, (𝕄).appVals (us.getD k₀ ∅)
              (recApp V hV hVV d (ModelStructure.levelsVal lvR (Level.params d.nlevels))
                (vs.getD p ∅) θs :: is.reverse) = some W ∧ f θs ∈ (𝕄).El W)) :
    ∃ W, (𝕄).interp ER ER.rules d.recLevels true cvR lvR
        (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)
        (IndDecl.ihType (k₀ + 1) Θ idx (A.length - 1 - p) p 0)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) =
        some W ∧ h ∈ (𝕄).El W ∧
      (KIsProp ER ER.rules d.recLevels true lvR
        (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)
        (IndDecl.ihType (k₀ + 1) Θ idx (A.length - 1 - p) p 0) → (𝕄).IsProp W) := by
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  obtain ⟨hrecT, hidxlen⟩ := hrecR p hp hap
  set idx'' := idx.map (fun s ↦ (s.liftN (k₀ + 1) (Θ.length + (A.length - 1 - p))).liftN (p + 1)
    Θ.length) with hidx''
  set ymk := mkApp (bvar (Θ.length + p)) (varsFrom 0 Θ.length) with hymk
  set Θ'' := liftTele (p + 1) 0 (liftTele (k₀ + 1) (A.length - 1 - p) Θ) with hΘ''
  have hihT : IndDecl.ihType (k₀ + 1) Θ idx (A.length - 1 - p) p 0 =
      pis Θ'' (mkApp (bvar (Θ.length + A.length + k₀)) (idx'' ++ [ymk])) := by
    unfold IndDecl.ihType
    simp only [Nat.zero_add, Nat.add_zero, hΘ'', hidx'', hymk]
    congr 3
    omega
  have hihK := IndDecl.kih_sort hER hv hargsR hp hap hrecT hidxlen hΔ hmot (ihs := [])
    (by simpa using hctxR)
  simp only [List.nil_append, List.length_nil, Nat.zero_add, Nat.add_zero] at hihK
  have hihK' : KType ER ER.rules d.recLevels true
      (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)
      (pis Θ'' (mkApp (bvar (Θ.length + A.length + k₀)) (idx'' ++ [ymk]))) := by
    rw [← hihT]
    unfold IndDecl.ihType
    simpa [List.append_assoc] using hihK
  rw [hihT]
  obtain ⟨hΘ''Γ, Db, mb, hbinf, hDb⟩ := KType.pis_inv hctxR hihK'
  have hcorr := ihTele_corr V hV hVV hEH hKH hER hKR hT hR hG hJU hJn hJU hcvR hcv hp hposΘ hnd hΘH
    hΔ hΔR hctxR hΘR (ps := ps) hus hvs (lvR := lvR)
  have hTDR := (hcorr.teleDefined).2 hTDH
  have hΘ''len : Θ''.length = Θ.length := by rw [hΘ'', liftTele_length, liftTele_length]
  have hmotpos : Θ.length + A.length + k₀ <
      (Θ'' ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)).length := by
    simp [hΘ''len, hΔ]; omega
  have hentC : (Θ'' ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))[Θ.length +
      A.length + k₀]'hmotpos = d.motiveType := by
    rw [List.getElem_append_right (by rw [hΘ''len]; omega), List.getElem_append_left (by
      simp [hΘ''len, hΔ]; omega), List.getElem_append_right (by simp [hΘ''len]; omega)]
    simp only [liftTele_length, IndDecl.argTypes_length, hΘ''len]
    rw [getElem_congr_idx (show Θ.length + A.length + k₀ - Θ.length - A.length = k₀ by omega)]
    exact hmot
  have hP : KIsProp ER ER.rules d.recLevels true lvR
      (Θ'' ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
      (mkApp (bvar (Θ.length + A.length + k₀)) (idx'' ++ [ymk])) ↔ d.elimLevel.eval lvR = 0 :=
    KIsProp.motiveApp_iff hER hKR hΘ''Γ hmotpos hentC hbinf
      (by simp [hidx'', hidxlen]) lvR
  -- the codomain at a value list of the telescope
  have hbodyval : ∀ θs, (𝕄).TeleVals ER ER.rules d.recLevels true cvR lvR
      (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs)
      Θ'' θs → ∀ is, (𝕄).interpList H H.rules d.nlevels true cv
        (ModelStructure.levelsVal lvR (Level.params d.nlevels))
        (Θ ++ (d.argTypes (A.drop (p + 1)) ++ d.params))
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps)
          (vs.drop (p + 1))) θs) idx = some is →
      (𝕄).interp ER ER.rules d.recLevels true cvR lvR
        (Θ'' ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
        (mkApp (bvar (Θ.length + A.length + k₀)) (idx'' ++ [ymk]))
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) θs) =
        (𝕄).appVals (us.getD k₀ ∅)
          (recApp V hV hVV d (ModelStructure.levelsVal lvR (Level.params d.nlevels))
            (vs.getD p ∅) θs :: is.reverse) := by
    intro θs hθs is his
    have hθH := (hcorr.teleVals θs).1 hθs
    have hθlen : θs.length = Θ.length := by rw [hθs.length, hΘ''len]
    have hρθ := SModel.envOfC_pushAll hER hKR hJU lvR hρ hΘ''Γ hθs
    -- the indices
    have hidxv : (𝕄).interpList ER ER.rules d.recLevels true cvR lvR
        (Θ'' ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) θs) idx'' = some is := by
      rw [hidx'', SModel.interpList_map_eq _ idx fun t ht ↦ by
        obtain ⟨Tt, htT⟩ := hidxH t ht
        exact ihTerm_transfer V hV hVV hEH hKH hER hKR hT hR hG hJU hJn hcvR hcv hp (hposidx t ht)
          htT hΘH hΔ hΔR hctxR hΘR hus hvs hθlen]
      exact his
    -- the recursive argument applied to its telescope
    have hy : (𝕄).interp ER ER.rules d.recLevels true cvR lvR
        (Θ'' ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)) ymk
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) θs) =
        some (recApp V hV hVV d (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (vs.getD p ∅) θs) := by
      obtain ⟨Ty, hyinf, hpf⟩ :=
        IndDecl.kyApp_proof_iff hER hKR hJU hDtyR hargsR hp hap hidxlen hΔ hctxR lvR
      by_cases hlev : d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0
      · rw [recApp, ite_eq_left hlev]
        exact SModel.interp_proof_eq hER hKR hSR hLR hJU _ (hpf.mpr hlev)
      · obtain ⟨g, hg⟩ := hval hlev
        have hjy : Θ.length + p <
            (Θ'' ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)).length := by
          simp [hΘ''len]; omega
        have hvars := SModel.interpList_varsFrom_of_envOfC hER hKR hJU lvR hΘ''Γ hρθ (k := 0)
          (n := Θ.length) (by simp [hΘ''len])
        simp only [Nat.add_zero] at hvars
        have hrev : (List.range Θ.length).reverse.map (fun i ↦ SModel.pushAll (M := 𝕄)
            (SModel.pushAll (M := 𝕄)
              (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) θs i) =
            θs.reverse := by
          rw [← hθlen]
          exact SModel.map_range_reverse_pushAll (M := 𝕄) _ θs
        rw [hrev] at hvars
        rw [SModel.interp_bvarApp hER hKR hJU lvR hΘ''Γ hρθ hjy hyinf (mt hpf.mp hlev) hvars,
          SModel.appList_eq_appVals, List.reverse_reverse]
        have hyv : SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
            (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) θs
            (Θ.length + p) = vs.getD p ∅ := by
          rw [SModel.pushAll_ge _ (by omega), SModel.pushAll_lt _ (by omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          simp only [Option.getD_some]
          congr 1
          omega
        rw [hyv, hg, SModel.appVals_lamTele _ hθH, recApp, ite_eq_right hlev,
          SModel.appVals_lamTele _ hθH, Option.getD_some]
    have hvals : (𝕄).interpList ER ER.rules d.recLevels true cvR lvR
        (Θ'' ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) θs) (idx'' ++ [ymk]) =
        some (is ++ [recApp V hV hVV d (ModelStructure.levelsVal lvR (Level.params d.nlevels))
          (vs.getD p ∅) θs]) := by
      rw [SModel.interpList_append, hidxv, Option.bind_some]
      simp only [SModel.interpList, hy, Option.bind_some, Option.map_some]
    rw [SModel.interp_bvarApp_of_type hER hKR hJU lvR hΘ''Γ hρθ hmotpos ⟨Db, mb, hbinf, hDb⟩
      hvals, SModel.appList_eq_appVals, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    congr 1
    rw [SModel.pushAll_ge _ (by omega), SModel.pushAll_ge _ (by omega),
      SModel.pushAll_lt _ (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]
    congr 1
    omega
  by_cases hel : d.elimLevel.eval lvR = 0
  · obtain ⟨rfl, hall⟩ := hIH.1 hel
    have hp' := hP.mpr hel
    obtain ⟨W, hW, h0⟩ := SModel.pis_mem_empty hER hKR hSR hLR hctxR hihK' hp' hTDR
      fun θs hθs ↦ by
        obtain ⟨is, his, W', hW', h0'⟩ := hall θs ((hcorr.teleVals θs).1 hθs)
        exact ⟨W', by rw [hbodyval θs hθs is his]; exact hW', h0'⟩
    refine ⟨W, hW, h0, fun hpW ↦ ?_⟩
    by_cases hΘe : Θ = []
    · subst hΘe
      obtain ⟨is, his, W', hW', -⟩ := hall [] trivial
      have h₁ := hbodyval [] trivial is his
      have hW₂ : (𝕄).interp ER ER.rules d.recLevels true cvR lvR
          (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)
          (mkApp (bvar (List.length ([] : List Term) + A.length + k₀)) (idx'' ++ [ymk]))
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us)
            vs) = some W := hW
      have h₂ : (𝕄).interp ER ER.rules d.recLevels true cvR lvR
          (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)
          (mkApp (bvar (List.length ([] : List Term) + A.length + k₀)) (idx'' ++ [ymk]))
          (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us)
            vs) = some W' := h₁.trans hW'
      rw [hW₂] at h₂
      obtain rfl := Option.some.inj h₂
      exact hCprop hel _ _ (by simp [SModel.interpList_length his, hidxlen]) hW'
    · have hΘ''ne : Θ'' ≠ [] := by
        intro h
        apply hΘe
        have := congrArg List.length h
        rw [hΘ''len] at this
        exact List.length_eq_zero_iff.1 this
      exact isProp_of_interp_pis V hV hVV hΘ''ne hW hpW
  · obtain ⟨f, rfl, hall⟩ := hIH.2 hel
    have hnp := mt hP.mp hel
    obtain ⟨W, hW, hmem⟩ := SModel.pis_mem_lamTele hER hKR hSR hLR hctxR f hihK' hnp hTDR
      fun θs hθs ↦ by
        obtain ⟨is, his, W', hW', hf⟩ := hall θs ((hcorr.teleVals θs).1 hθs)
        exact ⟨W', by rw [hbodyval θs hθs is his]; exact hW', hf⟩
    refine ⟨W, hW, ?_, fun hp'' ↦
      absurd ((KIsProp.pis_iff hER hKR hSR hLR hctxR hihK').mp hp'') hnp⟩
    rw [← hcorr.lamTele hTDH f]
    exact hmem

/-- The fields of the minor premise of the `k`-th constructor correspond to the constructor's
telescope read in the environment `H` of the family. -/
theorem fields_corr (hEH : H.ClosedTypes) (hKH : H.KTyped H.rules true)
    (hER : ER.ClosedTypes) (hKR : ER.KTyped ER.rules true)
    (hT : ∀ c x, H.type? c = some x → ER.type? c = some x)
    (hR : ∀ {t u}, H.rules.R t u → ER.rules.R t u) (hG : H.KGLe ER ER.rules)
    (hJU : SortJoin ER ER.rules d.recLevels true) (hJn : SortJoin ER ER.rules d.nlevels true)
    (hcvR : ∀ c x, H.type? c = some x → cvH c = cvR c) {A : List CtorArg}
    (hargsH : KWfCtx H H.rules d.nlevels true (d.argTypes A ++ d.params))
    (hargsR : KWfCtx ER ER.rules d.recLevels true (d.argTypes A ++ d.params))
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1)
    (hΔR : KWfCtx ER ER.rules d.recLevels true (Δ₁ ++ d.params))
    {ps us : List ZFSet.{u}} (hus : us.length = k₀ + 1) :
    SModel.TeleCorr (𝕄) ER ER.rules d.recLevels cvR lvR (Δ₁ ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) H H.rules d.nlevels cvH
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) d.params
      (SModel.pushAll (M := 𝕄) ρ₀ ps) true (liftTele (k₀ + 1) 0 (d.argTypes A)) (d.argTypes A) := by
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have h₁ := SModel.teleCorr_weakenMid (M := 𝕄) (cv := cvR) (lv := lvR) hER hKR hSR hLR hJU hΔR
    (ρ := SModel.pushAll (M := 𝕄) ρ₀ ps) (us := us) (by rw [hus, hΔ]) hargsR
  rw [hΔ] at h₁
  exact h₁.trans (SModel.teleCorr_transfer (M := 𝕄) hEH hKH hER hKR hT hR hG hJU hJn
    (Nat.le_add_right _ _) hcvR lvR hargsH)

/-- A term over the constructor's telescope, lifted into the body of the minor premise of the
`k`-th constructor, has the value it has in `H` at the values of the fields. -/
theorem minorTerm_transfer (hEH : H.ClosedTypes) (hKH : H.KTyped H.rules true)
    (hER : ER.ClosedTypes) (hKR : ER.KTyped ER.rules true)
    (hT : ∀ c x, H.type? c = some x → ER.type? c = some x)
    (hR : ∀ {t u}, H.rules.R t u → ER.rules.R t u) (hG : H.KGLe ER ER.rules)
    (hJU : SortJoin ER ER.rules d.recLevels true) (hJn : SortJoin ER ER.rules d.nlevels true)
    (hcvR : ∀ c x, H.type? c = some x → cvH c = cvR c) {A : List CtorArg} {t T : Term}
    (hargsH : KWfCtx H H.rules d.nlevels true (d.argTypes A ++ d.params))
    (htH : Chk H H.rules d.nlevels true (d.argTypes A ++ d.params) t T)
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1)
    (hΔR : KWfCtx ER ER.rules d.recLevels true (Δ₁ ++ d.params)) {ihsT : Ctx}
    (hctx : KWfCtx ER ER.rules d.recLevels true
      (ihsT ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params)))
    {ps us vs hs : List ZFSet.{u}} (hus : us.length = k₀ + 1) (hvs : vs.length = A.length)
    (hhs : hs.length = ihsT.length) :
    (𝕄).interp ER ER.rules d.recLevels true cvR lvR
      (ihsT ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
      ((t.liftN (k₀ + 1) A.length).liftN ihsT.length 0)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) hs) =
    (𝕄).interp H H.rules d.nlevels true cvH (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes A ++ d.params) t
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) := by
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  have htR : Chk ER ER.rules d.recLevels true (d.argTypes A ++ d.params) t T :=
    (Bidir.mono hT hR hG htH).monoU (U' := d.recLevels) (Nat.le_add_right _ _)
  have hargsR : KWfCtx ER ER.rules d.recLevels true (d.argTypes A ++ d.params) :=
    (KWfCtx.mono' hT hR hG hargsH).monoU (Nat.le_add_right _ _)
  -- the lift by the minor premises before it and the motive
  have h₁ := SModel.interp_weakenMid (M := 𝕄) (cv := cvR) (lv := lvR) hER hKR hSR hLR hJU htR
    hargsR Δ₁ hΔR (SModel.pushAll (M := 𝕄) ρ₀ ps) us vs (by rw [hus, hΔ])
    (by rw [hvs, IndDecl.argTypes_length])
  rw [hΔ, IndDecl.argTypes_length] at h₁
  -- the lift by the induction hypotheses
  have ht₁ := Chk.weakenMid hER htR Δ₁
  rw [hΔ, IndDecl.argTypes_length] at ht₁
  have hbase : KWfCtx ER ER.rules d.recLevels true
      (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params) := by
    simpa using hctx.drop ihsT.length
  have h₂ := SModel.interp_weakenMid (M := 𝕄) (cv := cvR) (lv := lvR) hER hKR hSR hLR hJU
    (Θ := []) (by simpa using ht₁) (by simpa using hbase) ihsT hctx
    (SModel.pushAll (M := 𝕄)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) hs [] hhs rfl
  -- the transfer from `H`
  have h₃ := SModel.interp_transfer (M := 𝕄) hEH hKH hER hKR hT hR hG hJU hJn
    (Nat.le_add_right _ _) hcvR lvR hargsH htH
    (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs)
  simp only [liftTele_nil, List.nil_append, List.length_nil] at h₂
  rw [← hhs]
  rw [show (𝕄).interp ER ER.rules d.recLevels true cvR lvR
      (ihsT ++ (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params))
      ((t.liftN (k₀ + 1) A.length).liftN hs.length 0)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) hs) =
      (𝕄).interp ER ER.rules d.recLevels true cvR lvR
      (liftTele (k₀ + 1) 0 (d.argTypes A) ++ Δ₁ ++ d.params) (t.liftN (k₀ + 1) A.length)
      (SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) from by
    rw [hhs]; exact h₂]
  rw [h₁, h₃]

/-- The body of the minor premise of the `k`-th constructor, `C t̄ (c p̄ ȳ)`, denotes, at
values of the fields and of the induction hypotheses, the motive's value applied to the values of
the result indices and to the constructor's application: its code, or `∅` for a family of
propositions. -/
theorem minorBody_val (hEH : H.ClosedTypes) (hKH : H.KTyped H.rules true)
    (hER : ER.ClosedTypes) (hKR : ER.KTyped ER.rules true)
    (hT : ∀ c x, H.type? c = some x → ER.type? c = some x)
    (hR : ∀ {t u}, H.rules.R t u → ER.rules.R t u) (hG : H.KGLe ER ER.rules)
    (hJU : SortJoin ER ER.rules d.recLevels true) (hJn : SortJoin ER ER.rules d.nlevels true)
    (hcvR : ∀ c x, H.type? c = some x → cvH c = cvR c)
    (hDtyR : ER.type? d.name = some (d.nlevels, d.familyType))
    {k : Nat} (hk : k < d.ctors.length)
    (hcR : ER.type? (d.ctors[k]).name = some (d.nlevels, d.ctorType d.ctors[k]))
    (hclw : (d.ctorType d.ctors[k]).LevelWF d.nlevels)
    (hcKR : KType ER ER.rules d.recLevels true [] (d.ctorType d.ctors[k]))
    (hcvc : cvR (d.ctors[k]).name (ModelStructure.levelsVal lvR (Level.params d.nlevels)) =
      ctorVal V hV hVV H d (ModelStructure.levelsVal lvR (Level.params d.nlevels)) cvH k d.ctors[k])
    (hargsH : KWfCtx H H.rules d.nlevels true (d.argTypes (d.ctors[k]).args ++ d.params))
    (hidxH : ∀ t ∈ (d.ctors[k]).indices, ∃ T,
      Chk H H.rules d.nlevels true (d.argTypes (d.ctors[k]).args ++ d.params) t T)
    (hidxlen : (d.ctors[k]).indices.length = d.indices.length)
    {Δ₁ : Ctx} (hΔ : Δ₁.length = k + 1) (hΔR : KWfCtx ER ER.rules d.recLevels true (Δ₁ ++ d.params))
    (hctx : KWfCtx ER ER.rules d.recLevels true (IndDecl.ihTele d.ctors[k] k ++
      (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++ Δ₁ ++ d.params)))
    (hbodyK : KType ER ER.rules d.recLevels true (IndDecl.ihTele d.ctors[k] k ++
      (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++ Δ₁ ++ d.params))
      (d.minorBody d.ctors[k] k))
    {ps us vs hs : List ZFSet.{u}} (hus : us.length = k + 1)
    (hvs : vs.length = (d.ctors[k]).args.length)
    (hhs : hs.length = (IndDecl.ihTele d.ctors[k] k).length)
    (hρ : SModel.EnvOfC (𝕄) ER d.recLevels true cvR lvR (IndDecl.ihTele d.ctors[k] k ++
      (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++ Δ₁ ++ d.params))
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) hs))
    (hpslen : ps.length = d.params.length)
    (hTV : (𝕄).TeleVals H H.rules d.nlevels true cvH
      (ModelStructure.levelsVal lvR (Level.params d.nlevels)) [] ρ₀
      (d.argTypes (d.ctors[k]).args ++ d.params) (vs ++ ps))
    {is : List ZFSet.{u}}
    (his : (𝕄).interpList H H.rules d.nlevels true cvH
      (ModelStructure.levelsVal lvR (Level.params d.nlevels))
      (d.argTypes (d.ctors[k]).args ++ d.params)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) vs) (d.ctors[k]).indices = some is) :
    (𝕄).interp ER ER.rules d.recLevels true cvR lvR (IndDecl.ihTele d.ctors[k] k ++
      (liftTele (k + 1) 0 (d.argTypes (d.ctors[k]).args) ++ Δ₁ ++ d.params))
      (d.minorBody d.ctors[k] k)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
        (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) hs) =
      (𝕄).appVals (us.getD k ∅)
        ((if d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 then ∅
          else ctorCode k vs) :: is.reverse) := by
  have hSR : ER.rules.Stable := Env.rules_stable ER
  have hLR : ER.rules.LevelCompat := Env.rules_levelCompat ER
  set c := d.ctors[k] with hcdef
  set Q := (IndDecl.ihTele c k).length with hQ
  set m := c.args.length with hm
  set ρE := SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄)
    (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs) hs with hρE
  set Γm := IndDecl.ihTele c k ++ (liftTele (k + 1) 0 (d.argTypes c.args) ++ Δ₁ ++ d.params)
    with hΓm
  have hmlen : (d.argTypes c.args).length = m := by rw [IndDecl.argTypes_length]
  have hΓmlen : Γm.length = Q + m + (k + 1) + d.params.length := by
    simp [hΓm, hΔ, hQ, hm]; omega
  -- the result indices
  have hidxv : (𝕄).interpList ER ER.rules d.recLevels true cvR lvR Γm ρE
      (c.indices.map (fun t ↦ (t.liftN (k + 1) m).liftN Q 0)) = some is := by
    rw [SModel.interpList_map_eq _ c.indices fun t ht ↦ by
      obtain ⟨Tt, htT⟩ := hidxH t ht
      exact minorTerm_transfer V hV hVV hEH hKH hER hKR hT hR hG hJU hJn hcvR hargsH htT hΔ hΔR hctx
        hus hvs hhs]
    exact his
  -- the constructor's application
  have hls : ∀ l ∈ Level.params d.nlevels, l.WF d.recLevels :=
    fun l hl ↦ (Level.params_wf _ l hl).mono (Nat.le_add_right _ _)
  obtain ⟨Tc, hctorInf, hpf⟩ := IndDecl.kctorApp_facts hER hKR hJU hDtyR hcR hclw hcKR hidxlen
    hΔ (ihs := IndDecl.ihTele c k) (by simpa [hΓm, List.append_assoc] using hctx) hls lvR
  have hvarsP : (𝕄).interpList ER ER.rules d.recLevels true cvR lvR Γm ρE
      (varsFrom (m + (k + 1) + Q) d.params.length) = some ps.reverse := by
    rw [SModel.interpList_varsFrom_of_envOfC hER hKR hJU lvR hctx hρ (by rw [hΓmlen]; omega)]
    congr 1
    rw [← hpslen, ← SModel.map_range_reverse_pushAll (M := 𝕄) ρ₀ ps]
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_reverse, List.mem_range] at hi
    rw [hρE, SModel.pushAll_ge _ (by omega), SModel.pushAll_ge _ (by omega),
      SModel.pushAll_ge _ (by omega)]
    congr 1
    omega
  have hvarsF : (𝕄).interpList ER ER.rules d.recLevels true cvR lvR Γm ρE (varsFrom Q m) =
      some vs.reverse := by
    rw [SModel.interpList_varsFrom_of_envOfC hER hKR hJU lvR hctx hρ (by rw [hΓmlen]; omega)]
    congr 1
    rw [← hvs, ← SModel.map_range_reverse_pushAll (M := 𝕄)
      (SModel.pushAll (M := 𝕄) (SModel.pushAll (M := 𝕄) ρ₀ ps) us) vs]
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_reverse, List.mem_range] at hi
    rw [hρE, SModel.pushAll_ge _ (by omega)]
    congr 1
    omega
  have hctorv : (𝕄).interp ER ER.rules d.recLevels true cvR lvR Γm
      (mkApp (const c.name (Level.params d.nlevels))
        (varsFrom (Q + m + (k + 1)) d.params.length ++ varsFrom Q m)) ρE =
      some (if d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 then ∅
        else ctorCode k vs) := by
    rw [show Q + m + (k + 1) = m + (k + 1) + Q by omega]
    have hctorInf' : Inf ER ER.rules d.recLevels true Γm
        (mkApp (const c.name (Level.params d.nlevels))
          (varsFrom (m + (k + 1) + Q) d.params.length ++ varsFrom Q m)) Tc := by
      simpa [hΓm, List.append_assoc] using hctorInf
    have hpf' : KIsProof ER ER.rules d.recLevels true lvR Γm
        (mkApp (const c.name (Level.params d.nlevels))
          (varsFrom (m + (k + 1) + Q) d.params.length ++ varsFrom Q m)) ↔
        d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 := by
      simpa [hΓm, List.append_assoc] using hpf
    by_cases hlev : d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0
    · rw [ite_eq_left hlev]
      exact SModel.interp_proof_eq hER hKR hSR hLR hJU _ (hpf'.mpr hlev)
    · rw [ite_eq_right hlev]
      have hnp := mt hpf'.mp hlev
      have hhead : ¬ KIsProof ER ER.rules d.recLevels true lvR Γm
          (const c.name (Level.params d.nlevels)) := fun h ↦
        hnp ((KIsProof.mkApp_iff hER hKR hSR hLR hJU hctx hctorInf').mpr h)
      rw [SModel.interp_mkApp fun i _ _ ↦
        KIsProof.not_mkApp_take hER hKR hSR hLR hJU hctx hctorInf' hhead i]
      simp only [SModel.interp, SModel.ifProof_neg hhead, Option.bind_some]
      rw [SModel.interpList_append, hvarsP, Option.bind_some, hvarsF, Option.map_some,
        Option.bind_some, hcvc, SModel.appList_eq_appVals, List.reverse_append,
        List.reverse_reverse, List.reverse_reverse, ctorVal, ite_eq_right hlev,
        SModel.appVals_lamTele _ hTV, List.take_left' (by rw [hvs])]
  -- the motive applied
  have hvals : (𝕄).interpList ER ER.rules d.recLevels true cvR lvR Γm ρE
      (c.indices.map (fun t ↦ (t.liftN (k + 1) m).liftN Q 0) ++
        [mkApp (const c.name (Level.params d.nlevels))
          (varsFrom (Q + m + (k + 1)) d.params.length ++ varsFrom Q m)]) =
      some (is ++ [if d.level.eval (ModelStructure.levelsVal lvR (Level.params d.nlevels)) = 0 then
        ∅ else ctorCode k vs]) := by
    rw [SModel.interpList_append, hidxv, Option.bind_some]
    simp only [SModel.interpList, hctorv, Option.bind_some, Option.map_some]
  have hj : Q + m + k < Γm.length := by rw [hΓmlen]; omega
  have hbody : d.minorBody c k = mkApp (bvar (Q + m + k))
      (c.indices.map (fun t ↦ (t.liftN (k + 1) m).liftN Q 0) ++
        [mkApp (const c.name (Level.params d.nlevels))
          (varsFrom (Q + m + (k + 1)) d.params.length ++ varsFrom Q m)]) := rfl
  rw [hbody] at hbodyK ⊢
  rw [SModel.interp_bvarApp_of_type hER hKR hJU lvR hctx hρ hj hbodyK hvals,
    SModel.appList_eq_appVals, List.reverse_append, List.reverse_singleton,
    List.singleton_append]
  congr 1
  rw [hρE, SModel.pushAll_ge _ (by omega), SModel.pushAll_ge _ (by omega),
    SModel.pushAll_lt _ (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  congr 1
  omega

end Minor

end SSet

end Eigenius
