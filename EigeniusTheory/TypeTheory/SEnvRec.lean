module

public import EigeniusTheory.TypeTheory.SEnvInd
public import EigeniusTheory.TypeTheory.SEnvKG

/-!
# The model of an inductive declaration: the recursor

Chapter 2, Section 2.9.3 (the inductive families of the stratified model, the model of an
environment).

The recursor's value (`recVal`) interprets the recursor's telescope under the valuation of the
constants that also values the recursor. In the environment of the family and its constructors
as axioms (`IndDecl.ctorEnv`), which does not declare the recursor, the recursor's type is a type
of K₁ (`IndDecl.krecType_sort_of`), so its telescope does not mention the recursor
(`recTele_free`), and the value is the same under every valuation that differs only at the
recursor (`recVal_cv_congr`); the telescope is defined there by validity in the model of that
environment (`recTele_defined`). The model of the environment extended by the declaration values
the recursor by `recVal` (`EnvData.ind`), with the settings of `RecSetting` at every valuation of
the recursor's levels, so that the rules `ι` are sound (`RecSetting.iota_sound`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-- A declaration with fresh, distinct names is in force in the environment it extends. -/
theorem Env.inForce_ind {E : Env} {d : IndDecl} (hfresh : ∀ c ∈ d.names, E.find? c = none) :
    (E ++ [Decl.ind d]).InForce d := by
  refine ⟨Env.find?_append_singleton_new (hfresh _ (by simp [IndDecl.names]))
      (by simp [Decl.names, IndDecl.names]),
    Env.find?_append_singleton_new (hfresh _ (by simp [IndDecl.names]))
      (by simp [Decl.names, IndDecl.names]), fun c hc ↦ ?_⟩
  exact Env.find?_append_singleton_new (hfresh _ (by simp [IndDecl.names, List.mem_map_of_mem hc]))
    (by simp [Decl.names, IndDecl.names, List.mem_map_of_mem hc])

namespace IndDecl

variable {d : IndDecl} {E : Env}

/-- The recursor is not declared in the environment of the constructors. -/
theorem ctorEnv_find?_rec (hfresh : ∀ c ∈ d.names, E.find? c = none) (hdist : d.NamesDistinct) :
    (d.ctorEnv E).find? d.recName = none := by
  obtain ⟨-, hR, -, hDR⟩ := hdist.ctors
  unfold IndDecl.ctorEnv
  rw [Env.find?_append_eq]
  have h₁ : (d.withFamily E).find? d.recName = none := by
    unfold IndDecl.withFamily
    rw [Env.find?_append_singleton, hfresh _ (by simp [IndDecl.names]), Option.none_or]
    have : d.recName ∉ (Decl.ax d.name d.nlevels d.familyType).names := by
      simp only [Decl.names, List.mem_singleton]
      exact fun h ↦ hDR h.symm
    rw [ite_eq_right this]
  rw [h₁, Option.none_or, ctorAxioms]
  exact find?_ctorAxioms_none hR

/-- The recursor's type is a type of K₁ in the environment of the constructors. -/
theorem ctorEnv_recType (hW : (E ++ [Decl.ind d]).WF) (hKC : (E ++ [Decl.ind d]).KChecked) :
    KType (d.ctorEnv E) (d.ctorEnv E).rules d.recLevels true [] d.recType := by
  obtain ⟨hW₀, hfresh⟩ := hW.init
  obtain ⟨hdist, -⟩ := hW.ind_inv
  obtain ⟨hW₂, -⟩ := ctorEnv_wf hW hKC
  exact krecType_sort_of hW₀.closedTypes hfresh hKC.ind_inv.family hKC.ind_inv.ctors
    hW₂.closedTypes (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append
    fun c hc ↦ ctorEnv_type?_ctor hfresh hdist hc

/-- The recursor's telescope is well formed in the environment of the constructors. -/
theorem ctorEnv_recTele (hW : (E ++ [Decl.ind d]).WF) (hKC : (E ++ [Decl.ind d]).KChecked) :
    KWfCtx (d.ctorEnv E) (d.ctorEnv E).rules d.recLevels true d.recTele := by
  have h := ctorEnv_recType hW hKC
  rw [recType_eq] at h
  simpa using (KType.pis_inv .nil h).1

/-- The recursor's telescope does not mention the recursor. -/
theorem recTele_free (hW : (E ++ [Decl.ind d]).WF) (hKC : (E ++ [Decl.ind d]).KChecked) :
    ∀ A ∈ d.recTele, ¬ Mentions d.recName A.erase := by
  intro A hA hm
  obtain ⟨x, hx⟩ := (ctorEnv_recTele hW hKC).mentions A hA d.recName (Term.mentions_of_erase hm)
  simp [Env.type?, ctorEnv_find?_rec hW.init.2 hW.ind_inv.1] at hx

/-- A declaration checked by the kernel over a well-formed environment is closed. -/
theorem closed_of_kchecked (hW : (E ++ [Decl.ind d]).WF) (hKC : (E ++ [Decl.ind d]).KChecked) :
    d.Closed :=
  closed_of_ktyped hW.init.1.closedTypes (hKC.ind_inv.family.sound_sort hW.init.1.closedTypes
    E.rules_stable E.rules_levelCompat .empty) hKC.ind_inv.ctors

/-- The parameters are well formed in the environment of the family. -/
theorem params_wf_withFamily (hKC : (E ++ [Decl.ind d]).KChecked) :
    KWfCtx (d.withFamily E) (d.withFamily E).rules d.nlevels true d.params := by
  have := (famTele_wf hKC.ind_inv.family).drop d.indices.length
  rw [List.drop_left] at this
  exact KWfCtx.mono' (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append this

end IndDecl

namespace SSet

variable {V : Nat → ZFSet.{u}} {hV : ∀ n, IsGrothendieck (V n)} {hVV : ∀ n, V n ∈ V (n + 1)}

local notation "𝕄" => model V hV hVV

/-- The recursor's value depends on the valuation of the constants only off the recursor, when
its telescope does not mention it. -/
theorem recVal_cv_congr {H ER : Env} {d : IndDecl} {cv cvR cvR' : Name → (Nat → Nat) → ZFSet.{u}}
    {lvR : Nat → Nat} (hfree : ∀ A ∈ d.recTele, ¬ Mentions d.recName A.erase)
    (h : ∀ c, c ≠ d.recName → cvR c = cvR' c) :
    recVal V hV hVV H ER d cv cvR lvR = recVal V hV hVV H ER d cv cvR' lvR := by
  unfold recVal
  split_ifs
  · rfl
  · have hsame : SModel.TeleSame (𝕄) ER ER.rules d.recLevels cvR ER ER.rules d.recLevels cvR'
        true lvR [] d.recTele :=
      SModel.teleSame_cv (Env.rules_stable ER) (Env.rules_levelCompat ER) fun A hA c hc ↦
        h c fun hcr ↦ hfree A hA (hcr ▸ hc)
    exact hsame.lamTele _

section Step

variable {E : Env} {d : IndDecl} (D : EnvData V hV hVV E) (hW : (E ++ [Decl.ind d]).WF)
  (hKC : (E ++ [Decl.ind d]).KChecked) (hω : ZFSet.omega ∈ V 0)

/-- The valuation of the environment extended by the declaration: the recursor denotes its value
`recVal`, read under the valuation of the environment of the constructors, and the other
constants denote their values in the model of that environment. -/
noncomputable def indCv : Name → (Nat → Nat) → ZFSet.{u} := fun c ↦
  if c = d.recName then fun lvR ↦ recVal V hV hVV (d.withFamily E) (E ++ [Decl.ind d]) d D.cv
    (ctorData D hW hKC hω).cv lvR
  else (ctorData D hW hKC hω).cv c

theorem indCv_of_ne {c : Name} (hc : c ≠ d.recName) :
    indCv D hW hKC hω c = (ctorData D hW hKC hω).cv c := by
  simp [indCv, hc]

/-- The recursor denotes its value under the valuation of the extended environment. -/
theorem indCv_rec (lvR : Nat → Nat) :
    indCv D hW hKC hω d.recName lvR =
      recVal V hV hVV (d.withFamily E) (E ++ [Decl.ind d]) d D.cv (indCv D hW hKC hω) lvR := by
  simp only [indCv, ite_true]
  exact recVal_cv_congr (IndDecl.recTele_free hW hKC) fun c hc ↦ (indCv_of_ne D hW hKC hω hc).symm

theorem indCv_agree_ctorEnv :
    ∀ c x, (d.ctorEnv E).type? c = some x → (ctorData D hW hKC hω).cv c = indCv D hW hKC hω c :=
  fun c _ hc ↦ (indCv_of_ne D hW hKC hω fun h ↦ by
    subst h
    simp [Env.type?, IndDecl.ctorEnv_find?_rec hW.init.2 hW.ind_inv.1] at hc).symm

theorem indCv_agree_withFamily :
    ∀ c x, (d.withFamily E).type? c = some x → (famData D hW hKC hω).cv c = indCv D hW hKC hω c :=
  fun c x hc ↦ (ctorCv_agree_withFamily D hW hKC hω c x hc).trans
    (indCv_agree_ctorEnv D hW hKC hω c x (Env.type?_append hc))

theorem indCv_agree_E : ∀ c x, E.type? c = some x → D.cv c = indCv D hW hKC hω c := by
  intro c x hc
  have hne : c ≠ d.name := by
    rintro rfl
    simp [Env.type?, hW.init.2 d.name (by simp [Decl.names, IndDecl.names])] at hc
  rw [← indCv_agree_withFamily D hW hKC hω c x (Env.type?_append hc)]
  simp [famData_cv, hne]

/-- The recursor's telescope is defined in the extended environment, at every valuation of the
recursor's levels: by validity in the model of the environment of the constructors, which does
not declare the recursor, read in the extension. -/
theorem recTele_defined (lvR : Nat → Nat) :
    (𝕄).TeleDefined (E ++ [Decl.ind d]) (E ++ [Decl.ind d]).rules d.recLevels true
      (indCv D hW hKC hω) lvR [] ρ₀ d.recTele := by
  obtain ⟨hW₂, hKC₂⟩ := IndDecl.ctorEnv_wf hW hKC
  have hK₂ := hKC₂.ktyped hW₂
  let EM₂ := (ctorData D hW hKC hω).model hW₂ hKC₂ d.recLevels
  have hTele := IndDecl.ctorEnv_recTele hW hKC
  have hTD := SEnvModel.teleDefined hW₂ (Env.AnnotatedBy.refl hW₂ hK₂) hK₂
    (hKC₂.ktypedBodies hW₂) (hKC₂.kindWf hW₂) EM₂ lvR (EM₂.envOf_nil lvR ρ₀)
    (Δ := d.recTele) (by simpa using hTele)
  have hsame := SModel.teleSame_envWeak hW₂.closedTypes hK₂ (Env.rules_stable _)
    (Env.rules_levelCompat _) (IndDecl.ctorEnv_type?_le hW.init.2 hW.ind_inv.1)
    IndDecl.ctorEnv_rules_le IndDecl.ctorEnv_kgLe hW.closedTypes (hKC.ktyped hW)
      (Env.rules_stable _)
    (Env.rules_levelCompat _) (hKC.sortJoin hW _) (M := 𝕄) (cv := (ctorData D hW hKC hω).cv)
    (cv' := indCv D hW hKC hω) (indCv_agree_ctorEnv D hW hKC hω) lvR (Γ := [])
    (by simpa using hTele)
  exact hsame.teleDefined.1 hTD

/-- The settings of the recursor's semantics at a valuation of its levels. -/
noncomputable def recSetting (lvR : Nat → Nat) :
    RecSetting V hV hVV (d.withFamily E) (E ++ [Decl.ind d]) d D.cv (indCv D hW hKC hω) lvR where
  EM := (famData D hW hKC hω).model (IndDecl.withFamily_wf hW hKC)
    (IndDecl.withFamily_kchecked hKC) d.nlevels
  wfH := IndDecl.withFamily_wf hW hKC
  ktH := (IndDecl.withFamily_kchecked hKC).ktyped (IndDecl.withFamily_wf hW hKC)
  kbH := (IndDecl.withFamily_kchecked hKC).ktypedBodies (IndDecl.withFamily_wf hW hKC)
  kiH := (IndDecl.withFamily_kchecked hKC).kindWf (IndDecl.withFamily_wf hW hKC)
  cv_ne c hc := by simp [famData_cv, hc]
  cv_D := by simp [famData_cv, levelsVal_params_idem]
  dty := IndDecl.withFamily_type?_name (hW.init.2 _ (by simp [Decl.names, IndDecl.names]))
  famFree := famFree hW hKC
  defI := defI D hW hKC _
  fibSet ps hps is := (fib_mem D hW hKC hω (levelsVal_params_idem lvR d.nlevels)
    ((params_teleVals_iff hW hKC (cv₁ := (famData D hW hKC hω).cv) (cv₂ := D.cv)
      (fun c hc ↦ by simp [famData_cv, hc]) _ ps).1 hps) is).2
  pos := hW.ind_inv.2.positive
  nondep := hW.ind_inv.2.nondep
  ctors k hk := hKC.ind_inv.ctors _ (List.getElem_mem hk)
  ctorK k hk := IndDecl.KCtorTyped.ctorType_ktype_withFamily hW.init.1.closedTypes hW.init.2
    hKC.ind_inv.family (hKC.ind_inv.ctors _ (List.getElem_mem hk))
  ctorLW k hk := ((hKC.kindWf hW) d (Env.inForce_ind hW.init.2)
    (IndDecl.closed_of_kchecked hW hKC) hW.ind_inv.1).2.2.1 _ (List.getElem_mem hk)
  paramsH := IndDecl.params_wf_withFamily hKC
  closedR := hW.closedTypes
  ktR := hKC.ktyped hW
  joinU := hKC.sortJoin hW _
  joinN := hKC.sortJoin hW _
  typeLe := Env.withFamily_type?_le
  rulesLe := Env.withFamily_rules_le
  kgLe := Env.withFamily_kgLe
  cv_R := indCv_agree_withFamily D hW hKC hω
  dtyR := Env.type?_ind_name hW.init.2
  rtyR := Env.type?_rec_of_inForce (Env.inForce_ind hW.init.2) hW.ind_inv.1
  closed := IndDecl.closed_of_kchecked hW hKC
  recLW := ((hKC.kindWf hW) d (Env.inForce_ind hW.init.2) (IndDecl.closed_of_kchecked hW hKC)
    hW.ind_inv.1).2.1
  famLW := ((hKC.kindWf hW) d (Env.inForce_ind hW.init.2) (IndDecl.closed_of_kchecked hW hKC)
    hW.ind_inv.1).1
  ctyR k hk := Env.type?_ind_ctor hW.init.2 hW.ind_inv.1 (List.getElem_mem hk)
  cv_c k hk := by
    obtain ⟨-, hR, hnd, -⟩ := hW.ind_inv.1.ctors
    have hne : (d.ctors[k]).name ≠ d.recName := fun h ↦ hR (h ▸ List.mem_map_of_mem
      (List.getElem_mem hk))
    rw [indCv_of_ne D hW hKC hω hne, ctorData_cv, ctorCv_ctor hnd hk]
    simp only [levelsVal_params_idem]
    rfl
  recK := hKC.ktyped hW _ _ _ (Env.type?_rec_of_inForce (Env.inForce_ind hW.init.2)
    hW.ind_inv.1)

/-- The semantics of the recursor of the new declaration. -/
noncomputable def indIota : IotaData V hV hVV (E ++ [Decl.ind d]) (indCv D hW hKC hω) d where
  H := d.withFamily E
  ER := E ++ [Decl.ind d]
  cvH := D.cv
  cvR := indCv D hW hKC hω
  R := recSetting D hW hKC hω
  tele := recTele_defined D hW hKC hω
  recEq := indCv_rec D hW hKC hω
  elim := hKC.ind_inv.elim
  typeLe _ _ h := h
  rulesLe h := h
  kgLe := Env.KGLe.refl
  cvEq _ _ _ := rfl

open Classical in
/-- The model of the environment extended by an inductive declaration that the kernel checks:
the family denotes its code, each constructor its value, and the recursor its value `recVal`. -/
noncomputable def EnvData.ind : EnvData V hV hVV (E ++ [Decl.ind d]) where
  cv := indCv D hW hKC hω
  const_mem {c n' A'} hc lv ρ := by
    obtain ⟨hW₀, hfresh⟩ := hW.init
    obtain ⟨hdist, -⟩ := hW.ind_inv
    have hKC₀ := hKC.init
    have hK₀ := hKC₀.ktyped hW₀
    have hK := hKC.ktyped hW
    have hWH := IndDecl.withFamily_wf hW hKC
    have hKCH := IndDecl.withFamily_kchecked hKC
    have hKH := hKCH.ktyped hWH
    obtain ⟨hW₂, hKC₂⟩ := IndDecl.ctorEnv_wf hW hKC
    have hK₂ := hKC₂.ktyped hW₂
    rcases Env.type?_append_singleton hc with hcE | ⟨-, -, hx⟩
    · exact constMem_extend hW₀.closedTypes hK₀ (fun _ _ ↦ Env.type?_append) Env.rules_append
        Env.KGLe.append hW.closedTypes hK (hKC.sortJoin hW) (indCv_agree_E D hW hKC hω)
        (fun _ ↦ congrFun (indCv_agree_E D hW hKC hω _ _ hcE) _) (hK₀ _ _ _ hcE)
        (D.const_mem hcE lv ρ)
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx with h₁ h₂
      · -- the family
        cases hx
        subst h₁
        have hcH := IndDecl.withFamily_type?_name (d := d) (E := E)
          (hfresh _ (by simp [Decl.names, IndDecl.names]))
        exact constMem_extend hWH.closedTypes hKH Env.withFamily_type?_le Env.withFamily_rules_le
          Env.withFamily_kgLe hW.closedTypes hK (hKC.sortJoin hW)
          (indCv_agree_withFamily D hW hKC hω)
            (fun _ ↦ congrFun (indCv_agree_withFamily D hW hKC hω _ _ hcH) _) (hKH _ _ _ hcH)
          ((famData D hW hKC hω).const_mem hcH lv ρ)
      · -- the recursor
        cases hx
        subst h₂
        have hR := recSetting D hW hKC hω lv
        obtain ⟨w, hw, hmem⟩ := hR.recVal_mem (recTele_defined D hW hKC hω lv) fun hl ↦
          (hKC.ind_inv.elim hl).imp_right IndDecl.KForcedSubsingleton.subsingleton
        have hcl : d.recType.Closed := hW.closedTypes _ _ _ hc
        refine ⟨w, (interp_closed_env hcl ρ ρ₀).trans hw, ?_, fun hp ↦ ?_⟩
        · rw [indCv_rec]
          exact hmem
        · rw [IndDecl.recType_eq] at hw hp
          exact isProp_of_interp_pis V hV hVV (by simp [IndDecl.recTele]) hw hp
      · -- a constructor
        obtain ⟨k, hk, hkx⟩ := Option.map_eq_some_iff.1 hx
        cases hkx
        have hkmem : k ∈ d.ctors := List.mem_of_find?_eq_some hk
        have hkn : k.name = c := by simpa using List.find?_some hk
        subst hkn
        have hc₂ := IndDecl.ctorEnv_type?_ctor hfresh hdist hkmem
        exact constMem_extend hW₂.closedTypes hK₂ (IndDecl.ctorEnv_type?_le hfresh hdist)
          IndDecl.ctorEnv_rules_le IndDecl.ctorEnv_kgLe hW.closedTypes hK (hKC.sortJoin hW)
          (indCv_agree_ctorEnv D hW hKC hω)
          (fun _ ↦ congrFun (indCv_agree_ctorEnv D hW hKC hω _ _ hc₂) _) (hK₂ _ _ _ hc₂)
          ((ctorData D hW hKC hω).const_mem hc₂ lv ρ)
  body_val {c n' A' body} hc lv ρ := by
    obtain ⟨hW₀, hfresh⟩ := hW.init
    have hKC₀ := hKC.init
    have hK₀ := hKC₀.ktyped hW₀
    rw [Env.find?_append_singleton] at hc
    cases hf : E.find? c with
    | some y =>
      rw [hf] at hc
      have hc' : E.find? c = some (.defn c n' A' body true) := hf.trans hc
      have hty : E.type? c = some (n', A') := Env.type?_of_find? hc'
      rw [← congrFun (indCv_agree_E D hW hKC hω _ _ hty) lv]
      exact bodyVal_extend hW₀.closedTypes hK₀ (fun _ _ ↦ Env.type?_append) Env.rules_append
        Env.KGLe.append hW.closedTypes (hKC.ktyped hW) (hKC.sortJoin hW) (indCv_agree_E D hW hKC hω)
        (hKC₀.ktypedBodies hW₀ _ _ _ _ hc') (D.body_val hc' lv ρ)
    | none =>
      rw [hf, Option.none_or] at hc
      split_ifs at hc
      cases hc
  iota d' hd' := by
    by_cases h : E.InForce d'
    · exact (D.iota d' h).extend (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append
        (indCv_agree_E D hW hKC hω)
    · obtain rfl : d = d' := by
        rcases Env.inForce_append_singleton hW.init.2 hd' with h' | h'
        · exact absurd h' h
        · exact Decl.ind.inj h'
      exact indIota D hW hKC hω
  kg_ent := kgEnt_extend (Env.kgLe_init fun _ h ↦ by cases h) (indCv_agree_E D hW hKC hω) D.kg_ent
  kg_anc := kgAnc_extend (Env.kgLe_init fun _ h ↦ by cases h) (indCv_agree_E D hW hKC hω) D.kg_anc
  kg_join := kgJoin_extend (Env.kgLe_init fun _ h ↦ by cases h) (indCv_agree_E D hW hKC hω)
    D.kg_join
  kg_sing := kgSing_extend (Env.kgLe_init fun _ h ↦ by cases h) (indCv_agree_E D hW hKC hω)
    D.kg_sing
  kg_cls_sub_set := kgClsSubSet_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (indCv_agree_E D hW hKC hω) D.kg_cls_sub_set
  kg_cls_mem := kgClsMem_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (indCv_agree_E D hW hKC hω) D.kg_cls_mem
  kg_cls_ent := kgClsEnt_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (indCv_agree_E D hW hKC hω) D.kg_cls_ent
  kg_ref := kgRef_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (indCv_agree_E D hW hKC hω) D.kg_ref

end Step

/-! ### The model of an environment -/

variable (V hV hVV) in
/-- The axioms of an environment have values in the set-theoretic model: in every model of the
declarations before an axiom, its type has an element at every valuation of its levels, a
proposition's element where the type is one. -/
def AxiomsInhabited (E : Env) : Prop :=
  ∀ (E₀ E₁ : Env) (c : Name) (n : Nat) (A : Term), E = E₀ ++ Decl.ax c n A :: E₁ →
    ∀ D : EnvData V hV hVV E₀, ∃ val : (Nat → Nat) → ZFSet.{u},
      ∀ (lv : Nat → Nat) (ρ : Nat → ZFSet.{u}), ∃ w,
        (𝕄).interp E₀ E₀.rules n true D.cv lv [] A ρ = some w ∧ val lv ∈ (𝕄).El w ∧
        (KIsProp E₀ E₀.rules n true lv [] A → (𝕄).IsProp w)

theorem AxiomsInhabited.init {E : Env} {x : Decl} (h : AxiomsInhabited V hV hVV (E ++ [x])) :
    AxiomsInhabited V hV hVV E := fun E₀ E₁ c n A hE D ↦
  h E₀ (E₁ ++ [x]) c n A (by rw [hE]; simp) D

/-- An environment without axioms has values for its axioms. -/
theorem axiomsInhabited_of_noAx {E : Env} (h : ∀ c n A, Decl.ax c n A ∉ E) :
    AxiomsInhabited V hV hVV E := fun E₀ E₁ c n A hE ↦
  absurd (by rw [hE]; simp) (h c n A)

/-- The model of a well-formed environment whose declarations the kernel checks, each over the
declarations before it, where the axioms have values: by induction on the declarations, with the
steps `EnvData.ax`, `EnvData.defn`, `EnvData.ind`, and `EnvData.kg`. The universes of the chain
lie above `ω`. -/
theorem envData_nonempty (hω : ZFSet.omega ∈ V 0) {E : Env} (hKC : E.KChecked) (hW : E.WF)
    (hax : AxiomsInhabited V hV hVV E) : Nonempty (EnvData V hV hVV E) := by
  induction hKC with
  | empty => exact ⟨EnvData.nil⟩
  | @ax E c n A hE hA ih =>
    obtain ⟨D⟩ := ih hW.init.1 hax.init
    obtain ⟨val, hval⟩ := hax E [] c n A rfl D
    exact ⟨D.ax hW (Env.KChecked.ax hE hA) val hval⟩
  | defn hE hA ht ih =>
    obtain ⟨D⟩ := ih hW.init.1 hax.init
    exact ⟨D.defn hW (Env.KChecked.defn hE hA ht)⟩
  | ind hE hd ih =>
    obtain ⟨D⟩ := ih hW.init.1 hax.init
    exact ⟨EnvData.ind D hW (Env.KChecked.ind hE hd) hω⟩
  | kg hE ih =>
    obtain ⟨D⟩ := ih hW.init.1 hax.init
    exact ⟨D.kg hW (Env.KChecked.kg hE)⟩

end SSet

end Eigenius
