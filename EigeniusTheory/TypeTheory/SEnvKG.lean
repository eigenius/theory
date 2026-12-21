module

public import EigeniusTheory.TypeTheory.SEnvData

/-!
# The model of a class system

Chapter 5, Section 5.9 (`thm:kg-model`), for the class system of a knowledge graph.

The model of an environment extends by a class system (`SSet.EnvData.kg`): a resource denotes its
code, the number of its position among the resources (`SSet.resCode`), `Entity` the set of the codes
of the resources (`SSet.entCode`), and a class the set of the codes of its members, the resources
whose type lies below it along `⊑*` (`SSet.classCode`). These sets are finite sets of finite sets
and lie in every universe of the chain. Rule `Class-Ent` holds since the members of a class are
resources, Rule `Class-Sub` since `⊑*` is transitive, and a resource lies in its type since `⊑*` is
reflexive. The universe `Class` denotes the set of the codes of the declared classes
(`SSet.classTypeCode`), a finite set of subsets of the code of `Entity`: a class is an element of
`Class`, and an element of `Class` is a type of `Sort 1` below `Entity` (`def:kg-class-type`). The
refinement former at the level `n + 1` denotes the code of `A, C ↦ A ∩ C` on `V n` and `V 0`
(`SSet.refCode`), and a Grothendieck universe holds `A ∩ C` with `A`, so a refinement lies below the
type it refines and below its class (Rule `Ref-Sub`). The record types of TTR need no constant: a
model interprets them by its record operations, a record type denoting a set of maps on labels
(`SModel.El_recCons`), and subtyping of record types is inclusion (`SEnvModel.subRec_valid`). The
join former at the level `n + 1` denotes the code of `A, B ↦ A ∪ B` on the universe `V n`
(`SSet.joinCode`), and the singleton former the code of `A, a ↦ {a}` (`SSet.singCode`), which lie in
their types since a Grothendieck universe is closed under binary unions and singletons. The types of
Rules `Join-E` and `Sing-E` are propositions, and their constants denote `∅`: at a motive into
`Prop` on a join, an element of the join lies in one of its two types, where the motive holds
(`SSet.jcaseType_mem`), and an element of a singleton is the element it is formed at
(`SSet.singEType_mem`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-- A class system of an environment extended by a class system is the new one, at a name fresh
before, or one of the environment before. -/
theorem Env.find?_kg_append {E : Env} {k k₀ : KGDecl} {c : Name}
    (h : (E ++ [Decl.kg k]).find? c = some (.kg k₀)) :
    E.find? c = some (.kg k₀) ∨ (E.find? c = none ∧ c ∈ k.names ∧ k₀ = k) := by
  rw [Env.find?_append_singleton] at h
  cases hf : E.find? c with
  | some y =>
    rw [hf, Option.some_or] at h
    exact Or.inl h
  | none =>
    rw [hf, Option.none_or] at h
    split_ifs at h with hc
    cases h
    exact Or.inr ⟨rfl, hc, rfl⟩

namespace SSet

/-! ### The codes -/

/-- The set of the elements of a list. -/
def listSet : List ZFSet.{u} → ZFSet.{u}
  | [] => ∅
  | x :: xs => {x} ∪ listSet xs

theorem mem_listSet {y : ZFSet.{u}} : ∀ {xs : List ZFSet.{u}}, y ∈ listSet xs ↔ y ∈ xs
  | [] => by simp [listSet]
  | x :: xs => by simp [listSet, mem_listSet]

theorem listSet_mem {W : ZFSet.{u}} (hW : IsGrothendieck W) :
    ∀ {xs : List ZFSet.{u}}, (∀ x ∈ xs, x ∈ W) → listSet xs ∈ W
  | [], _ => hW.empty_mem
  | x :: _, h => hW.union_mem (hW.singleton_mem (h x (List.mem_cons_self ..)))
      (listSet_mem hW fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

variable {k : KGDecl}

/-- The code of a resource: the number of its position among the resources. -/
def resCode (k : KGDecl) (r : Name) : ZFSet.{u} :=
  natCode (k.resources.idxOf r)

/-- The code of `Entity`: the set of the codes of the resources. -/
def entCode (k : KGDecl) : ZFSet.{u} :=
  listSet (k.resources.map (resCode k))

/-- The code of a class: the set of the codes of its members, the resources whose type lies
below it along `⊑*`. -/
def classCode (k : KGDecl) (C : Name) : ZFSet.{u} :=
  ZFSet.sep (fun x ↦ ∃ r ∈ k.resources, x = resCode k r ∧
    Relation.ReflTransGen k.anc (k.resType r) C) (entCode k)

theorem resCode_mem_classCode {r C : Name} (hr : r ∈ k.resources)
    (h : Relation.ReflTransGen k.anc (k.resType r) C) : resCode.{u} k r ∈ classCode k C :=
  ZFSet.mem_sep.2 ⟨mem_listSet.2 (List.mem_map_of_mem hr), r, hr, rfl, h⟩

theorem classCode_subset_entCode {C : Name} : classCode.{u} k C ⊆ entCode k :=
  ZFSet.sep_subset

theorem classCode_mono {C D : Name} (h : Relation.ReflTransGen k.anc C D) :
    classCode.{u} k C ⊆ classCode k D := fun x hx ↦ by
  obtain ⟨hx, r, hr, rfl, hrC⟩ := ZFSet.mem_sep.1 hx
  exact ZFSet.mem_sep.2 ⟨hx, r, hr, rfl, hrC.trans h⟩

theorem entCode_mem {W : ZFSet.{u}} (hW : IsGrothendieck W) : entCode k ∈ W :=
  listSet_mem hW fun x hx ↦ by
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact hW.natCode_mem _

theorem classCode_mem {W : ZFSet.{u}} (hW : IsGrothendieck W) {C : Name} : classCode k C ∈ W :=
  hW.mem_of_subset (entCode_mem hW) classCode_subset_entCode

/-- The code of `Class`: the set of the codes of the declared classes of `k`. -/
def classTypeCode (k : KGDecl) : ZFSet.{u} :=
  listSet (k.classes.map (classCode k))

theorem classCode_mem_classTypeCode {C : Name} (hC : C ∈ k.classes) :
    classCode.{u} k C ∈ classTypeCode k :=
  mem_listSet.2 (List.mem_map_of_mem hC)

theorem classTypeCode_mem {W : ZFSet.{u}} (hW : IsGrothendieck W) : classTypeCode k ∈ W :=
  listSet_mem hW fun x hx ↦ by
    obtain ⟨C, -, rfl⟩ := List.mem_map.1 hx
    exact classCode_mem hW

theorem classTypeCode_subset_mem {W : ZFSet.{u}} (hW : IsGrothendieck W) :
    ∀ x, x ∈ classTypeCode.{u} k → x ∈ W := fun x hx ↦ by
  obtain ⟨C, -, rfl⟩ := List.mem_map.1 (mem_listSet.1 hx)
  exact classCode_mem hW

theorem classTypeCode_elem_subset_entCode {x : ZFSet.{u}} (hx : x ∈ classTypeCode.{u} k) :
    x ⊆ entCode k := by
  obtain ⟨C, -, rfl⟩ := List.mem_map.1 (mem_listSet.1 hx)
  exact classCode_subset_entCode

/-- The code of the join former on the universe `W`: the code of `A, B ↦ A ∪ B`. -/
noncomputable def joinCode (W : ZFSet.{u}) : ZFSet.{u} :=
  lam W fun A ↦ lam W fun B ↦ A ∪ B

/-- The code of the singleton former on the universe `W`: the code of `A, a ↦ {a}`. -/
noncomputable def singCode (W : ZFSet.{u}) : ZFSet.{u} :=
  lam W fun A ↦ lam A fun a ↦ {a}

/-- The code of the refinement former on `W` and `V₀`: the code of `A, C ↦ A ∩ C`. -/
noncomputable def refCode (W V₀ : ZFSet.{u}) : ZFSet.{u} :=
  lam W fun A ↦ lam V₀ fun C ↦ A ∩ C

theorem joinCode_mem {W : ZFSet.{u}} (hW : IsGrothendieck W) :
    joinCode W ∈ piD W fun _ ↦ piD W fun _ ↦ W :=
  mem_piD.2 ⟨_, rfl, fun _ hA ↦ mem_piD.2 ⟨_, rfl, fun _ hB ↦ hW.union_mem hA hB⟩⟩

theorem singCode_mem {W : ZFSet.{u}} (hW : IsGrothendieck W) :
    singCode W ∈ piD W fun A ↦ piD A fun _ ↦ W :=
  mem_piD.2 ⟨_, rfl, fun _ hA ↦
    mem_piD.2 ⟨_, rfl, fun _ ha ↦ hW.singleton_mem (hW.mem_of_mem hA ha)⟩⟩

theorem refCode_mem {W V₀ : ZFSet.{u}} (hW : IsGrothendieck W) :
    refCode W V₀ ∈ piD W fun _ ↦ piD V₀ fun _ ↦ W :=
  mem_piD.2 ⟨_, rfl, fun _ hA ↦
    mem_piD.2 ⟨_, rfl, fun _ _ ↦ hW.mem_of_subset hA fun _ hx ↦ (ZFSet.mem_inter.1 hx).1⟩⟩

/-! ### The valuation -/

section Valuation

/-- The valuation of an environment extended by a class system: `Entity`, `Class`, the classes,
and the resources denote their codes, the join, singleton, and refinement formers at a level
`n + 1` denote the codes of union, singleton, and intersection on `V n`, and the constants of
Rules `Join-E` and `Sing-E`, whose types are propositions, `∅`, at every valuation of the levels,
and the other constants their values under `cv`. -/
noncomputable def kgCv (V : Nat → ZFSet.{u}) (k : KGDecl) (cv : Name → (Nat → Nat) → ZFSet.{u})
    (c : Name) (lv : Nat → Nat) : ZFSet.{u} :=
  if c = k.entity then entCode k
  else if c = k.cls then classTypeCode k
  else if c ∈ k.classes then classCode k c
  else if c ∈ k.resources then resCode k c
  else if c = k.join then joinCode (V (lv 0))
  else if c = k.sing then singCode (V (lv 0))
  else if c = k.ref then refCode (V (lv 0)) (V 0)
  else if c = k.jcase ∨ c = k.singE then ∅
  else cv c lv

variable {V : Nat → ZFSet.{u}} {cv : Name → (Nat → Nat) → ZFSet.{u}} {lv : Nat → Nat}

theorem kgCv_entity : kgCv V k cv k.entity lv = entCode k := by
  simp [kgCv]

theorem kgCv_cls (hk : k.WF) : kgCv V k cv k.cls lv = classTypeCode k := by
  have hd := hk.distinct
  simp [kgCv, hd.entity_cls.symm]

theorem kgCv_class (hk : k.WF) {C : Name} (hC : C ∈ k.classes) :
    kgCv V k cv C lv = classCode k C := by
  have hne : C ≠ k.entity := fun h ↦ hk.entity_not_class (h ▸ hC)
  have hnc : C ≠ k.cls := fun h ↦ hk.distinct.cls_class (h ▸ hC)
  simp [kgCv, hne, hnc, hC]

theorem kgCv_res (hk : k.WF) {r : Name} (hr : r ∈ k.resources) :
    kgCv V k cv r lv = resCode k r := by
  have h₁ : r ≠ k.entity := fun h ↦ hk.entity_not_res (h ▸ hr)
  have h₂ : r ≠ k.cls := fun h ↦ hk.distinct.cls_res (h ▸ hr)
  simp [kgCv, h₁, h₂, hk.res_not_class hr, hr]

theorem kgCv_join (hk : k.WF) : kgCv V k cv k.join lv = joinCode (V (lv 0)) := by
  have hd := hk.distinct
  simp [kgCv, hd.entity_join.symm, hd.cls_join.symm, hd.join_class, hd.join_res]

theorem kgCv_sing (hk : k.WF) : kgCv V k cv k.sing lv = singCode (V (lv 0)) := by
  have hd := hk.distinct
  simp [kgCv, hd.entity_sing.symm, hd.cls_sing.symm, hd.sing_class, hd.sing_res,
    hd.join_sing.symm]

theorem kgCv_ref (hk : k.WF) : kgCv V k cv k.ref lv = refCode (V (lv 0)) (V 0) := by
  have hd := hk.distinct
  simp [kgCv, hd.entity_ref.symm, hd.cls_ref.symm, hd.ref_class, hd.ref_res, hd.join_ref.symm,
    hd.sing_ref.symm]

theorem kgCv_jcase (hk : k.WF) : kgCv V k cv k.jcase lv = ∅ := by
  have hd := hk.distinct
  simp [kgCv, hd.entity_jcase.symm, hd.cls_jcase.symm, hd.jcase_class, hd.jcase_res,
    hd.join_jcase.symm, hd.sing_jcase.symm, hd.ref_jcase.symm]

theorem kgCv_singE (hk : k.WF) : kgCv V k cv k.singE lv = ∅ := by
  have hd := hk.distinct
  simp [kgCv, hd.entity_singE.symm, hd.cls_singE.symm, hd.singE_class, hd.singE_res,
    hd.join_singE.symm, hd.sing_singE.symm, hd.ref_singE.symm]

/-- The valuation of the extension agrees with `cv` on the constants of `E`. -/
theorem kgCv_agree {E : Env} (hfresh : ∀ c ∈ (Decl.kg k).names, E.find? c = none)
    (cv : Name → (Nat → Nat) → ZFSet.{u}) :
    ∀ c x, E.type? c = some x → cv c = kgCv V k cv c := by
  intro c x hx
  have hc : c ∉ k.names := fun hc ↦ by simp [Env.type?, hfresh c hc] at hx
  have h₁ : c ≠ k.entity := fun h ↦ hc (h ▸ k.entity_mem_names)
  have h₂ : c ≠ k.cls := fun h ↦ hc (h ▸ k.cls_mem_names)
  have h₃ : c ∉ k.classes := fun h ↦ hc (KGDecl.mem_names_of_class h)
  have h₄ : c ∉ k.resources := fun h ↦ hc (KGDecl.mem_names_of_res h)
  have h₅ : c ≠ k.join := fun h ↦ hc (by simp [h, KGDecl.names])
  have h₆ : c ≠ k.sing := fun h ↦ hc (by simp [h, KGDecl.names])
  have h₇ : c ≠ k.ref := fun h ↦ hc (h ▸ k.ref_mem_names)
  have h₈ : c ≠ k.jcase := fun h ↦ hc (by simp [h, KGDecl.names])
  have h₉ : c ≠ k.singE := fun h ↦ hc (by simp [h, KGDecl.names])
  funext lv
  simp [kgCv, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]

end Valuation

/-! ### The model -/

variable (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n)) (hVV : ∀ n, V n ∈ V (n + 1))

local notation "𝕄" => model V hV hVV

variable {V hV hVV}

/-! ### The types of the join and singleton formers -/

/-- A `Π`-type that is a proposition denotes a proposition. -/
theorem isProp_interp_pi {E' : Env} {S : RuleSet} {U : Nat} {cv : Name → (Nat → Nat) → ZFSet.{u}}
    {lv : Nat → Nat} {Γ : Ctx} {A B : Term} {ρ : Nat → ZFSet.{u}} {w : ZFSet.{u}}
    (hP : KIsProp E' S U true lv Γ (pi A B))
    (h : (𝕄).interp E' S U true cv lv Γ (pi A B) ρ = some w) : (𝕄).IsProp w := by
  simp only [SModel.interp] at h
  obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨F, -, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold SModel.piV
  rw [ite_eq_left hP]
  change piP a F ⊆ ({∅} : ZFSet.{u})
  exact ZFSet.sep_subset

section Formers

variable {E' : Env} (hE' : E'.ClosedTypes) (hK' : E'.KTyped E'.rules true)
include hE' hK'

/-- The code of the join former lies in the interpretation of its type, which is not a
proposition. -/
theorem joinType_mem (cv : Name → (Nat → Nat) → ZFSet.{u}) (lv : Nat → Nat)
    (ρ : Nat → ZFSet.{u}) :
    ∃ w, (𝕄).interp E' E'.rules 1 true cv lv [] KGDecl.joinType ρ = some w ∧
      joinCode (V (lv 0)) ∈ (𝕄).El w ∧ ¬ KIsProp E' E'.rules 1 true lv [] KGDecl.joinType := by
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hl' : (Level.succ (.param 0)).WF 1 := Nat.zero_lt_one
  obtain ⟨_, _, h₀, -⟩ := KGDecl.joinType_ktype (E := E') (S := E'.rules) (k1 := true)
  unfold KGDecl.joinType at h₀ ⊢
  obtain ⟨hA₀, ⟨_, _, h₁, -⟩, -⟩ := Inf.pi_inv h₀
  have hΓ₁ := KWfCtx.cons .nil hA₀
  have hnP₁ : ¬ KIsProp E' E'.rules 1 true lv [sort (.succ (.param 0))]
      (pi (sort (.succ (.param 0))) (sort (.succ (.param 0)))) := by
    rw [KIsProp.pi_iff hE' hK' hS' hL' hΓ₁ h₁]
    exact KIsProp.not_sort hE' hK' hS' hL' (.cons hΓ₁ (Inf.pi_inv h₁).1) hl'
  have hnP₀ : ¬ KIsProp E' E'.rules 1 true lv []
      (pi (sort (.succ (.param 0))) (pi (sort (.succ (.param 0))) (sort (.succ (.param 0))))) := by
    rw [KIsProp.pi_iff hE' hK' hS' hL' .nil h₀]
    exact hnP₁
  refine ⟨_, SModel.interp_pi_of rfl fun _ _ ↦ SModel.interp_pi_of rfl fun _ _ ↦ rfl, ?_, hnP₀⟩
  simp only [SModel.piV, ite_eq_right hnP₀, ite_eq_right hnP₁]
  exact joinCode_mem (hV _)

/-- The code of the singleton former lies in the interpretation of its type, which is not a
proposition. -/
theorem singType_mem (hJ' : SortJoin E' E'.rules 1 true) (cv : Name → (Nat → Nat) → ZFSet.{u})
    (lv : Nat → Nat) (ρ : Nat → ZFSet.{u}) :
    ∃ w, (𝕄).interp E' E'.rules 1 true cv lv [] KGDecl.singType ρ = some w ∧
      singCode (V (lv 0)) ∈ (𝕄).El w ∧ ¬ KIsProp E' E'.rules 1 true lv [] KGDecl.singType := by
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hl' : (Level.succ (.param 0)).WF 1 := Nat.zero_lt_one
  obtain ⟨_, _, h₀, -⟩ := KGDecl.singType_ktype (E := E') (S := E'.rules) (k1 := true)
  unfold KGDecl.singType at h₀ ⊢
  obtain ⟨hA₀, ⟨_, _, h₁, -⟩, -⟩ := Inf.pi_inv h₀
  have hΓ₁ := KWfCtx.cons .nil hA₀
  have hnP₁ : ¬ KIsProp E' E'.rules 1 true lv [sort (.succ (.param 0))]
      (pi (bvar 0) (sort (.succ (.param 0)))) := by
    rw [KIsProp.pi_iff hE' hK' hS' hL' hΓ₁ h₁]
    exact KIsProp.not_sort hE' hK' hS' hL' (.cons hΓ₁ (Inf.pi_inv h₁).1) hl'
  have hnP₀ : ¬ KIsProp E' E'.rules 1 true lv []
      (pi (sort (.succ (.param 0))) (pi (bvar 0) (sort (.succ (.param 0))))) := by
    rw [KIsProp.pi_iff hE' hK' hS' hL' .nil h₀]
    exact hnP₁
  have hA : ∀ (A : ZFSet.{u}), (𝕄).interp E' E'.rules 1 true cv lv [sort (.succ (.param 0))]
      (bvar 0) (SemEnv.push ρ A) = some A := fun A ↦
    SModel.interp_bvar_of hE' hK' hJ' hΓ₁ .zero (KIsProp.not_sort hE' hK' hS' hL' hΓ₁ hl')
  refine ⟨_, SModel.interp_pi_of rfl fun A _ ↦ SModel.interp_pi_of (hA A) fun _ _ ↦ rfl, ?_,
    hnP₀⟩
  simp only [SModel.piV, ite_eq_right hnP₀, ite_eq_right hnP₁]
  exact singCode_mem (hV _)

/-- The code of the refinement former lies in the interpretation of its type, which is not a
proposition. -/
theorem refType_mem (cv : Name → (Nat → Nat) → ZFSet.{u}) (lv : Nat → Nat)
    (ρ : Nat → ZFSet.{u}) :
    ∃ w, (𝕄).interp E' E'.rules 1 true cv lv [] KGDecl.refType ρ = some w ∧
      refCode (V (lv 0)) (V 0) ∈ (𝕄).El w ∧ ¬ KIsProp E' E'.rules 1 true lv [] KGDecl.refType := by
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hl' : (Level.succ (.param 0)).WF 1 := Nat.zero_lt_one
  obtain ⟨_, _, h₀, -⟩ := KGDecl.refType_ktype (E := E') (S := E'.rules) (k1 := true)
  unfold KGDecl.refType at h₀ ⊢
  obtain ⟨hA₀, ⟨_, _, h₁, -⟩, -⟩ := Inf.pi_inv h₀
  have hΓ₁ := KWfCtx.cons .nil hA₀
  have hnP₁ : ¬ KIsProp E' E'.rules 1 true lv [sort (.succ (.param 0))]
      (pi (sort (.succ .zero)) (sort (.succ (.param 0)))) := by
    rw [KIsProp.pi_iff hE' hK' hS' hL' hΓ₁ h₁]
    exact KIsProp.not_sort hE' hK' hS' hL' (.cons hΓ₁ (Inf.pi_inv h₁).1) hl'
  have hnP₀ : ¬ KIsProp E' E'.rules 1 true lv []
      (pi (sort (.succ (.param 0))) (pi (sort (.succ .zero)) (sort (.succ (.param 0))))) := by
    rw [KIsProp.pi_iff hE' hK' hS' hL' .nil h₀]
    exact hnP₁
  refine ⟨_, SModel.interp_pi_of rfl fun _ _ ↦ SModel.interp_pi_of rfl fun _ _ ↦ rfl, ?_, hnP₀⟩
  simp only [SModel.piV, ite_eq_right hnP₀, ite_eq_right hnP₁]
  exact refCode_mem (hV _)

/-- `∅` lies in the interpretation of the type of Rule `Join-E`, a proposition, where the join
former denotes the code of the union: at two types, a motive into `Prop` on their join, an element
of the join, and proofs of the motive at the elements of each type, the motive holds at the
element, which lies in one of the two types. -/
theorem jcaseType_mem (hJ' : SortJoin E' E'.rules 1 true) {k : KGDecl}
    (hj : E'.KGJoin E'.rules k.join) {cv : Name → (Nat → Nat) → ZFSet.{u}}
    (hcv : ∀ lv', cv k.join lv' = joinCode (V (lv' 0))) (lv : Nat → Nat) (ρ : Nat → ZFSet.{u}) :
    ∃ w, (𝕄).interp E' E'.rules 1 true cv lv [] k.jcaseType ρ = some w ∧ ∅ ∈ (𝕄).El w ∧
      (KIsProp E' E'.rules 1 true lv [] k.jcaseType → (𝕄).IsProp w) := by
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have hl' : (Level.succ (.param 0)).WF 1 := hl
  obtain ⟨m, h₀, -, hm⟩ := KGDecl.jcaseType_inf (E := E') (S := E'.rules) rfl hj
  have hP₀ : KIsProp E' E'.rules 1 true lv [] k.jcaseType :=
    (KIsProp.iff_inf hE' hK' hS' hL' .nil h₀ (RuleSet.DefEq.refl _)).mpr (hm lv)
  -- the variables of a universe, and the join of two of them
  have hvar : ∀ {Γ : Ctx} {i : Nat}, KWfCtx E' E'.rules 1 true Γ →
      Γ.Lookup i (sort (.succ (.param 0))) → ∀ ρ' : Nat → ZFSet.{u},
      (𝕄).interp E' E'.rules 1 true cv lv Γ (bvar i) ρ' = some (ρ' i) := fun hΓ hi _ ↦
    SModel.interp_bvar_of hE' hK' hJ' hΓ hi (KIsProp.not_sort hE' hK' hS' hL' hΓ hl')
  have hchk : ∀ {Γ : Ctx} {i : Nat}, Γ.Lookup i (sort (.succ (.param 0))) →
      Chk E' E'.rules 1 true Γ (bvar i) (sort (.succ (.param 0))) := fun hi ↦
    Inf.chk_self (.var hi) (KType.sort hl')
  have happJ : ∀ {A B : ZFSet.{u}}, A ∈ V (lv 0) → B ∈ V (lv 0) →
      ∃ F, (𝕄).app (cv k.join (ModelStructure.levelsVal lv [.param 0])) A = some F ∧
        (𝕄).app F B = some (A ∪ B) := fun hA hB ↦
    ⟨_, by rw [hcv]; exact app_lam _ _ _ hA, app_lam _ _ _ hB⟩
  have key : ∃ w, (𝕄).interp E' E'.rules 1 true cv lv [] k.jcaseType ρ = some w ∧
      ∅ ∈ (𝕄).El w := by
    unfold KGDecl.jcaseType at h₀ hP₀ ⊢
    -- the telescope
    obtain ⟨hA₀, ⟨_, _, h₁, -⟩, -⟩ := Inf.pi_inv h₀
    have hΓ₁ := KWfCtx.cons .nil hA₀
    obtain ⟨hA₁, ⟨_, _, h₂, -⟩, -⟩ := Inf.pi_inv h₁
    have hΓ₂ := KWfCtx.cons hΓ₁ hA₁
    obtain ⟨hA₂, ⟨_, _, h₃, -⟩, -⟩ := Inf.pi_inv h₂
    have hΓ₃ := KWfCtx.cons hΓ₂ hA₂
    obtain ⟨hA₃, ⟨_, _, h₄, -⟩, -⟩ := Inf.pi_inv h₃
    have hΓ₄ := KWfCtx.cons hΓ₃ hA₃
    obtain ⟨hA₄, ⟨_, _, h₅, -⟩, -⟩ := Inf.pi_inv h₄
    have hΓ₅ := KWfCtx.cons hΓ₄ hA₄
    obtain ⟨hA₅, hbody, -⟩ := Inf.pi_inv h₅
    have hΓ₆ := KWfCtx.cons hΓ₅ hA₅
    obtain ⟨_, _, hH₁, -⟩ := hA₄
    obtain ⟨hx₁, happ₁, -⟩ := Inf.pi_inv hH₁
    have hΓ₄x := KWfCtx.cons hΓ₄ hx₁
    obtain ⟨_, _, hH₂, -⟩ := hA₅
    obtain ⟨hx₂, happ₂, -⟩ := Inf.pi_inv hH₂
    have hΓ₅x := KWfCtx.cons hΓ₅ hx₂
    -- the propositions along the telescope
    have hP₁ := (KIsProp.pi_iff hE' hK' hS' hL' .nil h₀).mp hP₀
    have hP₂ := (KIsProp.pi_iff hE' hK' hS' hL' hΓ₁ h₁).mp hP₁
    have hP₃ := (KIsProp.pi_iff hE' hK' hS' hL' hΓ₂ h₂).mp hP₂
    have hP₄ := (KIsProp.pi_iff hE' hK' hS' hL' hΓ₃ h₃).mp hP₃
    have hP₅ := (KIsProp.pi_iff hE' hK' hS' hL' hΓ₄ h₄).mp hP₄
    -- the two types
    refine SModel.empty_mem_pi hP₀ rfl fun T₁ hT₁ ↦ ?_
    refine SModel.empty_mem_pi hP₁ rfl fun T₂ hT₂ ↦ ?_
    change T₁ ∈ V (lv 0) at hT₁
    change T₂ ∈ V (lv 0) at hT₂
    obtain ⟨F, hF, hX⟩ := happJ hT₁ hT₂
    -- the motive, a function into `Prop` on the union
    refine SModel.empty_mem_pi hP₂ (SModel.interp_pi_of (F := fun _ ↦ (𝕄).sortVal 0)
      (SModel.interp_mkJoin_of hE' hK' hJ' hΓ₂ hj hl (hchk (.succ .zero)) (hchk .zero)
        (hvar hΓ₂ (.succ .zero) _) (hvar hΓ₂ .zero _) hF hX) fun _ _ ↦ rfl) fun P hP ↦ ?_
    unfold SModel.piV at hP
    rw [ite_eq_right (KIsProp.not_pi_sort hE' hK' hS' hL' hΓ₂ hA₂ trivial), SModel.El_piD] at hP
    obtain ⟨g, rfl, hg⟩ := hP
    -- the element of the join
    refine SModel.empty_mem_pi hP₃ (SModel.interp_mkJoin_of hE' hK' hJ' hΓ₃ hj hl
      (hchk (.succ (.succ .zero))) (hchk (.succ .zero)) (hvar hΓ₃ (.succ (.succ .zero)) _)
      (hvar hΓ₃ (.succ .zero) _) hF hX) fun t ht ↦ ?_
    change t ∈ T₁ ∪ T₂ at ht
    -- the proofs of the motive at the elements of each type
    refine SModel.empty_mem_pi hP₄ (SModel.interp_pi_of (F := g)
      (hvar hΓ₄ (.succ (.succ (.succ .zero))) _) fun x hx ↦ ?_) fun h₁ hh₁ ↦ ?_
    · rw [SModel.interp_app_of (KIsProof.not_of_type hE' hK' hS' hL' hJ' hΓ₄x happ₁)
        (SModel.interp_bvar_of hE' hK' hJ' hΓ₄x (.succ (.succ .zero))
          (KIsProp.not_pi_sort hE' hK' hS' hL' hΓ₄x
            (Inf.valid hE' hK' hS' hL' hΓ₄x (.var (.succ (.succ .zero)))) trivial))
        (SModel.interp_bvar_of hE' hK' hJ' hΓ₄x .zero
          (KIsProp.not_of_succ hE' hK' hS' hL' hΓ₄x (.var (.succ (.succ (.succ (.succ .zero)))))
            (RuleSet.DefEq.refl _)))]
      exact app_lam _ _ _ (show x ∈ T₁ ∪ T₂ from ZFSet.mem_union.2 (Or.inl hx))
    refine SModel.empty_mem_pi hP₅ (SModel.interp_pi_of (F := g)
      (hvar hΓ₅ (.succ (.succ (.succ .zero))) _) fun x hx ↦ ?_) fun h₂ hh₂ ↦ ?_
    · rw [SModel.interp_app_of (KIsProof.not_of_type hE' hK' hS' hL' hJ' hΓ₅x happ₂)
        (SModel.interp_bvar_of hE' hK' hJ' hΓ₅x (.succ (.succ (.succ .zero)))
          (KIsProp.not_pi_sort hE' hK' hS' hL' hΓ₅x
            (Inf.valid hE' hK' hS' hL' hΓ₅x (.var (.succ (.succ (.succ .zero))))) trivial))
        (SModel.interp_bvar_of hE' hK' hJ' hΓ₅x .zero
          (KIsProp.not_of_succ hE' hK' hS' hL' hΓ₅x (.var (.succ (.succ (.succ (.succ .zero)))))
            (RuleSet.DefEq.refl _)))]
      exact app_lam _ _ _ (show x ∈ T₁ ∪ T₂ from ZFSet.mem_union.2 (Or.inr hx))
    -- the motive at the element of the join
    have hnJ := KIsProp.not_of_succ (lv := lv) hE' hK' hS' hL' hΓ₆
      (Inf.mkJoin_sort hj hl (hchk (.succ (.succ (.succ (.succ (.succ .zero))))))
        (hchk (.succ (.succ (.succ (.succ .zero)))))) (RuleSet.DefEq.refl _)
    refine ⟨_, (SModel.interp_app_of (KIsProof.not_of_type hE' hK' hS' hL' hJ' hΓ₆ hbody)
      (SModel.interp_bvar_of hE' hK' hJ' hΓ₆ (.succ (.succ (.succ .zero)))
        (KIsProp.not_pi_sort hE' hK' hS' hL' hΓ₆
          (Inf.valid hE' hK' hS' hL' hΓ₆ (.var (.succ (.succ (.succ .zero))))) trivial))
      (SModel.interp_bvar_of hE' hK' hJ' hΓ₆ (.succ (.succ .zero)) hnJ)).trans
        (app_lam _ _ _ ht), ?_⟩
    rcases ZFSet.mem_union.1 ht with ht | ht
    · exact SModel.empty_mem_of_mem_piV
        (fun v hv ↦ hg v (show v ∈ T₁ ∪ T₂ from ZFSet.mem_union.2 (Or.inl hv))) hh₁ t ht
    · exact SModel.empty_mem_of_mem_piV
        (fun v hv ↦ hg v (show v ∈ T₁ ∪ T₂ from ZFSet.mem_union.2 (Or.inr hv))) hh₂ t ht
  obtain ⟨w, hw, hmem⟩ := key
  exact ⟨w, hw, hmem, fun _ ↦ isProp_interp_pi hP₀ hw⟩

/-- `∅` lies in the interpretation of the type of Rule `Sing-E`, a proposition, where the
singleton former denotes the code of the singleton: an element of the singleton formed at an
element is that element. -/
theorem singEType_mem (hJ' : SortJoin E' E'.rules 1 true) {k : KGDecl}
    (hs : E'.KGSing E'.rules k.sing) {cv : Name → (Nat → Nat) → ZFSet.{u}}
    (hcv : ∀ lv', cv k.sing lv' = singCode (V (lv' 0))) (lv : Nat → Nat) (ρ : Nat → ZFSet.{u}) :
    ∃ w, (𝕄).interp E' E'.rules 1 true cv lv [] k.singEType ρ = some w ∧ ∅ ∈ (𝕄).El w ∧
      (KIsProp E' E'.rules 1 true lv [] k.singEType → (𝕄).IsProp w) := by
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have hl' : (Level.succ (.param 0)).WF 1 := hl
  obtain ⟨m, h₀, -, hm⟩ := KGDecl.singEType_inf (E := E') (S := E'.rules) hS' hL' rfl hs
  have hP₀ : KIsProp E' E'.rules 1 true lv [] k.singEType :=
    (KIsProp.iff_inf hE' hK' hS' hL' .nil h₀ (RuleSet.DefEq.refl _)).mpr (hm lv)
  have happS : ∀ {A a : ZFSet.{u}}, A ∈ V (lv 0) → a ∈ A →
      ∃ F, (𝕄).app (cv k.sing (ModelStructure.levelsVal lv [.param 0])) A = some F ∧
        (𝕄).app F a = some {a} := fun hA ha ↦
    ⟨_, by rw [hcv]; exact app_lam _ _ _ hA, app_lam _ _ _ ha⟩
  have key : ∃ w, (𝕄).interp E' E'.rules 1 true cv lv [] k.singEType ρ = some w ∧
      ∅ ∈ (𝕄).El w := by
    unfold KGDecl.singEType at h₀ hP₀ ⊢
    obtain ⟨hA₀, ⟨_, _, h₁, -⟩, -⟩ := Inf.pi_inv h₀
    have hΓ₁ := KWfCtx.cons .nil hA₀
    obtain ⟨hA₁, ⟨_, _, h₂, -⟩, -⟩ := Inf.pi_inv h₁
    have hΓ₂ := KWfCtx.cons hΓ₁ hA₁
    obtain ⟨hA₂, -, -⟩ := Inf.pi_inv h₂
    have hΓ₃ := KWfCtx.cons hΓ₂ hA₂
    have hP₁ := (KIsProp.pi_iff hE' hK' hS' hL' .nil h₀).mp hP₀
    have hP₂ := (KIsProp.pi_iff hE' hK' hS' hL' hΓ₁ h₁).mp hP₁
    -- the type and its element
    refine SModel.empty_mem_pi hP₀ rfl fun A hA ↦ ?_
    change A ∈ V (lv 0) at hA
    refine SModel.empty_mem_pi hP₁ (SModel.interp_bvar_of hE' hK' hJ' hΓ₁ .zero
      (KIsProp.not_sort hE' hK' hS' hL' hΓ₁ hl')) fun a ha ↦ ?_
    change a ∈ A at ha
    obtain ⟨F, hF, hX⟩ := happS hA ha
    -- an element of the singleton
    have hA₂K : KType E' E'.rules 1 true [bvar 0, sort (.succ (.param 0))] (bvar 1) :=
      ⟨_, _, .var (.succ .zero), .sort (RuleSet.DefEq.refl _) hl'⟩
    refine SModel.empty_mem_pi hP₂ (SModel.interp_mkSing_of hE' hK' hJ' hΓ₂ hs hl
      (Inf.chk_self (.var (.succ .zero)) (KType.sort hl')) (Inf.chk_self (.var .zero) hA₂K)
      (SModel.interp_bvar_of hE' hK' hJ' hΓ₂ (.succ .zero)
        (KIsProp.not_sort hE' hK' hS' hL' hΓ₂ hl'))
      (SModel.interp_bvar_of hE' hK' hJ' hΓ₂ .zero
        (KIsProp.not_of_succ hE' hK' hS' hL' hΓ₂ (.var (.succ .zero)) (RuleSet.DefEq.refl _)))
      hF hX) fun x hx ↦ ?_
    change x ∈ ({a} : ZFSet.{u}) at hx
    rw [ZFSet.mem_singleton] at hx
    -- the identity at the element
    have hA₃K : KType E' E'.rules 1 true
        [mkSing k.sing (.param 0) (bvar 1) (bvar 0), bvar 0, sort (.succ (.param 0))] (bvar 2) :=
      ⟨_, _, .var (.succ (.succ .zero)), .sort (RuleSet.DefEq.refl _) hl'⟩
    have hnx := KIsProp.not_of_succ (lv := lv) hE' hK' hS' hL' hΓ₃
      (Inf.mkSing_sort hS' hL' hs hl (Inf.chk_self (.var (.succ (.succ .zero))) (KType.sort hl'))
        (Inf.chk_self (.var (.succ .zero)) hA₃K)) (RuleSet.DefEq.refl _)
    refine ⟨_, SModel.interp_ident_of (SModel.interp_bvar_of hE' hK' hJ' hΓ₃ .zero hnx)
      (SModel.interp_bvar_of hE' hK' hJ' hΓ₃ (.succ .zero)
        (KIsProp.not_of_succ hE' hK' hS' hL' hΓ₃ (.var (.succ (.succ .zero)))
          (RuleSet.DefEq.refl _))), ?_⟩
    rw [SModel.El_ident]
    exact ⟨rfl, hx⟩
  obtain ⟨w, hw, hmem⟩ := key
  exact ⟨w, hw, hmem, fun _ ↦ isProp_interp_pi hP₀ hw⟩

end Formers

/-- The model of an environment extended by a class system: `Entity`, the classes, and the
resources denote their codes. -/
noncomputable def EnvData.kg {E : Env} (D : EnvData V hV hVV E) (hW : (E ++ [Decl.kg k]).WF)
    (hKC : (E ++ [Decl.kg k]).KChecked) : EnvData V hV hVV (E ++ [Decl.kg k]) where
  cv := kgCv V k D.cv
  const_mem {c n A} hc lv ρ := by
    obtain ⟨hW₀, hfresh⟩ := hW.init
    have hk := hW.kg_inv
    have hK₀ := hKC.init.ktyped hW₀
    have hcv := kgCv_agree (V := V) hfresh D.cv
    have hE' := hW.closedTypes
    have hK' := hKC.ktyped hW
    rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · exact constMem_extend hW₀.closedTypes hK₀ (fun _ _ ↦ Env.type?_append) Env.rules_append
        Env.KGLe.append hE' hK' (hKC.sortJoin hW) hcv (fun _ ↦ congrFun (hcv _ _ hc) _)
        (hK₀ _ _ _ hc) (D.const_mem hc lv ρ)
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      · -- `Entity` and the classes, elements of `Set`
        cases hx
        refine ⟨(𝕄).sortVal 1, rfl, ?_, fun hp ↦ absurd hp (KIsProp.not_sort hE' hK'
          (Env.rules_stable _) (Env.rules_levelCompat _) .nil trivial)⟩
        change kgCv V k D.cv c lv ∈ V 0
        rcases h₁ with rfl | hC
        · rw [kgCv_entity]
          exact entCode_mem (hV 0)
        · rw [kgCv_class hk hC]
          exact classCode_mem (hV 0)
      · -- `Class`, an element of `Sort 2` (`Type₁`)
        cases hx
        subst h₂
        refine ⟨(𝕄).sortVal 2, rfl, ?_, fun hp ↦ absurd hp (KIsProp.not_sort hE' hK'
          (Env.rules_stable _) (Env.rules_levelCompat _) .nil trivial)⟩
        change kgCv V k D.cv k.cls lv ∈ V 1
        rw [kgCv_cls hk]
        exact classTypeCode_mem (hV 1)
      · -- a resource, an element of its type
        cases hx
        have hτ := Env.type?_kg_class hfresh (hk.resType c h₃)
        refine ⟨kgCv V k D.cv (k.resType c) (ModelStructure.levelsVal lv []), ?_, ?_, fun hp ↦
          absurd hp (KIsProp.not_const_set hE' hK' (Env.rules_stable _)
            (Env.rules_levelCompat _) .nil hτ)⟩
        · simp only [SModel.interp]
          exact SModel.ifProof_neg (KIsProof.not_of_type hE' hK' (Env.rules_stable _)
            (Env.rules_levelCompat _) (hKC.sortJoin hW _) .nil (KType.const_set hτ))
        · change kgCv V k D.cv c lv ∈ kgCv V k D.cv (k.resType c) _
          rw [kgCv_res hk h₃, kgCv_class hk (hk.resType c h₃)]
          exact resCode_mem_classCode h₃ .refl
      · -- the join former, the code of the union
        cases hx
        subst h₄
        obtain ⟨w, hw, hmem, hnP⟩ := joinType_mem hE' hK' (kgCv V k D.cv) lv ρ
        exact ⟨w, hw, by rw [kgCv_join hk]; exact hmem, fun hP ↦ absurd hP hnP⟩
      · -- the singleton former, the code of the singleton
        cases hx
        subst h₅
        obtain ⟨w, hw, hmem, hnP⟩ :=
          singType_mem hE' hK' (hKC.sortJoin hW 1) (kgCv V k D.cv) lv ρ
        exact ⟨w, hw, by rw [kgCv_sing hk]; exact hmem, fun hP ↦ absurd hP hnP⟩
      · -- the refinement former, the code of intersection
        cases hx
        subst h₆
        obtain ⟨w, hw, hmem, hnP⟩ := refType_mem hE' hK' (kgCv V k D.cv) lv ρ
        exact ⟨w, hw, by rw [kgCv_ref hk]; exact hmem, fun hP ↦ absurd hP hnP⟩
      · -- the constant of Rule `Join-E`, a proof
        cases hx
        subst h₇
        rw [kgCv_jcase hk]
        exact jcaseType_mem hE' hK' (hKC.sortJoin hW 1) (Env.kgJoin_append hfresh hk)
          (fun _ ↦ kgCv_join hk) lv ρ
      · -- the constant of Rule `Sing-E`, a proof
        cases hx
        subst h₈
        rw [kgCv_singE hk]
        exact singEType_mem hE' hK' (hKC.sortJoin hW 1) (Env.kgSing_append hfresh hk)
          (fun _ ↦ kgCv_sing hk) lv ρ
  body_val {c n A body} hc lv ρ := by
    obtain ⟨hW₀, hfresh⟩ := hW.init
    have hK₀ := hKC.init.ktyped hW₀
    have hcv := kgCv_agree (V := V) hfresh D.cv
    rw [Env.find?_append_singleton] at hc
    cases hf : E.find? c with
    | some y =>
      rw [hf] at hc
      have hc' : E.find? c = some (.defn c n A body true) := hf.trans hc
      rw [← congrFun (hcv _ _ (Env.type?_of_find? hc')) lv]
      exact bodyVal_extend hW₀.closedTypes hK₀ (fun _ _ ↦ Env.type?_append) Env.rules_append
        Env.KGLe.append hW.closedTypes (hKC.ktyped hW) (hKC.sortJoin hW) hcv
        (hKC.init.ktypedBodies hW₀ _ _ _ _ hc') (D.body_val hc' lv ρ)
    | none =>
      rw [hf, Option.none_or] at hc
      split_ifs at hc
      cases hc
  iota d hd :=
    (D.iota d ((Env.inForce_append_singleton hW.init.2 hd).resolve_right (by simp))).extend
      (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append
      (kgCv_agree (V := V) hW.init.2 D.cv)
  kg_ent {C e} hc lv := by
    obtain ⟨-, hfresh⟩ := hW.init
    have hk := hW.kg_inv
    have hcv := kgCv_agree (V := V) hfresh D.cv
    obtain ⟨k₀, h₁, h₂, hk₀, h₃, h₄, h₅, -, -⟩ := hc
    rcases Env.find?_kg_append h₁ with hC | ⟨-, -, hC⟩ <;>
      rcases Env.find?_kg_append h₂ with he | ⟨-, -, he⟩
    · -- a class system before
      have hc₀ : E.KGClass E.rules C e :=
        ⟨k₀, hC, he, hk₀, h₃, h₄, h₅, Env.arity_kg hC, Env.arity_kg he⟩
      rw [← hcv _ _ hc₀.type?_class, ← hcv _ _ hc₀.type?_entity]
      exact D.kg_ent hc₀ lv
    · subst k₀
      rw [hfresh C (KGDecl.mem_names_of_class h₃)] at hC
      cases hC
    · subst k₀ e
      rw [hfresh _ (KGDecl.entity_mem_names k)] at he
      cases he
    · subst k₀ e
      rw [kgCv_class hk h₃, kgCv_entity]
      exact fun x hx ↦ classCode_subset_entCode hx
  kg_anc {C D₀} hc lv := by
    obtain ⟨-, hfresh⟩ := hW.init
    have hk := hW.kg_inv
    have hcv := kgCv_agree (V := V) hfresh D.cv
    obtain ⟨k₀, h₁, h₂, hk₀, h₃, h₄, h₅, -, -⟩ := hc
    rcases Env.find?_kg_append h₁ with hC | ⟨-, -, hC⟩ <;>
      rcases Env.find?_kg_append h₂ with hD | ⟨-, -, hD⟩
    · -- a class system before
      have hc₀ : E.KGAnc E.rules C D₀ :=
        ⟨k₀, hC, hD, hk₀, h₃, h₄, h₅, Env.arity_kg hC, Env.arity_kg hD⟩
      rw [← hcv _ _ hc₀.type?_left, ← hcv _ _ hc₀.type?_right]
      exact D.kg_anc hc₀ lv
    · subst k₀
      rw [hfresh C (KGDecl.mem_names_of_class h₃)] at hC
      cases hC
    · subst k₀
      rw [hfresh D₀ (KGDecl.mem_names_of_class h₄)] at hD
      cases hD
    · subst k₀
      rw [kgCv_class hk h₃, kgCv_class hk h₄]
      exact fun x hx ↦ classCode_mono h₅ hx
  kg_join {j} hj lv A B hA hB := by
    obtain ⟨-, hfresh⟩ := hW.init
    have hk := hW.kg_inv
    obtain ⟨k₀, h₁, hk₀, rfl, -⟩ := hj
    rcases Env.find?_kg_append h₁ with h₁ | ⟨-, -, rfl⟩
    · -- a class system before
      have hj₀ : E.KGJoin E.rules k₀.join := ⟨k₀, h₁, hk₀, rfl, Env.arity_kg h₁⟩
      rw [← kgCv_agree (V := V) hfresh D.cv _ _ hj₀.type?]
      exact D.kg_join hj₀ lv hA hB
    · rw [kgCv_join hk]
      exact ⟨_, _, app_lam _ _ _ hA, app_lam _ _ _ hB, Set.ext fun _ ↦ ZFSet.mem_union⟩
  kg_sing {s} hs lv A a hA ha := by
    obtain ⟨-, hfresh⟩ := hW.init
    have hk := hW.kg_inv
    obtain ⟨k₀, h₁, hk₀, rfl, -⟩ := hs
    rcases Env.find?_kg_append h₁ with h₁ | ⟨-, -, rfl⟩
    · -- a class system before
      have hs₀ : E.KGSing E.rules k₀.sing := ⟨k₀, h₁, hk₀, rfl, Env.arity_kg h₁⟩
      rw [← kgCv_agree (V := V) hfresh D.cv _ _ hs₀.type?]
      exact D.kg_sing hs₀ lv hA ha
    · rw [kgCv_sing hk]
      exact ⟨_, _, app_lam _ _ _ hA, app_lam _ _ _ ha, Set.ext fun _ ↦ ZFSet.mem_singleton⟩
  kg_cls_sub_set {cls} hc lv := by
    obtain ⟨-, hfresh⟩ := hW.init
    have hk := hW.kg_inv
    obtain ⟨k₀, h₁, hk₀, rfl, -⟩ := hc
    rcases Env.find?_kg_append h₁ with h₁ | ⟨-, -, rfl⟩
    · have hc₀ : E.KGCls E.rules k₀.cls := ⟨k₀, h₁, hk₀, rfl, Env.arity_kg h₁⟩
      rw [← kgCv_agree (V := V) hfresh D.cv _ _ hc₀.type?]
      exact D.kg_cls_sub_set hc₀ lv
    · rw [kgCv_cls hk]
      exact classTypeCode_subset_mem (hV 0)
  kg_cls_mem {C cls} hc lv := by
    obtain ⟨-, hfresh⟩ := hW.init
    have hk := hW.kg_inv
    have hcv := kgCv_agree (V := V) hfresh D.cv
    obtain ⟨k₀, h₁, h₂, hk₀, hC, rfl, -, -⟩ := hc
    rcases Env.find?_kg_append h₁ with h₁ | ⟨-, -, rfl⟩ <;>
      rcases Env.find?_kg_append h₂ with h₂ | ⟨-, -, h₂⟩
    · have hc₀ : E.KGClassCls E.rules C k₀.cls :=
        ⟨k₀, h₁, h₂, hk₀, hC, rfl, Env.arity_kg h₁, Env.arity_kg h₂⟩
      rw [← hcv _ _ hc₀.type?_class, ← hcv _ _ hc₀.kgCls.type?]
      exact D.kg_cls_mem hc₀ lv
    · subst k₀
      rw [hfresh C (KGDecl.mem_names_of_class hC)] at h₁
      cases h₁
    · rw [hfresh k₀.cls k₀.cls_mem_names] at h₂
      cases h₂
    · rw [kgCv_class hk hC, kgCv_cls hk]
      exact classCode_mem_classTypeCode hC
  kg_cls_ent {cls e} hc lv X hX := by
    obtain ⟨-, hfresh⟩ := hW.init
    have hk := hW.kg_inv
    have hcv := kgCv_agree (V := V) hfresh D.cv
    obtain ⟨k₀, h₁, h₂, hk₀, rfl, rfl, -, -⟩ := hc
    rcases Env.find?_kg_append h₁ with h₁ | ⟨-, -, rfl⟩ <;>
      rcases Env.find?_kg_append h₂ with h₂ | ⟨-, -, h₂⟩
    · have hc₀ : E.KGClassEnt E.rules k₀.cls k₀.entity :=
        ⟨k₀, h₁, h₂, hk₀, rfl, rfl, Env.arity_kg h₁, Env.arity_kg h₂⟩
      rw [← hcv _ _ hc₀.kgCls.type?] at hX
      rw [← hcv _ _ hc₀.type?_entity]
      exact D.kg_cls_ent hc₀ lv hX
    · subst k₀
      rw [hfresh k.cls k.cls_mem_names] at h₁
      cases h₁
    · rw [hfresh k₀.entity k₀.entity_mem_names] at h₂
      cases h₂
    · rw [kgCv_cls hk] at hX
      rw [kgCv_entity]
      exact classTypeCode_elem_subset_entCode hX
  kg_ref {r} hr lv A C hA hC := by
    obtain ⟨-, hfresh⟩ := hW.init
    have hk := hW.kg_inv
    obtain ⟨k₀, h₁, hk₀, rfl, -⟩ := hr
    rcases Env.find?_kg_append h₁ with h₁ | ⟨-, -, rfl⟩
    · have hr₀ : E.KGRef E.rules k₀.ref := ⟨k₀, h₁, hk₀, rfl, Env.arity_kg h₁⟩
      rw [← kgCv_agree (V := V) hfresh D.cv _ _ hr₀.type?]
      exact D.kg_ref hr₀ lv hA hC
    · rw [kgCv_ref hk]
      exact ⟨_, _, app_lam _ _ _ hA, app_lam _ _ _ hC, Set.ext fun _ ↦ ZFSet.mem_inter⟩

end SSet

end Eigenius
