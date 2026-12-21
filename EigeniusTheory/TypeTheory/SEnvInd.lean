module

public import EigeniusTheory.TypeTheory.SEnvData

/-!
# The model of an inductive declaration: the family

Chapter 2, Section 2.9.3 (the inductive families of the stratified model, the model of an
environment).

For an inductive declaration that the kernel checks over an environment with a model, the
environment of the family (`IndDecl.withFamily`) has two models. In one the family denotes the
code of the singletons (`unitCode`); there the types of the constructors' arguments lie in the
universe below the result level (`argsIn_of_unit`), which bounds the size of the fibers of a
data family (`indFam_mem`), so that they are sets (`fib_mem`). In the other the family denotes
the code of its fibers (`famCode`, `famData`), its semantics.
-/

@[expose] public section

namespace Eigenius

universe u

open Term

namespace Term

/-- Erasure mentions no constant that the term does not. -/
theorem mentions_of_erase {c : Name} : ∀ {t : Term}, Mentions c t.erase → Mentions c t
  | .bvar _, h | .sort _, h | .const _ _, h | .recEmpty _, h | .rvalEmpty, h => h
  | .pi A B, h | .lam A B, h | .app A B, h | .sigma A B, h | .pair A B, h
  | .recCons _ A B, h | .rvalCons _ A B, h =>
    h.imp (mentions_of_erase (t := A)) (mentions_of_erase (t := B))
  | .fst p, h | .snd p, h | .refl p, h | .proj p _, h => mentions_of_erase (t := p) h
  | .ident A a b, h => h.imp (mentions_of_erase (t := A))
      (Or.imp (mentions_of_erase (t := a)) (mentions_of_erase (t := b)))
  | .jelim a C d b p, h => h.imp (mentions_of_erase (t := a)) (Or.imp (mentions_of_erase (t := C))
      (Or.imp (mentions_of_erase (t := d))
        (Or.imp (mentions_of_erase (t := b)) (mentions_of_erase (t := p)))))
  | .ann a _, h => Or.inl (mentions_of_erase (t := a) h)

end Term

/-- The lookup of the family in the environment of the family. -/
theorem IndDecl.withFamily_type?_name {d : IndDecl} {E : Env} (hfresh : E.find? d.name = none) :
    (d.withFamily E).type? d.name = some (d.nlevels, d.familyType) := by
  unfold Env.type? IndDecl.withFamily
  rw [Env.find?_append_singleton_new hfresh (by simp [Decl.names])]
  simp [Decl.typeOf?]

/-- The family's telescope, its indices over its parameters, is well formed where its type is a
type. -/
theorem IndDecl.famTele_wf {d : IndDecl} {E : Env}
    (hfam : KType E E.rules d.nlevels true [] d.familyType) :
    KWfCtx E E.rules d.nlevels true (d.indices ++ d.params) := by
  rw [IndDecl.familyType, ← pis_append] at hfam
  obtain ⟨h, -⟩ := KType.pis_inv .nil hfam
  simpa using h

/-! ### The environment of the constructors -/

/-- The constructors of a declaration as axioms. -/
def IndDecl.ctorAxioms (d : IndDecl) : List Decl :=
  d.ctors.map fun c ↦ Decl.ax c.name d.nlevels (d.ctorType c)

/-- The environment of the family with the constructors as axioms: the declaration without its
recursor and its rules `ι`. -/
def IndDecl.ctorEnv (d : IndDecl) (E : Env) : Env :=
  d.withFamily E ++ d.ctorAxioms

theorem Env.find?_append_eq (E L : Env) (c : Name) :
    (E ++ L).find? c = (E.find? c).or (L.find? c) := by
  unfold Env.find?
  rw [List.find?_append]

namespace IndDecl

variable {d : IndDecl}

theorem find?_ctorAxioms_none {c : Name} :
    ∀ {cs : List Ctor}, c ∉ cs.map Ctor.name →
      Env.find? (cs.map fun k ↦ Decl.ax k.name d.nlevels (d.ctorType k)) c = none
  | [], _ => rfl
  | k :: cs, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    unfold Env.find?
    rw [List.map_cons, List.find?_cons_of_neg (by simp [Decl.names, h.1])]
    exact find?_ctorAxioms_none h.2

theorem find?_ctorAxioms_ctor :
    ∀ {cs : List Ctor}, (cs.map Ctor.name).Nodup → ∀ {k : Ctor}, k ∈ cs →
      Env.find? (cs.map fun k ↦ Decl.ax k.name d.nlevels (d.ctorType k)) k.name =
        some (Decl.ax k.name d.nlevels (d.ctorType k))
  | k₀ :: cs, hn, k, hk => by
    rw [List.map_cons, List.nodup_cons] at hn
    unfold Env.find?
    rw [List.map_cons]
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [List.find?_cons_of_pos (by simp [Decl.names])]
    · have hne : k.name ≠ k₀.name := fun h ↦ hn.1 (h ▸ List.mem_map_of_mem hk)
      rw [List.find?_cons_of_neg (by simp [Decl.names, hne])]
      exact find?_ctorAxioms_ctor hn.2 hk

theorem find?_ctorAxioms_inv {c : Name} {x : Decl} :
    ∀ {cs : List Ctor},
      Env.find? (cs.map fun k ↦ Decl.ax k.name d.nlevels (d.ctorType k)) c = some x →
      ∃ k ∈ cs, k.name = c ∧ x = Decl.ax k.name d.nlevels (d.ctorType k)
  | [], h => by simp [Env.find?] at h
  | k :: cs, h => by
    unfold Env.find? at h
    rw [List.map_cons] at h
    by_cases hc : k.name = c
    · rw [List.find?_cons_of_pos (by simp [Decl.names, hc])] at h
      exact ⟨k, List.mem_cons_self, hc, (Option.some.inj h).symm⟩
    · rw [List.find?_cons_of_neg (by simp [Decl.names, Ne.symm hc])] at h
      obtain ⟨k', hk', h₁, h₂⟩ := find?_ctorAxioms_inv h
      exact ⟨k', List.mem_cons_of_mem _ hk', h₁, h₂⟩

end IndDecl

/-- The lookups, bodies, and declarations in force of an environment extended by the
constructors as axioms are those of the environment, apart from the constructors. -/
theorem Env.find?_append_ctorAxioms {E : Env} {d : IndDecl} {c : Name} {x : Decl}
    (h : (E ++ d.ctorAxioms).find? c = some x) :
    E.find? c = some x ∨ (E.find? c = none ∧
      ∃ k ∈ d.ctors, k.name = c ∧ x = Decl.ax k.name d.nlevels (d.ctorType k)) := by
  rw [Env.find?_append_eq] at h
  cases hf : E.find? c with
  | some y =>
    rw [hf] at h
    exact Or.inl h
  | none =>
    rw [hf, Option.none_or] at h
    exact Or.inr ⟨rfl, IndDecl.find?_ctorAxioms_inv h⟩

theorem Env.rules_of_append_ctorAxioms {E : Env} {d : IndDecl} {t u : Term}
    (h : (E ++ d.ctorAxioms).rules.R t u) : E.rules.R t u := by
  have hind : ∀ {c : Name} {d' : IndDecl}, (E ++ d.ctorAxioms).find? c = some (.ind d') →
      E.find? c = some (.ind d') := fun hc ↦ by
    rcases Env.find?_append_ctorAxioms hc with hc | ⟨-, k, -, -, hx⟩
    · exact hc
    · cases hx
  rcases h with ⟨c, ls, body, hb, hcl, ht, hu⟩ | ⟨d', hin, hcl, hdist', hι⟩
  · refine Or.inl ⟨c, ls, body, ?_, hcl, ht, hu⟩
    unfold Env.body? at hb ⊢
    obtain ⟨y, hy, hyb⟩ := Option.bind_eq_some_iff.1 hb
    rcases Env.find?_append_ctorAxioms hy with hy | ⟨-, k, -, -, rfl⟩
    · rw [hy]
      exact hyb
    · simp [Decl.bodyOf?] at hyb
  · exact Or.inr ⟨d', ⟨hind hin.1, hind hin.2.1, fun c hc ↦ hind (hin.2.2 c hc)⟩, hcl, hdist',
      hι⟩

theorem Env.inForce_of_append_ctorAxioms {E : Env} {d d' : IndDecl}
    (h : (E ++ d.ctorAxioms).InForce d') : E.InForce d' := by
  have hind : ∀ {c : Name}, (E ++ d.ctorAxioms).find? c = some (.ind d') →
      E.find? c = some (.ind d') := fun hc ↦ by
    rcases Env.find?_append_ctorAxioms hc with hc | ⟨-, k, -, -, hx⟩
    · exact hc
    · cases hx
  exact ⟨hind h.1, hind h.2.1, fun c hc ↦ hind (h.2.2 c hc)⟩

/-- The constructors as axioms add no class system. -/
theorem Env.kgLe_of_append_ctorAxioms {E : Env} {d : IndDecl} :
    (E ++ d.ctorAxioms).KGLe E E.rules := fun _ _ hc ↦ by
  rcases Env.find?_append_ctorAxioms hc with hc | ⟨-, k, -, -, hx⟩
  · exact ⟨hc, Env.arity_kg hc⟩
  · cases hx

namespace IndDecl

variable {d : IndDecl} {E : Env}

/-- The names of a declaration with distinct names: the constructors' names are distinct and
differ from the family's and the recursor's. -/
theorem NamesDistinct.ctors (h : d.NamesDistinct) :
    d.name ∉ d.ctors.map Ctor.name ∧ d.recName ∉ d.ctors.map Ctor.name ∧
      (d.ctors.map Ctor.name).Nodup ∧ d.name ≠ d.recName := by
  simp only [IndDecl.NamesDistinct, IndDecl.names, List.nodup_cons, List.mem_cons,
    not_or] at h
  exact ⟨h.1.2, h.2.1, h.2.2, h.1.1⟩

theorem ctorEnv_type?_ctor (hfresh : ∀ c ∈ d.names, E.find? c = none)
    (hdist : d.NamesDistinct) {k : Ctor} (hk : k ∈ d.ctors) :
    (d.ctorEnv E).type? k.name = some (d.nlevels, d.ctorType k) := by
  obtain ⟨hD, -, hnd, -⟩ := hdist.ctors
  have hkE : E.find? k.name = none :=
    hfresh _ (by simp [IndDecl.names, List.mem_map_of_mem hk])
  have hkH : (d.withFamily E).find? k.name = none := by
    unfold IndDecl.withFamily
    rw [Env.find?_append_singleton, hkE, Option.none_or]
    have : k.name ∉ (Decl.ax d.name d.nlevels d.familyType).names := by
      simp only [Decl.names, List.mem_singleton]
      exact fun h ↦ hD (h ▸ List.mem_map_of_mem hk)
    rw [ite_eq_right this]
  unfold Env.type? IndDecl.ctorEnv
  rw [Env.find?_append_eq, hkH, Option.none_or, ctorAxioms, find?_ctorAxioms_ctor hnd hk]
  simp [Decl.typeOf?]

theorem ctorEnv_type?_le (hfresh : ∀ c ∈ d.names, E.find? c = none) (hdist : d.NamesDistinct) :
    ∀ c x, (d.ctorEnv E).type? c = some x → (E ++ [Decl.ind d]).type? c = some x := by
  intro c x hc
  unfold Env.type? at hc
  obtain ⟨y, hy, hyx⟩ := Option.bind_eq_some_iff.1 hc
  rcases Env.find?_append_ctorAxioms hy with hy | ⟨-, k, hk, rfl, rfl⟩
  · exact Env.withFamily_type?_le c x (by unfold Env.type?; rw [hy]; exact hyx)
  · simp only [Decl.typeOf?, ite_true, Option.some.injEq] at hyx
    subst hyx
    exact Env.type?_ind_ctor hfresh hdist hk

theorem ctorEnv_rules_le {t u : Term} (h : (d.ctorEnv E).rules.R t u) :
    (E ++ [Decl.ind d]).rules.R t u :=
  Env.withFamily_rules_le (Env.rules_of_append_ctorAxioms h)

/-- The environment of the constructors adds no class system to `E`. -/
theorem ctorEnv_kgLe : (d.ctorEnv E).KGLe (E ++ [Decl.ind d]) (E ++ [Decl.ind d]).rules :=
  Env.kgLe_of_append_ctorAxioms.trans Env.withFamily_kgLe

/-- A constructor is not declared in the environment of the family. -/
theorem withFamily_find?_ctor (hfresh : ∀ c ∈ d.names, E.find? c = none)
    (hdist : d.NamesDistinct) {k : Ctor} (hk : k ∈ d.ctors) :
    (d.withFamily E).find? k.name = none := by
  obtain ⟨hD, -, -, -⟩ := hdist.ctors
  unfold IndDecl.withFamily
  rw [Env.find?_append_singleton, hfresh _ (by simp [IndDecl.names, List.mem_map_of_mem hk]),
    Option.none_or]
  have : k.name ∉ (Decl.ax d.name d.nlevels d.familyType).names := by
    simp only [Decl.names, List.mem_singleton]
    exact fun h ↦ hD (h ▸ List.mem_map_of_mem hk)
  rw [ite_eq_right this]

/-- The constants of the environment of the family are not constructors. -/
theorem not_ctor_of_withFamily (hfresh : ∀ c ∈ d.names, E.find? c = none)
    (hdist : d.NamesDistinct) {c : Name} {x : Nat × Term}
    (hc : (d.withFamily E).type? c = some x) : c ∉ d.ctors.map Ctor.name := by
  intro hmem
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hmem
  simp [Env.type?, withFamily_find?_ctor hfresh hdist hk] at hc

theorem withFamily_wf (hW : (E ++ [Decl.ind d]).WF) (hKC : (E ++ [Decl.ind d]).KChecked) :
    (d.withFamily E).WF := by
  obtain ⟨hW₀, hfresh⟩ := hW.init
  obtain ⟨ℓ, hF⟩ := hKC.ind_inv.family.sound_sort hW₀.closedTypes E.rules_stable
    E.rules_levelCompat .empty
  exact Env.WF.ax hW₀ (hfresh _ (by simp [Decl.names, IndDecl.names])) hF

theorem withFamily_kchecked (hKC : (E ++ [Decl.ind d]).KChecked) : (d.withFamily E).KChecked :=
  Env.KChecked.ax hKC.init hKC.ind_inv.family

/-- The environment of the constructors is well formed and checked by the kernel, the
constructors' types being checked over the family. -/
theorem ctorEnv_wf (hW : (E ++ [Decl.ind d]).WF) (hKC : (E ++ [Decl.ind d]).KChecked) :
    (d.ctorEnv E).WF ∧ (d.ctorEnv E).KChecked := by
  obtain ⟨hW₀, hfresh⟩ := hW.init
  obtain ⟨hdist, -⟩ := hW.ind_inv
  obtain ⟨hD, -, hnd, -⟩ := hdist.ctors
  have hd := hKC.ind_inv
  have hWH := withFamily_wf hW hKC
  have hKCH := withFamily_kchecked hKC
  have key : ∀ j, j ≤ d.ctors.length →
      (d.withFamily E ++ (d.ctors.take j).map fun k ↦ Decl.ax k.name d.nlevels (d.ctorType k)).WF ∧
      (d.withFamily E ++ (d.ctors.take j).map fun k ↦
        Decl.ax k.name d.nlevels (d.ctorType k)).KChecked := by
    intro j
    induction j with
    | zero => intro _; simpa using ⟨hWH, hKCH⟩
    | succ j ih =>
      intro hj
      obtain ⟨hWj, hKCj⟩ := ih (by omega)
      have hjl : j < d.ctors.length := by omega
      have hkmem : d.ctors[j] ∈ d.ctors := List.getElem_mem hjl
      rw [List.take_succ_eq_append_getElem hjl, List.map_append, List.map_singleton,
        ← List.append_assoc]
      have hK : KType (d.withFamily E ++ (d.ctors.take j).map fun k ↦
          Decl.ax k.name d.nlevels (d.ctorType k))
          (d.withFamily E ++ (d.ctors.take j).map fun k ↦
            Decl.ax k.name d.nlevels (d.ctorType k)).rules d.nlevels true []
          (d.ctorType d.ctors[j]) :=
        (KCtorTyped.ctorType_ktype_withFamily hW₀.closedTypes hfresh hd.family
          (hd.ctors _ hkmem)).env_weakening
      obtain ⟨m, hm⟩ := hK.sound_sort hWj.closedTypes (Env.rules_stable _)
        (Env.rules_levelCompat _) .empty
      have hfr : (d.withFamily E ++ (d.ctors.take j).map fun k ↦
          Decl.ax k.name d.nlevels (d.ctorType k)).find? (d.ctors[j]).name = none := by
        rw [Env.find?_append_eq]
        have h₁ : (d.withFamily E).find? (d.ctors[j]).name = none := by
          unfold IndDecl.withFamily
          rw [Env.find?_append_singleton,
            hfresh _ (by simp [Decl.names, IndDecl.names, List.mem_map_of_mem hkmem]),
            Option.none_or]
          have : (d.ctors[j]).name ∉ (Decl.ax d.name d.nlevels d.familyType).names := by
            simp only [Decl.names, List.mem_singleton]
            exact fun h ↦ hD (h ▸ List.mem_map_of_mem hkmem)
          rw [ite_eq_right this]
        rw [h₁, Option.none_or]
        refine find?_ctorAxioms_none fun hmem ↦ ?_
        obtain ⟨k', hk', hk'n⟩ := List.mem_map.1 hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk'
        rw [List.getElem_take] at hk'n
        have hij := (List.Nodup.getElem_inj_iff hnd (i := i) (j := j) (hi := by simp at hi ⊢; omega)
          (hj := by simp; omega)).1 (by simpa using hk'n)
        simp at hi
        omega
      exact ⟨Env.WF.ax hWj hfr hm, Env.KChecked.ax hKCj hK⟩
  have := key d.ctors.length (Nat.le_refl _)
  rw [List.take_length] at this
  exact this

end IndDecl

namespace SSet

variable {V : Nat → ZFSet.{u}} {hV : ∀ n, IsGrothendieck (V n)} {hVV : ∀ n, V n ∈ V (n + 1)}

local notation "𝕄" => model V hV hVV

/-- A closed type whose levels are among the first `n` parameters has, at a valuation of the
levels, the value it has at the valuation read through the parameters. -/
theorem interp_params {E : Env} {n : Nat} {cv : Name → (Nat → Nat) → ZFSet.{u}}
    (hE : E.ClosedTypes) (hK : E.KTyped E.rules true) (hJ : SortJoin E E.rules n true)
    {A D : Term} (hA : Inf E E.rules n true [] A D) (hlw : A.LevelWF n) (lv : Nat → Nat)
    (ρ : Nat → ZFSet.{u}) :
    (𝕄).interp E E.rules n true cv lv [] A ρ =
      (𝕄).interp E E.rules n true cv (ModelStructure.levelsVal lv (Level.params n)) [] A ρ := by
  have h := Bidir.sInstL (M := 𝕄) (cv := cv) hE hK (Env.rules_stable E)
    (Env.rules_levelCompat E) hJ hJ (Level.params_wf n) lv hA .nil ρ
  simp only [Ctx.instL_nil, Term.instL_params hlw] at h
  exact h

/-- The value of a closed term does not depend on the environment. -/
theorem interp_closed_env {E : Env} {n : Nat} {cv : Name → (Nat → Nat) → ZFSet.{u}}
    {lv : Nat → Nat} {A : Term} (hA : A.Closed) (ρ ρ' : Nat → ZFSet.{u}) :
    (𝕄).interp E E.rules n true cv lv [] A ρ = (𝕄).interp E E.rules n true cv lv [] A ρ' :=
  SModel.interp_closedN_congr _ hA [] fun i hi ↦ absurd hi (Nat.not_lt_zero i)

/-- Whether a type with levels among the first `n` parameters is a proposition at a valuation of
the levels is whether it is one at the valuation read through the parameters. -/
theorem kisProp_params {E : Env} {n : Nat} (hE : E.ClosedTypes) (hK : E.KTyped E.rules true)
    {A D : Term} {m : Level} (hA : Inf E E.rules n true [] A D)
    (hD : E.TypeSort E.rules n true D m) (hlw : A.LevelWF n) (lv : Nat → Nat) :
    KIsProp E E.rules n true lv [] A ↔
      KIsProp E E.rules n true (ModelStructure.levelsVal lv (Level.params n)) [] A := by
  have h := KIsProp.instL_obs hE hK (Env.rules_stable E) (Env.rules_levelCompat E) (lv := lv)
    (Level.params_wf n) .nil hA hD
  simpa [Term.instL_params hlw] using h

variable (V hV hVV) in
/-- The valuation of the environment of the constructors: the `k`-th constructor denotes its
value at the valuation of the levels read through the parameters, under the valuation `cvF` of
the family's environment, and the other constants denote their values under `cvF`. -/
noncomputable def ctorCv (H : Env) (d : IndDecl) (cvF : Name → (Nat → Nat) → ZFSet.{u}) :
    Name → (Nat → Nat) → ZFSet.{u} := fun c ↦
  if hk : d.ctors.findIdx (fun k ↦ k.name = c) < d.ctors.length then
    fun lv ↦ ctorVal V hV hVV H d (ModelStructure.levelsVal lv (Level.params d.nlevels)) cvF
      (d.ctors.findIdx (fun k ↦ k.name = c)) (d.ctors[d.ctors.findIdx (fun k ↦ k.name = c)]'hk)
  else cvF c

theorem ctorCv_ctor {H : Env} {d : IndDecl} {cvF : Name → (Nat → Nat) → ZFSet.{u}}
    (hnd : (d.ctors.map Ctor.name).Nodup) {k : Nat} (hk : k < d.ctors.length) :
    ctorCv V hV hVV H d cvF (d.ctors[k]).name = fun lv ↦
      ctorVal V hV hVV H d (ModelStructure.levelsVal lv (Level.params d.nlevels)) cvF k
        d.ctors[k] := by
  have hidx : d.ctors.findIdx (fun c ↦ c.name = (d.ctors[k]).name) = k := by
    rw [List.findIdx_eq hk]
    refine ⟨by simp, fun j hj ↦ ?_⟩
    have hne : (d.ctors[j]).name ≠ (d.ctors[k]).name := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hnd (i := j) (j := k) (hi := by simp; omega)
        (hj := by simp; omega)).1 (by simpa using h)
      omega
    simpa using hne
  have hlt : d.ctors.findIdx (fun c ↦ c.name = (d.ctors[k]).name) < d.ctors.length := by
    rw [hidx]
    exact hk
  have key : ∀ (j : Nat) (hj : j < d.ctors.length), j = k → (fun lv ↦
      ctorVal V hV hVV H d (ModelStructure.levelsVal lv (Level.params d.nlevels)) cvF j
        (d.ctors[j]'hj)) = fun lv ↦
      ctorVal V hV hVV H d (ModelStructure.levelsVal lv (Level.params d.nlevels)) cvF k
        d.ctors[k] := by
    rintro j hj rfl
    rfl
  unfold ctorCv
  rw [dite_eq_left hlt]
  exact key _ hlt hidx

theorem ctorCv_of_not {H : Env} {d : IndDecl} {cvF : Name → (Nat → Nat) → ZFSet.{u}} {c : Name}
    (h : c ∉ d.ctors.map Ctor.name) : ctorCv V hV hVV H d cvF c = cvF c := by
  have hidx : d.ctors.findIdx (fun k ↦ k.name = c) = d.ctors.length :=
    List.findIdx_eq_length.2 fun k hk ↦ by
      simp only [decide_eq_false_iff_not]
      exact fun hkc ↦ h (hkc ▸ List.mem_map_of_mem hk)
  unfold ctorCv
  rw [dite_eq_right (by omega)]

section Step

variable {E : Env} {d : IndDecl} (D : EnvData V hV hVV E) (hW : (E ++ [Decl.ind d]).WF)
  (hKC : (E ++ [Decl.ind d]).KChecked)

include hW hKC in
/-- The indices and the parameters do not mention the family. -/
theorem famFree : ∀ T ∈ d.indices ++ d.params, ¬ Mentions d.name T.erase := by
  intro T hT hm
  have hfresh := hW.init.2 d.name (by simp [Decl.names, IndDecl.names])
  obtain ⟨x, hx⟩ := (IndDecl.famTele_wf hKC.ind_inv.family).mentions T hT d.name
    (Term.mentions_of_erase hm)
  simp [Env.type?, hfresh] at hx

include hW hKC in
/-- The family's telescope is defined in the environment of the family, at every valuation of
the levels, by validity in the model of `E`. -/
theorem defI (lv : Nat → Nat) :
    (𝕄).TeleDefined (d.withFamily E) (d.withFamily E).rules d.nlevels true D.cv lv [] ρ₀
      (d.indices ++ d.params) := by
  obtain ⟨hW₀, -⟩ := hW.init
  have hKC₀ := hKC.init
  have hK₀ := hKC₀.ktyped hW₀
  have hIP := IndDecl.famTele_wf hKC.ind_inv.family
  let EM := D.model hW₀ hKC₀ d.nlevels
  have hTD := SEnvModel.teleDefined hW₀ (Env.AnnotatedBy.refl hW₀ hK₀) hK₀
    (hKC₀.ktypedBodies hW₀) (hKC₀.kindWf hW₀) EM lv (EM.envOf_nil lv ρ₀)
    (Δ := d.indices ++ d.params) (by simpa using hIP)
  have hWH := IndDecl.withFamily_wf hW hKC
  have hKCH := IndDecl.withFamily_kchecked hKC
  have hsame := SModel.teleSame_envWeak hW₀.closedTypes hK₀ (Env.rules_stable E)
    (Env.rules_levelCompat E) (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append
    hWH.closedTypes (hKCH.ktyped hWH) (Env.rules_stable _) (Env.rules_levelCompat _)
      (hKCH.sortJoin hWH _)
    (M := 𝕄) (cv := D.cv) (cv' := D.cv) (fun _ _ _ ↦ rfl) lv (Γ := []) (by simpa using hIP)
  exact hsame.teleDefined.1 hTD

include hW hKC in
/-- The family's type at a valuation of the levels is defined in `E`, with the value the
family's type has in the environment of the family at the valuation read through the
parameters. -/
theorem famType_val (lv : Nat → Nat) (ρ : Nat → ZFSet.{u}) :
    (𝕄).interp E E.rules d.nlevels true D.cv lv [] d.familyType ρ =
      (𝕄).interp (d.withFamily E) (d.withFamily E).rules d.nlevels true D.cv
        (ModelStructure.levelsVal lv (Level.params d.nlevels)) [] d.familyType ρ₀ := by
  obtain ⟨hW₀, -⟩ := hW.init
  have hKC₀ := hKC.init
  have hK₀ := hKC₀.ktyped hW₀
  have hWH := IndDecl.withFamily_wf hW hKC
  have hKCH := IndDecl.withFamily_kchecked hKC
  obtain ⟨Df, m, hFD, -⟩ := hKC.ind_inv.family
  obtain ⟨ℓF, hF⟩ := hKC.ind_inv.family.sound_sort hW₀.closedTypes E.rules_stable
    E.rules_levelCompat .empty
  have hFcl : d.familyType.Closed := (hF.closed hW₀.closedTypes).1
  rw [interp_params hW₀.closedTypes hK₀ (hKC₀.sortJoin hW₀ _) hFD hF.levelWF.1,
    interp_closed_env hFcl ρ ρ₀]
  exact Bidir.sEnvWeak hW₀.closedTypes hK₀ (Env.rules_stable E) (Env.rules_levelCompat E)
    (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append hWH.closedTypes (hKCH.ktyped hWH)
    (Env.rules_stable _) (Env.rules_levelCompat _) (hKCH.sortJoin hWH _) (M := 𝕄)
    (fun _ _ _ ↦ rfl) _ hFD .nil ρ₀

include hW hKC in
/-- The family's type is not a proposition. -/
theorem famType_not_prop (lv : Nat → Nat) :
    ¬ KIsProp E E.rules d.nlevels true lv [] d.familyType := by
  obtain ⟨hW₀, -⟩ := hW.init
  have hKC₀ := hKC.init
  have hK₀ := hKC₀.ktyped hW₀
  have hFK := hKC.ind_inv.family
  rw [IndDecl.familyType, ← pis_append] at hFK ⊢
  exact KIsProp.not_pis_sort hW₀.closedTypes hK₀ (Env.rules_stable E) (Env.rules_levelCompat E)
    .nil hFK

/-- The model of the environment of the family in which the family denotes the code of the
singletons. -/
noncomputable def unitData : EnvData V hV hVV (d.withFamily E) :=
  D.ax (c := d.name) (n := d.nlevels) (A := d.familyType) (IndDecl.withFamily_wf hW hKC)
    (IndDecl.withFamily_kchecked hKC)
    (fun lv ↦ unitCode V hV hVV (d.withFamily E) d D.cv
      (ModelStructure.levelsVal lv (Level.params d.nlevels))) fun lv ρ ↦ by
    have hWH := IndDecl.withFamily_wf hW hKC
    have hKCH := IndDecl.withFamily_kchecked hKC
    have hfresh := hW.init.2 d.name (by simp [Decl.names, IndDecl.names])
    obtain ⟨w, hw, hmem⟩ := unitCode_mem (E := d.withFamily E) hWH.closedTypes (hKCH.ktyped hWH)
      ((hKCH.ktyped hWH) _ _ _ (IndDecl.withFamily_type?_name hfresh))
      (defI D hW hKC (ModelStructure.levelsVal lv (Level.params d.nlevels)))
    refine ⟨w, (famType_val D hW hKC lv ρ).trans hw, hmem, fun hp ↦
      absurd hp (famType_not_prop hW hKC lv)⟩

theorem unitData_cv (c : Name) : (unitData D hW hKC).cv c = if c = d.name then
    (fun lv ↦ unitCode V hV hVV (d.withFamily E) d D.cv
      (ModelStructure.levelsVal lv (Level.params d.nlevels))) else D.cv c := rfl

include hW hKC in
/-- The parameters read alike under valuations that agree off the family. -/
theorem params_teleVals_iff {cv₁ cv₂ : Name → (Nat → Nat) → ZFSet.{u}}
    (h : ∀ c, c ≠ d.name → cv₁ c = cv₂ c) (lv : Nat → Nat) (ps : List ZFSet.{u}) :
    (𝕄).TeleVals (d.withFamily E) (d.withFamily E).rules d.nlevels true cv₁ lv [] ρ₀ d.params ps ↔
      (𝕄).TeleVals (d.withFamily E) (d.withFamily E).rules d.nlevels true cv₂ lv [] ρ₀ d.params
        ps := by
  have hsame : SModel.TeleSame (𝕄) (d.withFamily E) (d.withFamily E).rules d.nlevels cv₁
      (d.withFamily E) (d.withFamily E).rules d.nlevels cv₂ true lv [] d.params :=
    SModel.teleSame_cv (Env.rules_stable _) (Env.rules_levelCompat _) fun B hB c hc ↦
      h c fun hcd ↦ famFree hW hKC B (List.mem_append_right _ hB) (hcd ▸ hc)
  exact hsame.teleVals ps

include hW hKC in
/-- At a valuation read through the parameters and values of the parameters, the fibers of the
family's fixed point are sets in the universe of the family's level: a family of propositions
has fibers inside `{∅}`, and the fibers of a data family are bounded by the arities of the
constructors (`indFam_mem`), whose argument types lie in the universe below the result level in
the model of the singletons (`argsIn_of_unit`). -/
theorem fib_mem (hω : ZFSet.omega ∈ V 0) {lv : Nat → Nat}
    (hlv : ModelStructure.levelsVal lv (Level.params d.nlevels) = lv) {ps : List ZFSet.{u}}
    (hps : (𝕄).TeleVals (d.withFamily E) (d.withFamily E).rules d.nlevels true D.cv lv [] ρ₀
      d.params ps) (is : List ZFSet.{u}) :
    famSet V hV hVV (d.withFamily E) d D.cv lv ps is ∈ (𝕄).El ((𝕄).sortVal (d.level.eval lv)) ∧
      ∃ Z : ZFSet.{u}, (Z : Set ZFSet.{u}) =
        indFam V hV hVV (d.withFamily E) d D.cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps) is := by
  by_cases hdata : d.level.eval lv = 0
  · refine ⟨by rw [hdata]; exact famSet_mem_prop hdata ps is, ZFSet.sep (fun x ↦ x ∈ indFam V hV hVV
      (d.withFamily E) d D.cv lv (SModel.pushAll (M := 𝕄) ρ₀ ps) is) {∅}, ?_⟩
    ext x
    change x ∈ ZFSet.sep _ _ ↔ _
    rw [ZFSet.mem_sep, ZFSet.mem_singleton]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨eq_empty_of_mem_indFam hdata hx, hx⟩⟩
  · have hWH := IndDecl.withFamily_wf hW hKC
    have hKCH := IndDecl.withFamily_kchecked hKC
    have hKH := hKCH.ktyped hWH
    have hfresh := hW.init.2 d.name (by simp [Decl.names, IndDecl.names])
    have hadm := hW.ind_inv.2
    let EMu := (unitData D hW hKC).model hWH hKCH d.nlevels
    have hcvu : ∀ c, c ≠ d.name → EMu.cv c = D.cv c := fun c hc ↦ by
      simp [EMu, unitData_cv, hc]
    have hDu : EMu.cv d.name lv = unitCode V hV hVV (d.withFamily E) d D.cv lv := by
      simp [EMu, unitData_cv, hlv]
    have hP : KWfCtx (d.withFamily E) (d.withFamily E).rules d.nlevels true d.params := by
      have := (IndDecl.famTele_wf hKC.ind_inv.family).drop d.indices.length
      rw [List.drop_left] at this
      exact KWfCtx.mono' (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append this
    have hpsu := (params_teleVals_iff hW hKC (cv₁ := D.cv) (cv₂ := EMu.cv)
      (fun c hc ↦ (hcvu c hc).symm) lv ps).1 hps
    have hω' : ZFSet.omega ∈ V (d.level.eval lv - 1) := subset_of_le hV hVV (Nat.zero_le _) hω
    have hA : ∀ (k : Nat) (hk : k < d.ctors.length), ArgsIn V hV hVV (d.withFamily E) d D.cv lv
        (V (d.level.eval lv - 1)) (SModel.pushAll (M := 𝕄) ρ₀ ps) (d.ctors[k]).args :=
      fun k hk ↦ argsIn_of_unit hWH hKH (hKCH.ktypedBodies hWH) (hKCH.kindWf hWH) EMu hcvu hDu
        (IndDecl.withFamily_type?_name hfresh) hlv (defI D hW hKC lv) hdata hP hpsu _
        (hKC.ind_inv.ctors _ (List.getElem_mem hk)).args
        (hadm.positive _ (List.getElem_mem hk)).1 (hadm.nondep _ (List.getElem_mem hk))
        (hKC.ind_inv.ctors _ (List.getElem_mem hk)).recur
        (hKC.ind_inv.universes _ (List.getElem_mem hk))
    obtain ⟨Z, -, hZ⟩ := indFam_mem (hV _) hω' hdata hA is
    exact ⟨famSet_mem_data hdata hω' hA is, Z, hZ⟩

/-- The model of the environment of the family in which the family denotes the code of its
fibers. -/
noncomputable def famData (hω : ZFSet.omega ∈ V 0) : EnvData V hV hVV (d.withFamily E) :=
  D.ax (c := d.name) (n := d.nlevels) (A := d.familyType) (IndDecl.withFamily_wf hW hKC)
    (IndDecl.withFamily_kchecked hKC)
    (fun lv ↦ famCode V hV hVV (d.withFamily E) d D.cv
      (ModelStructure.levelsVal lv (Level.params d.nlevels))) fun lv ρ ↦ by
    have hWH := IndDecl.withFamily_wf hW hKC
    have hKCH := IndDecl.withFamily_kchecked hKC
    have hfresh := hW.init.2 d.name (by simp [Decl.names, IndDecl.names])
    obtain ⟨w, hw, hmem⟩ := famCode_mem (E := d.withFamily E) hWH.closedTypes (hKCH.ktyped hWH)
      ((hKCH.ktyped hWH) _ _ _ (IndDecl.withFamily_type?_name hfresh))
      (defI D hW hKC (ModelStructure.levelsVal lv (Level.params d.nlevels)))
      fun ps hps is ↦ (fib_mem D hW hKC hω (levelsVal_params_idem lv d.nlevels) hps is).1
    exact ⟨w, (famType_val D hW hKC lv ρ).trans hw, hmem, fun hp ↦
      absurd hp (famType_not_prop hW hKC lv)⟩

theorem famData_cv (hω : ZFSet.omega ∈ V 0) (c : Name) : (famData D hW hKC hω).cv c =
    if c = d.name then (fun lv ↦ famCode V hV hVV (d.withFamily E) d D.cv
      (ModelStructure.levelsVal lv (Level.params d.nlevels))) else D.cv c := rfl

include hW hKC in
theorem ctorCv_agree_withFamily (hω : ZFSet.omega ∈ V 0) :
    ∀ c x, (d.withFamily E).type? c = some x →
      (famData D hW hKC hω).cv c = ctorCv V hV hVV (d.withFamily E) d (famData D hW hKC hω).cv c :=
  fun _ _ hc ↦ (ctorCv_of_not (IndDecl.not_ctor_of_withFamily hW.init.2 hW.ind_inv.1 hc)).symm

/-- The model of the environment of the constructors: the family denotes its code and each
constructor its value (`ctorVal`), which lies in its type (`ctorVal_mem`). -/
noncomputable def ctorData (hω : ZFSet.omega ∈ V 0) : EnvData V hV hVV (d.ctorEnv E) where
  cv := ctorCv V hV hVV (d.withFamily E) d (famData D hW hKC hω).cv
  const_mem {c n' A'} hc lv ρ := by
    obtain ⟨hW₀, hfresh⟩ := hW.init
    obtain ⟨hdist, hadm⟩ := hW.ind_inv
    obtain ⟨-, -, hnd, -⟩ := hdist.ctors
    have hWH := IndDecl.withFamily_wf hW hKC
    have hKCH := IndDecl.withFamily_kchecked hKC
    have hKH := hKCH.ktyped hWH
    obtain ⟨hW₂, hKC₂⟩ := IndDecl.ctorEnv_wf hW hKC
    have hK₂ := hKC₂.ktyped hW₂
    have hagree := ctorCv_agree_withFamily D hW hKC hω
    unfold Env.type? at hc
    obtain ⟨y, hy, hyx⟩ := Option.bind_eq_some_iff.1 hc
    rcases Env.find?_append_ctorAxioms hy with hy | ⟨-, k, hk, rfl, rfl⟩
    · have hcH : (d.withFamily E).type? c = some (n', A') := by
        unfold Env.type?
        rw [hy]
        exact hyx
      exact constMem_extend hWH.closedTypes hKH (fun _ _ ↦ Env.type?_append) Env.rules_append
        Env.KGLe.append hW₂.closedTypes hK₂ (hKC₂.sortJoin hW₂) hagree
        (fun _ ↦ congrFun (hagree _ _ hcH) _) (hKH _ _ _ hcH)
          ((famData D hW hKC hω).const_mem hcH lv ρ)
    · simp only [Decl.typeOf?, ite_true, Option.some.injEq, Prod.mk.injEq] at hyx
      obtain ⟨rfl, rfl⟩ := hyx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
      set lvn := ModelStructure.levelsVal lv (Level.params d.nlevels) with hlvn
      have hlvn' : ModelStructure.levelsVal lvn (Level.params d.nlevels) = lvn :=
        levelsVal_params_idem lv d.nlevels
      let EMF := (famData D hW hKC hω).model hWH hKCH d.nlevels
      have hcvF : ∀ c, c ≠ d.name → EMF.cv c = D.cv c := fun c hc ↦ by
        simp [EMF, famData_cv, hc]
      have hDv : EMF.cv d.name lvn = famCode V hV hVV (d.withFamily E) d D.cv lvn := by
        simp [EMF, famData_cv, hlvn']
      have hfresh' : ∀ c ∈ d.names, E.find? c = none := hfresh
      have hCt := hKC.ind_inv.ctors _ hk
      have hcK := IndDecl.KCtorTyped.ctorType_ktype_withFamily hW₀.closedTypes hfresh'
        hKC.ind_inv.family hCt
      have hset : ∀ ps, (𝕄).TeleVals (d.withFamily E) (d.withFamily E).rules d.nlevels true
          EMF.cv lvn [] ρ₀ d.params ps → ∀ is, ∃ Z : ZFSet.{u}, (Z : Set ZFSet.{u}) =
            indFam V hV hVV (d.withFamily E) d D.cv lvn (SModel.pushAll (M := 𝕄) ρ₀ ps) is :=
        fun ps hps is ↦ (fib_mem D hW hKC hω hlvn' ((params_teleVals_iff hW hKC
          (cv₁ := EMF.cv) (cv₂ := D.cv) hcvF lvn ps).1 hps) is).2
      obtain ⟨w, hw, hmem, hpw⟩ := ctorVal_mem hWH hKH (hKCH.ktypedBodies hWH) (hKCH.kindWf hWH)
        EMF hcvF hDv (IndDecl.withFamily_type?_name (hfresh _ (by simp [Decl.names,
          IndDecl.names]))) hlvn' (defI D hW hKC lvn) hadm.positive hadm.nondep hi hCt hcK hset ρ
      -- in the environment of the constructors, at the valuation read through the parameters
      obtain ⟨w', hw', hmem', hpw'⟩ := constMem_extend (v := fun _ ↦
          ctorVal V hV hVV (d.withFamily E) d lvn EMF.cv i d.ctors[i])
        (v' := fun _ ↦ ctorVal V hV hVV (d.withFamily E) d lvn EMF.cv i d.ctors[i])
        hWH.closedTypes hKH (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append
          hW₂.closedTypes hK₂
        (hKC₂.sortJoin hW₂) hagree (fun _ ↦ rfl) hcK ⟨w, hw, hmem, hpw⟩
      -- the valuation of the levels
      have hcK₂ := hK₂ _ _ _ (IndDecl.ctorEnv_type?_ctor hfresh' hdist hk)
      obtain ⟨Dc, mc, hcinf, hcD⟩ := hcK₂
      obtain ⟨m, hm⟩ := hcK.sound_sort hWH.closedTypes (Env.rules_stable _)
        (Env.rules_levelCompat _) .empty
      have hclw := hm.levelWF.1
      refine ⟨w', (interp_params hW₂.closedTypes hK₂ (hKC₂.sortJoin hW₂ _) hcinf hclw lv ρ).trans
        hw', ?_, fun hp ↦ hpw' ((kisProp_params hW₂.closedTypes hK₂ hcinf hcD hclw lv).1 hp)⟩
      rw [ctorCv_ctor hnd hi]
      exact hmem'
  body_val {c n' A' body} hc lv ρ := by
    have hWH := IndDecl.withFamily_wf hW hKC
    have hKCH := IndDecl.withFamily_kchecked hKC
    have hKH := hKCH.ktyped hWH
    obtain ⟨hW₂, hKC₂⟩ := IndDecl.ctorEnv_wf hW hKC
    have hagree := ctorCv_agree_withFamily D hW hKC hω
    rcases Env.find?_append_ctorAxioms hc with hc | ⟨-, k, -, -, hx⟩
    · have hty : (d.withFamily E).type? c = some (n', A') := Env.type?_of_find? hc
      rw [← congrFun (hagree _ _ hty) lv]
      exact bodyVal_extend hWH.closedTypes hKH (fun _ _ ↦ Env.type?_append) Env.rules_append
        Env.KGLe.append hW₂.closedTypes (hKC₂.ktyped hW₂) (hKC₂.sortJoin hW₂) hagree
        (hKCH.ktypedBodies hWH _ _ _ _ hc) ((famData D hW hKC hω).body_val hc lv ρ)
    · cases hx
  iota d' hd' := ((famData D hW hKC hω).iota d' (Env.inForce_of_append_ctorAxioms hd')).extend
    (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append
    (ctorCv_agree_withFamily D hW hKC hω)
  kg_ent := kgEnt_extend Env.kgLe_of_append_ctorAxioms (ctorCv_agree_withFamily D hW hKC hω)
    (famData D hW hKC hω).kg_ent
  kg_anc := kgAnc_extend Env.kgLe_of_append_ctorAxioms (ctorCv_agree_withFamily D hW hKC hω)
    (famData D hW hKC hω).kg_anc
  kg_join := kgJoin_extend Env.kgLe_of_append_ctorAxioms (ctorCv_agree_withFamily D hW hKC hω)
    (famData D hW hKC hω).kg_join
  kg_sing := kgSing_extend Env.kgLe_of_append_ctorAxioms (ctorCv_agree_withFamily D hW hKC hω)
    (famData D hW hKC hω).kg_sing
  kg_cls_sub_set := kgClsSubSet_extend Env.kgLe_of_append_ctorAxioms
    (ctorCv_agree_withFamily D hW hKC hω) (famData D hW hKC hω).kg_cls_sub_set
  kg_cls_mem := kgClsMem_extend Env.kgLe_of_append_ctorAxioms
    (ctorCv_agree_withFamily D hW hKC hω) (famData D hW hKC hω).kg_cls_mem
  kg_cls_ent := kgClsEnt_extend Env.kgLe_of_append_ctorAxioms
    (ctorCv_agree_withFamily D hW hKC hω) (famData D hW hKC hω).kg_cls_ent
  kg_ref := kgRef_extend Env.kgLe_of_append_ctorAxioms
    (ctorCv_agree_withFamily D hW hKC hω) (famData D hW hKC hω).kg_ref

theorem ctorData_cv (hω : ZFSet.omega ∈ V 0) :
    (ctorData D hW hKC hω).cv = ctorCv V hV hVV (d.withFamily E) d (famData D hW hKC hω).cv :=
  rfl

end Step

end SSet

end Eigenius
