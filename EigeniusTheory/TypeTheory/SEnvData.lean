module

public import EigeniusTheory.TypeTheory.SIotaSound

/-!
# The model of a kernel-checked environment

Chapter 2, Section 2.9.3 (the model of an environment).

The kernel checks each declaration of an environment in K₁ over the declarations before it
(`Env.KChecked`, with `IndDecl.KChecked` for an inductive declaration): the type of an axiom is
a type, the body of a definition checks against its type, and an inductive declaration's family
type is a type, its constructors are checked over the family, the universe constraint holds,
and its recursor eliminates into every universe only if the result level is at least `1` or the
declaration is a subsingleton whose data arguments Rule `ι` reads off the indices
(`IndDecl.KForcedSubsingleton`). A well-formed
environment checked in this way satisfies the hypotheses of the consistency theorems on the
typing of its declarations (`Env.KChecked.ktyped`, `Env.KChecked.ktypedBodies`,
`Env.KChecked.kindWf`).

The data of a model of such an environment in the set-theoretic model (`SSet.EnvData`) is a
valuation of the constants under which each constant lies in its type and each transparent
definition denotes its body, with the semantics of the recursor of each inductive declaration in
force (`SSet.IotaData`), which carries over to extensions (`SSet.IotaData.extend`) and makes
the rules `ι` sound (`SSet.EnvData.model`, by `RecSetting.iota_sound`), with the inclusions
of Rules `Class-Ent` and `Class-Sub` for the class systems in force, and with joins denoting
unions and singletons denoting sets of one element. The model extends by an
axiom with a value of its type (`SSet.EnvData.ax`) and by a definition, which denotes the value
of its body by validity in the model before it (`SSet.EnvData.defn`); `SEnvRec` gives the step
for an inductive declaration and `SEnvKG` the step for a class system.
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-! ### The kernel's checks over the prefixes -/

/-- The kernel's check of an inductive declaration over the environment `E` before it, in K₁:
the family's type is a type, the constructors are checked over the family, the universe
constraint holds, and the recursor eliminates into every universe only if the result level is at
least `1` or the declaration is a subsingleton whose data arguments Rule `ι` reads off the
indices. -/
structure IndDecl.KChecked (d : IndDecl) (E : Env) : Prop where
  family : KType E E.rules d.nlevels true [] d.familyType
  ctors : ∀ c ∈ d.ctors, d.KCtorTyped (d.withFamily E) c
  universes : ∀ c ∈ d.ctors, d.KArgsUniverseOk (d.withFamily E) c.args
  elim : d.largeElim = true →
    Level.succ Level.zero ≤ d.level ∨ d.KForcedSubsingleton (d.withFamily E)

/-- An environment whose declarations the kernel checks in K₁, each over the declarations before
it. A class system declares the types `Set` and its classes, types of K₁ by its well-formedness,
and has nothing further to check. -/
inductive Env.KChecked : Env → Prop
  | empty : Env.KChecked []
  | ax {E : Env} {c : Name} {n : Nat} {A : Term} : Env.KChecked E →
      KType E E.rules n true [] A → Env.KChecked (E ++ [Decl.ax c n A])
  | defn {E : Env} {c : Name} {n : Nat} {A t : Term} {tr : Bool} : Env.KChecked E →
      KType E E.rules n true [] A → Chk E E.rules n true [] t A →
      Env.KChecked (E ++ [Decl.defn c n A t tr])
  | ind {E : Env} {d : IndDecl} : Env.KChecked E → d.KChecked E → Env.KChecked (E ++ [Decl.ind d])
  | kg {E : Env} {k : KGDecl} : Env.KChecked E → Env.KChecked (E ++ [Decl.kg k])

/-! ### The prefixes of a well-formed environment -/

/-- The environment before the last declaration of a well-formed environment is well formed, and
the names of the last declaration are fresh in it. -/
theorem Env.WF.init {E : Env} {x : Decl} (h : (E ++ [x]).WF) :
    E.WF ∧ ∀ c ∈ x.names, E.find? c = none := by
  generalize hE' : E ++ [x] = E₀ at h
  cases h with
  | empty => simp at hE'
  | ax hW hf _ =>
    obtain ⟨rfl, hx⟩ := List.append_inj' hE' rfl
    cases hx
    exact ⟨hW, fun c hc ↦ by simp [Decl.names] at hc; exact hc ▸ hf⟩
  | defn hW hf _ _ =>
    obtain ⟨rfl, hx⟩ := List.append_inj' hE' rfl
    cases hx
    exact ⟨hW, fun c hc ↦ by simp [Decl.names] at hc; exact hc ▸ hf⟩
  | ind hW hf _ _ =>
    obtain ⟨rfl, hx⟩ := List.append_inj' hE' rfl
    cases hx
    exact ⟨hW, hf⟩
  | kg hW hf _ =>
    obtain ⟨rfl, hx⟩ := List.append_inj' hE' rfl
    cases hx
    exact ⟨hW, hf⟩

/-- The last inductive declaration of a well-formed environment binds distinct names and is
admissible over the environment before it. -/
theorem Env.WF.ind_inv {E : Env} {d : IndDecl} (h : (E ++ [Decl.ind d]).WF) :
    d.NamesDistinct ∧ d.Admissible E := by
  generalize hE' : E ++ [Decl.ind d] = E₀ at h
  cases h with
  | empty => simp at hE'
  | ax _ _ _ =>
    obtain ⟨-, hx⟩ := List.append_inj' hE' rfl
    cases hx
  | defn _ _ _ _ =>
    obtain ⟨-, hx⟩ := List.append_inj' hE' rfl
    cases hx
  | ind _ _ hdist hadm =>
    obtain ⟨rfl, hx⟩ := List.append_inj' hE' rfl
    cases hx
    exact ⟨hdist, hadm⟩
  | kg _ _ _ =>
    obtain ⟨-, hx⟩ := List.append_inj' hE' rfl
    cases hx

/-- The class system of the last declaration of a well-formed environment is well formed. -/
theorem Env.WF.kg_inv {E : Env} {k : KGDecl} (h : (E ++ [Decl.kg k]).WF) : k.WF := by
  generalize hE' : E ++ [Decl.kg k] = E₀ at h
  cases h with
  | empty => simp at hE'
  | ax _ _ _ => obtain ⟨-, hx⟩ := List.append_inj' hE' rfl; cases hx
  | defn _ _ _ _ => obtain ⟨-, hx⟩ := List.append_inj' hE' rfl; cases hx
  | ind _ _ _ _ => obtain ⟨-, hx⟩ := List.append_inj' hE' rfl; cases hx
  | kg _ _ hk => obtain ⟨-, hx⟩ := List.append_inj' hE' rfl; cases hx; exact hk

/-- A declaration in force in an environment extended by a declaration with fresh names is in
force before it, or is the new declaration. -/
theorem Env.inForce_append_singleton {E : Env} {x : Decl} {d : IndDecl}
    (hfresh : ∀ c ∈ x.names, E.find? c = none) (h : (E ++ [x]).InForce d) :
    E.InForce d ∨ x = .ind d := by
  have hcase : ∀ c, (E ++ [x]).find? c = some (.ind d) →
      E.find? c = some (.ind d) ∨ (c ∈ x.names ∧ x = .ind d) := by
    intro c hc
    rw [Env.find?_append_singleton] at hc
    cases hf : E.find? c with
    | some y =>
      rw [hf] at hc
      exact Or.inl hc
    | none =>
      rw [hf, Option.none_or] at hc
      split_ifs at hc with hcx
      exact Or.inr ⟨hcx, Option.some.inj hc⟩
  rcases hcase _ h.1 with hD | ⟨-, hx⟩
  · have hnot : x ≠ .ind d := by
      rintro rfl
      have := hfresh d.name (by simp [Decl.names, IndDecl.names])
      rw [this] at hD
      cases hD
    refine Or.inl ⟨hD, ?_, fun c hc ↦ ?_⟩
    · rcases hcase _ h.2.1 with h' | ⟨-, hx⟩
      · exact h'
      · exact absurd hx hnot
    · rcases hcase _ (h.2.2 c hc) with h' | ⟨-, hx⟩
      · exact h'
      · exact absurd hx hnot
  · exact Or.inr hx

/-! ### The typing of the declarations -/

/-- A constructor checked over the family has a type of K₁ there. -/
theorem IndDecl.KCtorTyped.ctorType_ktype_withFamily {d : IndDecl} {E : Env} {c : Ctor}
    (hE : E.ClosedTypes) (hfresh : ∀ c ∈ d.names, E.find? c = none)
    (hfam : KType E E.rules d.nlevels true [] d.familyType) (h : d.KCtorTyped (d.withFamily E) c) :
    KType (d.withFamily E) (d.withFamily E).rules d.nlevels true [] (d.ctorType c) := by
  obtain ⟨ℓF, hF⟩ := hfam.sound_sort hE E.rules_stable E.rules_levelCompat .empty
  have hFc : ClosedN d.familyType 0 := (hF.closed hE).1
  have hE' : (d.withFamily E).ClosedTypes := IndDecl.withFamily_closedTypes hE hFc
  have hFlw : d.familyType.LevelWF d.nlevels := hF.levelWF.1
  have hD' : (d.withFamily E).type? d.name = some (d.nlevels, d.familyType) := by
    unfold Env.type? IndDecl.withFamily
    rw [Env.find?_append_singleton_new (hfresh _ (by simp [IndDecl.names]))
      (by simp [Decl.names])]
    simp [Decl.typeOf?]
  have hfam' : KType (d.withFamily E) (d.withFamily E).rules d.nlevels true [] d.familyType :=
    hfam.env_weakening
  have hP' : KWfCtx (d.withFamily E) (d.withFamily E).rules d.nlevels true d.params := by
    have := h.args.drop (d.argTypes c.args).length
    rwa [List.drop_left] at this
  exact KType.pis_sort (Θ := d.params) (Γ := []) (by simpa using hP')
    (by simpa using h.ctorType_ktype hE' hD' hFlw hfam')

/-- The declared types of a well-formed environment checked by the kernel are types of K₁. -/
theorem Env.KChecked.ktyped {E : Env} (h : E.KChecked) (hW : E.WF) : E.KTyped E.rules true := by
  induction h with
  | empty => intro c n A hc; simp [Env.type?, Env.find?] at hc
  | ax hE hA ih =>
    intro c' n' A' hc
    rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · exact (ih hW.init.1 _ _ _ hc).env_weakening
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx
      cases hx
      exact hA.env_weakening
  | defn hE hA _ ih =>
    intro c' n' A' hc
    rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · exact (ih hW.init.1 _ _ _ hc).env_weakening
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx
      cases hx
      exact hA.env_weakening
  | @ind E d hE hd ih =>
    obtain ⟨hW₀, hfresh⟩ := hW.init
    obtain ⟨hdist, -⟩ := hW.ind_inv
    have hE₀ : E.ClosedTypes := hW₀.closedTypes
    intro c' n' A' hc
    rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · exact (ih hW₀ _ _ _ hc).env_weakening
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx with h₁ h₂
      · cases hx
        exact hd.family.env_weakening
      · cases hx
        exact IndDecl.krecType_sort hE₀ hfresh hdist hd.family hd.ctors
      · obtain ⟨k, hk, hkx⟩ := Option.map_eq_some_iff.1 hx
        cases hkx
        have hkmem : k ∈ d.ctors := List.mem_of_find?_eq_some hk
        exact (IndDecl.KCtorTyped.ctorType_ktype_withFamily hE₀ hfresh hd.family
          (hd.ctors k hkmem)).mono' Env.withFamily_type?_le Env.withFamily_rules_le
          Env.withFamily_kgLe
  | kg hE ih =>
    obtain ⟨hW₀, hfresh⟩ := hW.init
    have hk := hW.kg_inv
    intro c' n' A' hc
    rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · exact (ih hW₀ _ _ _ hc).env_weakening
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx with h₁ h₂ h₃
      · cases hx
        exact KType.sort trivial
      · cases hx
        exact KType.sort trivial
      · cases hx
        exact KType.const_set (Env.type?_kg_class hfresh (hk.resType c' h₃))
      · cases hx
        exact KGDecl.joinType_ktype
      · cases hx
        exact KGDecl.singType_ktype
      · cases hx
        exact KGDecl.refType_ktype
      · cases hx
        exact KGDecl.jcaseType_ktype rfl (Env.kgJoin_append hfresh hk)
      · cases hx
        exact KGDecl.singEType_ktype (Env.rules_stable _) (Env.rules_levelCompat _) rfl
          (Env.kgSing_append hfresh hk)

/-- The bodies of the transparent definitions of a well-formed environment checked by the kernel
check against their types. -/
theorem Env.KChecked.ktypedBodies {E : Env} (h : E.KChecked) (hW : E.WF) :
    E.KTypedBodies E.rules true := by
  induction h with
  | empty => intro c n A body hc; simp [Env.find?] at hc
  | ax _ _ ih =>
    intro c' n' A' body hc
    rw [Env.find?_append_singleton] at hc
    cases hf : Env.find? _ c' with
    | some y =>
      rw [hf] at hc
      exact Bidir.env_weakening (ih hW.init.1 _ _ _ _ (hf.trans hc))
    | none =>
      rw [hf, Option.none_or] at hc
      split_ifs at hc
      cases hc
  | defn _ _ ht ih =>
    intro c' n' A' body hc
    rw [Env.find?_append_singleton] at hc
    cases hf : Env.find? _ c' with
    | some y =>
      rw [hf] at hc
      exact Bidir.env_weakening (ih hW.init.1 _ _ _ _ (hf.trans hc))
    | none =>
      rw [hf, Option.none_or] at hc
      split_ifs at hc
      cases hc
      exact Bidir.env_weakening ht
  | ind _ _ ih =>
    intro c' n' A' body hc
    rw [Env.find?_append_singleton] at hc
    cases hf : Env.find? _ c' with
    | some y =>
      rw [hf] at hc
      exact Bidir.env_weakening (ih hW.init.1 _ _ _ _ (hf.trans hc))
    | none =>
      rw [hf, Option.none_or] at hc
      split_ifs at hc
      cases hc
  | kg _ ih =>
    intro c' n' A' body hc
    rw [Env.find?_append_singleton] at hc
    cases hf : Env.find? _ c' with
    | some y =>
      rw [hf] at hc
      exact Bidir.env_weakening (ih hW.init.1 _ _ _ _ (hf.trans hc))
    | none =>
      rw [hf, Option.none_or] at hc
      split_ifs at hc
      cases hc

/-- The inductive declarations in force in a well-formed environment checked by the kernel are
well formed as `Env.KIndWf` asks. -/
theorem Env.KChecked.kindWf {E : Env} (h : E.KChecked) (hW : E.WF) : E.KIndWf := by
  induction h with
  | empty =>
    intro d hd
    simp [Env.InForce, Env.find?] at hd
  | ax _ _ ih =>
    intro d hd hcl hdist
    rcases Env.inForce_append_singleton hW.init.2 hd with hd | hx
    · exact ih hW.init.1 d hd hcl hdist
    · cases hx
  | defn _ _ _ ih =>
    intro d hd hcl hdist
    rcases Env.inForce_append_singleton hW.init.2 hd with hd | hx
    · exact ih hW.init.1 d hd hcl hdist
    · cases hx
  | @ind E d₀ hE hd₀ ih =>
    intro d hd hcl hdist
    obtain ⟨hW₀, hfresh⟩ := hW.init
    rcases Env.inForce_append_singleton hfresh hd with hd | hx
    · exact ih hW₀ d hd hcl hdist
    · cases hx
      have hE₀ : E.ClosedTypes := hW₀.closedTypes
      obtain ⟨ℓF, hF⟩ := hd₀.family.sound_sort hE₀ E.rules_stable E.rules_levelCompat .empty
      have hrec := IndDecl.krecType_sort hE₀ hfresh hdist hd₀.family hd₀.ctors
      obtain ⟨ℓR, hR⟩ := hrec.sound_sort (Env.closedTypes_ind hE₀ hcl)
        (Env.rules_stable _) (Env.rules_levelCompat _) .empty
      have hFc : ClosedN d₀.familyType 0 := (hF.closed hE₀).1
      have hE' : (d₀.withFamily E).ClosedTypes := IndDecl.withFamily_closedTypes hE₀ hFc
      refine ⟨hF.levelWF.1, hR.levelWF.1, fun c hc ↦ ?_, fun c hc i hi Θ idx hai ↦
        (IndDecl.KArgsRecurTyped.get d₀ (hd₀.ctors c hc).recur i hi hai).2⟩
      obtain ⟨m, hm⟩ := (IndDecl.KCtorTyped.ctorType_ktype_withFamily hE₀ hfresh hd₀.family
        (hd₀.ctors c hc)).sound_sort hE' (Env.rules_stable _) (Env.rules_levelCompat _) .empty
      exact hm.levelWF.1
  | kg _ ih =>
    intro d hd hcl hdist
    rcases Env.inForce_append_singleton hW.init.2 hd with hd | hx
    · exact ih hW.init.1 d hd hcl hdist
    · cases hx

/-- The environment before the last declaration of an environment checked by the kernel is
checked by the kernel. -/
theorem Env.KChecked.init {E : Env} {x : Decl} (h : (E ++ [x]).KChecked) : E.KChecked := by
  generalize hE' : E ++ [x] = E₀ at h
  cases h with
  | empty => simp at hE'
  | ax hE _ => obtain ⟨rfl, -⟩ := List.append_inj' hE' rfl; exact hE
  | defn hE _ _ => obtain ⟨rfl, -⟩ := List.append_inj' hE' rfl; exact hE
  | ind hE _ => obtain ⟨rfl, -⟩ := List.append_inj' hE' rfl; exact hE
  | kg hE => obtain ⟨rfl, -⟩ := List.append_inj' hE' rfl; exact hE

theorem Env.KChecked.ax_inv {E : Env} {c : Name} {n : Nat} {A : Term}
    (h : (E ++ [Decl.ax c n A]).KChecked) : KType E E.rules n true [] A := by
  generalize hE' : E ++ [Decl.ax c n A] = E₀ at h
  cases h with
  | empty => simp at hE'
  | ax _ hA => obtain ⟨rfl, hx⟩ := List.append_inj' hE' rfl; cases hx; exact hA
  | defn _ _ _ => obtain ⟨-, hx⟩ := List.append_inj' hE' rfl; cases hx
  | ind _ _ => obtain ⟨-, hx⟩ := List.append_inj' hE' rfl; cases hx
  | kg _ => obtain ⟨-, hx⟩ := List.append_inj' hE' rfl; cases hx

theorem Env.KChecked.defn_inv {E : Env} {c : Name} {n : Nat} {A t : Term} {tr : Bool}
    (h : (E ++ [Decl.defn c n A t tr]).KChecked) :
    KType E E.rules n true [] A ∧ Chk E E.rules n true [] t A := by
  generalize hE' : E ++ [Decl.defn c n A t tr] = E₀ at h
  cases h with
  | empty => simp at hE'
  | ax _ _ => obtain ⟨-, hx⟩ := List.append_inj' hE' rfl; cases hx
  | defn _ hA ht => obtain ⟨rfl, hx⟩ := List.append_inj' hE' rfl; cases hx; exact ⟨hA, ht⟩
  | ind _ _ => obtain ⟨-, hx⟩ := List.append_inj' hE' rfl; cases hx
  | kg _ => obtain ⟨-, hx⟩ := List.append_inj' hE' rfl; cases hx

theorem Env.KChecked.ind_inv {E : Env} {d : IndDecl} (h : (E ++ [Decl.ind d]).KChecked) :
    d.KChecked E := by
  generalize hE' : E ++ [Decl.ind d] = E₀ at h
  cases h with
  | empty => simp at hE'
  | ax _ _ => obtain ⟨-, hx⟩ := List.append_inj' hE' rfl; cases hx
  | defn _ _ _ => obtain ⟨-, hx⟩ := List.append_inj' hE' rfl; cases hx
  | ind _ hd => obtain ⟨rfl, hx⟩ := List.append_inj' hE' rfl; cases hx; exact hd
  | kg _ => obtain ⟨-, hx⟩ := List.append_inj' hE' rfl; cases hx

/-- The sort agreement of a well-formed environment checked by the kernel, at every universe
bound. -/
theorem Env.KChecked.sortJoin {E : Env} (h : E.KChecked) (hW : E.WF) (U : Nat) :
    SortJoin E E.rules U true :=
  SortJoin.env hW (Env.AnnotatedBy.refl hW (h.ktyped hW)) (h.ktyped hW) (h.ktypedBodies hW)
    (h.kindWf hW)

namespace SSet

variable (V : Nat → ZFSet.{u}) (hV : ∀ n, IsGrothendieck (V n)) (hVV : ∀ n, V n ∈ V (n + 1))

local notation "𝕄" => model V hV hVV

/-! ### The data of a model -/

/-- The semantics of the recursor of an inductive declaration in force in `E`, under the
valuation `cv` of the constants of `E`: an environment `ER` whose lookups and rules are those of
`E`, with the settings of `RecSetting` at every valuation of the recursor's levels, the
definedness of the recursor's telescope, the recursor's value, and the kernel's elimination
restriction, under a valuation `cvR` that agrees with `cv` on the constants of `ER`. -/
structure IotaData (E : Env) (cv : Name → (Nat → Nat) → ZFSet.{u}) (d : IndDecl) where
  H : Env
  ER : Env
  cvH : Name → (Nat → Nat) → ZFSet.{u}
  cvR : Name → (Nat → Nat) → ZFSet.{u}
  R : ∀ lvR, RecSetting V hV hVV H ER d cvH cvR lvR
  tele : ∀ lvR, (𝕄).TeleDefined ER ER.rules d.recLevels true cvR lvR [] ρ₀ d.recTele
  recEq : ∀ lvR, cvR d.recName lvR = recVal V hV hVV H ER d cvH cvR lvR
  elim : d.largeElim = true → Level.succ Level.zero ≤ d.level ∨ d.KForcedSubsingleton H
  typeLe : ∀ c x, ER.type? c = some x → E.type? c = some x
  rulesLe : ∀ {t u}, ER.rules.R t u → E.rules.R t u
  kgLe : ER.KGLe E E.rules
  cvEq : ∀ c x, ER.type? c = some x → cvR c = cv c

/-- A model of an environment in the set-theoretic model: a valuation of its constants under
which each constant lies in its type, a proposition where the type is one, each transparent
definition denotes the value of its body, each inductive declaration in force has the semantics
of its recursor, the elements of a class are elements of `Entity` and of the class's
ancestors (Rules `Class-Ent` and `Class-Sub`), and the join and singleton formers denote unions
and singletons (Rules `Join-I`, `Join-L`, `Sing-I`, and `Sing-Sub`). -/
structure EnvData (E : Env) where
  cv : Name → (Nat → Nat) → ZFSet.{u}
  const_mem : ∀ {c : Name} {n : Nat} {A : Term}, E.type? c = some (n, A) →
    ∀ (lv : Nat → Nat) (ρ : Nat → ZFSet.{u}), ∃ w,
      (𝕄).interp E E.rules n true cv lv [] A ρ = some w ∧ cv c lv ∈ (𝕄).El w ∧
      (KIsProp E E.rules n true lv [] A → (𝕄).IsProp w)
  body_val : ∀ {c : Name} {n : Nat} {A body : Term}, E.find? c = some (.defn c n A body true) →
    ∀ (lv : Nat → Nat) (ρ : Nat → ZFSet.{u}),
      (𝕄).interp E E.rules n true cv lv [] body ρ = some (cv c lv)
  iota : ∀ d, E.InForce d → IotaData V hV hVV E cv d
  kg_ent : ∀ {C e : Name}, E.KGClass E.rules C e → ∀ lv, (𝕄).El (cv C lv) ⊆ (𝕄).El (cv e lv)
  kg_anc : ∀ {C D : Name}, E.KGAnc E.rules C D → ∀ lv, (𝕄).El (cv C lv) ⊆ (𝕄).El (cv D lv)
  kg_join : ∀ {j : Name}, E.KGJoin E.rules j → ∀ (lv : Nat → Nat) {A B : ZFSet.{u}},
    A ∈ (𝕄).El ((𝕄).sortVal (lv 0 + 1)) → B ∈ (𝕄).El ((𝕄).sortVal (lv 0 + 1)) →
    ∃ F X, (𝕄).app (cv j lv) A = some F ∧ (𝕄).app F B = some X ∧
      (𝕄).El X = (𝕄).El A ∪ (𝕄).El B
  kg_sing : ∀ {s : Name}, E.KGSing E.rules s → ∀ (lv : Nat → Nat) {A a : ZFSet.{u}},
    A ∈ (𝕄).El ((𝕄).sortVal (lv 0 + 1)) → a ∈ (𝕄).El A →
    ∃ F X, (𝕄).app (cv s lv) A = some F ∧ (𝕄).app F a = some X ∧ (𝕄).El X = {a}
  kg_cls_sub_set : ∀ {cls : Name}, E.KGCls E.rules cls → ∀ lv,
    (𝕄).El (cv cls lv) ⊆ (𝕄).El ((𝕄).sortVal 1)
  kg_cls_mem : ∀ {C cls : Name}, E.KGClassCls E.rules C cls → ∀ lv,
    cv C lv ∈ (𝕄).El (cv cls lv)
  kg_cls_ent : ∀ {cls e : Name}, E.KGClassEnt E.rules cls e → ∀ lv {X : ZFSet.{u}},
    X ∈ (𝕄).El (cv cls lv) → (𝕄).El X ⊆ (𝕄).El (cv e lv)
  kg_ref : ∀ {r : Name}, E.KGRef E.rules r → ∀ (lv : Nat → Nat) {A C : ZFSet.{u}},
    A ∈ (𝕄).El ((𝕄).sortVal (lv 0 + 1)) → C ∈ (𝕄).El ((𝕄).sortVal 1) →
    ∃ F X, (𝕄).app (cv r lv) A = some F ∧ (𝕄).app F C = some X ∧
      (𝕄).El X = (𝕄).El A ∩ (𝕄).El C

variable {V hV hVV}

/-- The semantics of a recursor carries over to an extension of the environment, under a
valuation that agrees on the constants of the environment. -/
def IotaData.extend {E E' : Env} {cv cv' : Name → (Nat → Nat) → ZFSet.{u}} {d : IndDecl}
    (I : IotaData V hV hVV E cv d) (hT : ∀ c x, E.type? c = some x → E'.type? c = some x)
    (hR : ∀ {t u}, E.rules.R t u → E'.rules.R t u) (hG : E.KGLe E' E'.rules)
    (hcv : ∀ c x, E.type? c = some x → cv c = cv' c) : IotaData V hV hVV E' cv' d where
  H := I.H
  ER := I.ER
  cvH := I.cvH
  cvR := I.cvR
  R := I.R
  tele := I.tele
  recEq := I.recEq
  elim := I.elim
  typeLe c x h := hT c x (I.typeLe c x h)
  rulesLe h := hR (I.rulesLe h)
  kgLe := I.kgLe.trans hG
  cvEq c x h := (I.cvEq c x h).trans (hcv c x (I.typeLe c x h))

/-- The model of a well-formed environment checked by the kernel, at every universe bound: the
rules `ι` keep the defined values of typed redexes by `RecSetting.iota_sound`. -/
noncomputable def EnvData.model {E : Env} (D : EnvData V hV hVV E) (hW : E.WF)
    (hKC : E.KChecked) (U : Nat) : SEnvModel E U true (𝕄) where
  cv := D.cv
  const_mem := D.const_mem
  body_val := D.body_val
  iota_sound hΓ hι ht hw := by
    obtain ⟨d, hin, -, hdist, hι⟩ := hι
    exact RecSetting.iota_sound (D.iota d hin).R (D.iota d hin).tele (D.iota d hin).recEq
      (D.iota d hin).elim hW.closedTypes (hKC.ktyped hW) (hKC.kindWf hW) (hKC.sortJoin hW U)
      (hKC.sortJoin hW _) (D.iota d hin).typeLe (D.iota d hin).rulesLe (D.iota d hin).kgLe
      (D.iota d hin).cvEq hin hdist hΓ hι ht hw
  kg_ent := D.kg_ent
  kg_anc := D.kg_anc
  kg_join := D.kg_join
  kg_sing := D.kg_sing
  kg_cls_sub_set := D.kg_cls_sub_set
  kg_cls_mem := D.kg_cls_mem
  kg_cls_ent := D.kg_cls_ent
  kg_ref := D.kg_ref

@[simp] theorem EnvData.model_cv {E : Env} (D : EnvData V hV hVV E) (hW : E.WF)
    (hKC : E.KChecked) (U : Nat) : (D.model hW hKC U).cv = D.cv := rfl

/-- A constant of `E` lies in its type in an extension `E'` of `E`, under a valuation that agrees
on the constants of `E`. -/
theorem constMem_extend {E E' : Env} {cv cv' : Name → (Nat → Nat) → ZFSet.{u}}
    (hE : E.ClosedTypes) (hK : E.KTyped E.rules true)
    (hT : ∀ c x, E.type? c = some x → E'.type? c = some x)
    (hR : ∀ {t u}, E.rules.R t u → E'.rules.R t u) (hG : E.KGLe E' E'.rules)
    (hE' : E'.ClosedTypes) (hK' : E'.KTyped E'.rules true) (hJ' : ∀ U, SortJoin E' E'.rules U true)
    (hcv : ∀ c x, E.type? c = some x → cv c = cv' c) {v v' : (Nat → Nat) → ZFSet.{u}}
    (hv : ∀ lv, v lv = v' lv) {n : Nat} {A : Term} (hA : KType E E.rules n true [] A)
    {lv : Nat → Nat} {ρ : Nat → ZFSet.{u}}
    (h : ∃ w, (𝕄).interp E E.rules n true cv lv [] A ρ = some w ∧ v lv ∈ (𝕄).El w ∧
      (KIsProp E E.rules n true lv [] A → (𝕄).IsProp w)) :
    ∃ w, (𝕄).interp E' E'.rules n true cv' lv [] A ρ = some w ∧ v' lv ∈ (𝕄).El w ∧
      (KIsProp E' E'.rules n true lv [] A → (𝕄).IsProp w) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  obtain ⟨w, hw, hmem, hp⟩ := h
  obtain ⟨D, m, hAD, hDm, -⟩ := hA
  have hweak := Bidir.sEnvWeak hE hK hS hL hT hR hG hE' hK' hS' hL' (hJ' n) (M := 𝕄) hcv lv hAD
    .nil ρ
  refine ⟨w, hweak ▸ hw, hv lv ▸ hmem, fun hp' ↦ hp ?_⟩
  exact (KIsProp.env_iff hT hR hG hE' hK' hS' hL' .nil hAD hDm).mpr hp'

/-- A transparent definition of `E` denotes the value of its body in an extension `E'` of `E`,
under a valuation that agrees on the constants of `E`. -/
theorem bodyVal_extend {E E' : Env} {cv cv' : Name → (Nat → Nat) → ZFSet.{u}}
    (hE : E.ClosedTypes) (hK : E.KTyped E.rules true)
    (hT : ∀ c x, E.type? c = some x → E'.type? c = some x)
    (hR : ∀ {t u}, E.rules.R t u → E'.rules.R t u) (hG : E.KGLe E' E'.rules)
    (hE' : E'.ClosedTypes) (hK' : E'.KTyped E'.rules true) (hJ' : ∀ U, SortJoin E' E'.rules U true)
    (hcv : ∀ c x, E.type? c = some x → cv c = cv' c) {n : Nat} {A body : Term}
    (hb : Chk E E.rules n true [] body A) {v : ZFSet.{u}} {lv : Nat → Nat}
    {ρ : Nat → ZFSet.{u}} (h : (𝕄).interp E E.rules n true cv lv [] body ρ = some v) :
    (𝕄).interp E' E'.rules n true cv' lv [] body ρ = some v := by
  have hweak := Bidir.sEnvWeak hE hK (Env.rules_stable E) (Env.rules_levelCompat E) hT hR hG hE'
    hK' (Env.rules_stable E') (Env.rules_levelCompat E') (hJ' n) (M := 𝕄) hcv lv hb .nil ρ
  rw [← hweak]
  exact h

/-- The model of the empty environment. -/
noncomputable def EnvData.nil : EnvData V hV hVV [] where
  cv _ _ := ∅
  const_mem hc := by simp [Env.type?, Env.find?] at hc
  body_val hc := by simp [Env.find?] at hc
  iota _ hd := absurd hd.1 (by simp [Env.find?])
  kg_ent hc := absurd hc.choose_spec.1 (by simp [Env.find?])
  kg_anc hc := absurd hc.choose_spec.1 (by simp [Env.find?])
  kg_join hj := absurd hj.choose_spec.1 (by simp [Env.find?])
  kg_sing hs := absurd hs.choose_spec.1 (by simp [Env.find?])
  kg_cls_sub_set hc := absurd hc.choose_spec.1 (by simp [Env.find?])
  kg_cls_mem hc := absurd hc.choose_spec.1 (by simp [Env.find?])
  kg_cls_ent hc := absurd hc.choose_spec.1 (by simp [Env.find?])
  kg_ref hr := absurd hr.choose_spec.1 (by simp [Env.find?])

/-- A valuation that agrees with `cv` except at the fresh constant `c` agrees with it on the
constants of `E`. -/
theorem cv_agree_of_fresh {E : Env} {c : Name} (hc : E.find? c = none)
    (cv : Name → (Nat → Nat) → ZFSet.{u}) (v : (Nat → Nat) → ZFSet.{u}) :
    ∀ c' x, E.type? c' = some x → cv c' = (fun c'' ↦ if c'' = c then v else cv c'') c' := by
  intro c' x hx
  have hne : c' ≠ c := by
    rintro rfl
    simp [Env.type?, hc] at hx
  simp [hne]

/-- The elements of a class are elements of `Entity` in an extension `E'` of `E` that adds no
class system, under a valuation that agrees on the constants of `E`. -/
theorem kgEnt_extend {E E' : Env} {cv cv' : Name → (Nat → Nat) → ZFSet.{u}}
    (hG : E'.KGLe E E.rules) (hcv : ∀ c x, E.type? c = some x → cv c = cv' c)
    (h : ∀ {C e : Name}, E.KGClass E.rules C e → ∀ lv, (𝕄).El (cv C lv) ⊆ (𝕄).El (cv e lv))
    {C e : Name} (hc : E'.KGClass E'.rules C e) (lv : Nat → Nat) :
    (𝕄).El (cv' C lv) ⊆ (𝕄).El (cv' e lv) := by
  have hc₀ := hc.mono hG
  rw [← hcv _ _ hc₀.type?_class, ← hcv _ _ hc₀.type?_entity]
  exact h hc₀ lv

/-- The elements of a class are elements of its ancestors in an extension `E'` of `E` that adds
no class system, under a valuation that agrees on the constants of `E`. -/
theorem kgAnc_extend {E E' : Env} {cv cv' : Name → (Nat → Nat) → ZFSet.{u}}
    (hG : E'.KGLe E E.rules) (hcv : ∀ c x, E.type? c = some x → cv c = cv' c)
    (h : ∀ {C D : Name}, E.KGAnc E.rules C D → ∀ lv, (𝕄).El (cv C lv) ⊆ (𝕄).El (cv D lv))
    {C D : Name} (hc : E'.KGAnc E'.rules C D) (lv : Nat → Nat) :
    (𝕄).El (cv' C lv) ⊆ (𝕄).El (cv' D lv) := by
  have hc₀ := hc.mono hG
  rw [← hcv _ _ hc₀.type?_left, ← hcv _ _ hc₀.type?_right]
  exact h hc₀ lv

/-- The join former denotes the union in an extension `E'` of `E` that adds no class system,
under a valuation that agrees on the constants of `E`. -/
theorem kgJoin_extend {E E' : Env} {cv cv' : Name → (Nat → Nat) → ZFSet.{u}}
    (hG : E'.KGLe E E.rules) (hcv : ∀ c x, E.type? c = some x → cv c = cv' c)
    (h : ∀ {j : Name}, E.KGJoin E.rules j → ∀ (lv : Nat → Nat) {A B : ZFSet.{u}},
      A ∈ (𝕄).El ((𝕄).sortVal (lv 0 + 1)) → B ∈ (𝕄).El ((𝕄).sortVal (lv 0 + 1)) →
      ∃ F X, (𝕄).app (cv j lv) A = some F ∧ (𝕄).app F B = some X ∧
        (𝕄).El X = (𝕄).El A ∪ (𝕄).El B)
    {j : Name} (hj : E'.KGJoin E'.rules j) (lv : Nat → Nat) {A B : ZFSet.{u}}
    (hA : A ∈ (𝕄).El ((𝕄).sortVal (lv 0 + 1))) (hB : B ∈ (𝕄).El ((𝕄).sortVal (lv 0 + 1))) :
    ∃ F X, (𝕄).app (cv' j lv) A = some F ∧ (𝕄).app F B = some X ∧
      (𝕄).El X = (𝕄).El A ∪ (𝕄).El B := by
  have hj₀ := hj.mono hG
  rw [← hcv _ _ hj₀.type?]
  exact h hj₀ lv hA hB

/-- The singleton former denotes the singleton in an extension `E'` of `E` that adds no class
system, under a valuation that agrees on the constants of `E`. -/
theorem kgSing_extend {E E' : Env} {cv cv' : Name → (Nat → Nat) → ZFSet.{u}}
    (hG : E'.KGLe E E.rules) (hcv : ∀ c x, E.type? c = some x → cv c = cv' c)
    (h : ∀ {s : Name}, E.KGSing E.rules s → ∀ (lv : Nat → Nat) {A a : ZFSet.{u}},
      A ∈ (𝕄).El ((𝕄).sortVal (lv 0 + 1)) → a ∈ (𝕄).El A →
      ∃ F X, (𝕄).app (cv s lv) A = some F ∧ (𝕄).app F a = some X ∧ (𝕄).El X = {a})
    {s : Name} (hs : E'.KGSing E'.rules s) (lv : Nat → Nat) {A a : ZFSet.{u}}
    (hA : A ∈ (𝕄).El ((𝕄).sortVal (lv 0 + 1))) (ha : a ∈ (𝕄).El A) :
    ∃ F X, (𝕄).app (cv' s lv) A = some F ∧ (𝕄).app F a = some X ∧ (𝕄).El X = {a} := by
  have hs₀ := hs.mono hG
  rw [← hcv _ _ hs₀.type?]
  exact h hs₀ lv hA ha

theorem kgClsSubSet_extend {E E' : Env} {cv cv' : Name → (Nat → Nat) → ZFSet.{u}}
    (hG : E'.KGLe E E.rules) (hcv : ∀ c x, E.type? c = some x → cv c = cv' c)
    (h : ∀ {cls : Name}, E.KGCls E.rules cls → ∀ lv,
      (𝕄).El (cv cls lv) ⊆ (𝕄).El ((𝕄).sortVal 1))
    {cls : Name} (hc : E'.KGCls E'.rules cls) (lv : Nat → Nat) :
    (𝕄).El (cv' cls lv) ⊆ (𝕄).El ((𝕄).sortVal 1) := by
  have hc₀ := hc.mono hG
  rw [← hcv _ _ hc₀.type?]
  exact h hc₀ lv

theorem kgClsMem_extend {E E' : Env} {cv cv' : Name → (Nat → Nat) → ZFSet.{u}}
    (hG : E'.KGLe E E.rules) (hcv : ∀ c x, E.type? c = some x → cv c = cv' c)
    (h : ∀ {C cls : Name}, E.KGClassCls E.rules C cls → ∀ lv, cv C lv ∈ (𝕄).El (cv cls lv))
    {C cls : Name} (hc : E'.KGClassCls E'.rules C cls) (lv : Nat → Nat) :
    cv' C lv ∈ (𝕄).El (cv' cls lv) := by
  have hc₀ := hc.mono hG
  rw [← hcv _ _ hc₀.type?_class, ← hcv _ _ hc₀.kgCls.type?]
  exact h hc₀ lv

theorem kgClsEnt_extend {E E' : Env} {cv cv' : Name → (Nat → Nat) → ZFSet.{u}}
    (hG : E'.KGLe E E.rules) (hcv : ∀ c x, E.type? c = some x → cv c = cv' c)
    (h : ∀ {cls e : Name}, E.KGClassEnt E.rules cls e → ∀ lv {X : ZFSet.{u}},
      X ∈ (𝕄).El (cv cls lv) → (𝕄).El X ⊆ (𝕄).El (cv e lv))
    {cls e : Name} (hc : E'.KGClassEnt E'.rules cls e) (lv : Nat → Nat) {X : ZFSet.{u}}
    (hX : X ∈ (𝕄).El (cv' cls lv)) : (𝕄).El X ⊆ (𝕄).El (cv' e lv) := by
  have hc₀ := hc.mono hG
  rw [← hcv _ _ hc₀.kgCls.type?] at hX
  rw [← hcv _ _ hc₀.type?_entity]
  exact h hc₀ lv hX

theorem kgRef_extend {E E' : Env} {cv cv' : Name → (Nat → Nat) → ZFSet.{u}}
    (hG : E'.KGLe E E.rules) (hcv : ∀ c x, E.type? c = some x → cv c = cv' c)
    (h : ∀ {r : Name}, E.KGRef E.rules r → ∀ (lv : Nat → Nat) {A C : ZFSet.{u}},
      A ∈ (𝕄).El ((𝕄).sortVal (lv 0 + 1)) → C ∈ (𝕄).El ((𝕄).sortVal 1) →
      ∃ F X, (𝕄).app (cv r lv) A = some F ∧ (𝕄).app F C = some X ∧
        (𝕄).El X = (𝕄).El A ∩ (𝕄).El C)
    {r : Name} (hr : E'.KGRef E'.rules r) (lv : Nat → Nat) {A C : ZFSet.{u}}
    (hA : A ∈ (𝕄).El ((𝕄).sortVal (lv 0 + 1))) (hC : C ∈ (𝕄).El ((𝕄).sortVal 1)) :
    ∃ F X, (𝕄).app (cv' r lv) A = some F ∧ (𝕄).app F C = some X ∧
      (𝕄).El X = (𝕄).El A ∩ (𝕄).El C := by
  have hr₀ := hr.mono hG
  rw [← hcv _ _ hr₀.type?]
  exact h hr₀ lv hA hC

/-- The model of an environment extended by an axiom whose type has, at every valuation of its
levels, an element `val lv` in the model of the environment before it. -/
noncomputable def EnvData.ax {E : Env} {c : Name} {n : Nat} {A : Term} (D : EnvData V hV hVV E)
    (hW : (E ++ [Decl.ax c n A]).WF) (hKC : (E ++ [Decl.ax c n A]).KChecked)
    (val : (Nat → Nat) → ZFSet.{u})
    (hval : ∀ (lv : Nat → Nat) (ρ : Nat → ZFSet.{u}), ∃ w,
      (𝕄).interp E E.rules n true D.cv lv [] A ρ = some w ∧ val lv ∈ (𝕄).El w ∧
      (KIsProp E E.rules n true lv [] A → (𝕄).IsProp w)) :
    EnvData V hV hVV (E ++ [Decl.ax c n A]) where
  cv := fun c' ↦ if c' = c then val else D.cv c'
  const_mem {c' n' A'} hc lv ρ := by
    obtain ⟨hW₀, hfresh⟩ := hW.init
    have hc₀ : E.find? c = none := hfresh c (by simp [Decl.names])
    have hK₀ := hKC.init.ktyped hW₀
    have hcv := cv_agree_of_fresh hc₀ D.cv val
    rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · exact constMem_extend hW₀.closedTypes hK₀ (fun _ _ ↦ Env.type?_append) Env.rules_append
        Env.KGLe.append hW.closedTypes (hKC.ktyped hW) (hKC.sortJoin hW) hcv
        (fun _ ↦ congrFun (hcv _ _ hc) _) (hK₀ _ _ _ hc) (D.const_mem hc lv ρ)
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx with hcc
      cases hx
      subst hcc
      exact constMem_extend hW₀.closedTypes hK₀ (fun _ _ ↦ Env.type?_append) Env.rules_append
        Env.KGLe.append hW.closedTypes (hKC.ktyped hW) (hKC.sortJoin hW) hcv (fun _ ↦ by simp)
        hKC.ax_inv (hval lv ρ)
  body_val {c' n' A' body} hc lv ρ := by
    obtain ⟨hW₀, hfresh⟩ := hW.init
    have hc₀ : E.find? c = none := hfresh c (by simp [Decl.names])
    have hK₀ := hKC.init.ktyped hW₀
    have hcv := cv_agree_of_fresh hc₀ D.cv val
    rw [Env.find?_append_singleton] at hc
    cases hf : E.find? c' with
    | some y =>
      rw [hf] at hc
      have hc' : E.find? c' = some (.defn c' n' A' body true) := hf.trans hc
      have hne : c' ≠ c := by
        rintro rfl
        rw [hc₀] at hc'
        cases hc'
      rw [ite_eq_right hne]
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
      (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv val)
  kg_ent := kgEnt_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv val) D.kg_ent
  kg_anc := kgAnc_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv val) D.kg_anc
  kg_join := kgJoin_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv val) D.kg_join
  kg_sing := kgSing_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv val) D.kg_sing
  kg_cls_sub_set := kgClsSubSet_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv val) D.kg_cls_sub_set
  kg_cls_mem := kgClsMem_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv val) D.kg_cls_mem
  kg_cls_ent := kgClsEnt_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv val) D.kg_cls_ent
  kg_ref := kgRef_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv val) D.kg_ref

/-- The model of an environment extended by a definition: the constant denotes the value of its
body in the model of the environment before it, which lies in its type by validity. -/
noncomputable def EnvData.defn {E : Env} {c : Name} {n : Nat} {A t : Term} {tr : Bool}
    (D : EnvData V hV hVV E) (hW : (E ++ [Decl.defn c n A t tr]).WF)
    (hKC : (E ++ [Decl.defn c n A t tr]).KChecked) :
    EnvData V hV hVV (E ++ [Decl.defn c n A t tr]) where
  cv := fun c' ↦ if c' = c then
    (fun lv ↦ ((𝕄).interp E E.rules n true D.cv lv [] t ρ₀).getD ∅) else D.cv c'
  const_mem {c' n' A'} hc lv ρ := by
    obtain ⟨hW₀, hfresh⟩ := hW.init
    have hc₀ : E.find? c = none := hfresh c (by simp [Decl.names])
    have hKC₀ := hKC.init
    have hK₀ := hKC₀.ktyped hW₀
    have hcv := cv_agree_of_fresh hc₀ D.cv
      (fun lv ↦ ((𝕄).interp E E.rules n true D.cv lv [] t ρ₀).getD ∅)
    rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · exact constMem_extend hW₀.closedTypes hK₀ (fun _ _ ↦ Env.type?_append) Env.rules_append
        Env.KGLe.append hW.closedTypes (hKC.ktyped hW) (hKC.sortJoin hW) hcv
        (fun _ ↦ congrFun (hcv _ _ hc) _) (hK₀ _ _ _ hc) (D.const_mem hc lv ρ)
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx with hcc
      cases hx
      subst hcc
      obtain ⟨hA, ht⟩ := hKC.defn_inv
      refine constMem_extend hW₀.closedTypes hK₀ (fun _ _ ↦ Env.type?_append) Env.rules_append
        Env.KGLe.append hW.closedTypes (hKC.ktyped hW) (hKC.sortJoin hW) hcv
        (v := fun lv ↦ ((𝕄).interp E E.rules n true D.cv lv [] t ρ₀).getD ∅) (fun _ ↦ by simp) hA
        ?_
      -- the body's value lies in the type, by validity in the model before the definition
      have h₀ := Env.AnnotatedBy.refl hW₀ hK₀
      let EM := D.model hW₀ hKC₀ n
      obtain ⟨v, W, hv, hWA, hvW⟩ := SEnvModel.sound hW₀ h₀ hK₀ (hKC₀.ktypedBodies hW₀)
        (hKC₀.kindWf hW₀) EM lv .nil ht (EM.envOf_nil lv ρ₀)
      obtain ⟨D', m, hAD, hDm, hm⟩ := hA
      obtain ⟨W', hW', -, hpW'⟩ := SEnvModel.type_val hW₀ h₀ hK₀ (hKC₀.ktypedBodies hW₀)
        (hKC₀.kindWf hW₀) EM lv .nil hAD hDm hm (EM.envOf_nil lv ρ₀)
      have hAcl : A.Closed := hW.closedTypes _ _ _ hc
      have hρ : (𝕄).interp E E.rules n true D.cv lv [] A ρ =
          (𝕄).interp E E.rules n true D.cv lv [] A ρ₀ :=
        SModel.interp_closedN_congr _ hAcl [] fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      change (𝕄).interp E E.rules n true D.cv lv [] t ρ₀ = some v at hv
      change (𝕄).interp E E.rules n true D.cv lv [] A ρ₀ = some W at hWA
      change (𝕄).interp E E.rules n true D.cv lv [] A ρ₀ = some W' at hW'
      rw [hWA] at hW'
      obtain rfl := Option.some.inj hW'
      refine ⟨W, hρ.trans hWA, ?_, hpW'⟩
      simp only [hv, Option.getD_some]
      exact hvW
  body_val {c' n' A' body} hc lv ρ := by
    obtain ⟨hW₀, hfresh⟩ := hW.init
    have hc₀ : E.find? c = none := hfresh c (by simp [Decl.names])
    have hKC₀ := hKC.init
    have hK₀ := hKC₀.ktyped hW₀
    have hcv := cv_agree_of_fresh hc₀ D.cv
      (fun lv ↦ ((𝕄).interp E E.rules n true D.cv lv [] t ρ₀).getD ∅)
    rw [Env.find?_append_singleton] at hc
    cases hf : E.find? c' with
    | some y =>
      rw [hf] at hc
      have hc' : E.find? c' = some (.defn c' n' A' body true) := hf.trans hc
      have hne : c' ≠ c := by
        rintro rfl
        rw [hc₀] at hc'
        cases hc'
      rw [ite_eq_right hne]
      exact bodyVal_extend hW₀.closedTypes hK₀ (fun _ _ ↦ Env.type?_append) Env.rules_append
        Env.KGLe.append hW.closedTypes (hKC.ktyped hW) (hKC.sortJoin hW) hcv
        (hKC₀.ktypedBodies hW₀ _ _ _ _ hc') (D.body_val hc' lv ρ)
    | none =>
      rw [hf, Option.none_or] at hc
      split_ifs at hc with hcc
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Decl.defn.inj (Option.some.inj hc)
      obtain ⟨hA, ht⟩ := hKC.defn_inv
      have h₀ := Env.AnnotatedBy.refl hW₀ hK₀
      let EM := D.model hW₀ hKC₀ n
      obtain ⟨v, W, hv, -, -⟩ := SEnvModel.sound hW₀ h₀ hK₀ (hKC₀.ktypedBodies hW₀)
        (hKC₀.kindWf hW₀) EM lv .nil ht (EM.envOf_nil lv ρ₀)
      change (𝕄).interp E E.rules n true D.cv lv [] t ρ₀ = some v at hv
      have hbcl : t.Closed := hW.closedBodies c t (by
        simp [Env.body?, Env.find?_append_singleton, hf, Decl.names, Decl.bodyOf?])
      have hρ : (𝕄).interp E E.rules n true D.cv lv [] t ρ =
          (𝕄).interp E E.rules n true D.cv lv [] t ρ₀ :=
        SModel.interp_closedN_congr _ hbcl [] fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      rw [bodyVal_extend hW₀.closedTypes hK₀ (fun _ _ ↦ Env.type?_append) Env.rules_append
        Env.KGLe.append hW.closedTypes (hKC.ktyped hW) (hKC.sortJoin hW) hcv ht (hρ.trans hv)]
      simp [hv]
  iota d hd :=
    (D.iota d ((Env.inForce_append_singleton hW.init.2 hd).resolve_right (by simp))).extend
      (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append
      (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv _)
  kg_ent := kgEnt_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv _) D.kg_ent
  kg_anc := kgAnc_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv _) D.kg_anc
  kg_join := kgJoin_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv _) D.kg_join
  kg_sing := kgSing_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv _) D.kg_sing
  kg_cls_sub_set := kgClsSubSet_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv _) D.kg_cls_sub_set
  kg_cls_mem := kgClsMem_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv _) D.kg_cls_mem
  kg_cls_ent := kgClsEnt_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv _) D.kg_cls_ent
  kg_ref := kgRef_extend (Env.kgLe_init fun _ h ↦ by cases h)
    (cv_agree_of_fresh (hW.init.2 c (by simp [Decl.names])) D.cv _) D.kg_ref

end SSet

end Eigenius
