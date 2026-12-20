module

public import EigeniusTheory.TypeTheory.SInvariance
public import EigeniusTheory.TypeTheory.SInstL
public import EigeniusTheory.TypeTheory.KBounded

/-!
# Validity of the stratified model and consistency

Chapter 2, Section 2.9.3 (`thm:mltt-k0-consistency`, `thm:mltt-k1-consistency`,
`thm:mltt-declarative-consistency`).

A model of an environment in a stratified model structure (`SEnvModel`) values the constants so that
each lies in the interpretation of its closed declared type at its own level parameters, a
proposition where the type is one, so that a transparent definition denotes the value of its body,
and so that the rules `ι` keep the defined values of typed redexes. The rules `δ` then keep them as
well (`SEnvModel.delta_sound`), and each constant lies in its type at its levels in every context
(`SEnvModel.const_mem'`), by level instantiation and the independence of closed terms from the
context (`SInstL.lean`). An environment of a context (`SEnvModel.EnvOf`) values each variable in the
interpretation of its type, a proposition where the type is one. Validity (`Bidir.sValid`) is one
induction over the derivations of K₀ or K₁ with joinability as conversion: a checked or inferring
term has a defined value in the defined interpretation of its type, at every environment of the
context, and a subsumption between types includes the elements. It holds for the derivations whose
universes lie below the bound of the model (`BidirB.sValid`), which the rules that name a universe
use, and so for every derivation in an unbounded model. A joinability premise between typed types
gives equal defined values (`SModel.interp_join_env`), so no bridge to a typed equality is needed.
At the `Π`-case of K₁ the domains are joinable and so denote one semantic type, the two `Π`-types
are propositions together (`SubK.isProp_iff`), and the codomains are included pointwise, so the
codes of the first are codes of the second: subsumption is inclusion, and annotations denote the
value of the term they annotate. Rules `Class-Ent` and `Class-Sub` are the inclusions of the
elements of a class in those of `Entity` and of its ancestors that a model of the environment
provides (`SEnvModel.kg_ent`, `SEnvModel.kg_anc`). In such a model the join of two types of a
universe above `Prop` denotes the union of their elements, and the singleton formed at an element
the set of the element (`SEnvModel.kg_join`, `SEnvModel.kg_sing`, `SEnvModel.interp_mkJoin`,
`SEnvModel.interp_mkSing`), so Rules `Sing-I` and `Join-I` in checking are memberships and Rules
`Join-I`, `Join-L`, and `Sing-Sub` inclusions. The statement for an inferring `Π`- or `Σ`-type also
records that its components are interpreted by propositions where they are propositions
(`SEnvModel.CompOK`), which the projections and the `Π`-case use. In particular no closed term
checks against a type whose interpretation has no element (`SEnvModel.consistency`), and over an
annotation of a well-formed environment no closed term of the declarative system has such a type, by
the translation into K₁ (`HasType.consistency`). In a model with the universes of the levels below
`N`, no closed term checks against such a type by a derivation whose universes lie below `N`
(`SEnvModel.consistencyB`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

variable {M : SModel.{u}} {k1 : Bool}

/-- The motive of `Id-E` applied to an endpoint and a proof infers the universe of the motive's
codomain. -/
theorem Inf.jMotive_app_sort {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool} (hS : S.Stable)
    (hL : S.LevelCompat) {Γ : Ctx} {C T A a b p : Term} {v ℓ : Level}
    (hC : Inf E S U k1 Γ C T)
    (hT : S.DefEq T (Term.pi A (Term.pi (Term.ident A.lift a.lift (Term.bvar 0)) (Term.sort v))))
    (hM : Inf E S U k1 Γ (Term.pi A (Term.pi (Term.ident A.lift a.lift (Term.bvar 0))
      (Term.sort v))) (Term.sort ℓ))
    (hb : Chk E S U k1 Γ b A) (hp : Chk E S U k1 Γ p (Term.ident A a b)) :
    ∃ D, Inf E S U k1 Γ (Term.app (Term.app C b) p) D ∧ S.DefEq D (Term.sort v) := by
  obtain ⟨hA, hInner, -⟩ := Inf.pi_inv hM
  obtain ⟨ℓ', hInner'⟩ := KType.pi_sort hInner
  obtain ⟨-, hSort, -⟩ := Inf.pi_inv hInner'
  obtain ⟨D, -, hD, -, -⟩ := hSort
  obtain ⟨hv, -⟩ := Inf.sort_inv hD
  obtain ⟨-, ha, -, -⟩ := Inf.ident_inv (KType.ident_sort (Chk.ktype hp))
  have hCb : Inf E S U k1 Γ (Term.app C b)
      ((Term.pi (Term.ident A.lift a.lift (Term.bvar 0)) (Term.sort v)).inst (Term.ann b A)) :=
    .infApp hC hT hM hb
  have hN : (Term.pi (Term.ident A.lift a.lift (Term.bvar 0)) (Term.sort v)).inst
      (Term.ann b A) = Term.pi (Term.ident A a (Term.ann b A)) (Term.sort v) := by
    simp [inst, Term.lift, inst_liftN]
  rw [hN] at hCb
  have hannb : Inf E S U k1 Γ (Term.ann b A) A := Chk.inf_ann hb
  have hIdb : KType E S U k1 Γ (Term.ident A a (Term.ann b A)) :=
    KType.ident hA ha (Inf.chk_self hannb hA)
  obtain ⟨ℓN, hNℓ⟩ := KType.pi_sort (KType.pi hIdb (KType.sort hv))
  have hp' : Chk E S U k1 Γ p (Term.ident A a (Term.ann b A)) := Chk.conv' hS hL hp
    (RuleSet.DefEq.ident (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
      (RuleSet.DefEq.of_erase_eq rfl)) hIdb
  exact ⟨_, .infApp hCb (RuleSet.DefEq.refl _) hNℓ hp', RuleSet.DefEq.refl _⟩

namespace SModel

variable {E : Env} {S : RuleSet} {U : Nat} {cv : Name → (Nat → Nat) → M.Val} {lv : Nat → Nat}

/-- A family defined at every element of the domain, with a property of its values. -/
theorem fam_of {a : M.Val} {G : M.Val → Option M.Val} {P : M.Val → M.Val → Prop}
    (h : ∀ v ∈ M.El a, ∃ b, G v = some b ∧ P v b) :
    ∃ F, M.fam a G = some F ∧ ∀ v ∈ M.El a, G v = some (F v) ∧ P v (F v) := by
  have hall : ∀ v ∈ M.El a, (G v).isSome := fun v hv ↦ by
    obtain ⟨b, hb, -⟩ := h v hv
    rw [hb]
    rfl
  refine ⟨fun v ↦ (G v).getD M.empty, by unfold fam; rw [ite_eq_left hall], fun v hv ↦ ?_⟩
  obtain ⟨b, hb, hPb⟩ := h v hv
  simp [hb, hPb]

/-- A `Π`-type denotes the `Π̂` of the values of its codomain over the value of its domain. -/
theorem interp_pi_of {Γ : Ctx} {A B : Term} {ρ : Nat → M.Val} {a : M.Val} {F : M.Val → M.Val}
    (ha : M.interp E S U k1 cv lv Γ A ρ = some a)
    (hF : ∀ v ∈ M.El a, M.interp E S U k1 cv lv (A :: Γ) B (SemEnv.push ρ v) = some (F v)) :
    M.interp E S U k1 cv lv Γ (pi A B) ρ = some (M.piV (KIsProp E S U k1 lv Γ (pi A B)) a F) := by
  obtain ⟨G, hG, hGF⟩ := fam_of (G := fun v ↦ M.interp E S U k1 cv lv (A :: Γ) B (SemEnv.push ρ v))
    (P := fun v b ↦ b = F v) fun v hv ↦ ⟨F v, hF v hv, rfl⟩
  simp only [interp]
  rw [ha, Option.bind_some, hG, Option.map_some, piV_ext _ fun v hv ↦ (hGF v hv).2]

/-- A `Π`-type that is a proposition has `∅` as an element where its codomain has `∅` as an
element at every element of its domain. -/
theorem empty_mem_pi {Γ : Ctx} {A B : Term} {ρ : Nat → M.Val} {a : M.Val}
    (hP : KIsProp E S U k1 lv Γ (pi A B)) (ha : M.interp E S U k1 cv lv Γ A ρ = some a)
    (hB : ∀ v ∈ M.El a, ∃ w, M.interp E S U k1 cv lv (A :: Γ) B (SemEnv.push ρ v) = some w ∧
      M.empty ∈ M.El w) :
    ∃ w, M.interp E S U k1 cv lv Γ (pi A B) ρ = some w ∧ M.empty ∈ M.El w := by
  obtain ⟨F, -, hF⟩ := fam_of (G := fun v ↦ M.interp E S U k1 cv lv (A :: Γ) B (SemEnv.push ρ v))
    (P := fun _ w ↦ M.empty ∈ M.El w) hB
  refine ⟨_, interp_pi_of ha fun v hv ↦ (hF v hv).1, ?_⟩
  unfold piV
  rw [ite_eq_left hP, M.El_piP]
  exact ⟨rfl, fun v hv ↦ (hF v hv).2⟩

/-- An element of a `Π̂` of propositions, whichever former it is, makes `∅` an element of each of
them. -/
theorem empty_mem_of_mem_piV {P : Prop} {a y : M.Val} {F : M.Val → M.Val}
    (hF : ∀ v ∈ M.El a, F v ∈ M.El (M.sortVal 0)) (hy : y ∈ M.El (M.piV P a F)) :
    ∀ v ∈ M.El a, M.empty ∈ M.El (F v) := by
  intro v hv
  unfold piV at hy
  split_ifs at hy
  · rw [M.El_piP] at hy
    exact hy.2 v hv
  · rw [M.El_piD] at hy
    obtain ⟨g, -, hg⟩ := hy
    have h := hg v hv
    rwa [M.eq_empty_of_isProp _ (M.isProp_of_mem_sort_zero _ (hF v hv)) _ h] at h

/-- An application that is not a proof denotes the application of the values. -/
theorem interp_app_of {Γ : Ctx} {f a : Term} {ρ : Nat → M.Val} {u x : M.Val}
    (hnp : ¬ KIsProof E S U k1 lv Γ (Term.app f a))
    (hf : M.interp E S U k1 cv lv Γ f ρ = some u) (ha : M.interp E S U k1 cv lv Γ a ρ = some x) :
    M.interp E S U k1 cv lv Γ (Term.app f a) ρ = M.app u x := by
  simp only [interp, ifProof_neg hnp, hf, ha, Option.bind_some]

/-- An identity type denotes the identity of the values of its endpoints. -/
theorem interp_ident_of {Γ : Ctx} {A a b : Term} {ρ : Nat → M.Val} {x y : M.Val}
    (ha : M.interp E S U k1 cv lv Γ a ρ = some x) (hb : M.interp E S U k1 cv lv Γ b ρ = some y) :
    M.interp E S U k1 cv lv Γ (Term.ident A a b) ρ = some (M.ident x y) := by
  simp only [interp, ha, hb, Option.bind_some, Option.map_some]

/-- A variable whose type is not a proposition denotes its value in the environment. -/
theorem interp_bvar_of (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1)
    (hJ : SortJoin E E.rules U k1) {Γ : Ctx} {i : Nat} {A : Term} {ρ : Nat → M.Val}
    (hΓ : KWfCtx E E.rules U k1 Γ) (hi : Γ.Lookup i A) (hA : ¬ KIsProp E E.rules U k1 lv Γ A) :
    M.interp E E.rules U k1 cv lv Γ (bvar i) ρ = some (ρ i) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  simp only [interp]
  exact ifProof_neg fun hP ↦ hA ((KIsProof.iff_isProp hE hK hS hL hJ hΓ
    (Inf.chk_self (.var hi) (Inf.valid hE hK hS hL hΓ (.var hi)))).mp hP)

/-- A join of two types of a universe above `Prop` denotes the value of the join former at their
values: no part of its spine is a proof. -/
theorem interp_mkJoin_of (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1)
    (hJ : SortJoin E E.rules U k1) {Γ : Ctx} {j : Name} {l : Level} {T₁ T₂ : Term}
    {ρ : Nat → M.Val} {v₁ v₂ F X : M.Val} (hΓ : KWfCtx E E.rules U k1 Γ)
    (hj : E.KGJoin E.rules j) (hl : l.WF U)
    (hT₁ : Chk E E.rules U k1 Γ T₁ (sort (.succ l)))
    (hT₂ : Chk E E.rules U k1 Γ T₂ (sort (.succ l)))
    (hv₁ : M.interp E E.rules U k1 cv lv Γ T₁ ρ = some v₁)
    (hv₂ : M.interp E E.rules U k1 cv lv Γ T₂ ρ = some v₂)
    (hF : M.app (cv j (ModelStructure.levelsVal lv [l])) v₁ = some F) (hX : M.app F v₂ = some X) :
    M.interp E E.rules U k1 cv lv Γ (mkJoin j l T₁ T₂) ρ = some X := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨hc, ⟨_, hpi₂⟩, h₁, ⟨_, hpi₁⟩⟩ := Inf.mkJoin_spine hj hl hT₁
  have hnp₂ : ¬ KIsProof E E.rules U k1 lv Γ (Term.app (Term.app (Term.const j [l]) T₁) T₂) :=
    KIsProof.not_of_type hE hK hS hL hJ hΓ (KType.join hj hl hT₁ hT₂)
  have hnp₁ : ¬ KIsProof E E.rules U k1 lv Γ (Term.app (Term.const j [l]) T₁) := fun h ↦
    hnp₂ ((KIsProof.app_iff hE hK hS hL hJ hΓ h₁ (RuleSet.DefEq.refl _) hpi₁ hT₂).mpr h)
  have hnp₀ : ¬ KIsProof E E.rules U k1 lv Γ (Term.const j [l]) := fun h ↦
    hnp₁ ((KIsProof.app_iff hE hK hS hL hJ hΓ hc (RuleSet.DefEq.refl _) hpi₂ hT₁).mpr h)
  simp only [Term.mkJoin, interp, ifProof_neg hnp₂, ifProof_neg hnp₁, ifProof_neg hnp₀,
    Option.bind_some, hv₁, hv₂, hF, hX]

/-- A singleton formed over a type of a universe above `Prop` at an element denotes the value of
the singleton former at their values: no part of its spine is a proof. -/
theorem interp_mkSing_of (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1)
    (hJ : SortJoin E E.rules U k1) {Γ : Ctx} {s : Name} {l : Level} {T b : Term}
    {ρ : Nat → M.Val} {vT vb F X : M.Val} (hΓ : KWfCtx E E.rules U k1 Γ)
    (hs : E.KGSing E.rules s) (hl : l.WF U)
    (hT : Chk E E.rules U k1 Γ T (sort (.succ l))) (hb : Chk E E.rules U k1 Γ b T)
    (hvT : M.interp E E.rules U k1 cv lv Γ T ρ = some vT)
    (hvb : M.interp E E.rules U k1 cv lv Γ b ρ = some vb)
    (hF : M.app (cv s (ModelStructure.levelsVal lv [l])) vT = some F) (hX : M.app F vb = some X) :
    M.interp E E.rules U k1 cv lv Γ (mkSing s l T b) ρ = some X := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨hc, ⟨_, hpi₂⟩, h₁, ⟨_, hpi₁⟩, hb'⟩ := Inf.mkSing_spine hS hL hs hl hT hb
  have hnp₂ : ¬ KIsProof E E.rules U k1 lv Γ (Term.app (Term.app (Term.const s [l]) T) b) :=
    KIsProof.not_of_type hE hK hS hL hJ hΓ (KType.sing hS hL hs hl hT hb)
  have hnp₁ : ¬ KIsProof E E.rules U k1 lv Γ (Term.app (Term.const s [l]) T) := fun h ↦
    hnp₂ ((KIsProof.app_iff hE hK hS hL hJ hΓ h₁ (RuleSet.DefEq.refl _) hpi₁ hb').mpr h)
  have hnp₀ : ¬ KIsProof E E.rules U k1 lv Γ (Term.const s [l]) := fun h ↦
    hnp₁ ((KIsProof.app_iff hE hK hS hL hJ hΓ hc (RuleSet.DefEq.refl _) hpi₂ hT).mpr h)
  simp only [Term.mkSing, interp, ifProof_neg hnp₂, ifProof_neg hnp₁, ifProof_neg hnp₀,
    Option.bind_some, hvT, hvb, hF, hX]

end SModel

/-- A model of an environment over a stratified model structure: a valuation of the constants,
at each valuation of their level parameters, under which each constant lies in the
interpretation of its closed declared type, a proposition where the type is one, a transparent
definition denotes the value of its body, and the rules `ι` keep the defined values of typed
redexes. The rules `δ` keep them by the second condition (`SEnvModel.delta_sound`). -/
structure SEnvModel (E : Env) (U : Nat) (k1 : Bool) (M : SModel.{u}) where
  /-- The valuation of the constants. -/
  cv : Name → (Nat → Nat) → M.Val
  /-- Each constant lies in its declared type, interpreted in the empty context at the valuation
  of the constant's level parameters. -/
  const_mem : ∀ {c : Name} {n : Nat} {A : Term}, E.type? c = some (n, A) →
    ∀ (lv : Nat → Nat) (ρ : Nat → M.Val), ∃ w, M.interp E E.rules n k1 cv lv [] A ρ = some w ∧
      cv c lv ∈ M.El w ∧ (KIsProp E E.rules n k1 lv [] A → M.IsProp w)
  /-- A transparent definition denotes the value of its body. -/
  body_val : ∀ {c : Name} {n : Nat} {A body : Term}, E.find? c = some (.defn c n A body true) →
    ∀ (lv : Nat → Nat) (ρ : Nat → M.Val), M.interp E E.rules n k1 cv lv [] body ρ = some (cv c lv)
  /-- The rules `ι` keep the defined values of typed redexes: the recursors denote the functions
  defined by recursion on the fixed points of the inductive declarations. -/
  iota_sound : ∀ {lv : Nat → Nat} {Γ : Ctx} {t u T : Term} {ρ : Nat → M.Val} {w : M.Val},
    KWfCtx E E.rules U k1 Γ → E.IotaRA t u → Inf E E.rules U k1 Γ t T →
    M.interp E E.rules U k1 cv lv Γ t ρ = some w → M.interp E E.rules U k1 cv lv Γ u ρ = some w
  /-- Rule `Class-Ent` (Chapter 5): the elements of a class are elements of `Entity`. -/
  kg_ent : ∀ {C e : Name}, E.KGClass E.rules C e → ∀ lv, M.El (cv C lv) ⊆ M.El (cv e lv)
  /-- Rule `Class-Sub` (Chapter 5): the elements of a class are elements of its ancestors. -/
  kg_anc : ∀ {C D : Name}, E.KGAnc E.rules C D → ∀ lv, M.El (cv C lv) ⊆ M.El (cv D lv)
  /-- Rules `Join-I` and `Join-L` (Chapter 5): the join of two types of a universe above `Prop`
  denotes the union of their elements. -/
  kg_join : ∀ {j : Name}, E.KGJoin E.rules j → ∀ (lv : Nat → Nat) {A B : M.Val},
    A ∈ M.El (M.sortVal (lv 0 + 1)) → B ∈ M.El (M.sortVal (lv 0 + 1)) →
    ∃ F X, M.app (cv j lv) A = some F ∧ M.app F B = some X ∧ M.El X = M.El A ∪ M.El B
  /-- Rules `Sing-I` and `Sing-Sub` (Chapter 5): the singleton formed over a type of a universe
  above `Prop` at an element denotes the set of that element. -/
  kg_sing : ∀ {s : Name}, E.KGSing E.rules s → ∀ (lv : Nat → Nat) {A a : M.Val},
    A ∈ M.El (M.sortVal (lv 0 + 1)) → a ∈ M.El A →
    ∃ F X, M.app (cv s lv) A = some F ∧ M.app F a = some X ∧ M.El X = {a}
  /-- `def:kg-class-type`: every element of `Class` is a type in `Set` (`sortVal 1`). -/
  kg_cls_sub_set : ∀ {cls : Name}, E.KGCls E.rules cls → ∀ lv,
    M.El (cv cls lv) ⊆ M.El (M.sortVal 1)
  /-- `def:kg-class-type`: every declared class is an element of `Class`. -/
  kg_cls_mem : ∀ {C cls : Name}, E.KGClassCls E.rules C cls → ∀ lv,
    cv C lv ∈ M.El (cv cls lv)
  /-- `def:kg-class-type`: every element of `Class` lies below `Entity`. -/
  kg_cls_ent : ∀ {cls e : Name}, E.KGClassEnt E.rules cls e → ∀ lv {X : M.Val},
    X ∈ M.El (cv cls lv) → M.El X ⊆ M.El (cv e lv)
  /-- Rule `Ref-Sub` (Chapter 5): the refinement `ref A C` of a type `A` by a class `C` denotes
  the intersection of their elements. -/
  kg_ref : ∀ {r : Name}, E.KGRef E.rules r → ∀ (lv : Nat → Nat) {A C : M.Val},
    A ∈ M.El (M.sortVal (lv 0 + 1)) → C ∈ M.El (M.sortVal 1) →
    ∃ F X, M.app (cv r lv) A = some F ∧ M.app F C = some X ∧ M.El X = M.El A ∩ M.El C

namespace SEnvModel

variable {E : Env} {U : Nat} (EM : SEnvModel E U k1 M) (lv : Nat → Nat)

/-- An environment of a context: each variable denotes an element of the interpretation of its
type, a proposition where the type is one. -/
def EnvOf (Γ : Ctx) (ρ : Nat → M.Val) : Prop :=
  ∀ i A, Γ.Lookup i A → ∃ w, M.interp E E.rules U k1 EM.cv lv Γ A ρ = some w ∧ ρ i ∈ M.El w ∧
    (KIsProp E E.rules U k1 lv Γ A → M.IsProp w)

theorem envOf_nil (ρ : Nat → M.Val) : EM.EnvOf lv [] ρ :=
  fun _ _ h ↦ by cases h

/-- The components of a `Π`- or a `Σ`-type are interpreted by propositions where they are
propositions. -/
def CompOK (Γ : Ctx) (t : Term) (ρ : Nat → M.Val) : Prop :=
  match t with
  | .pi A B | .sigma A B => ∀ a, M.interp E E.rules U k1 EM.cv lv Γ A ρ = some a →
      (KIsProp E E.rules U k1 lv Γ A → M.IsProp a) ∧
      ∀ v ∈ M.El a, ∀ b, M.interp E E.rules U k1 EM.cv lv (A :: Γ) B (SemEnv.push ρ v) = some b →
        (KIsProp E E.rules U k1 lv (A :: Γ) B → M.IsProp b)
  | _ => True

/-- Extending an environment at a variable of a type. -/
theorem envOf_push (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1)
    (hJ : SortJoin E E.rules U k1) {Γ : Ctx} {ρ : Nat → M.Val}
    (hΓ : KWfCtx E E.rules U k1 Γ) (hρ : EM.EnvOf lv Γ ρ) {A D : Term} {ℓ : Level}
    (hA : Inf E E.rules U k1 Γ A D) (hD : E.rules.DefEq D (sort ℓ)) (hℓ : ℓ.WF U)
    {a v : M.Val} (ha : M.interp E E.rules U k1 EM.cv lv Γ A ρ = some a) (hv : v ∈ M.El a)
    (hpa : KIsProp E E.rules U k1 lv Γ A → M.IsProp a) :
    EM.EnvOf lv (A :: Γ) (SemEnv.push ρ v) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hΓA : KWfCtx E E.rules U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hD, hℓ⟩
  have hW : Ctx.InsertAt A Γ 0 Γ (A :: Γ) := .zero
  intro i B hB
  cases hB with
  | zero =>
    have hw := Bidir.sWeak (M := M) (cv := EM.cv) (lv := lv) hE hK hS hL hJ hA hΓ hW hΓA
      (SemEnv.push ρ v)
    rw [SemEnv.liftEnv_one_zero_push] at hw
    refine ⟨a, by rw [lift, hw, ha], hv, fun hp ↦ hpa ?_⟩
    exact (KIsProp.weaken hE hK hS hL hW hΓ hΓA hA hD).mpr hp
  | @succ _ j B' _ hB' =>
    obtain ⟨w, hw, hjw, hpw⟩ := hρ j B' hB'
    obtain ⟨D', ℓ', hB'D, hD', -⟩ := KWfCtx.lookup hE hΓ hB'
    have hw' := Bidir.sWeak (M := M) (cv := EM.cv) (lv := lv) hE hK hS hL hJ hB'D hΓ hW hΓA
      (SemEnv.push ρ v)
    rw [SemEnv.liftEnv_one_zero_push] at hw'
    refine ⟨w, by rw [lift, hw', hw], hjw, fun hp ↦ hpw ?_⟩
    exact (KIsProp.weaken hE hK hS hL hW hΓ hΓA hB'D hD').mpr hp

end SEnvModel

namespace SEnvModel

section Derived

variable {E' E : Env} {U : Nat} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
  (hK : E'.KTyped E'.rules k1) (hKB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
  (EM : SEnvModel E' U k1 M)
include hW h₀ hK hKB hI

/-- A constant lies in its declared type at its levels, in every well-formed context: the value
of the closed type does not depend on the context, and level instantiation moves to the
valuation. -/
theorem const_mem' {c : Name} {n : Nat} {A : Term} (hc : E'.type? c = some (n, A))
    {ls : List Level} (hls : ∀ l ∈ ls, l.WF U) (lv : Nat → Nat) {Γ : Ctx} (ρ : Nat → M.Val)
    (hΓ : KWfCtx E' E'.rules U k1 Γ) :
    ∃ w, M.interp E' E'.rules U k1 EM.cv lv Γ (A.instL ls) ρ = some w ∧
      EM.cv c (ModelStructure.levelsVal lv ls) ∈ M.El w ∧
      (KIsProp E' E'.rules U k1 lv Γ (A.instL ls) → M.IsProp w) := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hJU : SortJoin E' E'.rules U k1 := SortJoin.env hW h₀ hK hKB hI
  have hJn : SortJoin E' E'.rules n k1 := SortJoin.env hW h₀ hK hKB hI
  obtain ⟨D, ℓ, hAD, hDℓ, -⟩ := hK c n A hc
  have hAD' : Inf E' E'.rules U k1 [] (A.instL ls) (D.instL ls) := Bidir.instL hls hAD
  have hcl : (A.instL ls).Closed := (hE _ _ _ hc).instL
  obtain ⟨w, hw, hcw, hpw⟩ :=
    EM.const_mem hc (ModelStructure.levelsVal lv ls) (SemEnv.dropEnv Γ.length ρ)
  have hinst := Bidir.sInstL (M := M) (cv := EM.cv) hE hK hS hL hJU hJn hls lv hAD .nil
    (SemEnv.dropEnv Γ.length ρ)
  simp only [Ctx.instL_nil] at hinst
  refine ⟨w, ?_, hcw, fun hp ↦ hpw ?_⟩
  · rw [SModel.interp_closed hE hK hS hL hJU hAD' hcl hΓ ρ, hinst]
    exact hw
  · rw [KIsProp.closed hE hK hS hL hAD' (RuleSet.DefEq.instL hDℓ ls) hcl hΓ] at hp
    exact (KIsProp.instL hE hK hS hL hls .nil hAD hDℓ).mp hp

/-- The rules `δ` keep the defined values of typed redexes: the annotated body at the levels of
the constant has, in every context, the value of the body at the valuation of the levels, which
is the value of the constant. -/
theorem delta_sound {lv : Nat → Nat} {Γ : Ctx} {t u T : Term} {ρ : Nat → M.Val} {w : M.Val}
    (hΓ : KWfCtx E' E'.rules U k1 Γ) (hd : E'.DeltaRA t u)
    (ht : Inf E' E'.rules U k1 Γ t T)
    (hw : M.interp E' E'.rules U k1 EM.cv lv Γ t ρ = some w) :
    M.interp E' E'.rules U k1 EM.cv lv Γ u ρ = some w := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hJU : SortJoin E' E'.rules U k1 := SortJoin.env hW h₀ hK hKB hI
  have hP := KIsProof.redA_inf_env hW h₀ hK hKB hI (lv := lv) hΓ ht (.rule (Or.inl hd))
  refine SModel.step_of_sorts hE hK hS hL hJU hP (fun hnp hw ↦ ?_) hw
  obtain ⟨c, ls, n, A, body, hf, hcl, rfl, rfl⟩ := hd
  obtain ⟨n', A', hc, -, hls, rfl⟩ := Inf.const_inv ht
  have hc' : E'.type? c = some (n, A) := Env.type?_of_find? hf
  rw [hc'] at hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
  simp only [SModel.interp, SModel.ifProof_neg hnp] at hw
  obtain rfl := Option.some.inj hw
  have hJn : SortJoin E' E'.rules n k1 := SortJoin.env hW h₀ hK hKB hI
  have hb' : Chk E' E'.rules U k1 [] (body.instL ls) (A.instL ls) :=
    Bidir.instL hls (hKB c n A body hf)
  have hclann : (Term.ann (body.instL ls) (A.instL ls)).Closed :=
    ⟨hcl.instL, (hE _ _ _ hc').instL⟩
  rw [SModel.interp_closed hE hK hS hL hJU (Chk.inf_ann hb') hclann hΓ ρ]
  simp only [SModel.interp]
  have hinst := Bidir.sInstL (M := M) (cv := EM.cv) hE hK hS hL hJU hJn hls lv
    (hKB c n A body hf) .nil (SemEnv.dropEnv Γ.length ρ)
  simp only [Ctx.instL_nil] at hinst
  rw [hinst]
  exact EM.body_val hf _ _

/-- A join of two types of a universe above `Prop` denotes the union of their elements
(`SEnvModel.kg_join`). -/
theorem interp_mkJoin {lv : Nat → Nat} {Γ : Ctx} {j : Name} {l : Level} {T₁ T₂ : Term}
    {ρ : Nat → M.Val} {v₁ v₂ : M.Val} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (hj : E'.KGJoin E'.rules j) (hl : l.WF U)
    (hT₁ : Chk E' E'.rules U k1 Γ T₁ (sort (.succ l)))
    (hT₂ : Chk E' E'.rules U k1 Γ T₂ (sort (.succ l)))
    (hv₁ : M.interp E' E'.rules U k1 EM.cv lv Γ T₁ ρ = some v₁)
    (hv₂ : M.interp E' E'.rules U k1 EM.cv lv Γ T₂ ρ = some v₂)
    (hU₁ : v₁ ∈ M.El (M.sortVal (l.eval lv + 1))) (hU₂ : v₂ ∈ M.El (M.sortVal (l.eval lv + 1))) :
    ∃ X, M.interp E' E'.rules U k1 EM.cv lv Γ (mkJoin j l T₁ T₂) ρ = some X ∧
      M.El X = M.El v₁ ∪ M.El v₂ := by
  obtain ⟨F, X, hF, hX, hXe⟩ := EM.kg_join hj (ModelStructure.levelsVal lv [l]) hU₁ hU₂
  exact ⟨X, SModel.interp_mkJoin_of h₀.wf.closedTypes hK (SortJoin.env hW h₀ hK hKB hI) hΓ hj hl
    hT₁ hT₂ hv₁ hv₂ hF hX, hXe⟩

/-- A singleton formed over a type of a universe above `Prop` at an element denotes the set of the
element (`SEnvModel.kg_sing`). -/
theorem interp_mkSing {lv : Nat → Nat} {Γ : Ctx} {s : Name} {l : Level} {T b : Term}
    {ρ : Nat → M.Val} {vT vb : M.Val} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (hs : E'.KGSing E'.rules s) (hl : l.WF U)
    (hT : Chk E' E'.rules U k1 Γ T (sort (.succ l))) (hb : Chk E' E'.rules U k1 Γ b T)
    (hvT : M.interp E' E'.rules U k1 EM.cv lv Γ T ρ = some vT)
    (hvb : M.interp E' E'.rules U k1 EM.cv lv Γ b ρ = some vb)
    (hTU : vT ∈ M.El (M.sortVal (l.eval lv + 1))) (hbT : vb ∈ M.El vT) :
    ∃ X, M.interp E' E'.rules U k1 EM.cv lv Γ (mkSing s l T b) ρ = some X ∧ M.El X = {vb} := by
  obtain ⟨F, X, hF, hX, hXe⟩ := EM.kg_sing hs (ModelStructure.levelsVal lv [l]) hTU hbT
  exact ⟨X, SModel.interp_mkSing_of h₀.wf.closedTypes hK (SortJoin.env hW h₀ hK hKB hI) hΓ hs hl
    hT hb hvT hvb hF hX, hXe⟩

/-- The rules `δ` and `ι` keep the defined values of typed redexes. -/
theorem rules_sound {lv : Nat → Nat} {Γ : Ctx} {t u T : Term} {ρ : Nat → M.Val} {w : M.Val}
    (hΓ : KWfCtx E' E'.rules U k1 Γ) (hr : E'.RulesA t u)
    (ht : Inf E' E'.rules U k1 Γ t T)
    (hw : M.interp E' E'.rules U k1 EM.cv lv Γ t ρ = some w) :
    M.interp E' E'.rules U k1 EM.cv lv Γ u ρ = some w :=
  hr.elim (fun hd ↦ delta_sound hW h₀ hK hKB hI EM hΓ hd ht hw)
    (fun hi ↦ EM.iota_sound hΓ hi ht hw)

end Derived

end SEnvModel

variable {E' E : Env} {U : Nat}

/-- Validity by judgment shape: a typed term has a defined value in the defined interpretation of
its type, an inferring `Σ`-type with components interpreted by propositions where they are
propositions; a subsumption between types includes the elements. -/
def KJudgment.SValidMotive (EM : SEnvModel E' U k1 M) (lv : Nat → Nat) : KJudgment → Prop
  | .inf Γ t T => KWfCtx E' E'.rules U k1 Γ → ∀ ρ : Nat → M.Val, EM.EnvOf lv Γ ρ →
      (∃ v W, M.interp E' E'.rules U k1 EM.cv lv Γ t ρ = some v ∧
        M.interp E' E'.rules U k1 EM.cv lv Γ T ρ = some W ∧ v ∈ M.El W) ∧ EM.CompOK lv Γ t ρ
  | .chk Γ t T => KWfCtx E' E'.rules U k1 Γ → ∀ ρ : Nat → M.Val, EM.EnvOf lv Γ ρ →
      ∃ v W, M.interp E' E'.rules U k1 EM.cv lv Γ t ρ = some v ∧
        M.interp E' E'.rules U k1 EM.cv lv Γ T ρ = some W ∧ v ∈ M.El W
  | .sub Γ A B => KWfCtx E' E'.rules U k1 Γ → KType E' E'.rules U k1 Γ A →
      KType E' E'.rules U k1 Γ B → ∀ ρ : Nat → M.Val, EM.EnvOf lv Γ ρ → ∀ W W' : M.Val,
      M.interp E' E'.rules U k1 EM.cv lv Γ A ρ = some W →
      M.interp E' E'.rules U k1 EM.cv lv Γ B ρ = some W' → M.El W ⊆ M.El W'

/-- Validity of the stratified model for the derivations whose universes lie below the bound of
the model: by induction on the derivation, over an annotation of a well-formed environment whose
declarations are typed as the kernel checks them. The rules that name a universe take its level
below the bound. -/
theorem BidirB.sValid (hW : E.WF) (h₀ : E'.AnnotatedBy E) (hK : E'.KTyped E'.rules k1)
    (hKB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf) (EM : SEnvModel E' U k1 M) (lv : Nat → Nat)
    {N : ℕ∞} (hN : N ≤ M.bound) {j : KJudgment} (h : BidirB E' E'.rules U k1 lv N j) :
    j.SValidMotive EM lv := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hJ : SortJoin E' E'.rules U k1 := SortJoin.env hW h₀ hK hKB hI
  have hRa : ∀ {Γ : Ctx} {t u T : Term} {ρ : Nat → M.Val} {w : M.Val},
      KWfCtx E' E'.rules U k1 Γ → E'.RulesA t u → Inf E' E'.rules U k1 Γ t T →
      M.interp E' E'.rules U k1 EM.cv lv Γ t ρ = some w →
      M.interp E' E'.rules U k1 EM.cv lv Γ u ρ = some w :=
    fun hΓ hr ht hw ↦ SEnvModel.rules_sound hW h₀ hK hKB hI EM hΓ hr ht hw
  have hchk : ∀ {Γ : Ctx} {t T : Term}, KWfCtx E' E'.rules U k1 Γ →
      Inf E' E'.rules U k1 Γ t T → Chk E' E'.rules U k1 Γ t T :=
    fun hΓ h ↦ Inf.chk_self h (Inf.valid hE hK hS hL hΓ h)
  have hjoin : ∀ {Γ : Ctx} {t t' T T' : Term} {ρ : Nat → M.Val} {w w' : M.Val},
      KWfCtx E' E'.rules U k1 Γ → Chk E' E'.rules U k1 Γ t T →
      Chk E' E'.rules U k1 Γ t' T' → E'.rules.DefEq t t' →
      M.interp E' E'.rules U k1 EM.cv lv Γ t ρ = some w →
      M.interp E' E'.rules U k1 EM.cv lv Γ t' ρ = some w' → w = w' :=
    fun hΓ h h' htt' hw hw' ↦ SModel.interp_join_env hW h₀ hK hKB hI hRa hΓ h h' htt' hw hw'
  have hsortmem : ∀ {Γ : Ctx} {X D : Term} {ℓ : Level} {ρ : Nat → M.Val} {v W : M.Val},
      KWfCtx E' E'.rules U k1 Γ → Inf E' E'.rules U k1 Γ X D →
      E'.rules.DefEq D (Term.sort ℓ) → ℓ.WF U →
      M.interp E' E'.rules U k1 EM.cv lv Γ D ρ = some W → v ∈ M.El W →
      v ∈ M.El (M.sortVal (ℓ.eval lv)) := by
    intro Γ X D ℓ ρ v W hΓ hX hD hℓ hDW hv
    obtain ⟨D₂, ℓ₂, hD₂, -, -⟩ := Inf.valid hE hK hS hL hΓ hX
    have hWs := hjoin hΓ (hchk hΓ hD₂) (hchk hΓ (.sort hℓ)) hD hDW rfl
    rw [hWs] at hv
    exact hv
  -- A constant declared at `Set`, as a class and `Entity` are, is not a proof.
  have hconst : ∀ {Γ : Ctx} {C : Name} {ρ : Nat → M.Val}, KWfCtx E' E'.rules U k1 Γ →
      E'.type? C = some (0, Term.sort (.succ .zero)) →
      M.interp E' E'.rules U k1 EM.cv lv Γ (Term.const C []) ρ =
        some (EM.cv C (ModelStructure.levelsVal lv [])) := by
    intro Γ C ρ hΓ hC
    simp only [SModel.interp]
    exact SModel.ifProof_neg (KIsProof.not_of_type hE hK hS hL hJ hΓ (KType.const_set hC))
  have hprop : ∀ {Γ : Ctx} {X D : Term} {ℓ : Level} {v : M.Val},
      KWfCtx E' E'.rules U k1 Γ → Inf E' E'.rules U k1 Γ X D →
      E'.rules.DefEq D (Term.sort ℓ) → v ∈ M.El (M.sortVal (ℓ.eval lv)) →
      KIsProp E' E'.rules U k1 lv Γ X → M.IsProp v := by
    intro Γ X D ℓ v hΓ hX hD hv hp
    rw [(KIsProp.iff_inf hE hK hS hL hΓ hX hD).mp hp] at hv
    exact M.isProp_of_mem_sort_zero v hv
  -- The projections of a typed term of a `Σ`-type denote elements of the components.
  have hproj : ∀ {Γ : Ctx} {p C A B : Term} {ℓ : Level} {ρ : Nat → M.Val} {u a : M.Val}
      {F : M.Val → M.Val}, KWfCtx E' E'.rules U k1 Γ → Inf E' E'.rules U k1 Γ p C →
      E'.rules.DefEq C (Term.sigma A B) →
      Inf E' E'.rules U k1 Γ (Term.sigma A B) (Term.sort ℓ) →
      M.interp E' E'.rules U k1 EM.cv lv Γ p ρ = some u →
      M.interp E' E'.rules U k1 EM.cv lv Γ A ρ = some a →
      M.fam a (fun v ↦ M.interp E' E'.rules U k1 EM.cv lv (A :: Γ) B (SemEnv.push ρ v)) = some F →
      u ∈ M.El (M.sigmaV (KIsProp E' E'.rules U k1 lv Γ (Term.sigma A B)) a F) →
      (KIsProp E' E'.rules U k1 lv Γ A → M.IsProp a) →
      (∀ v ∈ M.El a, ∀ b, M.interp E' E'.rules U k1 EM.cv lv (A :: Γ) B (SemEnv.push ρ v) = some b →
        (KIsProp E' E'.rules U k1 lv (A :: Γ) B → M.IsProp b)) →
      ∃ x y, x ∈ M.El a ∧ y ∈ M.El (F x) ∧
        M.interp E' E'.rules U k1 EM.cv lv Γ (Term.fst p) ρ = some x ∧
        M.interp E' E'.rules U k1 EM.cv lv Γ (Term.snd p) ρ = some y := by
    intro Γ p C A B ℓ ρ u a F hΓ hp hCs hsig hu ha hF huW hpa hpF
    have hCK := Inf.valid hE hK hS hL hΓ hp
    have hsigK := (Inf.sigma_inv hsig).2.2
    have hPiff : KIsProof E' E'.rules U k1 lv Γ p ↔
        KIsProp E' E'.rules U k1 lv Γ (Term.sigma A B) :=
      (KIsProof.iff_isProp hE hK hS hL hJ hΓ (Inf.chk_self hp hCK)).trans
        (KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hCK hsigK hCs)
    have hfstD : Inf E' E'.rules U k1 Γ (Term.fst p) A := .infFst hp hCs hsig
    have hsndD : Inf E' E'.rules U k1 Γ (Term.snd p) (B.inst (Term.fst p)) :=
      .infSnd hp hCs hsig
    have hfstP : KIsProof E' E'.rules U k1 lv Γ (Term.fst p) ↔
        KIsProp E' E'.rules U k1 lv Γ A :=
      KIsProof.iff_isProp hE hK hS hL hJ hΓ (hchk hΓ hfstD)
    obtain ⟨hAK, ⟨DB, mB, hBD, hDB, -⟩, -⟩ := Inf.sigma_inv hsig
    have hsndP : KIsProof E' E'.rules U k1 lv Γ (Term.snd p) ↔
        KIsProp E' E'.rules U k1 lv (A :: Γ) B :=
      (KIsProof.iff_isProp hE hK hS hL hJ hΓ (hchk hΓ hsndD)).trans
        (KIsProp.subst hE hK hS hL .zero (.cons hΓ hAK) hfstD hBD hDB).symm
    have hsigP := KIsProp.sigma_iff hE hK hS hL hΓ hsig (lv := lv)
    unfold SModel.sigmaV at huW
    by_cases hP : KIsProp E' E'.rules U k1 lv Γ (Term.sigma A B)
    · rw [ite_eq_left hP, M.El_sigmaP] at huW
      obtain ⟨-, x, hx, hFx⟩ := huW
      obtain ⟨hPA, hPB⟩ := hsigP.mp hP
      have hx0 := M.eq_empty_of_isProp a (hpa hPA) x hx
      subst hx0
      refine ⟨M.empty, M.empty, hx, hFx, ?_, ?_⟩
      · exact SModel.interp_proof_eq hE hK hS hL hJ _ (hfstP.mpr hPA)
      · exact SModel.interp_proof_eq hE hK hS hL hJ _ (hsndP.mpr hPB)
    · rw [ite_eq_right hP, M.El_sigmaD] at huW
      obtain ⟨x, y, rfl, hx, hy⟩ := huW
      have hnp : ¬ KIsProof E' E'.rules U k1 lv Γ p := mt hPiff.mp hP
      have hFx := SModel.fam_some hF x hx
      refine ⟨x, y, hx, hy, ?_, ?_⟩
      · by_cases hfp : KIsProof E' E'.rules U k1 lv Γ (Term.fst p)
        · rw [SModel.interp_proof_eq hE hK hS hL hJ _ hfp,
            M.eq_empty_of_isProp a (hpa (hfstP.mp hfp)) x hx]
        · simp only [SModel.interp, SModel.ifProof_neg hfp]
          rw [hu, Option.map_some, M.fst_pair]
      · by_cases hsp : KIsProof E' E'.rules U k1 lv Γ (Term.snd p)
        · rw [SModel.interp_proof_eq hE hK hS hL hJ _ hsp,
            M.eq_empty_of_isProp (F x) (hpF x hx (F x) hFx (hsndP.mp hsp)) y hy]
        · simp only [SModel.interp, SModel.ifProof_neg hsp]
          rw [hu, Option.map_some, M.snd_pair]
  induction h with
  | var hi =>
    rename_i Γ i A
    intro hΓ ρ hρ
    obtain ⟨w, hw, hiw, hpw⟩ := hρ i A hi
    refine ⟨?_, trivial⟩
    by_cases hp : KIsProof E' E'.rules U k1 lv Γ (bvar i)
    · have h0 := M.eq_empty_of_isProp w
        (hpw ((KIsProof.iff_isProp hE hK hS hL hJ hΓ (hchk hΓ (.var hi))).mp hp)) (ρ i) hiw
      refine ⟨M.empty, w, ?_, hw, h0 ▸ hiw⟩
      simp only [SModel.interp]
      exact SModel.ifProof_pos hp
    · refine ⟨ρ i, w, ?_, hw, hiw⟩
      simp only [SModel.interp]
      exact SModel.ifProof_neg hp
  | sort hℓ hN₁ =>
    rename_i Γ ℓ
    intro hΓ ρ hρ
    exact ⟨⟨_, _, rfl, rfl, M.sort_mem (ℓ.eval lv) (lt_of_lt_of_le hN₁ hN)⟩, trivial⟩
  | const hc hlen hls =>
    rename_i Γ c ls n A
    intro hΓ ρ hρ
    obtain ⟨w, hw, hcw, hpw⟩ := SEnvModel.const_mem' hW h₀ hK hKB hI EM hc hls lv ρ hΓ
    refine ⟨?_, trivial⟩
    by_cases hp : KIsProof E' E'.rules U k1 lv Γ (Term.const c ls)
    · have h0 := M.eq_empty_of_isProp w (hpw ((KIsProof.iff_isProp hE hK hS hL hJ hΓ
        (hchk hΓ (.const hc hlen hls))).mp hp)) _ hcw
      refine ⟨M.empty, w, ?_, hw, h0 ▸ hcw⟩
      simp only [SModel.interp]
      exact SModel.ifProof_pos hp
    · refine ⟨_, w, ?_, hw, hcw⟩
      simp only [SModel.interp]
      exact SModel.ifProof_neg hp
  | piF hA hC₁ hℓ₁ hB hC₂ hℓ₂ hN₁ ihA ihB =>
    replace hA := hA.toBidir
    replace hB := hB.toBidir
    rename_i Γ A B C₁ C₂ ℓ₁ ℓ₂
    intro hΓ ρ hρ
    have hΓA : KWfCtx E' E'.rules U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC₁, hℓ₁⟩
    have hpiD : Inf E' E'.rules U k1 Γ (pi A B) (Term.sort (.imax ℓ₁ ℓ₂)) :=
      .piF hA hC₁ hℓ₁ hB hC₂ hℓ₂
    obtain ⟨⟨a, W₁, ha, hW₁, haW⟩, -⟩ := ihA hΓ ρ hρ
    have ha₁ := hsortmem hΓ hA hC₁ hℓ₁ hW₁ haW
    have hpa := hprop hΓ hA hC₁ ha₁
    obtain ⟨F, hF, hFv⟩ := SModel.fam_of (a := a)
      (G := fun v ↦ M.interp E' E'.rules U k1 EM.cv lv (A :: Γ) B (SemEnv.push ρ v))
      (P := fun _ b ↦ b ∈ M.El (M.sortVal (ℓ₂.eval lv))) fun v hv ↦ by
        obtain ⟨⟨b, W₂, hb, hW₂, hbW⟩, -⟩ := ihB hΓA (SemEnv.push ρ v)
          (EM.envOf_push lv hE hK hJ hΓ hρ hA hC₁ hℓ₁ ha hv hpa)
        exact ⟨b, hb, hsortmem hΓA hB hC₂ hℓ₂ hW₂ hbW⟩
    refine ⟨⟨M.piV (KIsProp E' E'.rules U k1 lv Γ (pi A B)) a F, _, ?_, rfl, ?_⟩, ?_⟩
    · simp only [SModel.interp]
      rw [ha, Option.bind_some, hF, Option.map_some]
    · have hiff := (KIsProp.pi_iff hE hK hS hL hΓ hpiD).trans
        (KIsProp.iff_inf hE hK hS hL hΓA hB hC₂ (lv := lv))
      unfold SModel.piV
      by_cases hP : KIsProp E' E'.rules U k1 lv Γ (pi A B)
      · rw [ite_eq_left hP]
        have h2 := hiff.mp hP
        have hmem := M.piP_mem a F _ ha₁ fun v hv ↦ by rw [← h2]; exact (hFv v hv).2
        simpa [Level.eval, Level.natImax, h2] using hmem
      · rw [ite_eq_right hP]
        have h2 : ℓ₂.eval lv ≠ 0 := fun h ↦ hP (hiff.mpr h)
        have hmem := M.piD_mem a F _ _ ha₁ (fun v hv ↦ (hFv v hv).2) h2
          (lt_of_lt_of_le (by simpa [Level.eval, Level.natImax, h2] using hN₁) hN)
        simpa [Level.eval, Level.natImax, h2] using hmem
    · intro a' ha'
      rw [ha] at ha'
      obtain rfl := Option.some.inj ha'
      refine ⟨hpa, fun v hv b hb hpB ↦ ?_⟩
      obtain ⟨hFv₁, hFv₂⟩ := hFv v hv
      rw [hb] at hFv₁
      obtain rfl := Option.some.inj hFv₁
      exact hprop hΓA hB hC₂ hFv₂ hpB
  | infLam hA hC hℓ hb ihA ihb =>
    replace hA := hA.toBidir
    replace hb := hb.toBidir
    rename_i Γ A b B C ℓ
    intro hΓ ρ hρ
    have hΓA : KWfCtx E' E'.rules U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC, hℓ⟩
    have hlam : Inf E' E'.rules U k1 Γ (lam A b) (pi A B) := .infLam hA hC hℓ hb
    obtain ⟨Dpi, ℓpi, hpiD, -, -⟩ := Inf.valid hE hK hS hL hΓ hlam
    obtain ⟨⟨a, W₁, ha, hW₁, haW⟩, -⟩ := ihA hΓ ρ hρ
    have ha₁ := hsortmem hΓ hA hC hℓ hW₁ haW
    have hpa := hprop hΓ hA hC ha₁
    obtain ⟨g, hg, hgv⟩ := SModel.fam_of (a := a)
      (G := fun v ↦ M.interp E' E'.rules U k1 EM.cv lv (A :: Γ) b (SemEnv.push ρ v))
      (P := fun v y ↦ ∃ Wb, M.interp E' E'.rules U k1 EM.cv lv (A :: Γ) B (SemEnv.push ρ v) =
        some Wb ∧ y ∈ M.El Wb) fun v hv ↦ by
        obtain ⟨⟨y, Wb, hy, hWb, hyW⟩, -⟩ := ihb hΓA (SemEnv.push ρ v)
          (EM.envOf_push lv hE hK hJ hΓ hρ hA hC hℓ ha hv hpa)
        exact ⟨y, hy, Wb, hWb, hyW⟩
    obtain ⟨F, hF, hFv⟩ := SModel.fam_of (a := a)
      (G := fun v ↦ M.interp E' E'.rules U k1 EM.cv lv (A :: Γ) B (SemEnv.push ρ v))
      (P := fun v Wb ↦ g v ∈ M.El Wb) fun v hv ↦ by
        obtain ⟨-, Wb, hWb, hgW⟩ := hgv v hv
        exact ⟨Wb, hWb, hgW⟩
    have hTy : M.interp E' E'.rules U k1 EM.cv lv Γ (pi A B) ρ =
        some (M.piV (KIsProp E' E'.rules U k1 lv Γ (pi A B)) a F) := by
      simp only [SModel.interp]
      rw [ha, Option.bind_some, hF, Option.map_some]
    refine ⟨?_, trivial⟩
    by_cases hp : KIsProof E' E'.rules U k1 lv Γ (lam A b)
    · have hP : KIsProp E' E'.rules U k1 lv Γ (pi A B) :=
        (KIsProof.iff_isProp hE hK hS hL hJ hΓ (hchk hΓ hlam)).mp hp
      have hbp : KIsProof E' E'.rules U k1 lv (A :: Γ) b :=
        (KIsProof.iff_isProp hE hK hS hL hJ hΓA (hchk hΓA hb)).mpr
          ((KIsProp.pi_iff hE hK hS hL hΓ hpiD).mp hP)
      refine ⟨M.empty, _, ?_, hTy, ?_⟩
      · simp only [SModel.interp]
        exact SModel.ifProof_pos hp
      · unfold SModel.piV
        rw [ite_eq_left hP, M.El_piP]
        refine ⟨rfl, fun v hv ↦ ?_⟩
        have hgv' := (hgv v hv).1
        rw [SModel.interp_proof_eq hE hK hS hL hJ b hbp] at hgv'
        have hFv' := (hFv v hv).2
        rw [← Option.some.inj hgv'] at hFv'
        exact hFv'
    · have hP : ¬ KIsProp E' E'.rules U k1 lv Γ (pi A B) := fun h ↦
        hp ((KIsProof.iff_isProp hE hK hS hL hJ hΓ (hchk hΓ hlam)).mpr h)
      refine ⟨M.lam a g, _, ?_, hTy, ?_⟩
      · simp only [SModel.interp, SModel.ifProof_neg hp]
        rw [ha, Option.bind_some, hg, Option.map_some]
      · unfold SModel.piV
        rw [ite_eq_right hP, M.El_piD]
        exact ⟨g, rfl, fun v hv ↦ (hFv v hv).2⟩
  | infApp hf hCpi hpi ha ihf ihpi iha =>
    replace hf := hf.toBidir
    replace hpi := hpi.toBidir
    replace ha := ha.toBidir
    rename_i Γ f a C A B ℓ
    intro hΓ ρ hρ
    obtain ⟨hAK, ⟨DB, mB, hBD, hDB, -⟩, hpiK⟩ := Inf.pi_inv hpi
    have hΓA : KWfCtx E' E'.rules U k1 (A :: Γ) := .cons hΓ hAK
    have hCK := Inf.valid hE hK hS hL hΓ hf
    obtain ⟨DC, ℓC, hCD, -, -⟩ := Inf.valid hE hK hS hL hΓ hf
    obtain ⟨⟨u, WC, hu, hWC, huW⟩, -⟩ := ihf hΓ ρ hρ
    obtain ⟨⟨Wpi, -, hWpi, -, -⟩, -⟩ := ihpi hΓ ρ hρ
    obtain ⟨x, WA, hx, hWA, hxW⟩ := iha hΓ ρ hρ
    have heq : WC = Wpi := hjoin hΓ (hchk hΓ hCD) (hchk hΓ hpi) hCpi hWC hWpi
    subst heq
    simp only [SModel.interp] at hWpi
    obtain ⟨a', ha', hrest⟩ := Option.bind_eq_some_iff.mp hWpi
    obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp hrest
    rw [hWA] at ha'
    obtain rfl := Option.some.inj ha'
    have hTy : M.interp E' E'.rules U k1 EM.cv lv Γ (B.inst (ann a A)) ρ = some (F x) := by
      rw [Bidir.sSubst (M := M) (cv := EM.cv) (lv := lv) hE hK hS hL hJ hBD hΓA .zero
        (Chk.inf_ann ha) ρ x (by simp only [SemEnv.dropEnv_zero, SModel.interp]; exact hx),
        SemEnv.instEnv_zero]
      exact SModel.fam_some hF x hxW
    have hPf : KIsProof E' E'.rules U k1 lv Γ f ↔ KIsProp E' E'.rules U k1 lv Γ (pi A B) :=
      (KIsProof.iff_isProp hE hK hS hL hJ hΓ (hchk hΓ hf)).trans
        (KIsProp.iff_of_defEq hE hK hS hL hJ hΓ hCK hpiK hCpi)
    refine ⟨?_, trivial⟩
    by_cases hp : KIsProof E' E'.rules U k1 lv Γ (app f a)
    · have hfp := (KIsProof.app_iff hE hK hS hL hJ hΓ hf hCpi hpi ha).mp hp
      rw [SModel.interp_proof_eq hE hK hS hL hJ f hfp] at hu
      obtain rfl := Option.some.inj hu
      unfold SModel.piV at huW
      rw [ite_eq_left (hPf.mp hfp), M.El_piP] at huW
      refine ⟨M.empty, F x, ?_, hTy, huW.2 x hxW⟩
      simp only [SModel.interp]
      exact SModel.ifProof_pos hp
    · have hfp : ¬ KIsProof E' E'.rules U k1 lv Γ f :=
        mt (KIsProof.app_iff hE hK hS hL hJ hΓ hf hCpi hpi ha).mpr hp
      unfold SModel.piV at huW
      rw [ite_eq_right (mt hPf.mpr hfp), M.El_piD] at huW
      obtain ⟨g, rfl, hg⟩ := huW
      refine ⟨g x, F x, ?_, hTy, hg x hxW⟩
      simp only [SModel.interp, SModel.ifProof_neg hp]
      rw [hu, Option.bind_some, hx, Option.bind_some, M.app_lam _ g x hxW]
  | sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂ hN₁ ihA ihB =>
    replace hA := hA.toBidir
    replace hB := hB.toBidir
    rename_i Γ A B C₁ C₂ ℓ₁ ℓ₂
    intro hΓ ρ hρ
    have hΓA : KWfCtx E' E'.rules U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC₁, hℓ₁⟩
    have hsigD : Inf E' E'.rules U k1 Γ (sigma A B) (Term.sort (.max ℓ₁ ℓ₂)) :=
      .sigmaF hA hC₁ hℓ₁ hB hC₂ hℓ₂
    obtain ⟨⟨a, W₁, ha, hW₁, haW⟩, -⟩ := ihA hΓ ρ hρ
    have ha₁ := hsortmem hΓ hA hC₁ hℓ₁ hW₁ haW
    have hpa := hprop hΓ hA hC₁ ha₁
    have hBv : ∀ v ∈ M.El a, ∃ b, M.interp E' E'.rules U k1 EM.cv lv (A :: Γ) B
        (SemEnv.push ρ v) = some b ∧ b ∈ M.El (M.sortVal (ℓ₂.eval lv)) := fun v hv ↦ by
      obtain ⟨⟨b, W₂, hb, hW₂, hbW⟩, -⟩ := ihB hΓA (SemEnv.push ρ v)
        (EM.envOf_push lv hE hK hJ hΓ hρ hA hC₁ hℓ₁ ha hv hpa)
      exact ⟨b, hb, hsortmem hΓA hB hC₂ hℓ₂ hW₂ hbW⟩
    obtain ⟨F, hF, hFv⟩ := SModel.fam_of (a := a)
      (G := fun v ↦ M.interp E' E'.rules U k1 EM.cv lv (A :: Γ) B (SemEnv.push ρ v))
      (P := fun _ b ↦ b ∈ M.El (M.sortVal (ℓ₂.eval lv))) hBv
    refine ⟨⟨M.sigmaV (KIsProp E' E'.rules U k1 lv Γ (sigma A B)) a F, _, ?_, rfl, ?_⟩, ?_⟩
    · simp only [SModel.interp]
      rw [ha, Option.bind_some, hF, Option.map_some]
    · have hiff := KIsProp.sigma_iff hE hK hS hL hΓ hsigD (lv := lv)
      rw [KIsProp.iff_inf hE hK hS hL hΓ hA hC₁, KIsProp.iff_inf hE hK hS hL hΓA hB hC₂] at hiff
      unfold SModel.sigmaV
      by_cases hP : KIsProp E' E'.rules U k1 lv Γ (sigma A B)
      · rw [ite_eq_left hP]
        obtain ⟨h1, h2⟩ := hiff.mp hP
        have hmem := M.sigmaP_mem a F (by rw [← h1]; exact ha₁)
          fun v hv ↦ by rw [← h2]; exact (hFv v hv).2
        simpa [Level.eval, h1, h2] using hmem
      · rw [ite_eq_right hP]
        have h12 : ℓ₁.eval lv ≠ 0 ∨ ℓ₂.eval lv ≠ 0 := by
          by_contra hc
          exact hP (hiff.mpr ⟨by omega, by omega⟩)
        have hmem := M.sigmaD_mem a F _ _ ha₁ (fun v hv ↦ (hFv v hv).2) h12
          (lt_of_lt_of_le (by simpa [Level.eval] using hN₁) hN)
        simpa [Level.eval] using hmem
    · intro a' ha'
      rw [ha] at ha'
      obtain rfl := Option.some.inj ha'
      refine ⟨hpa, fun v hv b hb hpB ↦ ?_⟩
      obtain ⟨b', hb', hb'm⟩ := hBv v hv
      rw [hb] at hb'
      obtain rfl := Option.some.inj hb'
      exact hprop hΓA hB hC₂ hb'm hpB
  | infFst hp hCs hsig ihp ihsig =>
    replace hp := hp.toBidir
    replace hsig := hsig.toBidir
    rename_i Γ p C A B ℓ
    intro hΓ ρ hρ
    obtain ⟨DC, ℓC, hCD, -, -⟩ := Inf.valid hE hK hS hL hΓ hp
    obtain ⟨⟨u, WC, hu, hWC, huW⟩, -⟩ := ihp hΓ ρ hρ
    obtain ⟨⟨Ws, -, hWs, -, -⟩, hok⟩ := ihsig hΓ ρ hρ
    have heq : WC = Ws := hjoin hΓ (hchk hΓ hCD) (hchk hΓ hsig) hCs hWC hWs
    subst heq
    simp only [SModel.interp] at hWs
    obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hWs
    obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp hrest
    obtain ⟨hpa, hpF⟩ := hok a ha
    obtain ⟨x, y, hx, -, hfx, -⟩ := hproj hΓ hp hCs hsig hu ha hF huW hpa hpF
    exact ⟨⟨x, a, hfx, ha, hx⟩, trivial⟩
  | infSnd hp hCs hsig ihp ihsig =>
    replace hp := hp.toBidir
    replace hsig := hsig.toBidir
    rename_i Γ p C A B ℓ
    intro hΓ ρ hρ
    obtain ⟨hAK, ⟨DB, mB, hBD, hDB, -⟩, -⟩ := Inf.sigma_inv hsig
    have hΓA : KWfCtx E' E'.rules U k1 (A :: Γ) := .cons hΓ hAK
    obtain ⟨DC, ℓC, hCD, -, -⟩ := Inf.valid hE hK hS hL hΓ hp
    obtain ⟨⟨u, WC, hu, hWC, huW⟩, -⟩ := ihp hΓ ρ hρ
    obtain ⟨⟨Ws, -, hWs, -, -⟩, hok⟩ := ihsig hΓ ρ hρ
    have heq : WC = Ws := hjoin hΓ (hchk hΓ hCD) (hchk hΓ hsig) hCs hWC hWs
    subst heq
    simp only [SModel.interp] at hWs
    obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hWs
    obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp hrest
    obtain ⟨hpa, hpF⟩ := hok a ha
    obtain ⟨x, y, hx, hy, hfx, hsy⟩ := hproj hΓ hp hCs hsig hu ha hF huW hpa hpF
    have hTy : M.interp E' E'.rules U k1 EM.cv lv Γ (B.inst (fst p)) ρ = some (F x) := by
      rw [Bidir.sSubst (M := M) (cv := EM.cv) (lv := lv) hE hK hS hL hJ hBD hΓA .zero
        (.infFst hp hCs hsig) ρ x (by rw [SemEnv.dropEnv_zero]; exact hfx),
        SemEnv.instEnv_zero]
      exact SModel.fam_some hF x hx
    exact ⟨⟨y, F x, hsy, hTy, hy⟩, trivial⟩
  | idF hA hC hℓ ha hb ihA iha ihb =>
    replace hA := hA.toBidir
    replace ha := ha.toBidir
    replace hb := hb.toBidir
    intro hΓ ρ hρ
    obtain ⟨x, Wx, hx, -, -⟩ := iha hΓ ρ hρ
    obtain ⟨y, Wy, hy, -, -⟩ := ihb hΓ ρ hρ
    refine ⟨⟨M.ident x y, _, ?_, rfl, M.ident_mem x y⟩, trivial⟩
    simp only [SModel.interp]
    rw [hx, Option.bind_some, hy, Option.map_some]
  | infJ hC hT hM ha hd hb hp ihC ihM iha ihd ihb ihp =>
    replace hC := hC.toBidir
    replace hM := hM.toBidir
    replace ha := ha.toBidir
    replace hd := hd.toBidir
    replace hb := hb.toBidir
    replace hp := hp.toBidir
    rename_i Γ a C d b p T A v ℓ
    intro hΓ ρ hρ
    have hJd : Inf E' E'.rules U k1 Γ (jelim a C d b p) (app (app C b) p) :=
      .infJ hC hT hM ha hd hb hp
    obtain ⟨DI, ℓI, hI, hIℓ, hℓI⟩ := Chk.expected_wf hp
    obtain ⟨hAK, -, -, -⟩ := Inf.ident_inv hI
    have hrefl : Chk E' E'.rules U k1 Γ (refl a) (ident A a a) := by
      obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ, hℓ₀⟩ := hAK.ident ha ha
      exact .chkRefl hD₀ hD₀ℓ hℓ₀ (RuleSet.DefEq.refl _) (hAK.ident ha ha).ident_sort ha
        (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
    obtain ⟨vd, Wd, hvd, hWd, hvdW⟩ := ihd hΓ ρ hρ
    obtain ⟨vp, Wp, hvp, hWp, hvpW⟩ := ihp hΓ ρ hρ
    simp only [SModel.interp] at hWp
    obtain ⟨xa, hxa, hrest⟩ := Option.bind_eq_some_iff.mp hWp
    obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.mp hrest
    rw [M.El_ident] at hvpW
    obtain ⟨rfl, rfl⟩ := hvpW
    have hKbp := Inf.jMotive_app hS hL hC hT hM hb hp
    have hKar := Inf.jMotive_app hS hL hC hT hM ha hrefl
    have hTy : M.interp E' E'.rules U k1 EM.cv lv Γ (app (app C b) p) ρ = some Wd := by
      rw [← hWd]
      refine SModel.interp_app_eq ⟨fun h ↦ (KIsProof.not_of_type hE hK hS hL hJ hΓ hKbp h).elim,
        fun h ↦ (KIsProof.not_of_type hE hK hS hL hJ hΓ hKar h).elim⟩
        (SModel.interp_app_eq ((KIsProof.app_iff hE hK hS hL hJ hΓ hC hT hM hb).trans
          (KIsProof.app_iff hE hK hS hL hJ hΓ hC hT hM ha).symm) rfl (hxb.trans hxa.symm)) ?_
      rw [hvp]
      rfl
    refine ⟨?_, trivial⟩
    by_cases hJp : KIsProof E' E'.rules U k1 lv Γ (jelim a C d b p)
    · have hdp : KIsProof E' E'.rules U k1 lv Γ d := by
        have hJp' := (KIsProof.iff_isProp hE hK hS hL hJ hΓ (hchk hΓ hJd)).mp hJp
        rw [KIsProof.iff_isProp hE hK hS hL hJ hΓ hd]
        obtain ⟨D₁, h₁, hD₁⟩ := Inf.jMotive_app_sort hS hL hC hT hM hb hp
        obtain ⟨D₂, h₂, hD₂⟩ := Inf.jMotive_app_sort hS hL hC hT hM ha hrefl
        rw [KIsProp.iff_inf hE hK hS hL hΓ h₁ hD₁] at hJp'
        rw [KIsProp.iff_inf hE hK hS hL hΓ h₂ hD₂]
        exact hJp'
      rw [SModel.interp_proof_eq hE hK hS hL hJ d hdp] at hvd
      obtain rfl := Option.some.inj hvd
      refine ⟨M.empty, Wd, ?_, hTy, hvdW⟩
      simp only [SModel.interp]
      exact SModel.ifProof_pos hJp
    · refine ⟨vd, Wd, ?_, hTy, hvdW⟩
      simp only [SModel.interp, SModel.ifProof_neg hJp]
      exact hvd
  | infAnn hA hC hℓ ha ihA iha =>
    replace hA := hA.toBidir
    replace ha := ha.toBidir
    intro hΓ ρ hρ
    obtain ⟨v, W, hv, hW, hvW⟩ := iha hΓ ρ hρ
    exact ⟨⟨v, W, by simp only [SModel.interp]; exact hv, hW, hvW⟩, trivial⟩
  | chkLam hCD hDℓ hℓ₀ hCpi hpi hA hC' hℓ' hAA' hb ihCD ihpi ihA ihb =>
    replace hCD := hCD.toBidir
    replace hpi := hpi.toBidir
    replace hA := hA.toBidir
    replace hb := hb.toBidir
    rename_i Γ A b C D A' B C' ℓ₀ ℓ ℓ'
    intro hΓ ρ hρ
    have hΓA : KWfCtx E' E'.rules U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hC', hℓ'⟩
    have hchkl : Chk E' E'.rules U k1 Γ (lam A b) C :=
      .chkLam hCD hDℓ hℓ₀ hCpi hpi hA hC' hℓ' hAA' hb
    obtain ⟨⟨DA', ℓA', hA'D, -, -⟩, -, hpiK⟩ := Inf.pi_inv hpi
    obtain ⟨⟨WC, -, hWC, -, -⟩, -⟩ := ihCD hΓ ρ hρ
    obtain ⟨⟨Wpi, -, hWpi, -, -⟩, -⟩ := ihpi hΓ ρ hρ
    have heq : WC = Wpi := hjoin hΓ (hchk hΓ hCD) (hchk hΓ hpi) hCpi hWC hWpi
    subst heq
    obtain ⟨⟨a, W₁, ha, hW₁, haW⟩, -⟩ := ihA hΓ ρ hρ
    have ha₁ := hsortmem hΓ hA hC' hℓ' hW₁ haW
    have hpa := hprop hΓ hA hC' ha₁
    simp only [SModel.interp] at hWpi
    obtain ⟨a', ha', hrest⟩ := Option.bind_eq_some_iff.mp hWpi
    obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp hrest
    have haa' : a = a' := hjoin hΓ (hchk hΓ hA) (hchk hΓ hA'D) hAA' ha ha'
    subst haa'
    have hBctx : ∀ v, M.interp E' E'.rules U k1 EM.cv lv (A' :: Γ) B (SemEnv.push ρ v) =
        M.interp E' E'.rules U k1 EM.cv lv (A :: Γ) B (SemEnv.push ρ v) := fun v ↦
      SModel.interp_ctxJoin M EM.cv lv hS hL B (.cons hAA'.symm (CtxJoin.refl Γ)) _
    obtain ⟨g, hg, hgv⟩ := SModel.fam_of (a := a)
      (G := fun v ↦ M.interp E' E'.rules U k1 EM.cv lv (A :: Γ) b (SemEnv.push ρ v))
      (P := fun v y ↦ y ∈ M.El (F v)) fun v hv ↦ by
        obtain ⟨y, Wb, hy, hWb, hyW⟩ := ihb hΓA (SemEnv.push ρ v)
          (EM.envOf_push lv hE hK hJ hΓ hρ hA hC' hℓ' ha hv hpa)
        have hFv := SModel.fam_some hF v hv
        rw [hBctx, hWb] at hFv
        obtain rfl := Option.some.inj hFv
        exact ⟨y, hy, hyW⟩
    have hPiff : KIsProof E' E'.rules U k1 lv Γ (lam A b) ↔
        KIsProp E' E'.rules U k1 lv Γ (pi A' B) :=
      (KIsProof.iff_isProp hE hK hS hL hJ hΓ hchkl).trans
        (KIsProp.iff_of_defEq hE hK hS hL hJ hΓ ⟨_, _, hCD, hDℓ, hℓ₀⟩ hpiK hCpi)
    by_cases hp : KIsProof E' E'.rules U k1 lv Γ (lam A b)
    · have hP := hPiff.mp hp
      have hbp : KIsProof E' E'.rules U k1 lv (A :: Γ) b := by
        rw [KIsProof.iff_isProp hE hK hS hL hJ hΓA hb]
        exact KIsProp.congr hS hL (.cons hAA'.symm (CtxJoin.refl Γ)) (LEquiv.refl _)
          ((KIsProp.pi_iff hE hK hS hL hΓ hpi).mp hP)
      refine ⟨M.empty, _, ?_, hWC, ?_⟩
      · simp only [SModel.interp]
        exact SModel.ifProof_pos hp
      · unfold SModel.piV
        rw [ite_eq_left hP, M.El_piP]
        refine ⟨rfl, fun v hv ↦ ?_⟩
        have hgv' := (hgv v hv).1
        rw [SModel.interp_proof_eq hE hK hS hL hJ b hbp] at hgv'
        have hFv' := (hgv v hv).2
        rw [← Option.some.inj hgv'] at hFv'
        exact hFv'
    · refine ⟨M.lam a g, _, ?_, hWC, ?_⟩
      · simp only [SModel.interp, SModel.ifProof_neg hp]
        rw [ha, Option.bind_some, hg, Option.map_some]
      · unfold SModel.piV
        rw [ite_eq_right (mt hPiff.mpr hp), M.El_piD]
        exact ⟨g, rfl, fun v hv ↦ (hgv v hv).2⟩
  | chkPair hCD hDℓ hℓ₀ hCs hsig ha hb ihCD ihsig iha ihb =>
    replace hCD := hCD.toBidir
    replace hsig := hsig.toBidir
    replace ha := ha.toBidir
    replace hb := hb.toBidir
    rename_i Γ a b C D A B ℓ₀ ℓ
    intro hΓ ρ hρ
    obtain ⟨hAK, ⟨DB, mB, hBD, hDB, -⟩, hsigK⟩ := Inf.sigma_inv hsig
    have hΓA : KWfCtx E' E'.rules U k1 (A :: Γ) := .cons hΓ hAK
    have hchkp : Chk E' E'.rules U k1 Γ (pair a b) C := .chkPair hCD hDℓ hℓ₀ hCs hsig ha hb
    obtain ⟨⟨WC, -, hWC, -, -⟩, -⟩ := ihCD hΓ ρ hρ
    obtain ⟨⟨Ws, -, hWs, -, -⟩, -⟩ := ihsig hΓ ρ hρ
    have heq : WC = Ws := hjoin hΓ (hchk hΓ hCD) (hchk hΓ hsig) hCs hWC hWs
    subst heq
    simp only [SModel.interp] at hWs
    obtain ⟨a', ha', hrest⟩ := Option.bind_eq_some_iff.mp hWs
    obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp hrest
    obtain ⟨x, WA, hx, hWA, hxW⟩ := iha hΓ ρ hρ
    rw [hWA] at ha'
    obtain rfl := Option.some.inj ha'
    obtain ⟨y, WB, hy, hWB, hyW⟩ := ihb hΓ ρ hρ
    rw [Bidir.sSubst (M := M) (cv := EM.cv) (lv := lv) hE hK hS hL hJ hBD hΓA .zero
      (Chk.inf_ann ha) ρ x (by simp only [SemEnv.dropEnv_zero, SModel.interp]; exact hx),
      SemEnv.instEnv_zero, SModel.fam_some hF x hxW] at hWB
    obtain rfl := Option.some.inj hWB
    have hPiff : KIsProof E' E'.rules U k1 lv Γ (pair a b) ↔
        KIsProp E' E'.rules U k1 lv Γ (sigma A B) :=
      (KIsProof.iff_isProp hE hK hS hL hJ hΓ hchkp).trans
        (KIsProp.iff_of_defEq hE hK hS hL hJ hΓ ⟨_, _, hCD, hDℓ, hℓ₀⟩ hsigK hCs)
    by_cases hp : KIsProof E' E'.rules U k1 lv Γ (pair a b)
    · have hP := hPiff.mp hp
      obtain ⟨hPA, hPB⟩ := (KIsProp.sigma_iff hE hK hS hL hΓ hsig).mp hP
      have hap : KIsProof E' E'.rules U k1 lv Γ a :=
        (KIsProof.iff_isProp hE hK hS hL hJ hΓ ha).mpr hPA
      have hbp : KIsProof E' E'.rules U k1 lv Γ b :=
        (KIsProof.iff_isProp hE hK hS hL hJ hΓ hb).mpr
          ((KIsProp.subst hE hK hS hL .zero hΓA (Chk.inf_ann ha) hBD hDB).mp hPB)
      rw [SModel.interp_proof_eq hE hK hS hL hJ a hap] at hx
      obtain rfl := Option.some.inj hx
      rw [SModel.interp_proof_eq hE hK hS hL hJ b hbp] at hy
      obtain rfl := Option.some.inj hy
      refine ⟨M.empty, _, ?_, hWC, ?_⟩
      · simp only [SModel.interp]
        exact SModel.ifProof_pos hp
      · unfold SModel.sigmaV
        rw [ite_eq_left hP, M.El_sigmaP]
        exact ⟨rfl, M.empty, hxW, hyW⟩
    · refine ⟨M.pair x y, _, ?_, hWC, ?_⟩
      · simp only [SModel.interp, SModel.ifProof_neg hp]
        rw [hx, Option.bind_some, hy, Option.map_some]
      · unfold SModel.sigmaV
        rw [ite_eq_right (mt hPiff.mpr hp), M.El_sigmaD]
        exact ⟨x, y, rfl, hxW, hyW⟩
  | chkRefl hCD hDℓ hℓ₀ hCid hid ha hxa hay ihCD ihid iha =>
    replace hCD := hCD.toBidir
    replace hid := hid.toBidir
    replace ha := ha.toBidir
    rename_i Γ a C D A x y ℓ₀ ℓ
    intro hΓ ρ hρ
    obtain ⟨-, hx, hy, -⟩ := Inf.ident_inv hid
    obtain ⟨⟨WC, -, hWC, -, -⟩, -⟩ := ihCD hΓ ρ hρ
    obtain ⟨⟨Wid, -, hWid, -, -⟩, -⟩ := ihid hΓ ρ hρ
    have heq : WC = Wid := hjoin hΓ (hchk hΓ hCD) (hchk hΓ hid) hCid hWC hWid
    subst heq
    simp only [SModel.interp] at hWid
    obtain ⟨vx, hvx, hrest⟩ := Option.bind_eq_some_iff.mp hWid
    obtain ⟨vy, hvy, rfl⟩ := Option.map_eq_some_iff.mp hrest
    obtain ⟨va, -, hva, -, -⟩ := iha hΓ ρ hρ
    have h1 : vx = va := hjoin hΓ hx ha hxa hvx hva
    have h2 : va = vy := hjoin hΓ ha hy hay hva hvy
    refine ⟨M.empty, _, rfl, hWC, ?_⟩
    rw [M.El_ident]
    exact ⟨rfl, h1.trans h2⟩
  | chkSub hBD hDℓ hℓ₀ hinf hsub ihBD ihinf ihsub =>
    replace hBD := hBD.toBidir
    replace hinf := hinf.toBidir
    replace hsub := hsub.toBidir
    intro hΓ ρ hρ
    obtain ⟨⟨v, WA, hv, hWA, hvW⟩, -⟩ := ihinf hΓ ρ hρ
    obtain ⟨⟨WB, -, hWB, -, -⟩, -⟩ := ihBD hΓ ρ hρ
    exact ⟨v, WB, hv, hWB, ihsub hΓ (Inf.valid hE hK hS hL hΓ hinf) ⟨_, _, hBD, hDℓ, hℓ₀⟩ ρ hρ
      WA WB hWA hWB hvW⟩
  | subConv hAB =>
    intro hΓ hAK hBK ρ hρ W W' hW hW'
    obtain ⟨D, ℓ, hAD, -, -⟩ := hAK
    obtain ⟨D', ℓ', hBD', -, -⟩ := hBK
    obtain rfl := hjoin hΓ (hchk hΓ hAD) (hchk hΓ hBD') hAB hW hW'
    exact fun _ h ↦ h
  | subCum hA hB hle hl₁ hl₂ hN₁ =>
    intro hΓ hAK hBK ρ hρ W W' hW hW'
    obtain ⟨D, ℓ, hAD, -, -⟩ := hAK
    obtain ⟨D', ℓ', hBD', -, -⟩ := hBK
    obtain rfl := hjoin hΓ (hchk hΓ hAD) (hchk hΓ (.sort hl₁)) hA hW rfl
    obtain rfl := hjoin hΓ (hchk hΓ hBD') (hchk hΓ (.sort hl₂)) hB hW' rfl
    exact M.El_sort_mono _ _ (hle lv).1 (hle lv).2 (lt_of_lt_of_le hN₁ hN)
  | @subClassEnt Γ A B C e _ hA hB hC =>
    intro hΓ hAK hBK ρ hρ W W' hW hW'
    obtain ⟨D, ℓ, hAD, -, -⟩ := hAK
    obtain ⟨D', ℓ', hBD', -, -⟩ := hBK
    obtain rfl := hjoin hΓ (hchk hΓ hAD) (hchk hΓ (.const hC.type?_class rfl (by simp))) hA hW
      (hconst hΓ hC.type?_class)
    obtain rfl := hjoin hΓ (hchk hΓ hBD') (hchk hΓ (.const hC.type?_entity rfl (by simp))) hB hW'
      (hconst hΓ hC.type?_entity)
    exact EM.kg_ent hC _
  | @subClassSub Γ A B C D _ hA hB hC =>
    intro hΓ hAK hBK ρ hρ W W' hW hW'
    obtain ⟨D₁, ℓ, hAD, -, -⟩ := hAK
    obtain ⟨D', ℓ', hBD', -, -⟩ := hBK
    obtain rfl := hjoin hΓ (hchk hΓ hAD) (hchk hΓ (.const hC.type?_left rfl (by simp))) hA hW
      (hconst hΓ hC.type?_left)
    obtain rfl := hjoin hΓ (hchk hΓ hBD') (hchk hΓ (.const hC.type?_right rfl (by simp))) hB hW'
      (hconst hΓ hC.type?_right)
    exact EM.kg_anc hC _
  | chkSing _ hCD _ _ hC hs hl hT ha ihCD ihT iha =>
    replace hCD := hCD.toBidir
    replace hT := hT.toBidir
    replace ha := ha.toBidir
    intro hΓ ρ hρ
    obtain ⟨⟨WC, -, hWC, -, -⟩, -⟩ := ihCD hΓ ρ hρ
    obtain ⟨vT, WU, hvT, hWU, hTU⟩ := ihT hΓ ρ hρ
    obtain ⟨va, WT, hva, hWT, haT⟩ := iha hΓ ρ hρ
    simp only [SModel.interp] at hWU
    obtain rfl := Option.some.inj hWU
    obtain rfl : WT = vT := Option.some.inj (hWT.symm.trans hvT)
    obtain ⟨X, hX, hXe⟩ := SEnvModel.interp_mkSing hW h₀ hK hKB hI EM hΓ hs hl hT ha hvT hva hTU haT
    obtain rfl : WC = X := hjoin hΓ (hchk hΓ hCD)
      (Inf.chk_self (Inf.mkSing_sort hS hL hs hl hT ha) (KType.sort (ℓ := .succ _) hl)) hC hWC hX
    exact ⟨va, WC, hva, hWC, by rw [hXe]; rfl⟩
  | chkJoin _ hCD _ _ hC hj hl hT₁ hT₂ hT ha ihCD ihT₁ ihT₂ iha =>
    replace hCD := hCD.toBidir
    replace hT₁ := hT₁.toBidir
    replace hT₂ := hT₂.toBidir
    replace ha := ha.toBidir
    intro hΓ ρ hρ
    obtain ⟨⟨WC, -, hWC, -, -⟩, -⟩ := ihCD hΓ ρ hρ
    obtain ⟨v₁, WU₁, hv₁, hWU₁, hU₁⟩ := ihT₁ hΓ ρ hρ
    obtain ⟨v₂, WU₂, hv₂, hWU₂, hU₂⟩ := ihT₂ hΓ ρ hρ
    simp only [SModel.interp] at hWU₁ hWU₂
    obtain rfl := Option.some.inj hWU₁
    obtain rfl := Option.some.inj hWU₂
    obtain ⟨va, WT, hva, hWT, haT⟩ := iha hΓ ρ hρ
    obtain ⟨X, hX, hXe⟩ :=
      SEnvModel.interp_mkJoin hW h₀ hK hKB hI EM hΓ hj hl hT₁ hT₂ hv₁ hv₂ hU₁ hU₂
    obtain rfl : WC = X := hjoin hΓ (hchk hΓ hCD)
      (Inf.chk_self (Inf.mkJoin_sort hj hl hT₁ hT₂) (KType.sort (ℓ := .succ _) hl)) hC hWC hX
    refine ⟨va, WC, hva, hWC, ?_⟩
    rw [hXe]
    rcases hT with rfl | rfl
    · obtain rfl := Option.some.inj (hWT.symm.trans hv₁)
      exact Or.inl haT
    · obtain rfl := Option.some.inj (hWT.symm.trans hv₂)
      exact Or.inr haT
  | subJoinI _ hBj hj hl hT₁ hT₂ hT _ ihT₁ ihT₂ ih =>
    replace hT₁ := hT₁.toBidir
    replace hT₂ := hT₂.toBidir
    intro hΓ hAK hBK ρ hρ W W' hWA hWB
    obtain ⟨v₁, WU₁, hv₁, hWU₁, hU₁⟩ := ihT₁ hΓ ρ hρ
    obtain ⟨v₂, WU₂, hv₂, hWU₂, hU₂⟩ := ihT₂ hΓ ρ hρ
    simp only [SModel.interp] at hWU₁ hWU₂
    obtain rfl := Option.some.inj hWU₁
    obtain rfl := Option.some.inj hWU₂
    obtain ⟨X, hX, hXe⟩ :=
      SEnvModel.interp_mkJoin hW h₀ hK hKB hI EM hΓ hj hl hT₁ hT₂ hv₁ hv₂ hU₁ hU₂
    obtain ⟨D', ℓ', hBD', -, -⟩ := hBK
    obtain rfl : W' = X := hjoin hΓ (hchk hΓ hBD')
      (Inf.chk_self (Inf.mkJoin_sort hj hl hT₁ hT₂) (KType.sort (ℓ := .succ _) hl)) hBj hWB hX
    rw [hXe]
    have hT₁K := Chk.ktype_of_sort (ℓ := .succ _) hS hL hT₁ (RuleSet.DefEq.refl _) hl
    have hT₂K := Chk.ktype_of_sort (ℓ := .succ _) hS hL hT₂ (RuleSet.DefEq.refl _) hl
    rcases hT with rfl | rfl
    · exact fun x hx ↦ Or.inl (ih hΓ hAK hT₁K ρ hρ W v₁ hWA hv₁ hx)
    · exact fun x hx ↦ Or.inr (ih hΓ hAK hT₂K ρ hρ W v₂ hWA hv₂ hx)
  | subJoinL _ hAj hj hl hT₁ hT₂ _ _ _ _ ihT₁ ihT₂ ih₁ ih₂ =>
    replace hT₁ := hT₁.toBidir
    replace hT₂ := hT₂.toBidir
    intro hΓ hAK hBK ρ hρ W W' hWA hWB
    obtain ⟨v₁, WU₁, hv₁, hWU₁, hU₁⟩ := ihT₁ hΓ ρ hρ
    obtain ⟨v₂, WU₂, hv₂, hWU₂, hU₂⟩ := ihT₂ hΓ ρ hρ
    simp only [SModel.interp] at hWU₁ hWU₂
    obtain rfl := Option.some.inj hWU₁
    obtain rfl := Option.some.inj hWU₂
    obtain ⟨X, hX, hXe⟩ :=
      SEnvModel.interp_mkJoin hW h₀ hK hKB hI EM hΓ hj hl hT₁ hT₂ hv₁ hv₂ hU₁ hU₂
    obtain ⟨D, ℓ, hAD, -, -⟩ := hAK
    obtain rfl : W = X := hjoin hΓ (hchk hΓ hAD)
      (Inf.chk_self (Inf.mkJoin_sort hj hl hT₁ hT₂) (KType.sort (ℓ := .succ _) hl)) hAj hWA hX
    rw [hXe]
    have hT₁K := Chk.ktype_of_sort (ℓ := .succ _) hS hL hT₁ (RuleSet.DefEq.refl _) hl
    have hT₂K := Chk.ktype_of_sort (ℓ := .succ _) hS hL hT₂ (RuleSet.DefEq.refl _) hl
    rintro x (hx | hx)
    · exact ih₁ hΓ hT₁K hBK ρ hρ v₁ W' hv₁ hWB hx
    · exact ih₂ hΓ hT₂K hBK ρ hρ v₂ W' hv₂ hWB hx
  | subSing _ hAs hs hl hT hb _ _ _ ihT ihb ih =>
    replace hT := hT.toBidir
    replace hb := hb.toBidir
    intro hΓ hAK hBK ρ hρ W W' hWA hWB
    obtain ⟨vT, WU, hvT, hWU, hTU⟩ := ihT hΓ ρ hρ
    obtain ⟨vb, WT, hvb, hWT, hbT⟩ := ihb hΓ ρ hρ
    simp only [SModel.interp] at hWU
    obtain rfl := Option.some.inj hWU
    obtain rfl : WT = vT := Option.some.inj (hWT.symm.trans hvT)
    obtain ⟨X, hX, hXe⟩ := SEnvModel.interp_mkSing hW h₀ hK hKB hI EM hΓ hs hl hT hb hvT hvb hTU hbT
    obtain ⟨D, ℓ, hAD, -, -⟩ := hAK
    obtain rfl : W = X := hjoin hΓ (hchk hΓ hAD)
      (Inf.chk_self (Inf.mkSing_sort hS hL hs hl hT hb) (KType.sort (ℓ := .succ _) hl)) hAs hWA hX
    rw [hXe]
    have hTK := Chk.ktype_of_sort (ℓ := .succ _) hS hL hT (RuleSet.DefEq.refl _) hl
    rintro x rfl
    exact ih hΓ hTK hBK ρ hρ WT W' hvT hWB hbT
  | subPi hk hA hB hP₁ hP₂ hdom hcod ihP₁ ihP₂ ihcod =>
    replace hP₁ := hP₁.toBidir
    replace hP₂ := hP₂.toBidir
    replace hcod := hcod.toBidir
    rename_i Γ A B A₁ B₁ A₂ B₂ ℓ ℓ'
    intro hΓ hAK hBK ρ hρ W W' hW hW'
    obtain ⟨_, _, hAD, -, -⟩ := hAK
    obtain ⟨_, _, hBD', -, -⟩ := hBK
    obtain ⟨⟨V₁, -, hV₁, -, -⟩, -⟩ := ihP₁ hΓ ρ hρ
    obtain ⟨⟨V₂, -, hV₂, -, -⟩, hok₂⟩ := ihP₂ hΓ ρ hρ
    have hWV₁ : W = V₁ := hjoin hΓ (hchk hΓ hAD) (hchk hΓ hP₁) hA hW hV₁
    have hWV₂ : W' = V₂ := hjoin hΓ (hchk hΓ hBD') (hchk hΓ hP₂) hB hW' hV₂
    subst hWV₁ hWV₂
    have hP₁K : KType E' E'.rules U k1 Γ (pi A₁ B₁) :=
      ⟨_, _, hP₁, RuleSet.DefEq.refl _, Inf.pi_sort_wf hP₁⟩
    have hP₂K : KType E' E'.rules U k1 Γ (pi A₂ B₂) :=
      ⟨_, _, hP₂, RuleSet.DefEq.refl _, Inf.pi_sort_wf hP₂⟩
    have hflag := SubK.isProp_iff hE hK hS hL hJ (lv := lv) hΓ
      (.subPi hk (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) hP₁ hP₂ hdom hcod) hP₁K hP₂K
    obtain ⟨⟨_, _, hA₁D, -, -⟩, hB₁K⟩ := KType.pi_inv hP₁K
    obtain ⟨⟨_, _, hA₂D, hDA₂, hmA₂⟩, hB₂K⟩ := KType.pi_inv hP₂K
    simp only [SModel.interp] at hV₁ hV₂
    obtain ⟨a₁, ha₁, hrest₁⟩ := Option.bind_eq_some_iff.mp hV₁
    obtain ⟨F₁, hF₁, rfl⟩ := Option.map_eq_some_iff.mp hrest₁
    obtain ⟨a₂, ha₂, hrest₂⟩ := Option.bind_eq_some_iff.mp hV₂
    obtain ⟨F₂, hF₂, rfl⟩ := Option.map_eq_some_iff.mp hrest₂
    have ha₁₂ : a₁ = a₂ := hjoin hΓ (hchk hΓ hA₁D) (hchk hΓ hA₂D) hdom ha₁ ha₂
    subst ha₁₂
    obtain ⟨hpa, -⟩ := hok₂ a₁ ha₂
    have hΓ₂ : KWfCtx E' E'.rules U k1 (A₂ :: Γ) := .cons hΓ ⟨_, _, hA₂D, hDA₂, hmA₂⟩
    have hcodv : ∀ v ∈ M.El a₁, M.El (F₁ v) ⊆ M.El (F₂ v) := fun v hv ↦ by
      have h₁ : M.interp E' E'.rules U k1 EM.cv lv (A₂ :: Γ) B₁ (SemEnv.push ρ v) =
          some (F₁ v) := by
        rw [← SModel.interp_ctxJoin M EM.cv lv hS hL B₁ (.cons hdom (CtxJoin.refl Γ))]
        exact SModel.fam_some hF₁ v hv
      exact ihcod hΓ₂ (hB₁K.ctxConv₀ hS hL hdom) hB₂K (SemEnv.push ρ v)
        (EM.envOf_push lv hE hK hJ hΓ hρ hA₂D hDA₂ hmA₂ ha₂ hv hpa) _ _ h₁
        (SModel.fam_some hF₂ v hv)
    unfold SModel.piV
    by_cases hP : KIsProp E' E'.rules U k1 lv Γ (pi A₁ B₁)
    · rw [ite_eq_left hP, ite_eq_left (hflag.mp hP), M.El_piP, M.El_piP]
      rintro u ⟨rfl, hu⟩
      exact ⟨rfl, fun v hv ↦ hcodv v hv (hu v hv)⟩
    · rw [ite_eq_right hP, ite_eq_right (mt hflag.mpr hP), M.El_piD, M.El_piD]
      rintro u ⟨g, rfl, hg⟩
      exact ⟨g, rfl, fun v hv ↦ hcodv v hv (hg v hv)⟩

/-- Validity of the stratified model in a model with a universe at every level, for every
derivation (`BidirB.sValid` with the bound `⊤`). -/
theorem Bidir.sValid [M.Unbounded] (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hKB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    (EM : SEnvModel E' U k1 M) (lv : Nat → Nat) {j : KJudgment} (h : Bidir E' E'.rules U k1 j) :
    j.SValidMotive EM lv :=
  BidirB.sValid hW h₀ hK hKB hI EM lv (by rw [SModel.Unbounded.bound_eq]) h.toBidirB

namespace SEnvModel

/-- Theorems `thm:mltt-k0-consistency` and `thm:mltt-k1-consistency`: a term checked in K₀ or K₁
in a well-formed context has a defined value in the defined interpretation of its type, at every
environment of the context. -/
theorem sound [M.Unbounded] (hW : E.WF) (h₀ : E'.AnnotatedBy E) (hK : E'.KTyped E'.rules k1)
    (hKB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf) (EM : SEnvModel E' U k1 M)
    (lv : Nat → Nat) {Γ : Ctx} {a A : Term} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (h : Chk E' E'.rules U k1 Γ a A) {ρ : Nat → M.Val} (hρ : EM.EnvOf lv Γ ρ) :
    ∃ v W, M.interp E' E'.rules U k1 EM.cv lv Γ a ρ = some v ∧
      M.interp E' E'.rules U k1 EM.cv lv Γ A ρ = some W ∧ v ∈ M.El W :=
  Bidir.sValid hW h₀ hK hKB hI EM lv h hΓ ρ hρ

/-- Theorems `thm:mltt-k0-consistency` and `thm:mltt-k1-consistency`, in particular: no closed
term checks in K₀ or K₁ against a type whose interpretation has no element. -/
theorem consistency [M.Unbounded] (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1)
    (hKB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf) (EM : SEnvModel E' U k1 M)
    (lv : Nat → Nat) {a A : Term} (ρ : Nat → M.Val)
    (hA : ∀ W, M.interp E' E'.rules U k1 EM.cv lv [] A ρ = some W → M.El W = ∅) :
    ¬ Chk E' E'.rules U k1 [] a A := fun h ↦ by
  obtain ⟨v, W, -, hW', hvW⟩ := sound hW h₀ hK hKB hI EM lv .nil h (EM.envOf_nil lv ρ)
  rw [hA W hW'] at hvW
  exact hvW

/-- Theorems `thm:mltt-k0-consistency` and `thm:mltt-k1-consistency` with bounded universes: a
term checked in K₀ or K₁ in a well-formed context, by a derivation whose universes lie below the
bound of the model at `lv`, has a defined value in the defined interpretation of its type, at
every environment of the context. -/
theorem soundB (hW : E.WF) (h₀ : E'.AnnotatedBy E) (hK : E'.KTyped E'.rules k1)
    (hKB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf) (EM : SEnvModel E' U k1 M)
    (lv : Nat → Nat) {N : ℕ∞} (hN : N ≤ M.bound) {Γ : Ctx} {a A : Term}
    (hΓ : KWfCtx E' E'.rules U k1 Γ) (h : ChkB E' E'.rules U k1 lv N Γ a A) {ρ : Nat → M.Val}
    (hρ : EM.EnvOf lv Γ ρ) :
    ∃ v W, M.interp E' E'.rules U k1 EM.cv lv Γ a ρ = some v ∧
      M.interp E' E'.rules U k1 EM.cv lv Γ A ρ = some W ∧ v ∈ M.El W :=
  BidirB.sValid hW h₀ hK hKB hI EM lv hN h hΓ ρ hρ

/-- Theorems `thm:mltt-k0-consistency` and `thm:mltt-k1-consistency` with bounded universes: no
closed term checks in K₀ or K₁, by a derivation whose universes lie below the bound of the model
at `lv`, against a type whose interpretation has no element. -/
theorem consistencyB (hW : E.WF) (h₀ : E'.AnnotatedBy E) (hK : E'.KTyped E'.rules k1)
    (hKB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf) (EM : SEnvModel E' U k1 M)
    (lv : Nat → Nat) {N : ℕ∞} (hN : N ≤ M.bound) {a A : Term} (ρ : Nat → M.Val)
    (hA : ∀ W, M.interp E' E'.rules U k1 EM.cv lv [] A ρ = some W → M.El W = ∅) :
    ¬ ChkB E' E'.rules U k1 lv N [] a A := fun h ↦ by
  obtain ⟨v, W, -, hW', hvW⟩ := soundB hW h₀ hK hKB hI EM lv hN .nil h (EM.envOf_nil lv ρ)
  rw [hA W hW'] at hvW
  exact hvW

end SEnvModel

/-- Theorem `thm:mltt-declarative-consistency`: over an annotation of a well-formed environment
whose definitions and inductive declarations are typed in K₁ as the kernel checks them, no
closed term of the declarative system has a type whose interpretation, in a model of the
annotation, has no element. A closed judgment holds over the annotation and translates into K₁
with the type annotated (`prop:mltt-k1-complete`), and a type and its annotation have one
value. -/
theorem HasType.consistency [M.Unbounded] (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hKB : E'.KTypedBodies E'.rules true) (hI : E'.KIndWf) (EM : SEnvModel E' U true M)
    (lv : Nat → Nat) {a A : Term} (ρ : Nat → M.Val)
    (hA : ∀ W, M.interp E' E'.rules U true EM.cv lv [] A ρ = some W → M.El W = ∅) :
    ¬ HasType E E.rules U [] a A := fun h ↦ by
  obtain ⟨a', A', -, hAe, -, -, ha'⟩ := HasType.translate_closed h₀.wf.closedTypes
    h₀.wf.typedDecls h₀.ktyped (Env.rules_stable E') (Env.rules_levelCompat E')
    (h₀.transport hW h)
  refine SEnvModel.consistency hW h₀ h₀.ktyped hKB hI EM lv ρ (fun W hW' ↦ hA W ?_) ha'
  rw [SModel.interp_congr M EM.cv lv (Env.rules_stable E') (Env.rules_levelCompat E')
    (CtxJoin.refl []) (t := A) (t' := A') (by rw [hAe]; exact LEquiv.refl _) ρ]
  exact hW'

/-- Theorem `thm:mltt-declarative-consistency` for an environment whose declarations are typed
in K₁ as the kernel checks them, each over the declarations before it: the environment is an
annotation of itself (`Env.AnnotatedBy.refl`), so no closed declarative term has a type whose
interpretation, in a model of the environment, has no element. -/
theorem HasType.consistency_of_kernel [M.Unbounded] (hW : E.WF) (hK : E.KTyped E.rules true)
    (hKB : E.KTypedBodies E.rules true) (hI : E.KIndWf) (EM : SEnvModel E U true M)
    (lv : Nat → Nat) {a A : Term} (ρ : Nat → M.Val)
    (hA : ∀ W, M.interp E E.rules U true EM.cv lv [] A ρ = some W → M.El W = ∅) :
    ¬ HasType E E.rules U [] a A :=
  HasType.consistency hW (Env.AnnotatedBy.refl hW hK) hKB hI EM lv ρ hA

end Eigenius
