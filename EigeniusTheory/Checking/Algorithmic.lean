module

public import EigeniusTheory.Checking.Conversion
public import EigeniusTheory.Checking.TypedReducts
public import EigeniusTheory.Checking.GraphTypes
public import EigeniusTheory.Checking.Principal

/-!
# Deciding inference, checking, and subsumption

Chapter 6, Sections 6.6 and 6.7 (`def:checking-alg`, `thm:checking-sound`, `fig:checking-alg-kg`,
`prop:checking-kg`).

The algorithmic systems 𝒜₀ and 𝒜₁ (`Alg`, with `k1` selecting the fragment) read every premise
`C ≡ Π x:A. B` of K₀ and K₁ through the weak-head normal form that a weak-head normalization
strategy computes for `C`, and they keep the types of their judgments without annotations: a
type taken from the term is erased, and a term substituted into a type is erased. Their contexts
are the erasures of the contexts of K₀ and K₁. The conversion premises are definitional
equalities of the rule set over which the strategy reduces, which the conversion test decides
(`ConvRun.correct`).

Soundness (`Alg.sound`, `thm:checking-sound`): over an environment `E'` annotating a well-formed
environment `E`, and with the strategy reducing over `E`, an inferred type of 𝒜ᵢ is
definitionally equal to a type that Kᵢ infers, a term that 𝒜ᵢ checks against a type checks in Kᵢ
against every type of Kᵢ definitionally equal to it, and an algorithmic subsumption between types
gives `⊑_K` between every two types of Kᵢ definitionally equal to them. Each rule of Kᵢ names a
reduct that is a type; it is the typed reduct of `lem:checking-typed-reducts` with the outermost
former of the weak-head normal form (`KType.former_of_defEq`).

𝒜₁ has the rules of Chapter 5 that K₁ has (`fig:checking-alg-kg`): `A-Chk-Sing`, `A-Chk-Join`,
`A-Class-Ent`, `A-Class-Sub`, `A-Join-I`, `A-Join-L`, and `A-Sing-Sub`. Their soundness reads a
join or a singleton through a typed reduct whose components are typed as Chapter 5 types them
(`KType.join_of_defEq`, `KType.sing_of_defEq`).

𝒜₁ also has a rule for each rule of K₁ for records, refinements, and the class universe:
`A-Rec-F` for the empty record type and for the extension by a field, `A-Rec-E`, `A-Rec-I` for
the empty record, for a field with the label of the first field of the type, and for an extra
field, the rule for a declared class against `Class`, `Class ⊑ Sort ℓ`, `A-Class-Var`,
`A-Rec-Sub`, and `A-Ref-Sub`. A universe premise is read as a universe or, in 𝒜₁, as `Class` at
level `1` (`AlgSort`); the target of `A-Sing-Sub` is a graph type, a spine of a constant of a
class system or a record type (`AlgGraph`); the target of `A-Join-L` is graph data, read through
weak-head normal forms, layer by layer: `Entity` or a class, a join, a refinement, a singleton
over graph data, or a record type whose field types are graph data (`AlgJoinTarget`, the join
targets of `Join-L`, sound by `AlgJoinTarget.sound`); and `A-Rec-I` reads the universe of the
type of an extra field through the weak-head normal forms of the type and of its components
(`AlgUniv`). `A-Rec-Sub` compares the record types that the two sides normalize to: the fields
of the right record type, renamed along the embedding of labels, over the telescope of the left
record type. `A-Ref-Sub` reads each side as an iterated refinement, normalizing layer by layer
(`AlgRefs`), and compares the refined record types of two refinements by classes of one class
system. `A-Class-Var` reads the principal type of the weak-head neutral that its left side
normalizes to (`AlgNe`), which reads the context, so soundness for subsumption is over contexts
that read the algorithmic context entry by entry (`Alg.CtxRel`).

The readings `AlgNe` and `AlgUniv` do not infer. `AlgNe` synthesizes the type of a weak-head neutral
from its head, without checking arguments: a variable has its type in the context, a constant its
declared type, a declared class the class universe `Class` in 𝒜₁, and an elimination the type read
off the weak-head normal form of the type of the eliminated neutral, for a projection under its
singleton layers (`AlgRecOf`). `AlgUniv` reads the universe of a type former from the universes of
its components, and the universe of a neutral from its principal type. The readings are
deterministic (`AlgNe.det`, `AlgUniv.det`) and invariant under conversion, on terms and without
typing: definitionally equal weak-head normal forms that `AlgNe` reads, in contexts with
definitionally equal entries, have definitionally equal types, and definitionally equal types are
read at equivalent universes (`AlgNe.conv`, `AlgUniv.conv`).

The readings are sound for K₁ without a normalization hypothesis, by induction on the reading,
which carries the weak-head normal forms it is read through. A type of K₁ definitionally equal to
a weak-head neutral that `AlgNe` reads is definitionally equal to a term that infers a type
definitionally equal to the type read (`AlgNe.sound`): its typed reduct at a common reduct has a
principal type (`Inf.principal_ne_sort`, in `Checking/Principal.lean`), which is compared with
the reading along the spine (`AlgNe.pinf_conv`). A type definitionally equal to a type that
`AlgUniv` reads at a universe is definitionally equal to a type formed at a universe below it
(`AlgUniv.sound`). The soundness of `A-Class-Var` and of `A-Rec-I` for an extra field uses these
two facts, with the normal forms of the strategy being weak-head normal forms (`Whnf`, as those
of the strategy of `def:checking-wh` are), so that the neutral read has no weak-head step. That
the readings exist on the types of K₁ is used for completeness and termination only
(`Alg.KPrincipal`, in `Checking/AlgCompleteness.lean`).

The soundness of `A-Rec-Sub` and `A-Ref-Sub` uses two properties of K₁: the type of a field of
the right record type, renamed along the embedding, has the erasure of a type over the telescope
of the left record type when the earlier fields are compared (narrowing along the embedding,
`KType.recTel_narrow`), and a type definitionally equal to a refinement of a record type is
definitionally equal to a typed one (the typed reduct of a refinement, `KType.ref_of_defEq`,
`Chk.recTy_of_defEq`, and `AlgRefs.sound_ktype`).
-/

@[expose] public section

namespace Eigenius

open Term

namespace Term

theorem formIdx_erase : ∀ {t : Term}, (∀ a A, t ≠ ann a A) → t.erase.formIdx = t.formIdx
  | .ann a A, h => absurd rfl (h a A)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .pi _ _, _ | .lam _ _, _ | .app _ _, _
  | .sigma _ _, _ | .pair _ _, _ | .fst _, _ | .snd _, _ | .ident _ _ _, _ | .refl _, _
  | .jelim _ _ _ _ _, _ | .recEmpty _, _ | .recCons _ _ _, _ | .rvalEmpty, _
  | .rvalCons _ _ _, _ | .proj _ _, _ => rfl

theorem not_ann_of_formIdx {t : Term} (h : t.formIdx ≠ 13) : ∀ a A, t ≠ ann a A := by
  rintro a A rfl
  exact h rfl

theorem eq_sort_of_formIdx {t : Term} (h : t.formIdx = 1) : ∃ ℓ, t = sort ℓ := by
  cases t <;> simp_all [formIdx]

theorem eq_pi_of_formIdx {t : Term} (h : t.formIdx = 3) : ∃ A B, t = pi A B := by
  cases t <;> simp_all [formIdx]

theorem eq_sigma_of_formIdx {t : Term} (h : t.formIdx = 6) : ∃ A B, t = sigma A B := by
  cases t <;> simp_all [formIdx]

theorem eq_ident_of_formIdx {t : Term} (h : t.formIdx = 10) : ∃ A a b, t = ident A a b := by
  cases t <;> simp_all [formIdx]

end Term

/-- A variable of the erasure of a context has the erasure of its type in the context. -/
theorem Ctx.Lookup.of_map_erase : ∀ {Γ : Ctx} {i : Nat} {T : Term},
    Ctx.Lookup (Γ.map erase) i T → ∃ A, Γ.Lookup i A ∧ T = A.erase
  | A :: Γ, 0, _, .zero => ⟨A.lift, .zero, (erase_liftN 1 A 0).symm⟩
  | _ :: Γ, _ + 1, _, .succ h => by
    obtain ⟨A, hA, rfl⟩ := Ctx.Lookup.of_map_erase (Γ := Γ) h
    exact ⟨A.lift, .succ hA, (erase_liftN 1 A 0).symm⟩

variable {U : Nat} {k1 : Bool}

/-- A type of K₀ or K₁ definitionally equal to a term whose reducts keep its outermost former,
which is not an annotation, is definitionally equal to a type with that outermost former
(`lem:checking-typed-reducts`, read with confluence). -/
theorem KType.former_of_defEq {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X w : Term}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X w)
    (hw : ∀ v, E.rules.RedStar w v → v.formIdx = w.formIdx) (hna : w.formIdx ≠ 13) :
    ∃ X', KType E' E'.rules U k1 Γ X' ∧ E.rules.DefEq X' w ∧ X'.formIdx = w.formIdx := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨u, v, hu, hv, huv⟩ := (RuleSet.DefEq.erase X).symm.trans hS hL h
  have hfv := hw v hv
  have hfu : u.formIdx = w.formIdx := (huv.comps).1.trans hfv
  obtain ⟨X', hX', hXX', hXe, hXna⟩ := KType.typedReduct hW h₀ hK hB hI hΓ hX hu
  refine ⟨X', hX', ((Env.AnnotatedBy.defEq hW h₀).mpr hXX').trans hS hL h, ?_⟩
  rw [← formIdx_erase hXna, hXe, formIdx_erase (not_ann_of_formIdx (hfu ▸ hna)), hfu]

theorem RuleSet.formIdx_redStar_pi {S : RuleSet} {A B v : Term} (h : S.RedStar (pi A B) v) :
    v.formIdx = (pi A B).formIdx := by
  obtain ⟨_, _, rfl, -, -⟩ := RuleSet.RedStar.pi_inv h; rfl

theorem RuleSet.formIdx_redStar_sigma {S : RuleSet} {A B v : Term} (h : S.RedStar (sigma A B) v) :
    v.formIdx = (sigma A B).formIdx := by
  obtain ⟨_, _, rfl, -, -⟩ := RuleSet.RedStar.sigma_inv h; rfl

theorem RuleSet.formIdx_redStar_ident {S : RuleSet} {A a b v : Term}
    (h : S.RedStar (ident A a b) v) : v.formIdx = (ident A a b).formIdx := by
  obtain ⟨_, _, _, rfl, -, -, -⟩ := RuleSet.RedStar.ident_inv h; rfl

/-- A type definitionally equal to a `Π`-type is definitionally equal to a typed `Π`-type with
definitionally equal components. -/
theorem KType.pi_of_defEq {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X A B : Term}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X (Term.pi A B)) :
    ∃ A' B', KType E' E'.rules U k1 Γ (Term.pi A' B') ∧ E.rules.DefEq X (Term.pi A' B') ∧
      E.rules.DefEq A' A ∧ E.rules.DefEq B' B := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', hX', hXw, hf⟩ := KType.former_of_defEq hW h₀ hK hB hI hΓ hX h
    (fun _ ↦ RuleSet.formIdx_redStar_pi) (by simp [formIdx])
  obtain ⟨A', B', rfl⟩ := eq_pi_of_formIdx hf
  obtain ⟨hA, hB'⟩ := RuleSet.DefEq.pi_inj hXw
  exact ⟨A', B', hX', h.trans hS hL hXw.symm, hA, hB'⟩

theorem KType.sigma_of_defEq {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X A B : Term}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X (Term.sigma A B)) :
    ∃ A' B', KType E' E'.rules U k1 Γ (Term.sigma A' B') ∧ E.rules.DefEq X (Term.sigma A' B') ∧
      E.rules.DefEq A' A ∧ E.rules.DefEq B' B := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', hX', hXw, hf⟩ := KType.former_of_defEq hW h₀ hK hB hI hΓ hX h
    (fun _ ↦ RuleSet.formIdx_redStar_sigma) (by simp [formIdx])
  obtain ⟨A', B', rfl⟩ := eq_sigma_of_formIdx hf
  obtain ⟨hA, hB'⟩ := RuleSet.DefEq.sigma_inj hXw
  exact ⟨A', B', hX', h.trans hS hL hXw.symm, hA, hB'⟩

theorem KType.ident_of_defEq {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X A a b : Term}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X (Term.ident A a b)) :
    ∃ A' a' b', KType E' E'.rules U k1 Γ (Term.ident A' a' b') ∧
      E.rules.DefEq X (Term.ident A' a' b') ∧
      E.rules.DefEq A' A ∧ E.rules.DefEq a' a ∧ E.rules.DefEq b' b := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', hX', hXw, hf⟩ := KType.former_of_defEq hW h₀ hK hB hI hΓ hX h
    (fun _ ↦ RuleSet.formIdx_redStar_ident) (by simp [formIdx])
  obtain ⟨A', a', b', rfl⟩ := eq_ident_of_formIdx hf
  obtain ⟨hA, ha, hb⟩ := RuleSet.DefEq.ident_inj hXw
  exact ⟨A', a', b', hX', h.trans hS hL hXw.symm, hA, ha, hb⟩

theorem RuleSet.formIdx_redStar_sort {S : RuleSet} {ℓ : Level} {v : Term}
    (h : S.RedStar (sort ℓ) v) : v.formIdx = (sort ℓ).formIdx := by
  rw [RuleSet.RedStar.sort_inv h]

/-- A type definitionally equal to a universe is definitionally equal to a universe at a
well-formed equivalent level. -/
theorem KType.sort_of_defEq {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
    (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
    {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term} {ℓ : Level}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X (Term.sort ℓ)) :
    ∃ m : Level, m.WF U ∧ m ≈ ℓ ∧ E.rules.DefEq X (Term.sort m) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', hX', hXw, hf⟩ := KType.former_of_defEq hW h₀ hK hB hI hΓ hX h
    (fun _ ↦ RuleSet.formIdx_redStar_sort) (by simp [formIdx])
  obtain ⟨m, rfl⟩ := eq_sort_of_formIdx hf
  obtain ⟨D, -, hD, -⟩ := hX'
  have hm : m ≈ ℓ := RuleSet.DefEq.sort_inj hXw
  exact ⟨m, (Inf.sort_inv hD).1, hm, h.trans hS hL (RuleSet.DefEq.sort (Setoid.symm hm))⟩

/-! ### The algorithmic systems -/

/-- The reading of a universe premise in 𝒜ᵢ: the type normalizes to the universe at the level,
or, in 𝒜₁, to the class universe `Class`, which is read at level `1` (`def:kg-class-type`). -/
def AlgSort (E' : Env) {S : RuleSet} (W : S.WHStrategy) (k1 : Bool) (C : Term) (ℓ : Level) :
    Prop :=
  W.nf C (sort ℓ) ∨
    (k1 = true ∧ ℓ = .succ .zero ∧ ∃ cls, E'.KGCls E'.rules cls ∧ W.nf C (const cls []))

/-- The reading of a graph type in 𝒜₁ (`def:kg-graph-type`): the type normalizes to a constant
of a class system applied to arguments, or to a record type. -/
def AlgGraph (E' : Env) {S : RuleSet} (W : S.WHStrategy) (B : Term) : Prop :=
  (∃ c ls as, W.nf B (mkApp (const c ls) as) ∧ E'.KGConst E'.rules c) ∨
    ∃ R w, W.nf B R ∧ R.IsRecTy w

/-- The reading of the target of `A-Join-L` in 𝒜₁ (`Env.IsJoinTarget`, graph data up to
joinability), through weak-head normal forms: the type normalizes to `Entity` or a class, to a
join, to a refinement, to a singleton over a type that is read in the same way, or to a record
type whose field types are read in the same way, field by field. -/
inductive AlgJoinTarget (E' : Env) {S : RuleSet} (W : S.WHStrategy) : Term → Prop
  /-- The type normalizes to `Entity` or a class: a constant of a class system declared at
  `Set`. -/
  | set {B : Term} {c : Name} : W.nf B (const c []) → E'.KGData E'.rules c →
      E'.type? c = some (0, sort (.succ .zero)) → AlgJoinTarget E' W B
  /-- The type normalizes to a join. -/
  | join {B T₁ T₂ : Term} {j : Name} {l : Level} : W.nf B (mkJoin j l T₁ T₂) →
      E'.KGJoin E'.rules j → AlgJoinTarget E' W B
  /-- The type normalizes to a refinement. -/
  | ref {B A C : Term} {r : Name} {l : Level} : W.nf B (mkRef r l A C) →
      E'.KGRef E'.rules r → AlgJoinTarget E' W B
  /-- The type normalizes to a singleton over a type that is read in the same way. -/
  | sing {B T b : Term} {s : Name} {l : Level} : W.nf B (mkSing s l T b) →
      E'.KGSing E'.rules s → AlgJoinTarget E' W T → AlgJoinTarget E' W B
  /-- The type normalizes to the empty record type. -/
  | nil {B : Term} {w : Level} : W.nf B (recEmpty w) → AlgJoinTarget E' W B
  /-- The type normalizes to the extension of a record type by a field: the type of the field
  and the record type are read in the same way. -/
  | cons {B A R : Term} {l : Name} {w : Level} : W.nf B (recCons l A R) → R.IsRecTy w →
      l ∉ R.recLabels → AlgJoinTarget E' W A → AlgJoinTarget E' W R → AlgJoinTarget E' W B

/-- The reading of the target of `A-Join-L` is sound: a type that 𝒜₁ reads as graph data is
definitionally equal to graph data, a join target of `Join-L`. The reduct that is graph data is
rebuilt from the weak-head normal forms, layer by layer. -/
theorem AlgJoinTarget.sound {E' : Env} {S : RuleSet} {W : S.WHStrategy}
    (hS' : E'.rules.Stable) (hL' : E'.rules.LevelCompat)
    (toK : ∀ {a b : Term}, S.DefEq a b → E'.rules.DefEq a b) {B : Term}
    (h : AlgJoinTarget E' W B) : E'.IsJoinTarget E'.rules B := by
  have red : ∀ {t w : Term}, W.nf t w → E'.rules.DefEq t w :=
    fun h ↦ toK (RuleSet.DefEq.of_redStar (W.red h))
  induction h with
  | set hn hc ht => exact .ofSet (red hn) hc ht
  | join hn hj => exact .ofJoin (red hn) hj
  | ref hn hr => exact .ofRef (red hn) hr
  | sing hn hs _ ih =>
    obtain ⟨hTD, hD⟩ := ih
    exact .mk ((red hn).trans hS' hL' (RuleSet.DefEq.app
      (RuleSet.DefEq.app (RuleSet.DefEq.refl _) hTD) (RuleSet.DefEq.refl _))) (.sing hs hD)
  | nil hn => exact .mk (red hn) (.recEmpty _)
  | cons hn hR hl _ _ ihA ihR =>
    obtain ⟨hAD, hDA⟩ := ihA
    obtain ⟨hRD, hDR⟩ := ihR
    obtain ⟨w', hDRt⟩ := hDR.isRecTy_of_defEq hR hRD.symm
    have hlab := (RuleSet.DefEq.isRecTy_inj hR hDRt hRD).2
    exact .mk ((red hn).trans hS' hL' (RuleSet.DefEq.recCons _ hAD hRD))
      (.recCons hDA hDR hDRt (hlab ▸ hl))

/-- The reading of an iterated refinement in 𝒜₁, layer by layer: `AlgRefs E' W r l A R cs` when
`A` normalizes to a refinement, at a level equivalent to `l`, of a type that is read in the same
way, by a term that normalizes to a class of the class system of `r`, down to a type that
normalizes to the record type `R`; `cs` lists the classes from the outermost layer inwards. -/
inductive AlgRefs (E' : Env) {S : RuleSet} (W : S.WHStrategy) (r : Name) (l : Level) :
    Term → Term → List Name → Prop
  /-- The type normalizes to a record type. -/
  | base {A R : Term} {w : Level} : W.nf A R → R.IsRecTy w → AlgRefs E' W r l A R []
  /-- The type normalizes to a refinement of a type that is read as an iterated refinement. -/
  | step {A A₁ c R : Term} {l' : Level} {C : Name} {cs : List Name} :
      W.nf A (mkRef r l' A₁ c) → l' ≈ l → W.nf c (const C []) → E'.KGClassIn E'.rules C r →
      AlgRefs E' W r l A₁ R cs → AlgRefs E' W r l A R (C :: cs)

/-- The classes of an iterated refinement that 𝒜₁ reads are classes of the class system. -/
theorem AlgRefs.classIn {E' : Env} {S : RuleSet} {W : S.WHStrategy} {r : Name} {l : Level}
    {A R : Term} {cs : List Name} (h : AlgRefs E' W r l A R cs) :
    ∀ C ∈ cs, E'.KGClassIn E'.rules C r := by
  induction h with
  | base => intro C hC; cases hC
  | step _ _ _ hin _ ih =>
    intro C hC
    rcases List.mem_cons.1 hC with rfl | hC
    · exact hin
    · exact ih C hC

/-- The type under the refinements that 𝒜₁ reads is a record type. -/
theorem AlgRefs.isRecTy {E' : Env} {S : RuleSet} {W : S.WHStrategy} {r : Name} {l : Level}
    {A R : Term} {cs : List Name} (h : AlgRefs E' W r l A R cs) : ∃ w, R.IsRecTy w := by
  induction h with
  | base _ hR => exact ⟨_, hR⟩
  | step _ _ _ _ _ ih => exact ih

/-- The reading of an iterated refinement depends on the level up to equivalence. -/
theorem AlgRefs.level_congr {E' : Env} {S : RuleSet} {W : S.WHStrategy} {r : Name}
    {l l₁ : Level} (hl : l ≈ l₁) {A R : Term} {cs : List Name} (h : AlgRefs E' W r l A R cs) :
    AlgRefs E' W r l₁ A R cs := by
  induction h with
  | base hn hR => exact .base hn hR
  | step hn hl' hc hin _ ih => exact .step hn (Setoid.trans hl' hl) hc hin ih

/-- The reading of an iterated refinement determines the record type and the classes. -/
theorem AlgRefs.det {E' : Env} {S : RuleSet} {W : S.WHStrategy} {r : Name} {l l₁ : Level}
    {A R R₁ : Term} {cs cs₁ : List Name} (h : AlgRefs E' W r l A R cs) :
    AlgRefs E' W r l₁ A R₁ cs₁ → R = R₁ ∧ cs = cs₁ := by
  induction h generalizing R₁ cs₁ with
  | base hn hR =>
    intro h₁
    cases h₁ with
    | base hn₁ _ => exact ⟨W.det hn hn₁, rfl⟩
    | step hn₁ _ _ _ _ => cases W.det hn hn₁; cases hR
  | step hn _ hc _ _ ih =>
    intro h₁
    cases h₁ with
    | base hn₁ hR₁ => cases W.det hn hn₁; cases hR₁
    | step hn₁ _ hc₁ _ h₂ =>
      cases W.det hn hn₁
      cases W.det hc hc₁
      obtain ⟨rfl, rfl⟩ := ih h₂
      exact ⟨rfl, rfl⟩

/-- The reading of a universe premise determines the level. -/
theorem AlgSort.det {E' : Env} {S : RuleSet} {W : S.WHStrategy} {C : Term} {ℓ ℓ' : Level}
    (h : AlgSort E' W k1 C ℓ) (h' : AlgSort E' W k1 C ℓ') : ℓ = ℓ' := by
  rcases h with h | ⟨-, rfl, _, -, h⟩ <;> rcases h' with h' | ⟨-, rfl, _, -, h'⟩
  · cases W.det h h'; rfl
  · cases W.det h h'
  · cases W.det h h'
  · rfl

/-- The outermost former of a weak-head neutral: a variable, a constant, an application, a
projection from a pair or from a record, or the eliminator of the identity type. -/
def Term.IsNeForm (t : Term) : Prop :=
  t.formIdx ∈ ([0, 2, 5, 8, 9, 12, 18] : List Nat)

/-- A term with the outermost former of a term of the form of a weak-head neutral has that
form. -/
theorem Term.IsNeForm.of_formIdx {t u : Term} (h : t.IsNeForm) (hf : t.formIdx = u.formIdx) :
    u.IsNeForm := by
  unfold Term.IsNeForm at h ⊢
  rwa [← hf]

/-- A term of the form of a weak-head neutral is neutral. -/
theorem Term.IsNeForm.isNe {n : Term} (h : n.IsNeForm) : n.IsNe = true := by
  cases n <;> simp [Term.IsNeForm, Term.formIdx, Term.IsNe] at h ⊢

/-- A record type is the empty record type or the extension of a record type by a field. -/
theorem Term.IsRecTy.formIdx {R : Term} {w : Level} (h : R.IsRecTy w) :
    R.formIdx = 14 ∨ R.formIdx = 15 := by
  cases h <;> simp [Term.formIdx]

/-- A record type is not of the form of a weak-head neutral. -/
theorem Term.IsRecTy.not_isNeForm {R : Term} {w : Level} (h : R.IsRecTy w) : ¬ R.IsNeForm := by
  intro hn
  have := h.formIdx
  simp only [Term.IsNeForm, List.mem_cons, List.not_mem_nil, or_false] at hn
  omega

/-- A declared class has one class universe. -/
theorem Env.KGClassCls.unique {E : Env} {S S' : RuleSet} {C cls cls' : Name}
    (h : E.KGClassCls S C cls) (h' : E.KGClassCls S' C cls') : cls = cls' := by
  obtain ⟨k, h₁, -, -, -, rfl, -⟩ := h
  obtain ⟨k', h₁', -, -, -, rfl, -⟩ := h'
  rw [h₁] at h₁'
  cases h₁'
  rfl

/-- The reading of the record type under singletons in 𝒜₁, layer by layer: `AlgRecOf E' W C R`
when `C` normalizes to the record type `R`, or to a singleton over a type that is read in the
same way. A weak-head neutral whose principal type is a singleton of a record type is projected
at the record type. -/
inductive AlgRecOf (E' : Env) {S : RuleSet} (W : S.WHStrategy) : Term → Term → Prop
  /-- The type normalizes to a record type. -/
  | base {C R : Term} {w : Level} : W.nf C R → R.IsRecTy w → AlgRecOf E' W C R
  /-- The type normalizes to a singleton over a type that is read in the same way. -/
  | step {C T b R : Term} {s : Name} {l : Level} :
      W.nf C (mkSing s l T b) → E'.KGSing E'.rules s → AlgRecOf E' W T R → AlgRecOf E' W C R

/-- The type under the singletons that 𝒜₁ reads is a record type. -/
theorem AlgRecOf.isRecTy {E' : Env} {S : RuleSet} {W : S.WHStrategy} {C R : Term}
    (h : AlgRecOf E' W C R) : ∃ w, R.IsRecTy w := by
  induction h with
  | base _ hR => exact ⟨_, hR⟩
  | step _ _ _ ih => exact ih

/-- The reading of the record type under singletons determines the record type. -/
theorem AlgRecOf.det {E' : Env} {S : RuleSet} {W : S.WHStrategy} {C R : Term}
    (h : AlgRecOf E' W C R) : ∀ {R' : Term}, AlgRecOf E' W C R' → R = R' := by
  induction h with
  | base hn hR =>
    intro R' h'
    cases h' with
    | base hn' _ => exact W.det hn hn'
    | step hn' _ _ => cases W.det hn hn'; cases hR
  | step hn _ _ ih =>
    intro R' h'
    cases h' with
    | base hn' hR' => cases W.det hn hn'; cases hR'
    | step hn' _ h₁ => cases W.det hn hn'; exact ih h₁

/-- The principal type of a weak-head neutral in 𝒜ᵢ, synthesized from the context and the
declared types without checking the arguments: `AlgNe E' W k1 Γ n C`. A variable has its type in
the context and a constant its declared type, except that a declared class of 𝒜₁ has the class
universe `Class`, which lies below its declared universe; an application, a projection from a
pair, and a projection from a record read the principal type of the neutral they eliminate
through its weak-head normal form, the last one under singletons (`AlgRecOf`); the eliminator of
the identity type has its motive applied to the right side and the proof. -/
inductive AlgNe (E' : Env) {S : RuleSet} (W : S.WHStrategy) (k1 : Bool) (Γ : Ctx) :
    Term → Term → Prop
  /-- A variable has its type in the context. -/
  | bvar {i : Nat} {A : Term} : Γ.Lookup i A → AlgNe E' W k1 Γ (bvar i) A
  /-- A constant other than a declared class of 𝒜₁ has its declared type. -/
  | const {c : Name} {ls : List Level} {m : Nat} {A : Term} :
      E'.type? c = some (m, A) →
      ¬ (k1 = true ∧ ls = [] ∧ ∃ cls, E'.KGClassCls E'.rules c cls) →
      AlgNe E' W k1 Γ (const c ls) (A.instL ls).erase
  /-- A declared class of 𝒜₁ has the class universe `Class` (`def:kg-class-type`). -/
  | cls {C cls : Name} :
      k1 = true → E'.KGClassCls E'.rules C cls → AlgNe E' W k1 Γ (const C []) (const cls [])
  /-- An application of a neutral whose principal type normalizes to a `Π`-type. -/
  | app {n a C A B : Term} :
      AlgNe E' W k1 Γ n C → W.nf C (pi A B) → AlgNe E' W k1 Γ (app n a) (B.inst a)
  /-- The first projection of a neutral whose principal type normalizes to a `Σ`-type. -/
  | fst {n C A B : Term} : AlgNe E' W k1 Γ n C → W.nf C (sigma A B) → AlgNe E' W k1 Γ (fst n) A
  /-- The second projection of a neutral whose principal type normalizes to a `Σ`-type. -/
  | snd {n C A B : Term} :
      AlgNe E' W k1 Γ n C → W.nf C (sigma A B) → AlgNe E' W k1 Γ (snd n) (B.inst (fst n))
  /-- The projection of a neutral whose principal type is read as a record type. -/
  | proj {n C R A : Term} {l : Name} :
      AlgNe E' W k1 Γ n C → AlgRecOf E' W C R → recFieldType? n l R = some A →
      AlgNe E' W k1 Γ (proj n l) A
  /-- The eliminator of the identity type has its motive at the right side and the proof. -/
  | jelim {a C d b p : Term} : AlgNe E' W k1 Γ (jelim a C d b p) (app (app C b) p)

/-- A term with a principal type in 𝒜ᵢ has the form of a weak-head neutral. -/
theorem AlgNe.isNeForm {E' : Env} {S : RuleSet} {W : S.WHStrategy} {Γ : Ctx} {n C : Term}
    (h : AlgNe E' W k1 Γ n C) : n.IsNeForm := by
  cases h <;> simp [Term.IsNeForm, Term.formIdx]

/-- A reduct of a function type of two arguments into a universe is such a type. -/
theorem RuleSet.RedStar.pi₂_sort_inv {S : RuleSet} {P Q t : Term} {v : Level}
    (h : S.RedStar (Term.pi P (Term.pi Q (Term.sort v))) t) :
    ∃ P' Q', t = Term.pi P' (Term.pi Q' (Term.sort v)) := by
  obtain ⟨P', R', rfl, -, hR⟩ := RuleSet.RedStar.pi_inv h
  obtain ⟨Q', S', rfl, -, hS⟩ := RuleSet.RedStar.pi_inv hR
  cases RuleSet.RedStar.sort_inv hS
  exact ⟨P', Q', rfl⟩

/-- The type that `AlgNe` reads for a constant applied to two arguments, when the declared type
of the constant is a function type of two arguments into a universe, is the universe. -/
theorem AlgNe.app₂_const {E' : Env} {S : RuleSet} {W : S.WHStrategy} {Γ : Ctx} {c : Name}
    {l : Level} {a b C P Q A : Term} {m : Nat} {v : Level}
    (h : AlgNe E' W k1 Γ (Term.app (Term.app (Term.const c [l]) a) b) C)
    (hc : E'.type? c = some (m, A))
    (hA : (A.instL [l]).erase = Term.pi P (Term.pi Q (Term.sort v))) :
    C = Term.sort v := by
  cases h with
  | app h₁ hC₁ =>
    cases h₁ with
    | app h₀ hC₀ =>
      cases h₀ with
      | const hc' _ =>
        rw [hc] at hc'
        cases hc'
        rw [hA] at hC₀
        obtain ⟨P', Q', he⟩ := RuleSet.RedStar.pi₂_sort_inv (W.red hC₀)
        cases he
        obtain ⟨P'', R', he, -, hR⟩ := RuleSet.RedStar.pi_inv (W.red hC₁)
        cases he
        cases RuleSet.RedStar.sort_inv hR
        rfl

/-- The principal type of a weak-head neutral in 𝒜ᵢ is determined by the context and the
neutral. -/
theorem AlgNe.det {E' : Env} {S : RuleSet} {W : S.WHStrategy} {Γ : Ctx} {n C : Term}
    (h : AlgNe E' W k1 Γ n C) : ∀ {C' : Term}, AlgNe E' W k1 Γ n C' → C = C' := by
  induction h with
  | bvar hl => intro C' h'; cases h' with | bvar hl' => exact Ctx.Lookup.unique hl hl'
  | const hc hno =>
    intro C' h'
    cases h' with
    | const hc' _ => rw [hc] at hc'; cases hc'; rfl
    | cls hk hcls => exact absurd ⟨hk, rfl, _, hcls⟩ hno
  | cls hk hcls =>
    intro C' h'
    cases h' with
    | const _ hno => exact absurd ⟨hk, rfl, _, hcls⟩ hno
    | cls _ hcls' => rw [hcls.unique hcls']
  | app _ hC ih =>
    intro C' h'
    cases h' with | app h₁ hC' => cases ih h₁; cases W.det hC hC'; rfl
  | fst _ hC ih =>
    intro C' h'
    cases h' with | fst h₁ hC' => cases ih h₁; cases W.det hC hC'; rfl
  | snd _ hC ih =>
    intro C' h'
    cases h' with | snd h₁ hC' => cases ih h₁; cases W.det hC hC'; rfl
  | proj _ hR hf ih =>
    intro C' h'
    cases h' with
    | proj h₁ hR' hf' =>
      cases ih h₁
      cases hR.det hR'
      rw [hf] at hf'
      cases hf'
      rfl
  | jelim => intro C' h'; cases h'; rfl

/-- The universe that `A-Rec-I` reads off the type of an extra field, structurally through
weak-head normal forms and without inferring a type: a universe lies in the next universe, a
`Π`-type and a `Σ`-type in the universe of `Π-F` and `Σ-F` for the universes read off their
components, an identity type in `Sort 0` (Rule `Id-F`), a record type at `w` in `Sort (w + 2)`,
and a weak-head neutral in the universe that its principal type (`AlgNe`) is read as. -/
inductive AlgUniv (E' : Env) {S : RuleSet} (W : S.WHStrategy) (k1 : Bool) :
    Ctx → Term → Level → Prop
  /-- A type that normalizes to a universe. -/
  | sort {Γ : Ctx} {T : Term} {ℓ : Level} : W.nf T (sort ℓ) → AlgUniv E' W k1 Γ T (.succ ℓ)
  /-- A type that normalizes to a `Π`-type. -/
  | pi {Γ : Ctx} {T A B : Term} {u₁ u₂ : Level} :
      W.nf T (pi A B) → AlgUniv E' W k1 Γ A u₁ → AlgUniv E' W k1 (A :: Γ) B u₂ →
      AlgUniv E' W k1 Γ T (.imax u₁ u₂)
  /-- A type that normalizes to a `Σ`-type. -/
  | sigma {Γ : Ctx} {T A B : Term} {u₁ u₂ : Level} :
      W.nf T (sigma A B) → AlgUniv E' W k1 Γ A u₁ → AlgUniv E' W k1 (A :: Γ) B u₂ →
      AlgUniv E' W k1 Γ T (.max u₁ u₂)
  /-- A type that normalizes to an identity type. -/
  | ident {Γ : Ctx} {T A a b : Term} : W.nf T (ident A a b) → AlgUniv E' W k1 Γ T .zero
  /-- A type that normalizes to a record type. -/
  | recTy {Γ : Ctx} {T R : Term} {w : Level} :
      W.nf T R → R.IsRecTy w → AlgUniv E' W k1 Γ T (.succ (.succ w))
  /-- A type that normalizes to a weak-head neutral, whose principal type is read as a
  universe. -/
  | ne {Γ : Ctx} {T n C : Term} {u : Level} :
      W.nf T n → AlgNe E' W k1 Γ n C → AlgSort E' W k1 C u → AlgUniv E' W k1 Γ T u

/-- The reading of `AlgUniv` at the weak-head normal form of the type. -/
def AlgUnivAt (E' : Env) {S : RuleSet} (W : S.WHStrategy) (k1 : Bool) (Γ : Ctx) (u : Level) :
    Term → Prop
  | sort ℓ => u = .succ ℓ
  | pi A B => ∃ u₁ u₂, AlgUniv E' W k1 Γ A u₁ ∧ AlgUniv E' W k1 (A :: Γ) B u₂ ∧ u = .imax u₁ u₂
  | sigma A B =>
    ∃ u₁ u₂, AlgUniv E' W k1 Γ A u₁ ∧ AlgUniv E' W k1 (A :: Γ) B u₂ ∧ u = .max u₁ u₂
  | ident _ _ _ => u = .zero
  | recEmpty v => ∃ w, (recEmpty v).IsRecTy w ∧ u = .succ (.succ w)
  | recCons l A R => ∃ w, (recCons l A R).IsRecTy w ∧ u = .succ (.succ w)
  | n => ∃ C, AlgNe E' W k1 Γ n C ∧ AlgSort E' W k1 C u

/-- The reading of `AlgUniv` at a record type. -/
theorem AlgUnivAt.iff_recTy {E' : Env} {S : RuleSet} {W : S.WHStrategy} {Γ : Ctx} {u : Level}
    {R : Term} (h : R.formIdx = 14 ∨ R.formIdx = 15) :
    AlgUnivAt E' W k1 Γ u R ↔ ∃ w, R.IsRecTy w ∧ u = .succ (.succ w) := by
  cases R <;> first | exact Iff.rfl | simp [Term.formIdx] at h

/-- The reading of `AlgUniv` at a term of the form of a weak-head neutral. -/
theorem AlgUnivAt.iff_ne {E' : Env} {S : RuleSet} {W : S.WHStrategy} {Γ : Ctx} {u : Level}
    {n : Term} (h : n.IsNeForm) :
    AlgUnivAt E' W k1 Γ u n ↔ ∃ C, AlgNe E' W k1 Γ n C ∧ AlgSort E' W k1 C u := by
  cases n <;> first | exact Iff.rfl | simp [Term.IsNeForm, Term.formIdx] at h

/-- `AlgUniv` reads a type as its weak-head normal form is read. -/
theorem AlgUniv.iff_nf {E' : Env} {S : RuleSet} {W : S.WHStrategy} {Γ : Ctx} {T w : Term}
    {u : Level} (hn : W.nf T w) : AlgUniv E' W k1 Γ T u ↔ AlgUnivAt E' W k1 Γ u w := by
  constructor
  · intro h
    cases h with
    | sort hn' => cases W.det hn hn'; exact rfl
    | pi hn' hA hB => cases W.det hn hn'; exact ⟨_, _, hA, hB, rfl⟩
    | sigma hn' hA hB => cases W.det hn hn'; exact ⟨_, _, hA, hB, rfl⟩
    | ident hn' => cases W.det hn hn'; exact rfl
    | recTy hn' hR =>
      cases W.det hn hn'
      exact (AlgUnivAt.iff_recTy hR.formIdx).mpr ⟨_, hR, rfl⟩
    | ne hn' hne hs =>
      cases W.det hn hn'
      exact (AlgUnivAt.iff_ne hne.isNeForm).mpr ⟨_, hne, hs⟩
  · intro h
    cases w with
    | sort ℓ => obtain rfl : u = .succ ℓ := h; exact .sort hn
    | pi A B => obtain ⟨u₁, u₂, hA, hB, rfl⟩ := h; exact .pi hn hA hB
    | sigma A B => obtain ⟨u₁, u₂, hA, hB, rfl⟩ := h; exact .sigma hn hA hB
    | ident A a b => obtain rfl : u = .zero := h; exact .ident hn
    | recEmpty v => obtain ⟨w, hR, rfl⟩ := h; exact .recTy hn hR
    | recCons l A R => obtain ⟨w, hR, rfl⟩ := h; exact .recTy hn hR
    | _ => obtain ⟨C, hne, hs⟩ := h; exact .ne hn hne hs

/-- A type that `AlgUniv` reads has a weak-head normal form. -/
theorem AlgUniv.exists_nf {E' : Env} {S : RuleSet} {W : S.WHStrategy} {Γ : Ctx} {T : Term}
    {u : Level} (h : AlgUniv E' W k1 Γ T u) : ∃ w, W.nf T w := by
  cases h with
  | sort hn => exact ⟨_, hn⟩
  | pi hn _ _ => exact ⟨_, hn⟩
  | sigma hn _ _ => exact ⟨_, hn⟩
  | ident hn => exact ⟨_, hn⟩
  | recTy hn _ => exact ⟨_, hn⟩
  | ne hn _ _ => exact ⟨_, hn⟩

/-- The universe that `AlgUniv` reads off a type is unique. -/
theorem AlgUniv.det {E' : Env} {S : RuleSet} {W : S.WHStrategy} {Γ : Ctx} {T : Term}
    {u : Level} (h : AlgUniv E' W k1 Γ T u) :
    ∀ {u' : Level}, AlgUniv E' W k1 Γ T u' → u = u' := by
  induction h with
  | @sort Γ T ℓ hn =>
    intro u' h'
    have h₁ : u' = .succ ℓ := (AlgUniv.iff_nf hn).mp h'
    exact h₁.symm
  | pi hn _ _ ihA ihB =>
    intro u' h'
    obtain ⟨u₁', u₂', hA', hB', rfl⟩ := (AlgUniv.iff_nf hn).mp h'
    rw [ihA hA', ihB hB']
  | sigma hn _ _ ihA ihB =>
    intro u' h'
    obtain ⟨u₁', u₂', hA', hB', rfl⟩ := (AlgUniv.iff_nf hn).mp h'
    rw [ihA hA', ihB hB']
  | ident hn =>
    intro u' h'
    have h₁ : u' = .zero := (AlgUniv.iff_nf hn).mp h'
    exact h₁.symm
  | recTy hn hR =>
    intro u' h'
    obtain ⟨w', hR', rfl⟩ := (AlgUnivAt.iff_recTy hR.formIdx).mp ((AlgUniv.iff_nf hn).mp h')
    rw [hR.unique_level hR']
  | ne hn hne hs =>
    intro u' h'
    obtain ⟨C', hne', hs'⟩ := (AlgUnivAt.iff_ne hne.isNeForm).mp ((AlgUniv.iff_nf hn).mp h')
    cases hne.det hne'
    exact AlgSort.det hs hs'

/-- The algorithmic systems 𝒜₀ (`k1 = false`) and 𝒜₁ (`k1 = true`) of `def:checking-alg`, over a
weak-head normalization strategy `W` and the declared types of `E'`: inference, checking, and
subsumption, with annotation-free types and premises `C ↘ w` read as `W.nf C w`. -/
inductive Alg (E' : Env) {S : RuleSet} (W : S.WHStrategy) (U : Nat) (k1 : Bool) :
    KJudgment → Prop
  /-- Rule `A-Var`. -/
  | var {Γ : Ctx} {i : Nat} {A : Term} : Γ.Lookup i A → Alg E' W U k1 (.inf Γ (bvar i) A)
  /-- Rule `A-Sort`. -/
  | sort {Γ : Ctx} {ℓ : Level} : ℓ.WF U → Alg E' W U k1 (.inf Γ (sort ℓ) (sort (.succ ℓ)))
  /-- Rule `A-Const`. -/
  | const {Γ : Ctx} {c : Name} {ls : List Level} {m : Nat} {A : Term} :
      E'.type? c = some (m, A) → ls.length = m → (∀ l ∈ ls, l.WF U) →
      Alg E' W U k1 (.inf Γ (const c ls) (A.instL ls).erase)
  /-- Rule `A-Π`. -/
  | piF {Γ : Ctx} {A B C₁ C₂ : Term} {ℓ₁ ℓ₂ : Level} :
      Alg E' W U k1 (.inf Γ A C₁) → AlgSort E' W k1 C₁ ℓ₁ →
      Alg E' W U k1 (.inf (A.erase :: Γ) B C₂) → AlgSort E' W k1 C₂ ℓ₂ →
      Alg E' W U k1 (.inf Γ (pi A B) (sort (.imax ℓ₁ ℓ₂)))
  /-- Rule `A-Lam`. -/
  | infLam {Γ : Ctx} {A b B C : Term} {ℓ : Level} :
      Alg E' W U k1 (.inf Γ A C) → AlgSort E' W k1 C ℓ →
      Alg E' W U k1 (.inf (A.erase :: Γ) b B) → Alg E' W U k1 (.inf Γ (lam A b) (pi A.erase B))
  /-- Rule `A-App`. -/
  | infApp {Γ : Ctx} {f a C A B : Term} :
      Alg E' W U k1 (.inf Γ f C) → W.nf C (pi A B) → Alg E' W U k1 (.chk Γ a A) →
      Alg E' W U k1 (.inf Γ (app f a) (B.inst a.erase))
  /-- Rule `A-Σ`. -/
  | sigmaF {Γ : Ctx} {A B C₁ C₂ : Term} {ℓ₁ ℓ₂ : Level} :
      Alg E' W U k1 (.inf Γ A C₁) → AlgSort E' W k1 C₁ ℓ₁ →
      Alg E' W U k1 (.inf (A.erase :: Γ) B C₂) → AlgSort E' W k1 C₂ ℓ₂ →
      Alg E' W U k1 (.inf Γ (sigma A B) (sort (.max ℓ₁ ℓ₂)))
  /-- Rule `A-Fst`. -/
  | infFst {Γ : Ctx} {p C A B : Term} :
      Alg E' W U k1 (.inf Γ p C) → W.nf C (sigma A B) → Alg E' W U k1 (.inf Γ (fst p) A)
  /-- Rule `A-Snd`. -/
  | infSnd {Γ : Ctx} {p C A B : Term} :
      Alg E' W U k1 (.inf Γ p C) → W.nf C (sigma A B) →
      Alg E' W U k1 (.inf Γ (snd p) (B.inst (fst p.erase)))
  /-- Rule `A-Id`. -/
  | idF {Γ : Ctx} {A a b C : Term} {ℓ : Level} :
      Alg E' W U k1 (.inf Γ A C) → AlgSort E' W k1 C ℓ →
      Alg E' W U k1 (.chk Γ a A.erase) → Alg E' W U k1 (.chk Γ b A.erase) →
      Alg E' W U k1 (.inf Γ (ident A a b) (sort .zero))
  /-- Rule `A-J`: the type of the motive reduces to `Π y:A. Π z:Id A' a' y'. Sort v` with
  `A' ≡ A`, `a'` the base point of the term, and `y'` the bound variable. -/
  | infJ {Γ : Ctx} {a C d b p T A T₁ T₂ T₃ A' a' y' : Term} {v : Level} :
      Alg E' W U k1 (.inf Γ C T) → W.nf T (pi A T₁) → W.nf T₁ (pi T₂ T₃) →
      W.nf T₂ (ident A' a' y') → W.nf T₃ (sort v) → S.DefEq A' A.lift →
      S.DefEq y' (bvar 0) → Alg E' W U k1 (.chk Γ a A) → S.DefEq a' a.erase.lift →
      Alg E' W U k1 (.chk Γ d (app (app C.erase a.erase) (refl a.erase))) →
      Alg E' W U k1 (.chk Γ b A) → Alg E' W U k1 (.chk Γ p (ident A a.erase b.erase)) →
      Alg E' W U k1 (.inf Γ (jelim a C d b p) (app (app C.erase b.erase) p.erase))
  /-- Rule `A-Ann`. -/
  | infAnn {Γ : Ctx} {a A C : Term} {ℓ : Level} :
      Alg E' W U k1 (.inf Γ A C) → AlgSort E' W k1 C ℓ → Alg E' W U k1 (.chk Γ a A.erase) →
      Alg E' W U k1 (.inf Γ (ann a A) A.erase)
  /-- Rule `A-Chk-Lam`. -/
  | chkLam {Γ : Ctx} {A b C A' B D : Term} {ℓ : Level} :
      W.nf C (pi A' B) → Alg E' W U k1 (.inf Γ A D) → AlgSort E' W k1 D ℓ →
      S.DefEq A.erase A' → Alg E' W U k1 (.chk (A.erase :: Γ) b B) →
      Alg E' W U k1 (.chk Γ (lam A b) C)
  /-- Rule `A-Chk-Pair`. -/
  | chkPair {Γ : Ctx} {a b C A B : Term} :
      W.nf C (sigma A B) → Alg E' W U k1 (.chk Γ a A) →
      Alg E' W U k1 (.chk Γ b (B.inst a.erase)) → Alg E' W U k1 (.chk Γ (pair a b) C)
  /-- Rule `A-Chk-Refl`. -/
  | chkRefl {Γ : Ctx} {a C A x y : Term} :
      W.nf C (ident A x y) → Alg E' W U k1 (.chk Γ a A) → S.DefEq x a.erase → S.DefEq a.erase y →
      Alg E' W U k1 (.chk Γ (refl a) C)
  /-- Rule `A-Chk-Sub`. -/
  | chkSub {Γ : Ctx} {a A B : Term} :
      Alg E' W U k1 (.inf Γ a A) → Alg E' W U k1 (.sub Γ A B) → Alg E' W U k1 (.chk Γ a B)
  /-- Rule `A-Sub-Conv`. -/
  | subConv {Γ : Ctx} {A B : Term} : S.DefEq A B → Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Sub-Cum`. -/
  | subCum {Γ : Ctx} {A B : Term} {m n : Level} :
      W.nf A (sort m) → W.nf B (sort n) → m.CumLe n → Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Sub-Π`, in 𝒜₁. -/
  | subPi {Γ : Ctx} {A B A₁ B₁ A₂ B₂ : Term} :
      k1 = true → W.nf A (pi A₁ B₁) → W.nf B (pi A₂ B₂) → S.DefEq A₁ A₂ →
      Alg E' W U k1 (.sub (A₂ :: Γ) B₁ B₂) → Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Chk-Sing` (`fig:checking-alg-kg`). -/
  | chkSing {Γ : Ctx} {a C T b : Term} {s : Name} {l : Level} :
      k1 = true → W.nf C (mkSing s l T b) → E'.KGSing E'.rules s →
      Alg E' W U k1 (.chk Γ a T) → S.DefEq a.erase b → Alg E' W U k1 (.chk Γ a C)
  /-- Rule `A-Chk-Join`. -/
  | chkJoin {Γ : Ctx} {a C T T₁ T₂ : Term} {j : Name} {l : Level} :
      k1 = true → W.nf C (mkJoin j l T₁ T₂) → E'.KGJoin E'.rules j → (T = T₁ ∨ T = T₂) →
      Alg E' W U k1 (.chk Γ a T) → Alg E' W U k1 (.chk Γ a C)
  /-- Rule `A-Class-Ent`. -/
  | subClassEnt {Γ : Ctx} {A B : Term} {C e : Name} :
      k1 = true → W.nf A (const C []) → W.nf B (const e []) → E'.KGClass E'.rules C e →
      Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Class-Sub`. -/
  | subClassSub {Γ : Ctx} {A B : Term} {C D : Name} :
      k1 = true → W.nf A (const C []) → W.nf B (const D []) → E'.KGAnc E'.rules C D →
      Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Join-I`. -/
  | subJoinI {Γ : Ctx} {A B T T₁ T₂ : Term} {j : Name} {l : Level} :
      k1 = true → W.nf B (mkJoin j l T₁ T₂) → E'.KGJoin E'.rules j → (T = T₁ ∨ T = T₂) →
      Alg E' W U k1 (.sub Γ A T) → Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Join-L`, into graph data: a class, `Entity`, a join, a refinement, a singleton
  over graph data, or a record type of graph data. -/
  | subJoinL {Γ : Ctx} {A B T₁ T₂ : Term} {j : Name} {l : Level} :
      k1 = true → W.nf A (mkJoin j l T₁ T₂) → E'.KGJoin E'.rules j → AlgJoinTarget E' W B →
      Alg E' W U k1 (.sub Γ T₁ B) → Alg E' W U k1 (.sub Γ T₂ B) → Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Sing-Sub`, into a graph type. -/
  | subSing {Γ : Ctx} {A B T b : Term} {s : Name} {l : Level} :
      k1 = true → W.nf A (mkSing s l T b) → E'.KGSing E'.rules s → AlgGraph E' W B →
      Alg E' W U k1 (.sub Γ T B) → Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Rec-F`, the empty record type. -/
  | recEmptyF {Γ : Ctx} {w : Level} :
      k1 = true → w.WF U → Alg E' W U k1 (.inf Γ (recEmpty w) (sort (.succ (.succ w))))
  /-- Rule `A-Rec-F`, the extension by a field. -/
  | recConsF {Γ : Ctx} {l : Name} {A R C₁ : Term} {u w : Level} :
      k1 = true → Alg E' W U k1 (.inf Γ A C₁) → AlgSort E' W k1 C₁ u → u ≤ .succ w →
      Alg E' W U k1 (.inf (A.erase :: Γ) R (sort (.succ (.succ w)))) → R.IsRecTy w →
      l ∉ R.recLabels → Alg E' W U k1 (.inf Γ (recCons l A R) (sort (.succ (.succ w))))
  /-- Rule `A-Rec-E`: the type of the record normalizes to a record type, and the type of the
  field is read off it at the erased record. -/
  | infProj {Γ : Ctx} {r C R A : Term} {l : Name} {w : Level} :
      k1 = true → Alg E' W U k1 (.inf Γ r C) → W.nf C R → R.IsRecTy w →
      recFieldType? r.erase l R = some A → Alg E' W U k1 (.inf Γ (proj r l) A)
  /-- Rule `A-Rec-I`, the empty record. -/
  | chkRvalEmpty {Γ : Ctx} {C : Term} {w : Level} :
      k1 = true → W.nf C (recEmpty w) → Alg E' W U k1 (.chk Γ rvalEmpty C)
  /-- Rule `A-Rec-I`, a field with the label of the first field of the type. -/
  | chkRvalConsHit {Γ : Ctx} {l : Name} {a r C A R : Term} {w : Level} :
      k1 = true → W.nf C (recCons l A R) → (recCons l A R).IsRecTy w →
      Alg E' W U k1 (.chk Γ a A) → Alg E' W U k1 (.chk Γ r (R.inst a.erase)) →
      Alg E' W U k1 (.chk Γ (rvalCons l a r) C)
  /-- Rule `A-Rec-I`, a field with a label that the type does not have (width): the field
  infers a type whose universe, read by `AlgUniv`, fits the level of the record type. -/
  | chkRvalConsExtra {Γ : Ctx} {l : Name} {a r C R T : Term} {u w : Level} :
      k1 = true → W.nf C R → R.IsRecTy w → l ∉ R.recLabels →
      Alg E' W U k1 (.inf Γ a T) → AlgUniv E' W k1 Γ T u → u ≤ .succ w →
      Alg E' W U k1 (.chk Γ r R) → Alg E' W U k1 (.chk Γ (rvalCons l a r) C)
  /-- A declared class checks against `Class` (`def:kg-class-type`). -/
  | chkClassMem {Γ : Ctx} {C cls : Name} {T : Term} :
      k1 = true → W.nf T (const cls []) → E'.KGClassCls E'.rules C cls →
      Alg E' W U k1 (.chk Γ (const C []) T)
  /-- `Class ⊑ Sort ℓ` for `1 ≤_cum ℓ` (`def:kg-class-type`). -/
  | subClassSet {Γ : Ctx} {A B : Term} {cls : Name} {ℓ : Level} :
      k1 = true → W.nf A (const cls []) → W.nf B (sort ℓ) → E'.KGCls E'.rules cls →
      (Level.succ .zero).CumLe ℓ → Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Class-Var`: a type that normalizes to a weak-head neutral whose principal type
  (`AlgNe`) normalizes to `Class` lies below `Entity`. -/
  | subClassVar {Γ : Ctx} {A B n C : Term} {cls e : Name} :
      k1 = true → E'.KGClassEnt E'.rules cls e → W.nf A n → AlgNe E' W k1 Γ n C →
      W.nf C (const cls []) → W.nf B (const e []) → Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Rec-Sub`: width, depth, and reordering between the record types that the two
  sides normalize to, with the fields compared over the telescope of the left side. -/
  | subRec {Γ : Ctx} {A B : Term} {w w' : Level} {fs fs' : List (Name × Term)} :
      k1 = true → W.nf A (mkRecTy w fs) → W.nf B (mkRecTy w' fs') →
      (fs.map Prod.fst).Nodup → (fs'.map Prod.fst).Nodup → w ≤ w' →
      (∀ (j : Nat) (l : Name) (A' : Term), fs'[j]? = some (l, A') → l ∈ fs.map Prod.fst) →
      (∀ (j : Nat) (l : Name) (A' : Term) (i : Nat) (A₀ : Term),
        fs'[j]? = some (l, A') → fs[i]? = some (l, A₀) →
        Alg E' W U k1 (.sub (recTel fs ++ Γ) (A₀.liftN (fs.length - i))
          (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)))) →
      Alg E' W U k1 (.sub Γ A B)
  /-- Rule `A-Ref-Sub`: the two sides are read, layer by layer, as refinements of record types
  by classes of one class system (`AlgRefs`); the record types are compared, and every class of
  the right side has a class of the left side below it. -/
  | subRef {Γ : Ctx} {A B R R' : Term} {r : Name} {l l' : Level} {cs cs' : List Name} :
      k1 = true → E'.KGRef E'.rules r → AlgRefs E' W r l A R cs → AlgRefs E' W r l' B R' cs' →
      cs ≠ [] → cs' ≠ [] → Alg E' W U k1 (.sub Γ R R') →
      (∀ D' ∈ cs', ∃ D ∈ cs, E'.KGAnc E'.rules D D') → Alg E' W U k1 (.sub Γ A B)

/-- A context of the algorithmic system read by a context of Kᵢ: entry by entry, the type of
Kᵢ is definitionally equal to the algorithmic type. -/
abbrev Alg.CtxRel (S : RuleSet) (Γₐ Γ : Ctx) : Prop :=
  List.Forall₂ (fun T A ↦ S.DefEq A T) Γₐ Γ

/-- The erasure of a context is read by the context. -/
theorem Alg.CtxRel.of_erase {S : RuleSet} : ∀ Γ : Ctx, Alg.CtxRel S (Γ.map erase) Γ
  | [] => .nil
  | A :: Γ => .cons (RuleSet.DefEq.erase A) (Alg.CtxRel.of_erase Γ)

/-- A variable of the algorithmic context has a definitionally equal type in the context that
reads it. -/
theorem Alg.CtxRel.lookup {S : RuleSet} : ∀ {Γₐ Γ : Ctx} {i : Nat} {T : Term},
    Alg.CtxRel S Γₐ Γ → Γₐ.Lookup i T → ∃ A, Γ.Lookup i A ∧ S.DefEq A T
  | _, _, _, _, .cons h _, .zero => ⟨_, .zero, h.liftN 1 0⟩
  | _, _, _, _, .cons _ hr, .succ hl => by
    obtain ⟨A, hA, hAT⟩ := Alg.CtxRel.lookup hr hl
    exact ⟨A.lift, .succ hA, hAT.liftN 1 0⟩

/-- The telescopes of record field lists with the same labels and definitionally equal field
types read each other. -/
theorem Alg.CtxRel.recTel {S : RuleSet} : ∀ {fs fs₁ : List (Name × Term)},
    fs₁.length = fs.length → fs₁.map Prod.fst = fs.map Prod.fst →
    (∀ (i : Nat) (l : Name) (A₁ A : Term), fs₁[i]? = some (l, A₁) → fs[i]? = some (l, A) →
      S.DefEq A₁ A) → Alg.CtxRel S (recTel fs) (recTel fs₁)
  | [], [], _, _, _ => .nil
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | (k, A) :: fs, (k₁, A₁) :: fs₁, hlen, hlab, hf => by
    simp only [List.map_cons, List.cons.injEq] at hlab
    obtain ⟨rfl, hlab⟩ := hlab
    simp only [recTel_cons]
    exact List.forall₂_concat
      (Alg.CtxRel.recTel (by simpa using hlen) hlab fun i l B₁ B h₁ h ↦
        hf (i + 1) l B₁ B (by simpa using h₁) (by simpa using h))
      (hf 0 k₁ A₁ A (by simp) (by simp))

/-! ### Invariance of the readings under conversion -/

/-- A variable has definitionally equal types in contexts with definitionally equal entries. -/
theorem Ctx.Lookup.defEq_of_forall₂ {S : RuleSet} : ∀ {Γ Γ' : Ctx} {i : Nat} {A A' : Term},
    List.Forall₂ S.DefEq Γ Γ' → Γ.Lookup i A → Γ'.Lookup i A' → S.DefEq A A'
  | _, _, _, _, _, .cons h _, .zero, .zero => h.liftN 1 0
  | _, _, _, _, _, .cons _ hr, .succ hl, .succ hl' =>
    (Ctx.Lookup.defEq_of_forall₂ hr hl hl').liftN 1 0

section Conv

variable {E' : Env} {S : RuleSet} (hS : S.Stable) (hL : S.LevelCompat) (hW : S.WHShape)
  {W : S.WHStrategy} (hWh : ∀ {t w : Term}, W.nf t w → S.Whnf w)

include hS hL in
/-- The reading of a universe premise is invariant under conversion, up to the equivalence of
levels. -/
theorem AlgSort.conv {C C' : Term} {u u' : Level} (h : AlgSort E' W k1 C u)
    (h' : AlgSort E' W k1 C' u') (hC : S.DefEq C C') : u ≈ u' := by
  have nfd : ∀ {w w' : Term}, W.nf C w → W.nf C' w' → S.DefEq w w' := fun h h' ↦
    ((RuleSet.DefEq.of_redStar (W.red h)).symm.trans hS hL hC).trans hS hL
      (RuleSet.DefEq.of_redStar (W.red h'))
  rcases h with hn | ⟨-, rfl, cls, -, hn⟩ <;> rcases h' with hn' | ⟨-, rfl, cls', -, hn'⟩
  · exact RuleSet.DefEq.sort_inj (nfd hn hn')
  · exact absurd (RuleSet.Rigid.join (W.rigid hn) (W.rigid hn') (nfd hn hn')).1
      (by simp [Term.formIdx])
  · exact absurd (RuleSet.Rigid.join (W.rigid hn) (W.rigid hn') (nfd hn hn')).1
      (by simp [Term.formIdx])
  · exact Setoid.refl _

include hS hL hW hWh in
/-- The reading of the record type under singletons is invariant under conversion. -/
theorem AlgRecOf.conv {C R : Term} (h : AlgRecOf E' W C R) :
    ∀ {C' R' : Term}, AlgRecOf E' W C' R' → S.DefEq C C' → S.DefEq R R' := by
  have nfd : ∀ {C C' w w' : Term}, S.DefEq C C' → W.nf C w → W.nf C' w' → S.DefEq w w' :=
    fun hC h h' ↦ ((RuleSet.DefEq.of_redStar (W.red h)).symm.trans hS hL hC).trans hS hL
      (RuleSet.DefEq.of_redStar (W.red h'))
  induction h with
  | base hn hR =>
    intro C' R' h' hC
    cases h' with
    | base hn' _ => exact nfd hC hn hn'
    | step hn' _ _ =>
      have hf : _ = 5 := (RuleSet.Rigid.join (W.rigid hn) (W.rigid hn') (nfd hC hn hn')).1
      have := hR.formIdx
      omega
  | step hn _ _ ih =>
    intro C' R' h' hC
    cases h' with
    | base hn' hR' =>
      have hf : 5 = _ := (RuleSet.Rigid.join (W.rigid hn) (W.rigid hn') (nfd hC hn hn')).1
      have := hR'.formIdx
      omega
    | step hn' _ h₁ =>
      obtain ⟨-, -, hc⟩ := RuleSet.Rigid.join (W.rigid hn) (W.rigid hn') (nfd hC hn hn')
      simp only [mkSing, Term.comps, List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hc
      have w₁ : S.Whnf _ := fun u hu ↦ hWh hn _ (.app hu)
      have w₂ : S.Whnf _ := fun u hu ↦ hWh hn' _ (.app hu)
      obtain ⟨-, -, hc'⟩ := RuleSet.Rigid.join (w₁.rigid hW) (w₂.rigid hW) hc.1
      simp only [Term.comps, List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hc'
      exact ih h₁ hc'.2

include hS hL hW hWh in
/-- The principal type of a weak-head neutral in 𝒜ᵢ is invariant under conversion: two terms
without weak-head steps that are definitionally equal, in contexts with definitionally equal
entries, have definitionally equal principal types. The statement is about terms and needs no
typing. -/
theorem AlgNe.conv {Γ Γ' : Ctx} (hΓ : List.Forall₂ S.DefEq Γ Γ') {n C : Term}
    (h : AlgNe E' W k1 Γ n C) :
    ∀ {n' C' : Term}, AlgNe E' W k1 Γ' n' C' → S.Whnf n → S.Whnf n' → S.DefEq n n' →
      S.DefEq C C' := by
  have nfd : ∀ {C C' w w' : Term}, S.DefEq C C' → W.nf C w → W.nf C' w' → S.DefEq w w' :=
    fun hC h h' ↦ ((RuleSet.DefEq.of_redStar (W.red h)).symm.trans hS hL hC).trans hS hL
      (RuleSet.DefEq.of_redStar (W.red h'))
  induction h with
  | bvar hl =>
    intro n' C' h' hn hn' hd
    obtain ⟨hf, ha, -⟩ := RuleSet.Rigid.join (hn.rigid hW) (hn'.rigid hW) hd
    cases h' with
    | bvar hl' =>
      cases (show _ = _ from ha)
      exact Ctx.Lookup.defEq_of_forall₂ hΓ hl hl'
    | _ => exact absurd hf (by simp [Term.formIdx])
  | @const c ls m A hc hno =>
    intro n' C' h' hn hn' hd
    obtain ⟨hf, ha, -⟩ := RuleSet.Rigid.join (hn.rigid hW) (hn'.rigid hW) hd
    cases h' with
    | @const c' ls' m' A' hc' _ =>
      obtain ⟨rfl, hls⟩ : c = c' ∧ Pointwise (· ≈ ·) ls ls' := ha
      rw [hc] at hc'
      cases hc'
      exact ((RuleSet.DefEq.erase _).symm.trans hS hL (RuleSet.DefEq.of_lequiv
        (Term.LEquiv.instL_congr_subst hls A))).trans hS hL (RuleSet.DefEq.erase _)
    | @cls C₁ cls hk hcls =>
      obtain ⟨rfl, hls⟩ : c = C₁ ∧ Pointwise (· ≈ ·) ls [] := ha
      exact absurd ⟨hk, List.eq_nil_of_length_eq_zero hls.1, _, hcls⟩ hno
    | _ => exact absurd hf (by simp [Term.formIdx])
  | @cls C₀ cls hk hcls =>
    intro n' C' h' hn hn' hd
    obtain ⟨hf, ha, -⟩ := RuleSet.Rigid.join (hn.rigid hW) (hn'.rigid hW) hd
    cases h' with
    | @const c' ls' m' A' _ hno =>
      obtain ⟨rfl, hls⟩ : C₀ = c' ∧ Pointwise (· ≈ ·) [] ls' := ha
      exact absurd ⟨hk, List.eq_nil_of_length_eq_zero hls.1.symm, _, hcls⟩ hno
    | @cls C₁ cls' _ hcls' =>
      obtain ⟨rfl, -⟩ : C₀ = C₁ ∧ Pointwise (· ≈ ·) ([] : List Level) [] := ha
      rw [hcls.unique hcls']
      exact RuleSet.DefEq.refl _
    | _ => exact absurd hf (by simp [Term.formIdx])
  | app _ hC ih =>
    intro n' C' h' hn hn' hd
    obtain ⟨hf, -, hc⟩ := RuleSet.Rigid.join (hn.rigid hW) (hn'.rigid hW) hd
    cases h' with
    | app h₁ hC' =>
      simp only [Term.comps, List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hc
      have hCC := ih h₁ (fun u hu ↦ hn _ (.app hu)) (fun u hu ↦ hn' _ (.app hu)) hc.1
      exact RuleSet.DefEq.inst (RuleSet.DefEq.pi_inj (nfd hCC hC hC')).2 hc.2 0
    | _ => exact absurd hf (by simp [Term.formIdx])
  | fst _ hC ih =>
    intro n' C' h' hn hn' hd
    obtain ⟨hf, -, hc⟩ := RuleSet.Rigid.join (hn.rigid hW) (hn'.rigid hW) hd
    cases h' with
    | fst h₁ hC' =>
      simp only [Term.comps, List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hc
      have hCC := ih h₁ (fun u hu ↦ hn _ (.fst hu)) (fun u hu ↦ hn' _ (.fst hu)) hc
      exact (RuleSet.DefEq.sigma_inj (nfd hCC hC hC')).1
    | _ => exact absurd hf (by simp [Term.formIdx])
  | snd _ hC ih =>
    intro n' C' h' hn hn' hd
    obtain ⟨hf, -, hc⟩ := RuleSet.Rigid.join (hn.rigid hW) (hn'.rigid hW) hd
    cases h' with
    | snd h₁ hC' =>
      simp only [Term.comps, List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hc
      have hCC := ih h₁ (fun u hu ↦ hn _ (.snd hu)) (fun u hu ↦ hn' _ (.snd hu)) hc
      exact RuleSet.DefEq.inst (RuleSet.DefEq.sigma_inj (nfd hCC hC hC')).2
        (RuleSet.DefEq.fst hc) 0
    | _ => exact absurd hf (by simp [Term.formIdx])
  | @proj n₀ C₀ R A l _ hR hfld ih =>
    intro n' C' h' hn hn' hd
    obtain ⟨hf, ha, hc⟩ := RuleSet.Rigid.join (hn.rigid hW) (hn'.rigid hW) hd
    cases h' with
    | @proj n₁ C₁ R' A' l' h₁ hR' hfld' =>
      obtain rfl : l = l' := ha
      simp only [Term.comps, List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hc
      have hCC := ih h₁ (fun u hu ↦ hn _ (.proj hu)) (fun u hu ↦ hn' _ (.proj hu)) hc
      obtain ⟨w, hRw⟩ := hR.isRecTy
      obtain ⟨w', hRw'⟩ := hR'.isRecTy
      exact RuleSet.DefEq.recFieldType? hc hRw hRw' (hR.conv hS hL hW hWh hR' hCC) hfld hfld'
    | _ => exact absurd hf (by simp [Term.formIdx])
  | jelim =>
    intro n' C' h' hn hn' hd
    obtain ⟨hf, -, hc⟩ := RuleSet.Rigid.join (hn.rigid hW) (hn'.rigid hW) hd
    cases h' with
    | jelim =>
      simp only [Term.comps, List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hc
      exact RuleSet.DefEq.app (RuleSet.DefEq.app hc.2.1 hc.2.2.2.1) hc.2.2.2.2
    | _ => exact absurd hf (by simp [Term.formIdx])

include hS hL hW hWh in
/-- The universe that `AlgUniv` reads is invariant under conversion, up to the equivalence of
levels: two definitionally equal types, in contexts with definitionally equal entries, are read
at equivalent levels. The statement is about terms and needs no typing. -/
theorem AlgUniv.conv {Γ : Ctx} {T : Term} {u : Level} (h : AlgUniv E' W k1 Γ T u) :
    ∀ {Γ' : Ctx} {T' : Term} {u' : Level}, List.Forall₂ S.DefEq Γ Γ' →
      AlgUniv E' W k1 Γ' T' u' → S.DefEq T T' → u ≈ u' := by
  have nfd : ∀ {C C' w w' : Term}, S.DefEq C C' → W.nf C w → W.nf C' w' → S.DefEq w w' :=
    fun hC h h' ↦ ((RuleSet.DefEq.of_redStar (W.red h)).symm.trans hS hL hC).trans hS hL
      (RuleSet.DefEq.of_redStar (W.red h'))
  induction h with
  | sort hn =>
    intro Γ' T' u' _ h' hT
    obtain ⟨w', hn'⟩ := h'.exists_nf
    have hd := nfd hT hn hn'
    obtain ⟨ℓ', rfl⟩ := Term.eq_sort_of_formIdx
      (RuleSet.Rigid.join (W.rigid hn) (W.rigid hn') hd).1.symm
    have hu' : u' = .succ ℓ' := (AlgUniv.iff_nf hn').mp h'
    rw [hu']
    exact Level.succ_congr (RuleSet.DefEq.sort_inj hd)
  | pi hn _ _ ihA ihB =>
    intro Γ' T' u' hΓ h' hT
    obtain ⟨w', hn'⟩ := h'.exists_nf
    have hd := nfd hT hn hn'
    obtain ⟨A', B', rfl⟩ := Term.eq_pi_of_formIdx
      (RuleSet.Rigid.join (W.rigid hn) (W.rigid hn') hd).1.symm
    obtain ⟨u₁', u₂', hA', hB', rfl⟩ := (AlgUniv.iff_nf hn').mp h'
    obtain ⟨hAA, hBB⟩ := RuleSet.DefEq.pi_inj hd
    exact Level.imax_congr (ihA hΓ hA' hAA) (ihB (.cons hAA hΓ) hB' hBB)
  | sigma hn _ _ ihA ihB =>
    intro Γ' T' u' hΓ h' hT
    obtain ⟨w', hn'⟩ := h'.exists_nf
    have hd := nfd hT hn hn'
    obtain ⟨A', B', rfl⟩ := Term.eq_sigma_of_formIdx
      (RuleSet.Rigid.join (W.rigid hn) (W.rigid hn') hd).1.symm
    obtain ⟨u₁', u₂', hA', hB', rfl⟩ := (AlgUniv.iff_nf hn').mp h'
    obtain ⟨hAA, hBB⟩ := RuleSet.DefEq.sigma_inj hd
    exact Level.max_congr (ihA hΓ hA' hAA) (ihB (.cons hAA hΓ) hB' hBB)
  | ident hn =>
    intro Γ' T' u' _ h' hT
    obtain ⟨w', hn'⟩ := h'.exists_nf
    obtain ⟨A', a', b', rfl⟩ := Term.eq_ident_of_formIdx
      (RuleSet.Rigid.join (W.rigid hn) (W.rigid hn') (nfd hT hn hn')).1.symm
    have hu' : u' = .zero := (AlgUniv.iff_nf hn').mp h'
    rw [hu']
    exact Setoid.refl _
  | recTy hn hR =>
    intro Γ' T' u' _ h' hT
    obtain ⟨w', hn'⟩ := h'.exists_nf
    have hd := nfd hT hn hn'
    have hf := (RuleSet.Rigid.join (W.rigid hn) (W.rigid hn') hd).1
    obtain ⟨v', hR', rfl⟩ := (AlgUnivAt.iff_recTy (by rw [← hf]; exact hR.formIdx)).mp
      ((AlgUniv.iff_nf hn').mp h')
    exact Level.succ_congr (Level.succ_congr (RuleSet.DefEq.isRecTy_inj hR hR' hd).1)
  | ne hn hne hs =>
    intro Γ' T' u' hΓ h' hT
    obtain ⟨w', hn'⟩ := h'.exists_nf
    have hd := nfd hT hn hn'
    have hf := (RuleSet.Rigid.join (W.rigid hn) (W.rigid hn') hd).1
    obtain ⟨C', hne', hs'⟩ := (AlgUnivAt.iff_ne (hne.isNeForm.of_formIdx hf)).mp
      ((AlgUniv.iff_nf hn').mp h')
    exact AlgSort.conv hS hL hs hs' (hne.conv hS hL hW hWh hΓ hne' (hWh hn) (hWh hn') hd)

end Conv

/-- The statement of soundness, by judgment shape: for inference and checking over contexts
whose erasure is the context of the algorithmic judgment, and for subsumption over contexts that
read it. -/
def Alg.SoundMotive (E' : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .inf Γₐ a T => ∀ Γ : Ctx, Γₐ = Γ.map erase → KWfCtx E' E'.rules U k1 Γ →
      ∃ A, Inf E' E'.rules U k1 Γ a A ∧ S.DefEq A T
  | .chk Γₐ a T => ∀ Γ : Ctx, Γₐ = Γ.map erase → KWfCtx E' E'.rules U k1 Γ →
      ∀ A, KType E' E'.rules U k1 Γ A → S.DefEq A T → Chk E' E'.rules U k1 Γ a A
  | .sub Γₐ T T' => ∀ Γ : Ctx, Alg.CtxRel S Γₐ Γ → KWfCtx E' E'.rules U k1 Γ → ∀ A B,
      KType E' E'.rules U k1 Γ A → KType E' E'.rules U k1 Γ B → S.DefEq A T → S.DefEq B T' →
      SubK E' E'.rules U k1 Γ A B

section Sound

variable {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
  (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
  {W : E.rules.WHStrategy}
include hW h₀ hK hB hI

/-- A type whose inferred type is read as a universe by 𝒜ᵢ is a type of Kᵢ at an equivalent
level. -/
theorem AlgSort.typeSort {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {D C : Term} {ℓ : Level}
    (hD : KType E' E'.rules U k1 Γ D) (hDC : E.rules.DefEq D C) (h : AlgSort E' W k1 C ℓ) :
    ∃ m, E'.TypeSort E'.rules U k1 D m ∧ m ≈ ℓ := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  rcases h with hn | ⟨hk, rfl, cls, hc, hn⟩
  · obtain ⟨m, hm, hme, hDm⟩ := KType.sort_of_defEq hW h₀ hK hB hI hΓ hD
      (hDC.trans hS hL (RuleSet.DefEq.of_redStar (W.red hn)))
    exact ⟨m, .sort ((Env.AnnotatedBy.defEq hW h₀).mp hDm) hm, hme⟩
  · exact ⟨_, .cls hk hc ((Env.AnnotatedBy.defEq hW h₀).mp
      (hDC.trans hS hL (RuleSet.DefEq.of_redStar (W.red hn)))), Setoid.refl _⟩

omit hW hB hI in
/-- A type whose inferred sort is a universe is a type. -/
theorem KType.of_inf_sort {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {T : Term} {ℓ : Level}
    (h : Inf E' E'.rules U k1 Γ T (Term.sort ℓ)) : KType E' E'.rules U k1 Γ T := by
  obtain ⟨D, -, hD, -⟩ := Inf.valid h₀.wf.closedTypes hK (Env.rules_stable E')
    (Env.rules_levelCompat E') hΓ h
  exact ⟨_, _, h, .sort (RuleSet.DefEq.refl _) (Inf.sort_inv hD).1⟩

/-- A type of a universe of K₁ definitionally equal to a type that 𝒜₁ reads as an iterated
refinement at an equivalent level is definitionally equal to the refinement, at its level and by
the same classes, of a record type of the universe (`lem:checking-typed-reducts` for `Ref-F`,
layer by layer). -/
theorem AlgRefs.sound (hk : k1 = true) {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {r : Name}
    (hr : E'.KGRef E'.rules r) {l : Level} {A R : Term} {cs : List Name}
    (h : AlgRefs E' W r l A R cs) :
    ∀ {X : Term} {lx : Level}, lx.WF U → lx ≈ l →
      Chk E' E'.rules U k1 Γ X (Term.sort (.succ lx)) → E.rules.DefEq X A →
      ∃ R₁ w₁, R₁.IsRecTy w₁ ∧ E.rules.DefEq X (Term.mkRefs r lx R₁ cs) ∧
        Chk E' E'.rules U k1 Γ R₁ (Term.sort (.succ lx)) ∧ E.rules.DefEq R₁ R := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have red : ∀ {t w : Term}, W.nf t w → E.rules.DefEq t w :=
    fun h ↦ RuleSet.DefEq.of_redStar (W.red h)
  induction h with
  | base hn hR =>
    intro X lx hlx _ hX hXA
    obtain ⟨R', w', hR', hXR', hR'c⟩ := Chk.recTy_of_defEq hW h₀ hK hB hI hk hΓ
      (ℓ := .succ lx) hlx hX (hXA.trans hS hL (red hn)) hR
    exact ⟨R', w', hR', hXR', hR'c, hXR'.symm.trans hS hL (hXA.trans hS hL (red hn))⟩
  | @step A A₁ c R l' C cs hn hl' hc _ _ ih =>
    intro X lx hlx hlxl hX hXA
    obtain ⟨l₂, T', C', hl₂, -, hXr, hT'A₁, hC'c, hT', -⟩ := KType.ref_of_defEq hW h₀ hK hB hI
      hΓ (Chk.ktype_of_sort hS' hL' hX (RuleSet.DefEq.refl _) hlx) (hXA.trans hS hL (red hn)) hr
    have hl₂x : l₂ ≈ lx := Setoid.trans hl₂ (Setoid.trans hl' (Setoid.symm hlxl))
    obtain ⟨R₁, w₁, hR₁, hT'R₁, hR₁c, hR₁R⟩ := ih hlx hlxl
      (Chk.conv' hS' hL' hT' (RuleSet.DefEq.sort (Level.succ_congr hl₂x)) (KType.sort hlx))
      hT'A₁
    refine ⟨R₁, w₁, hR₁, hXr.trans hS hL ?_, hR₁c, hR₁R⟩
    exact RuleSet.DefEq.app (RuleSet.DefEq.app
      (RuleSet.DefEq.const r ⟨rfl, fun i hi ↦ by
        have : i = 0 := by simpa using hi
        subst this
        exact hl₂x⟩) hT'R₁) (hC'c.trans hS hL (red hc))

/-- A type of K₁ definitionally equal to a type that 𝒜₁ reads as a refinement by at least one
class is definitionally equal to the refinement, at a well-formed level and by the same classes,
of a record type of the universe at that level (the typed reduct of a refinement). -/
theorem AlgRefs.sound_ktype (hk : k1 = true) {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    {r : Name} (hr : E'.KGRef E'.rules r) {l : Level} {A R : Term} {cs : List Name}
    (h : AlgRefs E' W r l A R cs) (hcs : cs ≠ []) {X : Term}
    (hX : KType E' E'.rules U k1 Γ X) (hXA : E.rules.DefEq X A) :
    ∃ lx R₁ w₁, lx.WF U ∧ R₁.IsRecTy w₁ ∧ E.rules.DefEq X (Term.mkRefs r lx R₁ cs) ∧
      Chk E' E'.rules U k1 Γ R₁ (Term.sort (.succ lx)) ∧ E.rules.DefEq R₁ R := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  cases h with
  | base => exact absurd rfl hcs
  | @step A A₁ c R l' C cs hn hl' hc _ h₁ =>
    obtain ⟨l₂, T', C', hl₂, hl₂wf, hXr, hT'A₁, hC'c, hT', -⟩ :=
      KType.ref_of_defEq hW h₀ hK hB hI hΓ hX
        (hXA.trans hS hL (RuleSet.DefEq.of_redStar (W.red hn))) hr
    obtain ⟨R₁, w₁, hR₁, hT'R₁, hR₁c, hR₁R⟩ := AlgRefs.sound hW h₀ hK hB hI hk hΓ hr h₁ hl₂wf
      (Setoid.trans hl₂ hl') hT' hT'A₁
    refine ⟨l₂, R₁, w₁, hl₂wf, hR₁, hXr.trans hS hL ?_, hR₁c, hR₁R⟩
    exact RuleSet.DefEq.app (RuleSet.DefEq.app (RuleSet.DefEq.refl _) hT'R₁)
      (hC'c.trans hS hL (RuleSet.DefEq.of_redStar (W.red hc)))

/-! ### Soundness of the readings

The readings `AlgNe` and `AlgUniv` of 𝒜₁ carry the weak-head normal forms they are read through,
so they are sound for K₁ by induction on the reading, without a normalization hypothesis. -/

omit hK hB hI in
/-- The record type under the singleton layers of a type of K₁ (`SingOver`) is the record type
that 𝒜₁ reads (`AlgRecOf`) for a definitionally equal type. A singleton former has no rules, so
a singleton is not a record type, and definitionally equal singletons are over definitionally
equal types. -/
theorem AlgRecOf.singOver_conv {Γ : Ctx} {G : Prop} {C₀ R₀ : Term}
    (h : AlgRecOf E' W C₀ R₀) :
    ∀ {C R : Term} {w : Level}, SingOver E' E'.rules U k1 Γ G R C → R.IsRecTy w →
      E'.rules.DefEq C C₀ → E'.rules.DefEq R R₀ := by
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have red : ∀ {t w : Term}, W.nf t w → E'.rules.DefEq t w :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mp (RuleSet.DefEq.of_redStar (W.red h))
  have sing_ne : ∀ {s : Name} {l : Level} {T b R : Term} {w : Level}, E'.KGSing E'.rules s →
      R.IsRecTy w → ¬ E'.rules.DefEq (mkSing s l T b) R := by
    intro s l T b R w hs hR
    obtain ⟨hd, hhd, rfl | ⟨l', rfl⟩⟩ := RuleSet.DefEq.head?_isRecTy hR <;>
      exact RuleSet.DefEq.mkSing_ne_former hs.arity hhd nofun nofun
  induction h with
  | base hn hR₀ =>
    intro C R w hover hR hC
    cases hover with
    | here hCR => exact (hCR.symm.trans hS' hL' hC).trans hS' hL' (red hn)
    | layer _ hCs hs _ _ _ _ =>
      exact absurd ((hCs.symm.trans hS' hL' hC).trans hS' hL' (red hn)) (sing_ne hs hR₀)
  | step hn hs₀ _ ih =>
    intro C R w hover hR hC
    cases hover with
    | here hCR =>
      exact absurd (((red hn).symm.trans hS' hL' hC.symm).trans hS' hL' hCR) (sing_ne hs₀ hR)
    | layer _ hCs hs _ _ _ hover' =>
      exact ih hover' hR (RuleSet.DefEq.mkSing_inj hs.arity hs₀.arity
        ((hCs.symm.trans hS' hL' hC).trans hS' hL' (red hn))).1

omit hK hB hI in
/-- The principal type that Kᵢ infers for a neutral term (`PInf`) is the type that 𝒜ᵢ reads
(`AlgNe`) for a weak-head neutral definitionally equal to the erasure of the term, when the
erasure has no weak-head step and the context of Kᵢ reads the algorithmic context. The proof
follows the spine, as `AlgNe.conv` does, and uses no normal form other than those of the
reading. -/
theorem AlgNe.pinf_conv {Γₐ Γ : Ctx} (hrel : Alg.CtxRel E.rules Γₐ Γ) {n C : Term}
    (h : AlgNe E' W k1 Γₐ n C) :
    ∀ {t P : Term}, PInf E' E'.rules U k1 Γ t P → E.rules.Whnf t.erase → E.rules.Whnf n →
      E.rules.DefEq t.erase n → E.rules.DefEq P C := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hWS : E.rules.WHShape := Env.rules_whShape E
  have toK : ∀ {a b : Term}, E.rules.DefEq a b → E'.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mp h
  have toE : ∀ {a b : Term}, E'.rules.DefEq a b → E.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mpr h
  have red : ∀ {t w : Term}, W.nf t w → E.rules.DefEq t w :=
    fun h ↦ RuleSet.DefEq.of_redStar (W.red h)
  have er : ∀ t : Term, E.rules.DefEq t t.erase := RuleSet.DefEq.erase
  induction h with
  | bvar hl =>
    intro t P hP ht hn hd
    obtain ⟨hf, ha, -⟩ := RuleSet.Rigid.join (ht.rigid hWS) (hn.rigid hWS) hd
    cases hP with
    | var hl' =>
      cases (show _ = _ from ha)
      obtain ⟨A', hA', hA'A⟩ := hrel.lookup hl
      cases Ctx.Lookup.unique hl' hA'
      exact hA'A
    | _ => exact absurd hf (by simp [Term.formIdx, Term.erase])
  | @const c ls m A hc hno =>
    intro t P hP ht hn hd
    obtain ⟨hf, ha, -⟩ := RuleSet.Rigid.join (ht.rigid hWS) (hn.rigid hWS) hd
    cases hP with
    | @const c' ls' m' A' hc' _ _ _ =>
      obtain ⟨rfl, hls⟩ : c' = c ∧ Pointwise (· ≈ ·) ls' ls := ha
      rw [hc] at hc'
      cases hc'
      exact (RuleSet.DefEq.of_lequiv (Term.LEquiv.instL_congr_subst hls A)).trans hS hL (er _)
    | @cls C₁ cls₁ hk hcls =>
      obtain ⟨rfl, hls⟩ : C₁ = c ∧ Pointwise (· ≈ ·) [] ls := ha
      exact absurd ⟨hk, List.eq_nil_of_length_eq_zero hls.1.symm, _, hcls⟩ hno
    | _ => exact absurd hf (by simp [Term.formIdx, Term.erase])
  | @cls C₀ cls₀ hk hcls =>
    intro t P hP ht hn hd
    obtain ⟨hf, ha, -⟩ := RuleSet.Rigid.join (ht.rigid hWS) (hn.rigid hWS) hd
    cases hP with
    | @const c' ls' m' A' _ _ _ hno' =>
      obtain ⟨rfl, -⟩ : c' = C₀ ∧ Pointwise (· ≈ ·) ls' [] := ha
      exact absurd hcls (hno' hk _)
    | @cls C₁ cls₁ _ hcls' =>
      obtain ⟨rfl, -⟩ : C₁ = C₀ ∧ Pointwise (· ≈ ·) ([] : List Level) [] := ha
      rw [hcls'.unique hcls]
      exact RuleSet.DefEq.refl _
    | _ => exact absurd hf (by simp [Term.formIdx, Term.erase])
  | app _ hC ih =>
    intro t P hP ht hn hd
    obtain ⟨hf, -, hc⟩ := RuleSet.Rigid.join (ht.rigid hWS) (hn.rigid hWS) hd
    cases hP with
    | app hf' hCf _ _ =>
      simp only [Term.erase, Term.comps, List.forall₂_cons, List.forall₂_nil_left_iff,
        and_true] at hc
      have hCC := ih hf' (fun u hu ↦ ht _ (.app hu)) (fun u hu ↦ hn _ (.app hu)) hc.1
      have hpi := ((toE hCf).symm.trans hS hL hCC).trans hS hL (red hC)
      exact RuleSet.DefEq.inst (RuleSet.DefEq.pi_inj hpi).2
        ((er (ann _ _)).trans hS hL hc.2) 0
    | _ => exact absurd hf (by simp [Term.formIdx, Term.erase])
  | fst _ hC ih =>
    intro t P hP ht hn hd
    obtain ⟨hf, -, hc⟩ := RuleSet.Rigid.join (ht.rigid hWS) (hn.rigid hWS) hd
    cases hP with
    | fst hp hCp _ =>
      simp only [Term.erase, Term.comps, List.forall₂_cons, List.forall₂_nil_left_iff,
        and_true] at hc
      have hCC := ih hp (fun u hu ↦ ht _ (.fst hu)) (fun u hu ↦ hn _ (.fst hu)) hc
      exact (RuleSet.DefEq.sigma_inj
        (((toE hCp).symm.trans hS hL hCC).trans hS hL (red hC))).1
    | _ => exact absurd hf (by simp [Term.formIdx, Term.erase])
  | snd _ hC ih =>
    intro t P hP ht hn hd
    obtain ⟨hf, -, hc⟩ := RuleSet.Rigid.join (ht.rigid hWS) (hn.rigid hWS) hd
    cases hP with
    | snd hp hCp _ =>
      simp only [Term.erase, Term.comps, List.forall₂_cons, List.forall₂_nil_left_iff,
        and_true] at hc
      have hCC := ih hp (fun u hu ↦ ht _ (.snd hu)) (fun u hu ↦ hn _ (.snd hu)) hc
      exact RuleSet.DefEq.inst (RuleSet.DefEq.sigma_inj
        (((toE hCp).symm.trans hS hL hCC).trans hS hL (red hC))).2
        (RuleSet.DefEq.fst ((er _).trans hS hL hc)) 0
    | _ => exact absurd hf (by simp [Term.formIdx, Term.erase])
  | @proj n₀ C₀ R A l _ hR hfld ih =>
    intro t P hP ht hn hd
    obtain ⟨hf, ha, hc⟩ := RuleSet.Rigid.join (ht.rigid hWS) (hn.rigid hWS) hd
    cases hP with
    | @proj r Cr R' A' l' w _ hr hover _ hR's hfld' =>
      obtain rfl : l' = l := ha
      simp only [Term.erase, Term.comps, List.forall₂_cons, List.forall₂_nil_left_iff,
        and_true] at hc
      have hCC := ih hr (fun u hu ↦ ht _ (.proj hu)) (fun u hu ↦ hn _ (.proj hu)) hc
      obtain ⟨w₀, hRw₀⟩ := hR.isRecTy
      have hRR : E.rules.DefEq R' R := toE (hR.singOver_conv hW h₀ hover hR's (toK hCC))
      exact RuleSet.DefEq.recFieldType? ((er (ann _ _)).trans hS hL hc) hR's hRw₀ hRR hfld'
        hfld
    | _ => exact absurd hf (by simp [Term.formIdx, Term.erase])
  | jelim =>
    intro t P hP ht hn hd
    obtain ⟨hf, -, hc⟩ := RuleSet.Rigid.join (ht.rigid hWS) (hn.rigid hWS) hd
    cases hP with
    | jelim hinf =>
      cases hinf with
      | infJ _ _ _ _ _ _ _ =>
        simp only [Term.erase, Term.comps, List.forall₂_cons, List.forall₂_nil_left_iff,
          and_true] at hc
        exact RuleSet.DefEq.app (RuleSet.DefEq.app ((er _).trans hS hL hc.2.1)
          ((er _).trans hS hL hc.2.2.2.1)) ((er _).trans hS hL hc.2.2.2.2)
    | _ => exact absurd hf (by simp [Term.formIdx, Term.erase])

/-- The reading of the principal type of a weak-head neutral is sound (`thm:checking-sound`): a
type of Kᵢ definitionally equal to a weak-head neutral that 𝒜ᵢ reads is definitionally equal to
a term that infers, in Kᵢ, a type definitionally equal to the type read. The typed reduct of
the type at a common reduct (`lem:checking-typed-reducts`) has an erasure without weak-head
step, of the form of a neutral; it has a principal type (`Inf.principal_ne_sort`), which is the
type read (`AlgNe.pinf_conv`). No normal form is computed. -/
theorem AlgNe.sound {Γₐ Γ : Ctx} (hrel : Alg.CtxRel E.rules Γₐ Γ)
    (hΓ : KWfCtx E' E'.rules U k1 Γ) {n C X : Term} (h : AlgNe E' W k1 Γₐ n C)
    (hn : E.rules.Whnf n) (hX : KType E' E'.rules U k1 Γ X) (hXn : E.rules.DefEq X n) :
    ∃ t Ct, Inf E' E'.rules U k1 Γ t Ct ∧ E'.rules.DefEq t X ∧ E.rules.DefEq Ct C := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hWS : E.rules.WHShape := Env.rules_whShape E
  obtain ⟨u, v, hu, hv, huv⟩ := (RuleSet.DefEq.erase X).symm.trans hS hL hXn
  have huw : E.rules.Whnf u := (hn.redStar hWS hv).lequiv hL huv
  have hfu : u.formIdx = n.formIdx := huv.comps.1.trans (hn.rigid hWS v hv).1.symm
  have hne : u.IsNeForm := h.isNeForm.of_formIdx hfu.symm
  have hna : ∀ a A, u ≠ ann a A := by
    refine Term.not_ann_of_formIdx fun h13 ↦ ?_
    simp only [Term.IsNeForm, List.mem_cons, List.not_mem_nil, or_false] at hne
    omega
  obtain ⟨X', ⟨D, ℓ, hD, hDℓ⟩, hX'X, hX'e, -⟩ := KType.typedReduct hW h₀ hK hB hI hΓ hX hu
  have hw : E.rules.Whnf X'.erase := by
    rw [hX'e]
    exact huw.redStar hWS (RuleSet.RedStar.erase u)
  have hne' : X'.erase.IsNe = true := by
    rw [hX'e]
    exact (hne.of_formIdx (Term.formIdx_erase hna).symm).isNe
  obtain ⟨t', P, _, ht', hPI, -, -⟩ :=
    Inf.principal_ne_sort h₀.wf.closedTypes hS' hL' hD hDℓ hw hne'
  have hd : E.rules.DefEq t'.erase n := by
    rw [ht', hX'e]
    exact ((RuleSet.DefEq.erase u).symm.trans hS hL (RuleSet.DefEq.of_lequiv huv)).trans hS hL
      (RuleSet.DefEq.of_redStar hv).symm
  exact ⟨t', P, hPI.inf hS' hL', (RuleSet.DefEq.of_erase_eq ht').trans hS' hL' hX'X,
    h.pinf_conv hW h₀ hrel hPI (ht' ▸ hw) hn hd⟩

/-- The reading of the universe of a type is sound (`thm:checking-sound`, for the universe of
the type of an extra field in `A-Rec-I`): a type of Kᵢ definitionally equal to a type that 𝒜ᵢ
reads at a universe is definitionally equal to a type that Kᵢ forms at a universe below it. By
induction on the reading: each weak-head normal form of the reading is read as a typed reduct
(`lem:checking-typed-reducts`), and a weak-head neutral by its principal type (`AlgNe.sound`).
No normal form is computed. -/
theorem AlgUniv.sound (hWh : ∀ {t w : Term}, W.nf t w → E.rules.Whnf w) {Γₐ : Ctx} {T : Term}
    {u : Level} (h : AlgUniv E' W k1 Γₐ T u) :
    ∀ {Γ : Ctx} {X : Term}, Alg.CtxRel E.rules Γₐ Γ → KWfCtx E' E'.rules U k1 Γ →
      KType E' E'.rules U k1 Γ X → E.rules.DefEq X T →
      ∃ T₁ UT u₁, E'.rules.DefEq T₁ X ∧ Inf E' E'.rules U k1 Γ T₁ UT ∧
        E'.TypeSort E'.rules U k1 UT u₁ ∧ u₁ ≤ u := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have toK : ∀ {a b : Term}, E.rules.DefEq a b → E'.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mp h
  have red : ∀ {t w : Term}, W.nf t w → E.rules.DefEq t w :=
    fun h ↦ RuleSet.DefEq.of_redStar (W.red h)
  induction h with
  | sort hn =>
    intro Γ X _ hΓ hX hXT
    obtain ⟨m, hm, hmℓ, hXm⟩ :=
      KType.sort_of_defEq hW h₀ hK hB hI hΓ hX (hXT.trans hS hL (red hn))
    exact ⟨Term.sort m, _, _, (toK hXm).symm, .sort hm, .sort (RuleSet.DefEq.refl _) hm,
      Level.succ_le_succ (Level.Equiv.le hmℓ)⟩
  | pi hn _ _ ihA ihB =>
    intro Γ X hrel hΓ hX hXT
    obtain ⟨A', B', hK', hXpi, hA'A, hB'B⟩ :=
      KType.pi_of_defEq hW h₀ hK hB hI hΓ hX (hXT.trans hS hL (red hn))
    obtain ⟨hKA', hKB'⟩ := hK'.pi_inv
    obtain ⟨TA, UA, v₁, hTA, hTAi, hUA, hv₁⟩ := ihA hrel hΓ hKA' hA'A
    obtain ⟨TB, UB, v₂, hTB, hTBi, hUB, hv₂⟩ :=
      ihB (.cons hA'A hrel) (hΓ.cons hKA') hKB' hB'B
    obtain ⟨UB', hTBi', hUB'⟩ := Inf.ctxConv₀ hS' hL' hTBi hTA.symm
    exact ⟨Term.pi TA TB, _, _, (RuleSet.DefEq.pi hTA hTB).trans hS' hL' (toK hXpi).symm,
      .piF hTAi hUA hTBi' (hUB.defEq_left hS' hL' hUB'),
      .sort (RuleSet.DefEq.refl _) ⟨hUA.levelWF, hUB.levelWF⟩, Level.imax_le_imax hv₁ hv₂⟩
  | sigma hn _ _ ihA ihB =>
    intro Γ X hrel hΓ hX hXT
    obtain ⟨A', B', ⟨D₀, -, hD₀, -⟩, hXsig, hA'A, hB'B⟩ :=
      KType.sigma_of_defEq hW h₀ hK hB hI hΓ hX (hXT.trans hS hL (red hn))
    obtain ⟨hKA', hKB', -⟩ := Inf.sigma_inv hD₀
    obtain ⟨TA, UA, v₁, hTA, hTAi, hUA, hv₁⟩ := ihA hrel hΓ hKA' hA'A
    obtain ⟨TB, UB, v₂, hTB, hTBi, hUB, hv₂⟩ :=
      ihB (.cons hA'A hrel) (hΓ.cons hKA') hKB' hB'B
    obtain ⟨UB', hTBi', hUB'⟩ := Inf.ctxConv₀ hS' hL' hTBi hTA.symm
    exact ⟨Term.sigma TA TB, _, _,
      (RuleSet.DefEq.sigma hTA hTB).trans hS' hL' (toK hXsig).symm,
      .sigmaF hTAi hUA hTBi' (hUB.defEq_left hS' hL' hUB'),
      .sort (RuleSet.DefEq.refl _) ⟨hUA.levelWF, hUB.levelWF⟩, Level.max_le_max hv₁ hv₂⟩
  | ident hn =>
    intro Γ X _ hΓ hX hXT
    obtain ⟨A', a', b', ⟨D₁, -, hD₁, -⟩, hXid, -, -, -⟩ :=
      KType.ident_of_defEq hW h₀ hK hB hI hΓ hX (hXT.trans hS hL (red hn))
    cases hD₁ with
    | idF hA hC ha hb =>
      exact ⟨Term.ident A' a' b', _, _, (toK hXid).symm, .idF hA hC ha hb,
        .sort (RuleSet.DefEq.refl _) trivial, le_rfl⟩
  | recTy hn hR =>
    intro Γ X _ hΓ hX hXT
    have hXR := hXT.trans hS hL (red hn)
    obtain ⟨w', fs, hXR', hinf⟩ := KType.recTy_of_defEq hW h₀ hK hB hI hΓ hX hXR hR
    have hR' := Inf.mkRecTy_isRecTy hinf
    obtain ⟨hw, -⟩ := RuleSet.DefEq.isRecTy_inj hR' hR (hXR'.symm.trans hS hL hXR)
    exact ⟨mkRecTy w' fs, _, _, (toK hXR').symm, hinf,
      .sort (RuleSet.DefEq.refl _) (Inf.recTy_wf hR' hinf : w'.WF U),
      Level.succ_le_succ (Level.succ_le_succ (Level.Equiv.le hw))⟩
  | ne hn hne hs =>
    intro Γ X hrel hΓ hX hXT
    obtain ⟨t, Ct, ht, htX, hCt⟩ := hne.sound hW h₀ hK hB hI hrel hΓ (hWh hn) hX
      (hXT.trans hS hL (red hn))
    obtain ⟨m, hm, hmu⟩ :=
      AlgSort.typeSort hW h₀ hK hB hI hΓ (Inf.valid hE hK hS' hL' hΓ ht) hCt hs
    exact ⟨t, Ct, m, htX, ht, hm, Level.Equiv.le hmu⟩

/-- `thm:checking-sound`: over an environment `E'` annotating a well-formed environment `E`, with
a strategy reducing over `E`, the judgments of 𝒜ᵢ are sound for Kᵢ. `A-Rec-Sub` reads narrowing
along the embedding of labels (`KType.recTel_narrow`), and `A-Ref-Sub` the typed reduct of a
refinement (`AlgRefs.sound_ktype`). `A-Class-Var` and `A-Rec-I` for an extra field read the
principal type of a weak-head neutral and the universe of a type, soundly (`AlgNe.sound`,
`AlgUniv.sound`); they use that the normal forms of the strategy are weak-head normal forms
(`hWh`). The statement carries no normalization hypothesis. -/
theorem Alg.sound (hWh : ∀ {t w : Term}, W.nf t w → E.rules.Whnf w) {j : KJudgment}
    (h : Alg E' W U k1 j) : Alg.SoundMotive E' E.rules U k1 j := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have toK : ∀ {a b : Term}, E.rules.DefEq a b → E'.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mp h
  have toE : ∀ {a b : Term}, E'.rules.DefEq a b → E.rules.DefEq a b :=
    fun h ↦ (Env.AnnotatedBy.defEq hW h₀).mpr h
  have red : ∀ {t w : Term}, W.nf t w → E.rules.DefEq t w :=
    fun h ↦ RuleSet.DefEq.of_redStar (W.red h)
  have er : ∀ t : Term, E.rules.DefEq t t.erase := RuleSet.DefEq.erase
  have valid : ∀ {Γ : Ctx} {a A : Term}, KWfCtx E' E'.rules U k1 Γ →
      Inf E' E'.rules U k1 Γ a A → KType E' E'.rules U k1 Γ A :=
    fun hΓ h ↦ Inf.valid hE hK hS' hL' hΓ h
  have srt := @AlgSort.typeSort U k1 E' E hW h₀ hK hB hI W
  have graph : ∀ {Y B : Term}, E.rules.DefEq Y B → AlgGraph E' W B →
      E'.IsGraphType E'.rules Y := by
    rintro Y B hYB (⟨c, ls, as, hn, hc⟩ | ⟨R, w, hn, hR⟩)
    · exact .kgConst (toK (hYB.trans hS hL (red hn))) hc
    · exact .recTy (toK (hYB.trans hS hL (red hn))) hR
  have jt : ∀ {Y B : Term}, E.rules.DefEq Y B → AlgJoinTarget E' W B →
      E'.IsJoinTarget E'.rules Y :=
    fun hYB hg ↦ (hg.sound hS' hL' toK).defEq_left hS' hL' (toK hYB)
  induction h with
  | var hl =>
    intro Γ hΓe _
    subst hΓe
    obtain ⟨A, hA, rfl⟩ := Ctx.Lookup.of_map_erase hl
    exact ⟨A, .var hA, er A⟩
  | sort hℓ => intro Γ _ _; exact ⟨_, .sort hℓ, RuleSet.DefEq.refl _⟩
  | const hc hlen hls => intro Γ _ _; exact ⟨_, .const hc hlen hls, er _⟩
  | @piF Γₐ A B C₁ C₂ ℓ₁ ℓ₂ _ hC₁ _ hC₂ ihA ihB =>
    intro Γ hΓe hΓ
    obtain ⟨D₁, hD₁, hD₁e⟩ := ihA Γ hΓe hΓ
    obtain ⟨m₁, hT₁, hm₁e⟩ := srt hΓ (valid hΓ hD₁) hD₁e hC₁
    have hAK : KType E' E'.rules U k1 Γ A := ⟨D₁, m₁, hD₁, hT₁⟩
    obtain ⟨D₂, hD₂, hD₂e⟩ := ihB (A :: Γ) (by simp [hΓe]) (hΓ.cons hAK)
    obtain ⟨m₂, hT₂, hm₂e⟩ := srt (hΓ.cons hAK) (valid (hΓ.cons hAK) hD₂) hD₂e hC₂
    exact ⟨_, .piF hD₁ hT₁ hD₂ hT₂, RuleSet.DefEq.sort (Level.imax_congr hm₁e hm₂e)⟩
  | @sigmaF Γₐ A B C₁ C₂ ℓ₁ ℓ₂ _ hC₁ _ hC₂ ihA ihB =>
    intro Γ hΓe hΓ
    obtain ⟨D₁, hD₁, hD₁e⟩ := ihA Γ hΓe hΓ
    obtain ⟨m₁, hT₁, hm₁e⟩ := srt hΓ (valid hΓ hD₁) hD₁e hC₁
    have hAK : KType E' E'.rules U k1 Γ A := ⟨D₁, m₁, hD₁, hT₁⟩
    obtain ⟨D₂, hD₂, hD₂e⟩ := ihB (A :: Γ) (by simp [hΓe]) (hΓ.cons hAK)
    obtain ⟨m₂, hT₂, hm₂e⟩ := srt (hΓ.cons hAK) (valid (hΓ.cons hAK) hD₂) hD₂e hC₂
    exact ⟨_, .sigmaF hD₁ hT₁ hD₂ hT₂, RuleSet.DefEq.sort (Level.max_congr hm₁e hm₂e)⟩
  | @infLam Γₐ A b B C ℓ _ hC _ ihA ihb =>
    intro Γ hΓe hΓ
    obtain ⟨D, hD, hDe⟩ := ihA Γ hΓe hΓ
    obtain ⟨m, hT, -⟩ := srt hΓ (valid hΓ hD) hDe hC
    obtain ⟨Bk, hBk, hBke⟩ := ihb (A :: Γ) (by simp [hΓe]) (hΓ.cons ⟨D, m, hD, hT⟩)
    exact ⟨_, .infLam hD hT hBk, RuleSet.DefEq.pi (er A) hBke⟩
  | @infApp Γₐ f a C A B _ hC _ ihf iha =>
    intro Γ hΓe hΓ
    obtain ⟨Ck, hCk, hCke⟩ := ihf Γ hΓe hΓ
    obtain ⟨A₁, B₁, hP, hCP, hA₁, hB₁⟩ := KType.pi_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hCk) (hCke.trans hS hL (red hC))
    obtain ⟨ℓ, hPℓ⟩ := KType.pi_sort hP
    obtain ⟨hA₁K, -, -⟩ := Inf.pi_inv hPℓ
    have ha := iha Γ hΓe hΓ A₁ hA₁K hA₁
    exact ⟨_, .infApp hCk (toK hCP) hPℓ ha,
      RuleSet.DefEq.inst hB₁ (er (ann a A₁) : E.rules.DefEq (ann a A₁) a.erase) 0⟩
  | @infFst Γₐ p C A B _ hC ihp =>
    intro Γ hΓe hΓ
    obtain ⟨Ck, hCk, hCke⟩ := ihp Γ hΓe hΓ
    obtain ⟨A₁, B₁, hP, hCP, hA₁, -⟩ := KType.sigma_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hCk) (hCke.trans hS hL (red hC))
    obtain ⟨ℓ, hPℓ⟩ := KType.sigma_sort hP
    exact ⟨_, .infFst hCk (toK hCP) hPℓ, hA₁⟩
  | @infSnd Γₐ p C A B _ hC ihp =>
    intro Γ hΓe hΓ
    obtain ⟨Ck, hCk, hCke⟩ := ihp Γ hΓe hΓ
    obtain ⟨A₁, B₁, hP, hCP, -, hB₁⟩ := KType.sigma_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hCk) (hCke.trans hS hL (red hC))
    obtain ⟨ℓ, hPℓ⟩ := KType.sigma_sort hP
    exact ⟨_, .infSnd hCk (toK hCP) hPℓ,
      RuleSet.DefEq.inst hB₁ (er (fst p) : E.rules.DefEq (fst p) (fst p.erase)) 0⟩
  | @idF Γₐ A a b C ℓ _ hC _ _ ihA iha ihb =>
    intro Γ hΓe hΓ
    obtain ⟨D, hD, hDe⟩ := ihA Γ hΓe hΓ
    obtain ⟨m, hT, -⟩ := srt hΓ (valid hΓ hD) hDe hC
    have hAK : KType E' E'.rules U k1 Γ A := ⟨D, m, hD, hT⟩
    exact ⟨_, .idF hD hT (iha Γ hΓe hΓ A hAK (er A)) (ihb Γ hΓe hΓ A hAK (er A)),
      RuleSet.DefEq.refl _⟩
  | @infJ Γₐ a C d b p T A T₁ T₂ T₃ A' a' y' v _ hT hT₁ hT₂ hT₃ hA'A hy' _ ha' _ _ _
      ihC iha ihd ihb ihp =>
    intro Γ hΓe hΓ
    obtain ⟨Tk, hTk, hTke⟩ := ihC Γ hΓe hΓ
    obtain ⟨Ak, Bk, hP, -, hAk, hBk⟩ := KType.pi_of_defEq hW h₀ hK hB hI hΓ
      (Inf.valid hE hK hS' hL' hΓ hTk) (hTke.trans hS hL (red hT))
    obtain ⟨ℓP, hPℓ⟩ := KType.pi_sort hP
    obtain ⟨hAkK, hBkK, -⟩ := Inf.pi_inv hPℓ
    have hΓA := hΓ.cons hAkK
    obtain ⟨Ik, Sk, hQ, -, -, hSk⟩ := KType.pi_of_defEq hW h₀ hK hB hI hΓA hBkK
      (hBk.trans hS hL (red hT₁))
    obtain ⟨ℓQ, hQℓ⟩ := KType.pi_sort hQ
    obtain ⟨hIkK, hSkK, -⟩ := Inf.pi_inv hQℓ
    obtain ⟨v', hv, hv'e, -⟩ := KType.sort_of_defEq hW h₀ hK hB hI (hΓA.cons hIkK) hSkK
      (hSk.trans hS hL (red hT₃))
    have haK := iha Γ hΓe hΓ Ak hAkK hAk
    have hAl : KType E' E'.rules U k1 (Ak :: Γ) Ak.lift := KType.weaken₀ hE hAkK _
    have hal : Chk E' E'.rules U k1 (Ak :: Γ) a.lift Ak.lift := Bidir.weakenAt hE haK .zero
    have hvar : Chk E' E'.rules U k1 (Ak :: Γ) (bvar 0) Ak.lift := Inf.chk_self (.var .zero) hAl
    have hM : KType E' E'.rules U k1 Γ
        (Term.pi Ak (Term.pi (Term.ident Ak.lift a.lift (bvar 0)) (Term.sort v'))) :=
      KType.pi hAkK (KType.pi (KType.ident hAl hal hvar) (KType.sort hv))
    obtain ⟨ℓM, hMℓ⟩ := KType.pi_sort hM
    have hTM : E.rules.DefEq Tk
        (Term.pi Ak (Term.pi (Term.ident Ak.lift a.lift (bvar 0)) (Term.sort v'))) := by
      refine (hTke.trans hS hL (red hT)).trans hS hL (RuleSet.DefEq.pi hAk.symm ?_)
      refine (red hT₁).trans hS hL (RuleSet.DefEq.pi ((red hT₂).trans hS hL
        (RuleSet.DefEq.ident ?_ ?_ hy'))
        ((red hT₃).trans hS hL (RuleSet.DefEq.sort (Setoid.symm hv'e))))
      · exact hA'A.trans hS hL (RuleSet.DefEq.liftN hAk.symm 1 0)
      · exact ha'.trans hS hL (RuleSet.DefEq.liftN (er a).symm 1 0)
    have hrefl : Chk E' E'.rules U k1 Γ (refl a) (Term.ident Ak a a) := by
      obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ⟩ := hAkK.ident haK haK
      exact .chkRefl hD₀ hD₀ℓ (RuleSet.DefEq.refl _) (hAkK.ident haK haK).ident_sort haK
        (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _)
    have hdT := Inf.jMotive_app hS' hL' hTk (toK hTM) hMℓ haK hrefl
    have hdK := ihd Γ hΓe hΓ _ hdT (er _)
    have hbK := ihb Γ hΓe hΓ Ak hAkK hAk
    have hpK := ihp Γ hΓe hΓ (Term.ident Ak a b) (hAkK.ident haK hbK)
      (RuleSet.DefEq.ident hAk (er a) (er b))
    exact ⟨_, .infJ hTk (toK hTM) hMℓ haK hdK hbK hpK, er _⟩
  | @infAnn Γₐ a A C ℓ _ hC _ ihA iha =>
    intro Γ hΓe hΓ
    obtain ⟨D, hD, hDe⟩ := ihA Γ hΓe hΓ
    obtain ⟨m, hT, -⟩ := srt hΓ (valid hΓ hD) hDe hC
    have ha := iha Γ hΓe hΓ A ⟨D, m, hD, hT⟩ (er A)
    exact ⟨A, .infAnn hD hT ha, er A⟩
  | @chkLam Γₐ A b C A' B D ℓ hC _ hD hAA' _ ihA ihb =>
    intro Γ hΓe hΓ X hX hXC
    obtain ⟨Dk, hDk, hDke⟩ := ihA Γ hΓe hΓ
    obtain ⟨m, hDℓ, -⟩ := srt hΓ (valid hΓ hDk) hDke hD
    obtain ⟨A₁, B₁, hP', hXP, hA₁, hB₁⟩ := KType.pi_of_defEq hW h₀ hK hB hI hΓ hX
      (hXC.trans hS hL (red hC))
    obtain ⟨ℓP, hPℓ⟩ := KType.pi_sort hP'
    obtain ⟨-, hB₁K, -⟩ := Inf.pi_inv hPℓ
    obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ⟩ := hX
    have hAA₁ : E.rules.DefEq A A₁ := ((er A).trans hS hL hAA').trans hS hL hA₁.symm
    have hB₁' : KType E' E'.rules U k1 (A :: Γ) B₁ := KType.ctxConv₀ hS' hL' hB₁K (toK hAA₁.symm)
    have hb := ihb (A :: Γ) (by simp [hΓe]) (hΓ.cons ⟨Dk, m, hDk, hDℓ⟩) B₁ hB₁' hB₁
    exact .chkLam hD₀ hD₀ℓ (toK hXP) hPℓ hDk hDℓ (toK hAA₁) hb
  | @chkPair Γₐ a b C A B hC _ _ iha ihb =>
    intro Γ hΓe hΓ X hX hXC
    obtain ⟨A₁, B₁, hP', hXP, hA₁, hB₁⟩ := KType.sigma_of_defEq hW h₀ hK hB hI hΓ hX
      (hXC.trans hS hL (red hC))
    obtain ⟨ℓP, hPℓ⟩ := KType.sigma_sort hP'
    obtain ⟨hA₁K, hB₁K, -⟩ := Inf.sigma_inv hPℓ
    obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ⟩ := hX
    have ha := iha Γ hΓe hΓ A₁ hA₁K hA₁
    have hBa : KType E' E'.rules U k1 Γ (B₁.inst (ann a A₁)) :=
      KType.subst₀ hE hB₁K (Chk.inf_ann ha)
    have hb := ihb Γ hΓe hΓ _ hBa
      (RuleSet.DefEq.inst hB₁ (er (ann a A₁) : E.rules.DefEq (ann a A₁) a.erase) 0)
    exact .chkPair hD₀ hD₀ℓ (toK hXP) hPℓ ha hb
  | @chkRefl Γₐ a C A x y hC _ hxa hay iha =>
    intro Γ hΓe hΓ X hX hXC
    obtain ⟨A₁, x₁, y₁, hP', hXP, hA₁, hx₁, hy₁⟩ := KType.ident_of_defEq hW h₀ hK hB hI hΓ hX
      (hXC.trans hS hL (red hC))
    have hPℓ := KType.ident_sort hP'
    obtain ⟨hA₁K, -, -, -⟩ := Inf.ident_inv hPℓ
    obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ⟩ := hX
    have ha := iha Γ hΓe hΓ A₁ hA₁K hA₁
    have hx : E.rules.DefEq x₁ a := (hx₁.trans hS hL hxa).trans hS hL (er a).symm
    have hy : E.rules.DefEq a y₁ := ((er a).trans hS hL hay).trans hS hL hy₁.symm
    exact .chkRefl hD₀ hD₀ℓ (toK hXP) hPℓ ha (toK hx) (toK hy)
  | @chkSub Γₐ a A B _ _ iha ihs =>
    intro Γ hΓe hΓ X hX hXB
    obtain ⟨Ak, hAk, hAke⟩ := iha Γ hΓe hΓ
    have hsub := ihs Γ (hΓe ▸ Alg.CtxRel.of_erase Γ) hΓ Ak X (valid hΓ hAk) hX hAke hXB
    obtain ⟨D₀, ℓ₀, hD₀, hD₀ℓ⟩ := hX
    exact .chkSub hD₀ hD₀ℓ hAk hsub
  | subConv hAB =>
    intro Γ _ _ X Y _ _ hXA hYB
    exact .subConv (toK ((hXA.trans hS hL hAB).trans hS hL hYB.symm))
  | subCum hA₀ hB₀ hmn =>
    intro Γ _ hΓ X Y hX hY hXA hYB
    obtain ⟨m', hm', hm'e, hXm⟩ := KType.sort_of_defEq hW h₀ hK hB hI hΓ hX
      (hXA.trans hS hL (red hA₀))
    obtain ⟨n', hn', hn'e, hYn⟩ := KType.sort_of_defEq hW h₀ hK hB hI hΓ hY
      (hYB.trans hS hL (red hB₀))
    exact .subCum (toK hXm) (toK hYn) (((Level.CumLe.of_equiv hm'e).trans hmn).trans
      (Level.CumLe.of_equiv (Setoid.symm hn'e))) hm' hn'
  | @subPi Γₐ A B A₁ B₁ A₂ B₂ hk hA₀ hB₀ h12 _ ih =>
    intro Γ hrel hΓ X Y hX hY hXA hYB
    obtain ⟨P₁, Q₁, hP', hXP, hP₁, hQ₁⟩ := KType.pi_of_defEq hW h₀ hK hB hI hΓ hX
      (hXA.trans hS hL (red hA₀))
    obtain ⟨P₂, Q₂, hP'', hYP, hP₂, hQ₂⟩ := KType.pi_of_defEq hW h₀ hK hB hI hΓ hY
      (hYB.trans hS hL (red hB₀))
    obtain ⟨ℓ, hPℓ⟩ := KType.pi_sort hP'
    obtain ⟨ℓ', hPℓ'⟩ := KType.pi_sort hP''
    obtain ⟨-, hQ₁K, -⟩ := Inf.pi_inv hPℓ
    obtain ⟨hP₂K, hQ₂K, -⟩ := Inf.pi_inv hPℓ'
    have h12' : E.rules.DefEq P₁ P₂ := (hP₁.trans hS hL h12).trans hS hL hP₂.symm
    have hQ₁' : KType E' E'.rules U k1 (P₂ :: Γ) Q₁ := KType.ctxConv₀ hS' hL' hQ₁K (toK h12')
    have hs := ih (P₂ :: Γ) (.cons hP₂ hrel) (hΓ.cons hP₂K) Q₁ Q₂ hQ₁' hQ₂K hQ₁ hQ₂
    exact .subPi hk (toK hXP) (toK hYP) hPℓ hPℓ' (toK h12') hs
  | @chkSing Γₐ a C T b s l hk hn hs _ hab ih =>
    intro Γ hΓe hΓ X hX hXC
    obtain ⟨l', T', b', hXs, hT'T, hb'b, hT', hb', hl'⟩ :=
      KType.sing_of_defEq hW h₀ hK hB hI hΓ hX (hXC.trans hS hL (red hn)) hs
    have ha := ih Γ hΓe hΓ T' (Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl') hT'T
    obtain ⟨D, ℓ, hD, hDℓ⟩ := hX
    have hb'a : E.rules.DefEq b' a := (hb'b.trans hS hL hab.symm).trans hS hL (er a).symm
    exact .chkSing hk hD hDℓ (toK (hXs.trans hS hL (RuleSet.DefEq.app (RuleSet.DefEq.refl _)
      hb'a))) hs hl' hT' ha
  | chkJoin hk hn hj hT _ ih =>
    intro Γ hΓe hΓ X hX hXC
    obtain ⟨l', A', B', hXj, hA', hB', hA'K, hB'K, hl'⟩ :=
      KType.join_of_defEq hW h₀ hK hB hI hΓ hX (hXC.trans hS hL (red hn)) hj
    obtain ⟨D, ℓ, hD, hDℓ⟩ := hX
    rcases hT with rfl | rfl
    · exact .chkJoin hk hD hDℓ (toK hXj) hj hl' hA'K hB'K (.inl rfl)
        (ih Γ hΓe hΓ A' (Chk.ktype_of_sort hS' hL' hA'K (RuleSet.DefEq.refl _) hl') hA')
    · exact .chkJoin hk hD hDℓ (toK hXj) hj hl' hA'K hB'K (.inr rfl)
        (ih Γ hΓe hΓ B' (Chk.ktype_of_sort hS' hL' hB'K (RuleSet.DefEq.refl _) hl') hB')
  | subClassEnt hk hA₀ hB₀ hc =>
    intro Γ _ _ X Y _ _ hXA hYB
    exact .subClassEnt hk (toK (hXA.trans hS hL (red hA₀))) (toK (hYB.trans hS hL (red hB₀))) hc
  | subClassSub hk hA₀ hB₀ hc =>
    intro Γ _ _ X Y _ _ hXA hYB
    exact .subClassSub hk (toK (hXA.trans hS hL (red hA₀))) (toK (hYB.trans hS hL (red hB₀))) hc
  | subJoinI hk hn hj hT _ ih =>
    intro Γ hrel hΓ X Y hX hY hXA hYB
    obtain ⟨l', A', B', hYj, hA', hB', hA'K, hB'K, hl'⟩ :=
      KType.join_of_defEq hW h₀ hK hB hI hΓ hY (hYB.trans hS hL (red hn)) hj
    rcases hT with rfl | rfl
    · exact .subJoinI hk (toK hYj) hj hl' hA'K hB'K (.inl rfl)
        (ih Γ hrel hΓ X A' hX (Chk.ktype_of_sort hS' hL' hA'K (RuleSet.DefEq.refl _) hl') hXA
          hA')
    · exact .subJoinI hk (toK hYj) hj hl' hA'K hB'K (.inr rfl)
        (ih Γ hrel hΓ X B' hX (Chk.ktype_of_sort hS' hL' hB'K (RuleSet.DefEq.refl _) hl') hXA
          hB')
  | subJoinL hk hnA hj hg _ _ ih₁ ih₂ =>
    intro Γ hrel hΓ X Y hX hY hXA hYB
    obtain ⟨l', A', B', hXj, hA', hB', hA'K, hB'K, hl'⟩ :=
      KType.join_of_defEq hW h₀ hK hB hI hΓ hX (hXA.trans hS hL (red hnA)) hj
    exact .subJoinL hk (toK hXj) hj hl' hA'K hB'K (jt hYB hg)
      (ih₁ Γ hrel hΓ A' Y (Chk.ktype_of_sort hS' hL' hA'K (RuleSet.DefEq.refl _) hl') hY hA'
        hYB)
      (ih₂ Γ hrel hΓ B' Y (Chk.ktype_of_sort hS' hL' hB'K (RuleSet.DefEq.refl _) hl') hY hB'
        hYB)
  | subSing hk hnA hs hg _ ih =>
    intro Γ hrel hΓ X Y hX hY hXA hYB
    obtain ⟨l', T', b', hXs, hT'T, -, hT', hb', hl'⟩ :=
      KType.sing_of_defEq hW h₀ hK hB hI hΓ hX (hXA.trans hS hL (red hnA)) hs
    exact .subSing hk (toK hXs) hs hl' hT' hb' (graph hYB hg)
      (ih Γ hrel hΓ T' Y (Chk.ktype_of_sort hS' hL' hT' (RuleSet.DefEq.refl _) hl') hY hT'T
        hYB)
  | recEmptyF hk hw => intro Γ _ _; exact ⟨_, .recEmptyF hk hw, RuleSet.DefEq.refl _⟩
  | @recConsF Γₐ l A R C₁ u w hk _ hC₁ hu _ hR hl ihA ihR =>
    intro Γ hΓe hΓ
    obtain ⟨D₁, hD₁, hD₁e⟩ := ihA Γ hΓe hΓ
    obtain ⟨m, hT, hme⟩ := srt hΓ (valid hΓ hD₁) hD₁e hC₁
    have hAK : KType E' E'.rules U k1 Γ A := ⟨D₁, m, hD₁, hT⟩
    obtain ⟨D₂, hD₂, -⟩ := ihR (A :: Γ) (by simp [hΓe]) (hΓ.cons hAK)
    cases Inf.recTy_eq_sort hR hD₂
    exact ⟨_, .recConsF hk hD₁ hT (le_trans (Level.Equiv.le hme) hu) hD₂ hR hl,
      RuleSet.DefEq.refl _⟩
  | @infProj Γₐ r C R A l w hk _ hC hR hf ihr =>
    intro Γ hΓe hΓ
    obtain ⟨Ck, hCk, hCke⟩ := ihr Γ hΓe hΓ
    have hCR := hCke.trans hS hL (red hC)
    obtain ⟨w', fs, hCR', hinf⟩ := KType.recTy_of_defEq hW h₀ hK hB hI hΓ (valid hΓ hCk) hCR hR
    have hR' := Inf.mkRecTy_isRecTy hinf
    have hRR : E.rules.DefEq (mkRecTy w' fs) R := hCR'.symm.trans hS hL hCR
    have hl : l ∈ (mkRecTy w' fs).recLabels := by
      rw [(RuleSet.DefEq.isRecTy_inj hR' hR hRR).2, ← recFieldType?_isSome_iff r.erase l R, hf]
      rfl
    obtain ⟨A', hf'⟩ := Option.isSome_iff_exists.1 ((recFieldType?_isSome_iff r l _).2 hl)
    exact ⟨A', .infProj hk hCk (toK hCR') hinf hR' hf',
      RuleSet.DefEq.recFieldType? (er r) hR' hR hRR hf' hf⟩
  | @chkRvalEmpty Γₐ C w hk hC =>
    intro Γ _ hΓ X hX hXC
    have hXR := hXC.trans hS hL (red hC)
    obtain ⟨w', fs, hXR', hinf⟩ :=
      KType.recTy_of_defEq hW h₀ hK hB hI hΓ hX hXR (.empty w)
    have hj : E.rules.DefEq (mkRecTy w' fs) (mkRecTy w []) := hXR'.symm.trans hS hL hXR
    have hfs : fs = [] := List.eq_nil_of_length_eq_zero (RuleSet.DefEq.mkRecTy_inj hj).2.1
    subst hfs
    obtain ⟨D, ℓ, hD, hDℓ⟩ := hX
    exact .chkRvalEmpty hk hD hDℓ (toK hXR') (Inf.recEmpty_inv hinf).2.1
  | @chkRvalConsHit Γₐ l a r C A R w hk hC hRt _ _ iha ihr =>
    intro Γ hΓe hΓ X hX hXC
    have hXR := hXC.trans hS hL (red hC)
    obtain ⟨w', fs, hXR', hinf⟩ := KType.recTy_of_defEq hW h₀ hK hB hI hΓ hX hXR hRt
    have hj : E.rules.DefEq (mkRecTy w' fs) (recCons l A R) := hXR'.symm.trans hS hL hXR
    match fs, hj, hinf, hXR' with
    | [], hj, _, _ => exact absurd hj (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
    | (l', A') :: fs', hj, hinf, hXR' =>
      obtain ⟨rfl, hA', hR'⟩ := RuleSet.DefEq.recCons_inj hj
      obtain ⟨_, _, -, -, hA'K, -, -, hTail, -, -⟩ := Inf.recCons_inv hinf
      have ha := iha Γ hΓe hΓ A' hA'K hA'
      have hRa : KType E' E'.rules U k1 Γ ((mkRecTy w' fs').inst (ann a A')) :=
        KType.subst₀ hE (KType.of_inf_sort h₀ hK (hΓ.cons hA'K) hTail) (Chk.inf_ann ha)
      have hr := ihr Γ hΓe hΓ _ hRa
        (RuleSet.DefEq.inst hR' (er (ann a A') : E.rules.DefEq (ann a A') a.erase) 0)
      obtain ⟨D, ℓ, hD, hDℓ⟩ := hX
      exact .chkRvalConsHit hk hD hDℓ (toK hXR') hinf ha hr
  | @chkRvalConsExtra Γₐ l a r C R T u w hk hC hRt hl _ hu hle _ iha ihr =>
    intro Γ hΓe hΓ X hX hXC
    have hXR := hXC.trans hS hL (red hC)
    obtain ⟨w', fs, hXR', hinf⟩ := KType.recTy_of_defEq hW h₀ hK hB hI hΓ hX hXR hRt
    have hRt' := Inf.mkRecTy_isRecTy hinf
    have hRR : E.rules.DefEq R (mkRecTy w' fs) := hXR.symm.trans hS hL hXR'
    obtain ⟨hw, hlab⟩ := RuleSet.DefEq.isRecTy_inj hRt hRt' hRR
    obtain ⟨Tk, hTk, hTke⟩ := iha Γ hΓe hΓ
    have hr := ihr Γ hΓe hΓ _ (KType.of_inf_sort h₀ hK hΓ hinf) hRR.symm
    subst hΓe
    obtain ⟨T₀, UT, u₁, hT₀T, hT₀, hUT, hu₁⟩ := hu.sound hW h₀ hK hB hI hWh
      (Alg.CtxRel.of_erase Γ) hΓ (valid hΓ hTk) hTke
    obtain ⟨D, ℓ, hD, hDℓ⟩ := hX
    exact .chkRvalConsExtra hk hD hDℓ (toK hXR') hinf hRt' (hlab ▸ hl) hTk hT₀T.symm hT₀ hUT
      (le_trans hu₁ (le_trans hle (Level.succ_le_succ (Level.Equiv.le hw)))) hr
  | chkClassMem hk hT₀ hc =>
    intro Γ _ _ X hX hXT
    obtain ⟨D, ℓ, hD, hDℓ⟩ := hX
    exact .chkClassMem hk hD hDℓ (toK (hXT.trans hS hL (red hT₀))) hc
  | subClassSet hk hA₀ hB₀ hc hℓ =>
    intro Γ _ hΓ X Y _ hY hXA hYB
    obtain ⟨m, hm, hme, hYm⟩ := KType.sort_of_defEq hW h₀ hK hB hI hΓ hY
      (hYB.trans hS hL (red hB₀))
    exact .subClassSet hk (toK (hXA.trans hS hL (red hA₀))) (toK hYm) hc
      (hℓ.trans (Level.CumLe.of_equiv (Setoid.symm hme))) hm
  | @subClassVar Γₐ A B n C cls e hk hce hA₀ hne hC₀ hB₀ =>
    intro Γ hrel hΓ X Y hX _ hXA hYB
    obtain ⟨t, Ct, ht, htX, hCt⟩ := hne.sound hW h₀ hK hB hI hrel hΓ (hWh hA₀) hX
      (hXA.trans hS hL (red hA₀))
    exact .subClassVar hk hce (.subConv htX.symm) ht (toK (hCt.trans hS hL (red hC₀)))
      (toK (hYB.trans hS hL (red hB₀)))
  | @subRec Γₐ A B w w' fs fs' hk hA₀ hB₀ hnd hnd' hww hsub _ ih =>
    intro Γ hrel hΓ X Y hX hY hXA hYB
    have hXR := hXA.trans hS hL (red hA₀)
    have hYR := hYB.trans hS hL (red hB₀)
    obtain ⟨w₁, fs₁, hX₁, hinf₁⟩ := KType.recTy_of_defEq hW h₀ hK hB hI hΓ hX hXR
      (Term.IsRecTy.mkRecTy_iff.2 hnd)
    obtain ⟨w₂, fs₂, hY₂, hinf₂⟩ := KType.recTy_of_defEq hW h₀ hK hB hI hΓ hY hYR
      (Term.IsRecTy.mkRecTy_iff.2 hnd')
    obtain ⟨hw₁, hlen₁, hlab₁, hf₁⟩ := RuleSet.DefEq.mkRecTy_inj (hX₁.symm.trans hS hL hXR)
    obtain ⟨hw₂, hlen₂, hlab₂, hf₂⟩ := RuleSet.DefEq.mkRecTy_inj (hY₂.symm.trans hS hL hYR)
    have hΓ₁ := KWfCtx.append_recTel hΓ hinf₁
    have hrel₁ : Alg.CtxRel E.rules (recTel fs ++ Γₐ) (recTel fs₁ ++ Γ) :=
      List.rel_append (Alg.CtxRel.recTel hlen₁ hlab₁ hf₁) hrel
    have hsub₁ : ∀ (j : Nat) (l : Name) (A' : Term), fs₂[j]? = some (l, A') →
        l ∈ fs₁.map Prod.fst := by
      intro j l A' hj
      obtain ⟨A'', hj'⟩ := Term.field_of_labels_eq hlab₂ hj
      exact hlab₁ ▸ hsub j l A'' hj'
    have hfields : ∀ (n j : Nat), j < n → ∀ (l : Name) (A' : Term) (i : Nat) (A₁ : Term),
        fs₂[j]? = some (l, A') → fs₁[i]? = some (l, A₁) →
        SubK E' E'.rules U k1 (recTel fs₁ ++ Γ) (A₁.liftN (fs₁.length - i))
          (A'.rename (embedRen (fs₁.map Prod.fst) (fs₂.map Prod.fst) j)) := by
      intro n
      induction n with
      | zero => intro j hj; omega
      | succ n ihn =>
        intro j hj l A' i A₁ hj' hi'
        obtain ⟨Y', hY'K, hY'e⟩ := KType.recTel_narrow hE hS' hL' hinf₂ hj'
          (fun m k B' _ hm' ↦ hsub₁ m k B' hm')
          fun m k B' i' B₀ hm hm' hi'' ↦ ihn m (by omega) k B' i' B₀ hm' hi''
        have hY' : E'.rules.DefEq Y'
            (A'.rename (embedRen (fs₁.map Prod.fst) (fs₂.map Prod.fst) j)) :=
          RuleSet.DefEq.of_erase_eq hY'e
        obtain ⟨A'ₐ, hj'ₐ⟩ := Term.field_of_labels_eq hlab₂ hj'
        obtain ⟨A₁ₐ, hi'ₐ⟩ := Term.field_of_labels_eq hlab₁ hi'
        have hXj : KType E' E'.rules U k1 (recTel fs₁ ++ Γ) (A₁.liftN (fs₁.length - i)) :=
          valid hΓ₁ (Inf.recTel_var hi')
        have hjlt : j ≤ fs'.length := by
          have := (List.getElem?_eq_some_iff.1 hj'ₐ).1
          omega
        have hren : E.rules.DefEq Y'
            (A'ₐ.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)) := by
          rw [← hlab₁, ← hlab₂]
          rw [hlab₁, hlab₂] at *
          exact (toE hY').trans hS hL (RuleSet.DefEq.rename_embedRen
            (Term.labels_lt_of_sub hsub hjlt) (hf₂ j l A' A'ₐ hj' hj'ₐ))
        have hs := ih j l A'ₐ i A₁ₐ hj'ₐ hi'ₐ (recTel fs₁ ++ Γ) hrel₁ hΓ₁ _ Y' hXj hY'K
          (hlen₁ ▸ RuleSet.DefEq.liftN (hf₁ i l A₁ A₁ₐ hi' hi'ₐ) _ 0) hren
        exact SubK.defEq_right hS' hL' hs hY'
    exact .subRec hk (toK hX₁) (toK hY₂) hinf₁ hinf₂
      (le_trans (Level.Equiv.le hw₁) (le_trans hww (Level.Equiv.le (Setoid.symm hw₂)))) hsub₁
      fun j l A' i A₁ hj hi ↦ hfields (j + 1) j (Nat.lt_succ_self j) l A' i A₁ hj hi
  | subRef hk hr hA₀ hB₀ hcs hcs' _ hanc ih =>
    intro Γ hrel hΓ X Y hX hY hXA hYB
    obtain ⟨l₁, R₁, w₁, hl₁, hR₁, hX₁, hR₁c, hRR₁⟩ :=
      AlgRefs.sound_ktype hW h₀ hK hB hI hk hΓ hr hA₀ hcs hX hXA
    obtain ⟨l₂, R₂, w₂, hl₂, hR₂, hY₂, hR₂c, hRR₂⟩ :=
      AlgRefs.sound_ktype hW h₀ hK hB hI hk hΓ hr hB₀ hcs' hY hYB
    have hs := ih Γ hrel hΓ R₁ R₂
      (Chk.ktype_of_sort hS' hL' hR₁c (RuleSet.DefEq.refl _) hl₁)
      (Chk.ktype_of_sort hS' hL' hR₂c (RuleSet.DefEq.refl _) hl₂) hRR₁ hRR₂
    exact .subRef hk hr hl₁ hl₂ (toK hX₁) (toK hY₂) hR₁ hR₂ hcs hcs' hA₀.classIn hB₀.classIn
      hR₁c hR₂c hs hanc

end Sound

end Eigenius
