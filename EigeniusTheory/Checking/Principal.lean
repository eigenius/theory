module

public import EigeniusTheory.Checking.WeakHead
public import EigeniusTheory.TypeTheory.KProofs

/-!
# Principal types of weak-head normal forms

Chapter 6, Section 6.7 (`prop:checking-kg`).

In `K₁` a term is used at a type above the one it infers: rule `Chk-Sub` passes along
subsumption, and rules `Sing-I` and `Join-I` pass from a type to a singleton or a join formed
over it. The type checker reads two facts off a type that it cannot take from an expected type:
the least universe of a type (rule `Rec-I` with an extra field), and whether a neutral type is of
type `Class` (rule `Class-Var`). Both are read off the *principal type* of the weak-head normal
form of the erasure, which is synthesized without checking the arguments again.

* `KReach E S U k1 Γ P D`: the type `D` is reached from `P` by a chain of steps of subsumption
  and of the formation of a singleton or a join over the type reached. It is closed under
  subsumption on the right by construction, and its inversions at a universe, at `Class`, at a
  `Π`-type, a `Σ`-type and an identity type read the form of `P` off that of `D`
  (`KReach.typeSort_inv`, `KReach.cls_inv`, `KReach.pi_inv`, `KReach.sigma_inv`,
  `KReach.ident_inv`). At a record type the inversion has two cases (`KReach.recTy_inv`): `P`
  is over a record type below `D`, or `D` is a join target, a record type of graph data that
  rule `Join-L` leads into from a join.
* `PInf E S U k1 Γ t C`: principal inference for neutral terms, which follows the head of the
  spine and checks the arguments at the domains of the principal type of the head. It is sound
  for inference (`PInf.inf`).
* `PForm E S U k1 Γ e P`: the erased weak-head normal form `e` has the principal type `P`,
  by the form of `e`: a neutral term has the type of `PInf`, a type former its least universe,
  and an introduction form a type of the matching former.

The main lemma (`Inf.pform`, `Chk.pform`) gives every typed term whose erasure is a weak-head
normal form a principal type from which its type is reached, or shows that its type is a join
target (`Env.IsJoinTarget`). The second case is not avoidable: a projection `(r : R).l` out of
a record `r` whose type is a join below the record type `R` of graph data is typed, and its
erasure `r.l` drops the annotation that names `R`, so no type of the erasure is principal. A
join target is joinable with neither a universe, `Class`, a `Π`-type nor a `Σ`-type, and the
join targets are closed upward under subsumption, under the fields of a record type and under
singletons, so the terms without a principal type are neither types nor of type `Class`, are
not applied and have no components (`Inf.pform_type`).

The corollaries of the main lemma are the interface of the type checker: `Inf.principal_ne`
for neutral terms, `Inf.principal_type_form`, `Inf.principal_ne_sort`, `Inf.principal_sort`,
`Inf.principal_pi`, `Inf.principal_sigma`, `Inf.principal_ident` and `Inf.principal_recTy` for
the least universe of a type, and `Inf.principal_cls` for the terms of type `Class`. The order
of levels is monotone in the formers of the universes read here (`Level.imax_le_imax`,
`Level.max_le_max`, `Level.CumLe.imax`, `Level.CumLe.max`).
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-! ### Graph types and formers -/

/-- A graph type is not definitionally equal to a term whose head is a former other than a
constant and a record type. -/
theorem Env.IsGraphType.ne_former (hS : S.Stable) (hL : S.LevelCompat) {B T : Term} {hd : Head}
    (h : E.IsGraphType S B) (hT : head? T = some hd) (h0 : ∀ c, hd ≠ .const c)
    (h1 : hd ≠ .recEmpty) (h2 : ∀ l, hd ≠ .recCons l) : ¬ S.DefEq B T := by
  intro hBT
  cases h with
  | kgConst hB hc =>
    exact RuleSet.DefEq.mkApp_const_ne_former hc.arity hT (h0 _) (fun c e ↦ absurd e (h0 c))
      (hB.symm.trans hS hL hBT)
  | recTy hB hR =>
    exact RuleSet.DefEq.isRecTy_ne_former hR hT h1 h2 (fun c e ↦ absurd e (h0 c))
      (hB.symm.trans hS hL hBT)

/-- Subsumption into a type that is not a graph type: the types are joinable, or the type on the
right is a universe, or both are `Π`-types with joinable domains and codomains in subsumption. -/
theorem SubK.cases_of_not_graph {Γ : Ctx} {A B : Term} (h : SubK E S U k1 Γ A B)
    (hB : ¬ E.IsGraphType S B) :
    S.DefEq A B ∨ (∃ ℓ, S.DefEq B (Term.sort ℓ)) ∨
      ∃ A₁ B₁ A₂ B₂ ℓ, S.DefEq A (Term.pi A₁ B₁) ∧ S.DefEq B (Term.pi A₂ B₂) ∧
        Inf E S U k1 Γ (Term.pi A₁ B₁) (Term.sort ℓ) ∧ S.DefEq A₁ A₂ ∧
        SubK E S U k1 (A₂ :: Γ) B₁ B₂ := by
  cases h with
  | subConv hAB => exact .inl hAB
  | subCum _ hBn _ _ _ => exact .inr (.inl ⟨_, hBn⟩)
  | subPi _ hA₁ hB₂ hP₁ _ hdom hcod => exact .inr (.inr ⟨_, _, _, _, _, hA₁, hB₂, hP₁, hdom, hcod⟩)
  | subClassEnt _ _ hCe hC => exact absurd (.kgConst (as := []) hCe hC.kgConst_entity) hB
  | subClassSub _ _ hCD hC => exact absurd (.kgConst (as := []) hCD hC.kgConst_right) hB
  | subJoinI _ hCj hj _ _ _ _ _ => exact absurd (.kgConst (as := [_, _]) hCj hj.kgConst) hB
  | subJoinL _ _ _ _ _ _ hC' _ _ => exact absurd hC'.isGraphType hB
  | subSing _ _ _ _ _ _ hC' _ => exact absurd hC' hB
  | subRec _ _ hC' _ hR' _ _ _ => exact absurd (.recTy hC' (Inf.mkRecTy_isRecTy hR')) hB
  | subClassSet _ _ hBℓ _ _ _ => exact .inr (.inl ⟨_, hBℓ⟩)
  | subClassVar _ hc _ _ _ hBe => exact absurd (.kgConst (as := []) hBe hc.kgConst_entity) hB
  | @subRef _ _ _ _ _ _ _ _ _ _ _ cs' _ hr _ _ _ hC' _ _ _ hcs' _ _ _ _ _ _ =>
    cases cs' with
    | nil => exact absurd rfl hcs'
    | cons D ds =>
      rw [Term.mkRefs, Term.mkRef_eq_mkApp] at hC'
      exact absurd (.kgConst hC' hr.kgConst) hB

/-- A type over a type, in the sense of `SingOver`, is over every type joinable with it. -/
theorem SingOver.defEq_left (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {G : Prop}
    {X C C' : Term} (h : SingOver E S U k1 Γ G X C) (hC : S.DefEq C' C) :
    SingOver E S U k1 Γ G X C' := by
  cases h with
  | here hCX => exact .here (hC.trans hS hL hCX)
  | layer hG hCs hs hl hT hb hover => exact .layer hG (hC.trans hS hL hCs) hs hl hT hb hover

/-- A type over a record type lies below it, by `Sing-Sub` at each layer. -/
theorem SingOver.sub_recTy (hS : S.Stable) (hL : S.LevelCompat) (hk : k1 = true) {Γ : Ctx}
    {G : Prop} {R C : Term} {w : Level} (h : SingOver E S U k1 Γ G R C) (hR : R.IsRecTy w) :
    SubK E S U k1 Γ C R :=
  h.sub hS hL hk (RuleSet.DefEq.refl _) (.recTy (RuleSet.DefEq.refl _) hR)

/-- A universe, or `Class` in `K₁`, is not joinable with a term whose head is a former other
than a universe and a constant. -/
theorem Env.TypeSort.ne_former (hS : S.Stable) (hL : S.LevelCompat) {D T : Term} {u : Level}
    {hd : Head} (h : E.TypeSort S U k1 D u) (hT : head? T = some hd) (h0 : hd ≠ .sort)
    (h1 : ∀ c, hd ≠ .const c) : ¬ S.DefEq D T := by
  intro hDT
  rcases h with ⟨hDs, -⟩ | ⟨-, -, cls, hc, hDc⟩
  · exact h0 (RuleSet.DefEq.head_eq (hDT.symm.trans hS hL hDs) hT rfl
      (fun c e ↦ absurd e (h1 c)) nofun)
  · exact h1 _ (RuleSet.DefEq.head_eq (hDT.symm.trans hS hL hDc) hT rfl
      (fun c e ↦ absurd e (h1 c)) (fun _ e ↦ by cases e; exact hc.arity))

/-- A universe, or `Class` in `K₁`, is not a join target. -/
theorem Env.TypeSort.not_joinTarget (hS : S.Stable) (hL : S.LevelCompat) {D : Term} {u : Level}
    (h : E.TypeSort S U k1 D u) : ¬ E.IsJoinTarget S D := by
  intro hjt
  rcases h with ⟨hDs, -⟩ | ⟨-, -, cls, hc, hDc⟩
  · exact hjt.ne_sort hS hL hDs
  · exact hjt.ne_cls hS hL hc hDc

/-! ### Reaching a type -/

/-- `KReach E S U k1 Γ P D`: the type `D` is reached from the type `P` by a chain of steps, each
of which passes to a type above in subsumption (rule `Chk-Sub`), to a singleton formed over the
type reached (rule `Sing-I`), or to a join with the type reached as a component (rule `Join-I`
in checking). These are the types at which a term of principal type `P` is used. -/
inductive KReach (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (P : Term) :
    Term → Prop
  /-- The chain of no steps. -/
  | refl : KReach E S U k1 Γ P P
  /-- A step of subsumption. -/
  | sub {D D' : Term} : KReach E S U k1 Γ P D → SubK E S U k1 Γ D D' →
      KReach E S U k1 Γ P D'
  /-- A step to a singleton formed over the type reached. -/
  | sing {D T b : Term} {s : Name} {l : Level} : k1 = true → KReach E S U k1 Γ P T →
      S.DefEq D (mkSing s l T b) → E.KGSing S s → l.WF U →
      Chk E S U k1 Γ T (sort (.succ l)) → Chk E S U k1 Γ b T → KReach E S U k1 Γ P D
  /-- A step to a join with the type reached as a component. -/
  | join {D T T₁ T₂ : Term} {j : Name} {l : Level} : k1 = true → KReach E S U k1 Γ P T →
      (T = T₁ ∨ T = T₂) → S.DefEq D (mkJoin j l T₁ T₂) → E.KGJoin S j → l.WF U →
      Chk E S U k1 Γ T₁ (sort (.succ l)) → Chk E S U k1 Γ T₂ (sort (.succ l)) →
      KReach E S U k1 Γ P D

namespace KReach

/-- A type joinable with the principal type is reached. -/
theorem of_defEq {Γ : Ctx} {P D : Term} (h : S.DefEq P D) : KReach E S U k1 Γ P D :=
  .sub .refl (.subConv h)

/-- A type above the principal type is reached. -/
theorem of_sub {Γ : Ctx} {P D : Term} (h : SubK E S U k1 Γ P D) : KReach E S U k1 Γ P D :=
  .sub .refl h

/-- Chains compose. -/
theorem trans {Γ : Ctx} {P D D' : Term} (h₁ : KReach E S U k1 Γ P D)
    (h₂ : KReach E S U k1 Γ D D') : KReach E S U k1 Γ P D' := by
  induction h₂ with
  | refl => exact h₁
  | sub _ hs ih => exact .sub ih hs
  | sing hk _ hD hs hl hT hb ih => exact .sing hk ih hD hs hl hT hb
  | join hk _ hT hD hj hl hT₁ hT₂ ih => exact .join hk ih hT hD hj hl hT₁ hT₂

variable (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
include hE hS hL

/-- A type that is reached and is not a graph type lies above the principal type: the steps to
a singleton and to a join end at graph types, and above a graph type lie only graph types. -/
theorem subK {Γ : Ctx} {P D : Term} (h : KReach E S U k1 Γ P D) (hD : ¬ E.IsGraphType S D) :
    SubK E S U k1 Γ P D := by
  induction h with
  | refl => exact .subConv (RuleSet.DefEq.refl _)
  | @sub D₀ D' _ hs ih =>
    by_cases hg : E.IsGraphType S D₀
    · exact absurd (SubK.data_right hS hL hg hs) hD
    · exact SubK.trans hE hS hL (ih hg) hs
  | sing _ _ hDs hs _ _ _ _ => exact absurd (.kgConst (as := [_, _]) hDs hs.kgConst) hD
  | join _ _ _ hDj hj _ _ _ _ => exact absurd (.kgConst (as := [_, _]) hDj hj.kgConst) hD

/-- Inversion at a universe, or at `Class` in `K₁`: the principal type is a universe, or `Class`
in `K₁`, at a level below in the order of cumulativity. -/
theorem typeSort_inv {Γ : Ctx} {P D : Term} {u : Level} (h : KReach E S U k1 Γ P D)
    (hD : E.TypeSort S U k1 D u) : ∃ u', E.TypeSort S U k1 P u' ∧ u'.CumLe u := by
  rcases hD with ⟨hDs, hu⟩ | ⟨hk, rfl, cls, hc, hDc⟩
  · exact SubK.sort_inv hS hL
      (h.subK hE hS hL fun hg ↦ hg.ne_former hS hL (hd := .sort) rfl nofun nofun nofun hDs) hu hDs
  · have hsub := h.subK hE hS hL fun hg ↦ hg.ne_cls hS hL hc hDc
    rcases hsub.cases_of_not_graph (fun hg ↦ hg.ne_cls hS hL hc hDc) with
      hPD | ⟨ℓ, hDℓ⟩ | ⟨_, _, A₂, B₂, _, -, hDpi, -⟩
    · exact ⟨_, .cls hk hc (hPD.trans hS hL hDc), Level.CumLe.refl _⟩
    · exact absurd (hDc.symm.trans hS hL hDℓ)
        (RuleSet.DefEq.const_ne_former hc.arity rfl nofun nofun)
    · exact absurd (hDc.symm.trans hS hL hDpi)
        (RuleSet.DefEq.const_ne_former hc.arity rfl nofun nofun)

/-- Inversion at `Class`: the principal type is `Class`. -/
theorem cls_inv {Γ : Ctx} {P D : Term} {cls : Name} (h : KReach E S U k1 Γ P D)
    (hD : S.DefEq D (Term.const cls [])) (hc : E.KGCls S cls) :
    S.DefEq P (Term.const cls []) := by
  have hsub := h.subK hE hS hL fun hg ↦ hg.ne_cls hS hL hc hD
  rcases hsub.cases_of_not_graph (fun hg ↦ hg.ne_cls hS hL hc hD) with
    hPD | ⟨ℓ, hDℓ⟩ | ⟨_, _, A₂, B₂, _, -, hDpi, -⟩
  · exact hPD.trans hS hL hD
  · exact absurd (hD.symm.trans hS hL hDℓ)
      (RuleSet.DefEq.const_ne_former hc.arity rfl nofun nofun)
  · exact absurd (hD.symm.trans hS hL hDpi)
      (RuleSet.DefEq.const_ne_former hc.arity rfl nofun nofun)

/-- Inversion at a `Π`-type: the principal type is a `Π`-type, a type, with a joinable domain and
a codomain below. -/
theorem pi_inv {Γ : Ctx} {P D A B : Term} {ℓ : Level} (h : KReach E S U k1 Γ P D)
    (hD : S.DefEq D (Term.pi A B)) (hpi : Inf E S U k1 Γ (Term.pi A B) (Term.sort ℓ)) :
    ∃ A' B' ℓ', S.DefEq P (Term.pi A' B') ∧ Inf E S U k1 Γ (Term.pi A' B') (Term.sort ℓ') ∧
      S.DefEq A' A ∧ SubK E S U k1 (A :: Γ) B' B := by
  have hng : ¬ E.IsGraphType S D :=
    fun hg ↦ hg.ne_former hS hL (hd := .pi) rfl nofun nofun nofun hD
  rcases (h.subK hE hS hL hng).cases_of_not_graph hng with
    hPD | ⟨ℓ', hDℓ⟩ | ⟨A₁, B₁, A₂, B₂, ℓ', hP, hDpi, hP₁, hdom, hcod⟩
  · exact ⟨A, B, ℓ, hPD.trans hS hL hD, hpi, RuleSet.DefEq.refl _,
      .subConv (RuleSet.DefEq.refl _)⟩
  · exact absurd (hD.symm.trans hS hL hDℓ)
      (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  · obtain ⟨hA, hB⟩ := RuleSet.DefEq.pi_inj (hDpi.symm.trans hS hL hD)
    exact ⟨A₁, B₁, ℓ', hP, hP₁, hdom.trans hS hL hA,
      (SubK.ctxConv₀ hS hL hcod hA).defEq_right hS hL hB⟩

/-- Inversion at a `Σ`-type: the principal type is joinable with it. -/
theorem sigma_inv {Γ : Ctx} {P D A B : Term} (h : KReach E S U k1 Γ P D)
    (hD : S.DefEq D (Term.sigma A B)) : S.DefEq P (Term.sigma A B) := by
  have hng : ¬ E.IsGraphType S D :=
    fun hg ↦ hg.ne_former hS hL (hd := .sigma) rfl nofun nofun nofun hD
  rcases (h.subK hE hS hL hng).cases_of_not_graph hng with
    hPD | ⟨ℓ', hDℓ⟩ | ⟨_, _, A₂, B₂, _, -, hDpi, -⟩
  · exact hPD.trans hS hL hD
  · exact absurd (hD.symm.trans hS hL hDℓ)
      (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  · exact absurd (hD.symm.trans hS hL hDpi)
      (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)

/-- Inversion at an identity type: the principal type is joinable with it. -/
theorem ident_inv {Γ : Ctx} {P D A a b : Term} (h : KReach E S U k1 Γ P D)
    (hD : S.DefEq D (Term.ident A a b)) : S.DefEq P (Term.ident A a b) := by
  have hng : ¬ E.IsGraphType S D :=
    fun hg ↦ hg.ne_former hS hL (hd := .ident) rfl nofun nofun nofun hD
  rcases (h.subK hE hS hL hng).cases_of_not_graph hng with
    hPD | ⟨ℓ', hDℓ⟩ | ⟨_, _, A₂, B₂, _, -, hDpi, -⟩
  · exact hPD.trans hS hL hD
  · exact absurd (hD.symm.trans hS hL hDℓ)
      (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  · exact absurd (hD.symm.trans hS hL hDpi)
      (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)

/-- A universe from which a universe, or `Class` in `K₁`, is reached lies below it in the order
of cumulativity. -/
theorem sort_cumLe {Γ : Ctx} {D : Term} {v u : Level}
    (h : KReach E S U k1 Γ (Term.sort v) D) (hD : E.TypeSort S U k1 D u) : v.CumLe u := by
  obtain ⟨u', hu', hle⟩ := h.typeSort_inv hE hS hL hD
  rcases hu' with ⟨hvs, -⟩ | ⟨-, rfl, cls, hc, hvc⟩
  · exact (Level.CumLe.of_equiv (RuleSet.DefEq.sort_inj hvs)).trans hle
  · exact absurd hvc.symm (RuleSet.DefEq.const_ne_former hc.arity rfl nofun nofun)

end KReach

/-! ### Subsumption at a record type -/

/-- The statement of the inversion of `⊑_K` at a record type, by judgment shape: the type on the
left is, through a number of singleton layers, over a record type below the one on the right, or
the type on the right is a join target, a record type of graph data that rule `Join-L` leads
into. -/
def KJudgment.RecInvMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) : KJudgment → Prop
  | .sub Γ A B => ∀ {R : Term} {w : Level}, S.DefEq B R → R.IsRecTy w →
      Inf E S U k1 Γ R (Term.sort (.succ (.succ w))) →
      (∃ R₀ w₀, R₀.IsRecTy w₀ ∧ Inf E S U k1 Γ R₀ (Term.sort (.succ (.succ w₀))) ∧
        SingOver E S U k1 Γ True R₀ A ∧ SubK E S U k1 Γ R₀ B) ∨ E.IsJoinTarget S B
  | _ => True

/-- The inversion of `⊑_K` at a record type, by induction on the derivation: joinability,
`Rec-Sub` and `Sing-Sub` lead into a record type from a type over a record type, and `Join-L`
leads into a record type of graph data from a join. -/
theorem Bidir.recInvMotive (hS : S.Stable) (hL : S.LevelCompat) {j : KJudgment}
    (h : Bidir E S U k1 j) : j.RecInvMotive E S U k1 := by
  induction h with
  | subConv hAB =>
    intro R w hB hR hRt
    exact .inl ⟨R, w, hR, hRt, .here (hAB.trans hS hL hB), .subConv hB.symm⟩
  | subCum _ hBn _ _ _ =>
    intro R w hB hR _
    exact absurd (hB.symm.trans hS hL hBn)
      (RuleSet.DefEq.isRecTy_ne_former (hd := .sort) hR rfl nofun (fun _ ↦ nofun) nofun)
  | subPi _ _ hB' _ _ _ _ _ _ _ =>
    intro R w hB hR _
    exact absurd (hB.symm.trans hS hL hB')
      (RuleSet.DefEq.isRecTy_ne_former (hd := .pi) hR rfl nofun (fun _ ↦ nofun) nofun)
  | subClassEnt _ _ hB' hC =>
    intro R w hB hR _
    exact absurd (hB.symm.trans hS hL hB')
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hC.arity_entity))
  | subClassSub _ _ hB' hC =>
    intro R w hB hR _
    exact absurd (hB.symm.trans hS hL hB')
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hC.arity_right))
  | subJoinI _ hB' hj _ _ _ _ _ _ _ _ =>
    intro R w hB hR _
    exact absurd (hB.symm.trans hS hL hB')
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hj.arity))
  | subJoinL _ _ _ _ _ _ hB' _ _ _ _ _ _ =>
    intro R w _ _ _
    exact .inr hB'
  | subSing _ hX hs hl hT hb _ _ _ _ ih =>
    intro R w hB hR hRt
    rcases ih hB hR hRt with ⟨R₀, w₀, hR₀, hR₀t, hover, hsub⟩ | hjt
    · exact .inl ⟨R₀, w₀, hR₀, hR₀t, .layer trivial hX hs hl hT hb hover, hsub⟩
    · exact .inr hjt
  | subRec hk hX hX' hR₁ hR₂ hww hsub_lbl hfields _ _ _ =>
    intro R w _ _ _
    exact .inl ⟨_, _, Inf.mkRecTy_isRecTy hR₁, hR₁, .here hX,
      .subRec hk (RuleSet.DefEq.refl _) hX' hR₁ hR₂ hww hsub_lbl hfields⟩
  | subClassSet _ _ hB' _ _ _ =>
    intro R w hB hR _
    exact absurd (hB.symm.trans hS hL hB')
      (RuleSet.DefEq.isRecTy_ne_former (hd := .sort) hR rfl nofun (fun _ ↦ nofun) nofun)
  | subClassVar _ hc _ _ _ hB' _ _ =>
    intro R w hB hR _
    exact absurd (hB.symm.trans hS hL hB')
      (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR rfl nofun (fun _ ↦ nofun)
        (fun _ e ↦ by cases e; exact hc.arity_entity))
  | subRef _ hr _ _ _ hB' _ _ _ hcs' _ _ _ _ _ _ _ _ _ =>
    intro R w hB hR _
    obtain ⟨hd₀, hhd₀, hcase⟩ := RuleSet.DefEq.head?_isRecTy hR
    refine absurd (hB'.symm.trans hS hL hB)
      (RuleSet.DefEq.mkRefs_ne_former hr.arity hcs' hhd₀ ?_ ?_)
    · rcases hcase with rfl | ⟨l, rfl⟩ <;> nofun
    · rcases hcase with rfl | ⟨l, rfl⟩ <;> nofun
  | _ => trivial

/-- Inversion of `⊑_K` at a record type: the type on the left is, through a number of singleton
layers, over a record type, a type, that lies below the type on the right; or the type on the
right is a join target. -/
theorem SubK.recTy_inv (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B R : Term}
    {w : Level} (h : SubK E S U k1 Γ A B) (hB : S.DefEq B R) (hR : R.IsRecTy w)
    (hRt : Inf E S U k1 Γ R (Term.sort (.succ (.succ w)))) :
    (∃ R₀ w₀, R₀.IsRecTy w₀ ∧ Inf E S U k1 Γ R₀ (Term.sort (.succ (.succ w₀))) ∧
      SingOver E S U k1 Γ True R₀ A ∧ SubK E S U k1 Γ R₀ B) ∨ E.IsJoinTarget S B :=
  h.recInvMotive hS hL hB hR hRt

/-- Inversion of a chain at a type below a record type, by induction on the chain: a step to a
singleton is undone by `Sing-Sub`, and a step to a join by the inversion of `Join-L`, a
component of a join lying below whatever the join lies below (`SubK.join_left_inv`). The
principal type is over a record type, or the type above is a join target. -/
theorem KReach.recTy_inv_aux (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Γ : Ctx} {P D : Term} (h : KReach E S U k1 Γ P D) :
    ∀ {B R : Term} {w : Level}, SubK E S U k1 Γ D B → S.DefEq B R → R.IsRecTy w →
      Inf E S U k1 Γ R (Term.sort (.succ (.succ w))) →
      (∃ R₀ w₀, R₀.IsRecTy w₀ ∧ Inf E S U k1 Γ R₀ (Term.sort (.succ (.succ w₀))) ∧
        SingOver E S U k1 Γ True R₀ P ∧ SubK E S U k1 Γ R₀ B) ∨ E.IsJoinTarget S B := by
  induction h with
  | refl =>
    intro B R w hsub hB hR hRt
    exact hsub.recTy_inv hS hL hB hR hRt
  | sub _ hs ih =>
    intro B R w hsub hB hR hRt
    exact ih (SubK.trans hE hS hL hs hsub) hB hR hRt
  | @sing D T b s l hk _ hDs hs _ _ _ ih =>
    intro B R w hsub hB hR hRt
    rcases hsub.recTy_inv hS hL hB hR hRt with ⟨R₁, w₁, hR₁, hR₁t, hover, hsub₁⟩ | hjt
    · have hTR₁ : SubK E S U k1 Γ T R₁ := by
        cases hover with
        | here hDR₁ =>
          exact absurd (hDR₁.symm.trans hS hL hDs)
            (RuleSet.DefEq.isRecTy_ne_former (hd := .const _) hR₁ rfl nofun (fun _ ↦ nofun)
              (fun _ e ↦ by cases e; exact hs.arity))
        | layer _ hDs' hs' _ _ _ hover' =>
          obtain ⟨hTT', -⟩ :=
            RuleSet.DefEq.mkSing_inj hs.arity hs'.arity (hDs.symm.trans hS hL hDs')
          exact (hover'.defEq_left hS hL hTT').sub_recTy hS hL hk hR₁
      rcases ih hTR₁ (RuleSet.DefEq.refl _) hR₁ hR₁t with
        ⟨R₀, w₀, hR₀, hR₀t, hover₀, hsub₀⟩ | hjt₁
      · exact .inl ⟨R₀, w₀, hR₀, hR₀t, hover₀, SubK.trans hE hS hL hsub₀ hsub₁⟩
      · exact .inr (SubK.joinTarget_right hS hL hjt₁ hsub₁)
    · exact .inr hjt
  | join hk _ hT hDj hj hl hT₁ hT₂ ih =>
    intro B R w hsub hB hR hRt
    exact ih (SubK.join_left_inv hS hL hk hj hl hT₁ hT₂ hT hDj hsub) hB hR hRt

/-- Inversion at a record type: the principal type is, through a number of singleton layers, over
a record type, a type, that lies below the given one; or the given record type is a join target,
which a principal type that is a join, or is over one, lies below by `Join-L`. -/
theorem KReach.recTy_inv (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {P D R : Term} {w : Level} (h : KReach E S U k1 Γ P D) (hD : S.DefEq D R)
    (hR : R.IsRecTy w) (hRt : Inf E S U k1 Γ R (Term.sort (.succ (.succ w)))) :
    (∃ R₀ w₀, R₀.IsRecTy w₀ ∧ Inf E S U k1 Γ R₀ (Term.sort (.succ (.succ w₀))) ∧
      SingOver E S U k1 Γ True R₀ P ∧ SubK E S U k1 Γ R₀ R) ∨ E.IsJoinTarget S R :=
  h.recTy_inv_aux hE hS hL (.subConv hD) (RuleSet.DefEq.refl _) hR hRt

/-! ### Weak-head normal eliminations -/

namespace RuleSet

variable {S₀ : RuleSet}

/-- The function of a weak-head normal application is weak-head normal. -/
theorem Whnf.app_fun {f a : Term} (h : S₀.Whnf (app f a)) : S₀.Whnf f :=
  fun _ hu ↦ h _ (.app hu)

/-- The argument of a weak-head normal first projection is weak-head normal. -/
theorem Whnf.fst_arg {p : Term} (h : S₀.Whnf (fst p)) : S₀.Whnf p :=
  fun _ hu ↦ h _ (.fst hu)

/-- The argument of a weak-head normal second projection is weak-head normal. -/
theorem Whnf.snd_arg {p : Term} (h : S₀.Whnf (snd p)) : S₀.Whnf p :=
  fun _ hu ↦ h _ (.snd hu)

/-- The subject of a weak-head normal record projection is weak-head normal. -/
theorem Whnf.proj_arg {r : Term} {l : Name} (h : S₀.Whnf (proj r l)) : S₀.Whnf r :=
  fun _ hu ↦ h _ (.proj hu)

/-- An application of an abstraction is not weak-head normal. -/
theorem Whnf.not_app_lam {A b a : Term} : ¬ S₀.Whnf (app (lam A b) a) :=
  fun h ↦ h _ (.root (.beta A b a))

/-- A first projection of a pair is not weak-head normal. -/
theorem Whnf.not_fst_pair {a b : Term} : ¬ S₀.Whnf (fst (pair a b)) :=
  fun h ↦ h _ (.root (.fstPair a b))

/-- A second projection of a pair is not weak-head normal. -/
theorem Whnf.not_snd_pair {a b : Term} : ¬ S₀.Whnf (snd (pair a b)) :=
  fun h ↦ h _ (.root (.sndPair a b))

/-- A projection of a record literal with a field is not weak-head normal. -/
theorem Whnf.not_proj_rvalCons {k l : Name} {a r : Term} :
    ¬ S₀.Whnf (proj (rvalCons k a r) l) := by
  intro h
  by_cases hkl : k = l
  · subst hkl
    exact h _ (.root (.projHit k a r))
  · exact h _ (.root (.projMiss hkl a r))

end RuleSet

/-! ### Principal inference for neutral terms -/

/-- The neutral forms: a variable, a constant, an application, a projection of a pair or of a
record, and an eliminator of an identity. A weak-head normal form of another form is a type
former or an introduction form. -/
def Term.IsNe : Term → Bool
  | .bvar _ | .const _ _ | .app _ _ | .fst _ | .snd _ | .proj _ _ | .jelim _ _ _ _ _ => true
  | _ => false

/-- `PInf E S U k1 Γ t C`: principal inference for a neutral term `t`, which infers the type
`C`. It follows the head of the spine: a variable and a constant infer their declared types, a
declared class infers `Class` (under an annotation by `Class`, at which rule `Chk-Sub` does not
apply), an application and a projection infer from the principal type of the function or the
subject, with the arguments checked at the domains of that type, and an eliminator of an
identity infers as in K₀. At a record projection the principal type of the subject is, through a
number of singleton layers, over a record type, at which the subject is annotated. -/
inductive PInf (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) : Term → Term → Prop
  /-- A variable infers its type in the context. -/
  | var {i : Nat} {A : Term} : Γ.Lookup i A → PInf E S U k1 Γ (bvar i) A
  /-- A constant that is not a declared class of `K₁` infers its declared type. -/
  | const {c : Name} {ls : List Level} {m : Nat} {A : Term} :
      E.type? c = some (m, A) → ls.length = m → (∀ l ∈ ls, l.WF U) →
      (k1 = true → ∀ cls, ¬ E.KGClassCls S c cls) → PInf E S U k1 Γ (const c ls) (A.instL ls)
  /-- A declared class of `K₁` infers `Class`, under an annotation. -/
  | cls {C cls : Name} : k1 = true → E.KGClassCls S C cls →
      PInf E S U k1 Γ (ann (const C []) (const cls [])) (const cls [])
  /-- An application, with the argument checked at the domain of the principal type. -/
  | app {f a C A B : Term} {ℓ : Level} : PInf E S U k1 Γ f C → S.DefEq C (pi A B) →
      Inf E S U k1 Γ (pi A B) (sort ℓ) → Chk E S U k1 Γ a A →
      PInf E S U k1 Γ (app f a) (B.inst (ann a A))
  /-- A first projection. -/
  | fst {p C A B : Term} {ℓ : Level} : PInf E S U k1 Γ p C →
      S.DefEq C (sigma A B) → Inf E S U k1 Γ (sigma A B) (sort ℓ) → PInf E S U k1 Γ (fst p) A
  /-- A second projection. -/
  | snd {p C A B : Term} {ℓ : Level} : PInf E S U k1 Γ p C →
      S.DefEq C (sigma A B) → Inf E S U k1 Γ (sigma A B) (sort ℓ) →
      PInf E S U k1 Γ (snd p) (B.inst (fst p))
  /-- A record projection: the principal type of the subject is over a record type, at which
  the subject is annotated. -/
  | proj {r C R A : Term} {l : Name} {w : Level} : k1 = true → PInf E S U k1 Γ r C →
      SingOver E S U k1 Γ True R C → Inf E S U k1 Γ R (sort (.succ (.succ w))) → R.IsRecTy w →
      recFieldType? (ann r R) l R = some A → PInf E S U k1 Γ (proj (ann r R) l) A
  /-- An eliminator of an identity infers as in K₀. -/
  | jelim {a C d b p T : Term} : Inf E S U k1 Γ (jelim a C d b p) T →
      PInf E S U k1 Γ (jelim a C d b p) T

/-- Principal inference is sound for inference. -/
theorem PInf.inf (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {t C : Term}
    (h : PInf E S U k1 Γ t C) : Inf E S U k1 Γ t C := by
  induction h with
  | var h => exact .var h
  | const hc hlen hls _ => exact .const hc hlen hls
  | @cls C cls hk hc =>
    obtain ⟨D, ℓ, hD, hDℓ⟩ := KType.const_cls (U := U) (k1 := k1) (Γ := Γ) hc.kgCls
    exact .infAnn hD hDℓ (.chkClassMem hk hD hDℓ (RuleSet.DefEq.refl _) hc)
  | app _ hC hpi ha ih => exact .infApp ih hC hpi ha
  | fst _ hC hsig ih => exact .infFst ih hC hsig
  | snd _ hC hsig ih => exact .infSnd ih hC hsig
  | proj hk _ hover hR hRs hf ih =>
    have hw := Inf.recTy_wf hRs hR
    exact .infProj hk
      (Chk.inf_ann (KType.chkSub ⟨_, _, hR, .sort (RuleSet.DefEq.refl _) hw⟩ ih
        (hover.sub_recTy hS hL hk hRs)))
      (RuleSet.DefEq.refl _) hR hRs hf
  | jelim h => exact h

/-- The erasure of the subject of principal inference is neutral. -/
theorem PInf.isNe {Γ : Ctx} {t C : Term} (h : PInf E S U k1 Γ t C) : t.erase.IsNe = true := by
  cases h <;> rfl

/-! ### Principal types by form -/

/-- `PForm E S U k1 Γ e P`: the erased term `e` has the principal type `P`, by its form. A
neutral term has the type of principal inference at a term with that erasure. A type former has
its least universe: the successor for a universe, the impredicative maximum and the maximum of
the universes of typed components for a `Π`-type and a `Σ`-type, `Sort 0` for an identity type,
and the universe two above its level for a record type. An introduction form has a type joinable
with the matching former. -/
inductive PForm (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) : Term → Term → Prop
  /-- A neutral term. -/
  | ne {e t C : Term} : t.erase = e → PInf E S U k1 Γ t C → PForm E S U k1 Γ e C
  /-- A universe. -/
  | sort {ℓ : Level} : ℓ.WF U → PForm E S U k1 Γ (sort ℓ) (sort (.succ ℓ))
  /-- A `Π`-type, with typed components. -/
  | pi {e A B C₁ C₂ : Term} {ℓ₁ ℓ₂ : Level} : (pi A B).erase = e → Inf E S U k1 Γ A C₁ →
      E.TypeSort S U k1 C₁ ℓ₁ → Inf E S U k1 (A :: Γ) B C₂ → E.TypeSort S U k1 C₂ ℓ₂ →
      PForm E S U k1 Γ e (sort (.imax ℓ₁ ℓ₂))
  /-- A `Σ`-type, with typed components. -/
  | sigma {e A B C₁ C₂ : Term} {ℓ₁ ℓ₂ : Level} : (sigma A B).erase = e →
      Inf E S U k1 Γ A C₁ → E.TypeSort S U k1 C₁ ℓ₁ → Inf E S U k1 (A :: Γ) B C₂ →
      E.TypeSort S U k1 C₂ ℓ₂ → PForm E S U k1 Γ e (sort (.max ℓ₁ ℓ₂))
  /-- An identity type. -/
  | ident {A a b : Term} : PForm E S U k1 Γ (ident A a b) (sort .zero)
  /-- A record type. -/
  | recTy {e : Term} {w : Level} : e.IsRecTy w → w.WF U →
      PForm E S U k1 Γ e (sort (.succ (.succ w)))
  /-- An abstraction. -/
  | lam {A b P A' B' : Term} : S.DefEq P (pi A' B') → PForm E S U k1 Γ (lam A b) P
  /-- A pair. -/
  | pair {a b P A B : Term} : S.DefEq P (sigma A B) → PForm E S U k1 Γ (pair a b) P
  /-- A reflexivity proof. -/
  | refl {a P A x y : Term} : S.DefEq P (ident A x y) → PForm E S U k1 Γ (refl a) P
  /-- The empty record literal. -/
  | rvalEmpty {P : Term} {w : Level} : S.DefEq P (recEmpty w) → PForm E S U k1 Γ rvalEmpty P
  /-- A record literal with a field. -/
  | rvalCons {l : Name} {a r P R : Term} {w : Level} : S.DefEq P R → R.IsRecTy w →
      PForm E S U k1 Γ (rvalCons l a r) P

namespace PForm

/-- A principal type by form is that of a neutral term, or is joinable with a term whose head
is a former other than a constant, which the form of the term introduces. -/
theorem ne_or_intro {Γ : Ctx} {e P : Term} (h : PForm E S U k1 Γ e P) :
    (∃ t, t.erase = e ∧ PInf E S U k1 Γ t P) ∨
      ∃ T hd, S.DefEq P T ∧ head? T = some hd ∧ (∀ c, hd ≠ .const c) ∧
        (hd = .pi → ∃ A b, e = Term.lam A b) ∧ (hd = .sigma → ∃ a b, e = Term.pair a b) ∧
        (hd = .recEmpty → e = Term.rvalEmpty ∨ ∃ l a r, e = Term.rvalCons l a r) ∧
        (∀ l, hd = .recCons l → ∃ l' a r, e = Term.rvalCons l' a r) := by
  cases h with
  | ne he hP => exact .inl ⟨_, he, hP⟩
  | sort _ =>
    exact .inr ⟨_, .sort, RuleSet.DefEq.refl _, rfl, nofun, nofun, nofun, nofun, nofun⟩
  | pi _ _ _ _ _ =>
    exact .inr ⟨_, .sort, RuleSet.DefEq.refl _, rfl, nofun, nofun, nofun, nofun, nofun⟩
  | sigma _ _ _ _ _ =>
    exact .inr ⟨_, .sort, RuleSet.DefEq.refl _, rfl, nofun, nofun, nofun, nofun, nofun⟩
  | ident =>
    exact .inr ⟨_, .sort, RuleSet.DefEq.refl _, rfl, nofun, nofun, nofun, nofun, nofun⟩
  | recTy _ _ =>
    exact .inr ⟨_, .sort, RuleSet.DefEq.refl _, rfl, nofun, nofun, nofun, nofun, nofun⟩
  | lam hP => exact .inr ⟨_, .pi, hP, rfl, nofun, fun _ ↦ ⟨_, _, rfl⟩, nofun, nofun, nofun⟩
  | pair hP => exact .inr ⟨_, .sigma, hP, rfl, nofun, nofun, fun _ ↦ ⟨_, _, rfl⟩, nofun, nofun⟩
  | refl hP => exact .inr ⟨_, .ident, hP, rfl, nofun, nofun, nofun, nofun, nofun⟩
  | rvalEmpty hP =>
    exact .inr ⟨_, .recEmpty, hP, rfl, nofun, nofun, nofun, fun _ ↦ .inl rfl, nofun⟩
  | rvalCons hP hR =>
    obtain ⟨hd₀, hhd₀, hcase⟩ := RuleSet.DefEq.head?_isRecTy hR
    refine .inr ⟨_, hd₀, hP, hhd₀, ?_, ?_, ?_, fun _ ↦ .inr ⟨_, _, _, rfl⟩,
      fun _ _ ↦ ⟨_, _, _, rfl⟩⟩
    · rcases hcase with rfl | ⟨l, rfl⟩ <;> nofun
    · rcases hcase with rfl | ⟨l, rfl⟩ <;> nofun
    · rcases hcase with rfl | ⟨l, rfl⟩ <;> nofun

/-- The principal type of a neutral term is that of principal inference. -/
theorem of_isNe {Γ : Ctx} {e P : Term} (h : PForm E S U k1 Γ e P) (hne : e.IsNe = true) :
    ∃ t, t.erase = e ∧ PInf E S U k1 Γ t P := by
  cases h with
  | ne he hP => exact ⟨_, he, hP⟩
  | pi he _ _ _ _ => subst he; simp [Term.erase, Term.IsNe] at hne
  | sigma he _ _ _ _ => subst he; simp [Term.erase, Term.IsNe] at hne
  | recTy hR _ => cases hR <;> simp [Term.IsNe] at hne
  | _ => simp [Term.IsNe] at hne

/-- The principal type of a universe is its successor. -/
theorem sort_inv {Γ : Ctx} {ℓ : Level} {P : Term} (h : PForm E S U k1 Γ (Term.sort ℓ) P) :
    P = Term.sort (.succ ℓ) := by
  cases h with
  | ne he hP =>
    have := hP.isNe
    rw [he] at this
    simp [Term.IsNe] at this
  | sort _ => rfl
  | pi he _ _ _ _ => simp [Term.erase] at he
  | sigma he _ _ _ _ => simp [Term.erase] at he
  | recTy hR _ => cases hR

/-- The principal type of a `Π`-type is the impredicative maximum of the universes of typed
components. -/
theorem pi_inv {Γ : Ctx} {A₀ B₀ P : Term} (h : PForm E S U k1 Γ (Term.pi A₀ B₀) P) :
    ∃ A B C₁ C₂ ℓ₁ ℓ₂, A.erase = A₀ ∧ B.erase = B₀ ∧ Inf E S U k1 Γ A C₁ ∧
      E.TypeSort S U k1 C₁ ℓ₁ ∧ Inf E S U k1 (A :: Γ) B C₂ ∧ E.TypeSort S U k1 C₂ ℓ₂ ∧
      P = Term.sort (.imax ℓ₁ ℓ₂) := by
  cases h with
  | ne he hP =>
    have := hP.isNe
    rw [he] at this
    simp [Term.IsNe] at this
  | pi he hA hC₁ hB hC₂ =>
    simp only [Term.erase, Term.pi.injEq] at he
    exact ⟨_, _, _, _, _, _, he.1, he.2, hA, hC₁, hB, hC₂, rfl⟩
  | sigma he _ _ _ _ => simp [Term.erase] at he
  | recTy hR _ => cases hR

/-- The principal type of a `Σ`-type is the maximum of the universes of typed components. -/
theorem sigma_inv {Γ : Ctx} {A₀ B₀ P : Term} (h : PForm E S U k1 Γ (Term.sigma A₀ B₀) P) :
    ∃ A B C₁ C₂ ℓ₁ ℓ₂, A.erase = A₀ ∧ B.erase = B₀ ∧ Inf E S U k1 Γ A C₁ ∧
      E.TypeSort S U k1 C₁ ℓ₁ ∧ Inf E S U k1 (A :: Γ) B C₂ ∧ E.TypeSort S U k1 C₂ ℓ₂ ∧
      P = Term.sort (.max ℓ₁ ℓ₂) := by
  cases h with
  | ne he hP =>
    have := hP.isNe
    rw [he] at this
    simp [Term.IsNe] at this
  | pi he _ _ _ _ => simp [Term.erase] at he
  | sigma he hA hC₁ hB hC₂ =>
    simp only [Term.erase, Term.sigma.injEq] at he
    exact ⟨_, _, _, _, _, _, he.1, he.2, hA, hC₁, hB, hC₂, rfl⟩
  | recTy hR _ => cases hR

/-- The principal type of an identity type is `Sort 0`. -/
theorem ident_inv {Γ : Ctx} {A a b P : Term} (h : PForm E S U k1 Γ (Term.ident A a b) P) :
    P = Term.sort .zero := by
  cases h with
  | ne he hP =>
    have := hP.isNe
    rw [he] at this
    simp [Term.IsNe] at this
  | pi he _ _ _ _ => simp [Term.erase] at he
  | sigma he _ _ _ _ => simp [Term.erase] at he
  | ident => rfl
  | recTy hR _ => cases hR

/-- The principal type of a record type is the universe two above its level. -/
theorem recTy_inv {Γ : Ctx} {e P : Term} {w : Level} (h : PForm E S U k1 Γ e P)
    (hR : e.IsRecTy w) : P = Term.sort (.succ (.succ w)) := by
  cases h with
  | ne he hP =>
    have := hP.isNe
    rw [he] at this
    cases hR <;> simp [Term.IsNe] at this
  | recTy hR' _ => rw [hR.unique_level hR']
  | pi he _ _ _ _ =>
    simp only [Term.erase] at he
    subst he
    cases hR
  | sigma he _ _ _ _ =>
    simp only [Term.erase] at he
    subst he
    cases hR
  | _ => cases hR

/-- The principal type of an abstraction is joinable with a `Π`-type. -/
theorem lam_inv {Γ : Ctx} {A b P : Term} (h : PForm E S U k1 Γ (Term.lam A b) P) :
    ∃ A' B', S.DefEq P (Term.pi A' B') := by
  cases h with
  | ne he hP =>
    have := hP.isNe
    rw [he] at this
    simp [Term.IsNe] at this
  | pi he _ _ _ _ => simp [Term.erase] at he
  | sigma he _ _ _ _ => simp [Term.erase] at he
  | recTy hR _ => cases hR
  | lam hP => exact ⟨_, _, hP⟩

/-- The principal type of a pair is joinable with a `Σ`-type. -/
theorem pair_inv {Γ : Ctx} {a b P : Term} (h : PForm E S U k1 Γ (Term.pair a b) P) :
    ∃ A B, S.DefEq P (Term.sigma A B) := by
  cases h with
  | ne he hP =>
    have := hP.isNe
    rw [he] at this
    simp [Term.IsNe] at this
  | pi he _ _ _ _ => simp [Term.erase] at he
  | sigma he _ _ _ _ => simp [Term.erase] at he
  | recTy hR _ => cases hR
  | pair hP => exact ⟨_, _, hP⟩

/-- The principal type of a reflexivity proof is joinable with an identity type. -/
theorem refl_inv {Γ : Ctx} {a P : Term} (h : PForm E S U k1 Γ (Term.refl a) P) :
    ∃ A x y, S.DefEq P (Term.ident A x y) := by
  cases h with
  | ne he hP =>
    have := hP.isNe
    rw [he] at this
    simp [Term.IsNe] at this
  | pi he _ _ _ _ => simp [Term.erase] at he
  | sigma he _ _ _ _ => simp [Term.erase] at he
  | recTy hR _ => cases hR
  | refl hP => exact ⟨_, _, _, hP⟩

/-- The principal type of the empty record literal is joinable with an empty record type. -/
theorem rvalEmpty_inv {Γ : Ctx} {P : Term} (h : PForm E S U k1 Γ Term.rvalEmpty P) :
    ∃ w, S.DefEq P (Term.recEmpty w) := by
  cases h with
  | ne he hP =>
    have := hP.isNe
    rw [he] at this
    simp [Term.IsNe] at this
  | pi he _ _ _ _ => simp [Term.erase] at he
  | sigma he _ _ _ _ => simp [Term.erase] at he
  | recTy hR _ => cases hR
  | rvalEmpty hP => exact ⟨_, hP⟩

/-- The principal type of a record literal with a field is joinable with a record type. -/
theorem rvalCons_inv {Γ : Ctx} {l : Name} {a r P : Term}
    (h : PForm E S U k1 Γ (Term.rvalCons l a r) P) : ∃ R w, S.DefEq P R ∧ R.IsRecTy w := by
  cases h with
  | ne he hP =>
    have := hP.isNe
    rw [he] at this
    simp [Term.IsNe] at this
  | pi he _ _ _ _ => simp [Term.erase] at he
  | sigma he _ _ _ _ => simp [Term.erase] at he
  | recTy hR _ => cases hR
  | rvalCons hP hR => exact ⟨_, _, hP, hR⟩

/-- A term whose principal type is a universe, or `Class` in `K₁`, is neutral or a type former:
the principal type of an introduction form is joinable with the former it introduces. -/
theorem type_form (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {e P : Term} {u : Level}
    (h : PForm E S U k1 Γ e P) (hP : E.TypeSort S U k1 P u) :
    e.IsNe = true ∨ (∃ ℓ, e = Term.sort ℓ) ∨ (∃ A B, e = Term.pi A B) ∨
      (∃ A B, e = Term.sigma A B) ∨ (∃ A a b, e = Term.ident A a b) ∨ ∃ w, e.IsRecTy w := by
  cases h with
  | ne he hPI => exact .inl (he ▸ hPI.isNe)
  | sort _ => exact .inr (.inl ⟨_, rfl⟩)
  | pi he _ _ _ _ => exact .inr (.inr (.inl ⟨_, _, he.symm⟩))
  | sigma he _ _ _ _ => exact .inr (.inr (.inr (.inl ⟨_, _, he.symm⟩)))
  | ident => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))
  | recTy hR _ => exact .inr (.inr (.inr (.inr (.inr ⟨_, hR⟩))))
  | lam hPT => exact absurd hPT (hP.ne_former hS hL (hd := .pi) rfl nofun nofun)
  | pair hPT => exact absurd hPT (hP.ne_former hS hL (hd := .sigma) rfl nofun nofun)
  | refl hPT => exact absurd hPT (hP.ne_former hS hL (hd := .ident) rfl nofun nofun)
  | rvalEmpty hPT => exact absurd hPT (hP.ne_former hS hL (hd := .recEmpty) rfl nofun nofun)
  | rvalCons hPT hR =>
    obtain ⟨hd₀, hhd₀, hcase⟩ := RuleSet.DefEq.head?_isRecTy hR
    refine absurd hPT (hP.ne_former hS hL hhd₀ ?_ ?_)
    · rcases hcase with rfl | ⟨l, rfl⟩ <;> nofun
    · rcases hcase with rfl | ⟨l, rfl⟩ <;> nofun

end PForm

/-! ### The principal type of a weak-head normal form -/

/-- The statement of the main lemma, by judgment shape: a typed term whose erasure is a weak-head
normal form has a principal type by the form of the erasure, from which its type is reached; or
its type is a join target. The second case is that of a projection out of a record whose type
lies below the record type by `Join-L` only: the erasure drops the annotation that names the
record type, and no type of the erasure is principal. -/
def KJudgment.PFormMotive (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (S₀ : RuleSet) :
    KJudgment → Prop
  | .inf Γ t D => S₀.Whnf t.erase →
      (∃ P, PForm E S U k1 Γ t.erase P ∧ KReach E S U k1 Γ P D) ∨ E.IsJoinTarget S D
  | .chk Γ t D => S₀.Whnf t.erase →
      (∃ P, PForm E S U k1 Γ t.erase P ∧ KReach E S U k1 Γ P D) ∨ E.IsJoinTarget S D
  | .sub _ _ _ => True

/-- The main lemma, by induction on the derivation. An elimination follows the principal type
of its head, read through the inversion of the chain at the former the rule names; an
introduction form at the head contradicts that the erasure is a weak-head normal form, or the
former. Rules `Chk-Sub`, `Sing-I` and `Join-I` extend the chain. A head whose type is a join
target is not applied and has no components, a join target being joinable with neither a
`Π`-type nor a `Σ`-type; a field of it is a join target (`Env.IsJoinTarget.recField`), and so
is a type above it (`SubK.joinTarget_right`) and a singleton over it. -/
theorem Bidir.pformMotive (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {S₀ : RuleSet} {j : KJudgment} (h : Bidir E S U k1 j) : j.PFormMotive E S U k1 S₀ := by
  induction h with
  | var h =>
    intro _
    exact .inl ⟨_, .ne rfl (.var h), .refl⟩
  | sort hℓ =>
    intro _
    exact .inl ⟨_, .sort hℓ, .refl⟩
  | @const Γ c ls m A hc hlen hls =>
    intro _
    by_cases hcl : k1 = true ∧ ∃ cls, E.KGClassCls S c cls
    · obtain ⟨hk, cls, hcc⟩ := hcl
      rw [hcc.type?_class] at hc
      obtain ⟨rfl, rfl⟩ : 0 = m ∧ Term.sort (.succ .zero) = A := by simpa using hc
      obtain rfl : ls = [] := List.length_eq_zero_iff.mp hlen
      exact .inl ⟨Term.const cls [],
        .ne (t := ann (Term.const c []) (Term.const cls [])) rfl (.cls hk hcc),
        .of_sub (.subClassSet hk (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) hcc.kgCls
          (Level.CumLe.refl _) trivial)⟩
    · exact .inl ⟨_, .ne rfl (.const hc hlen hls fun hk cls hcc ↦ hcl ⟨hk, cls, hcc⟩), .refl⟩
  | piF hA hC₁ hB hC₂ _ _ =>
    intro _
    exact .inl ⟨_, .pi rfl hA hC₁ hB hC₂, .refl⟩
  | infLam _ _ _ _ _ =>
    intro _
    exact .inl ⟨_, .lam (RuleSet.DefEq.refl _), .refl⟩
  | @infApp Γ f a C A B ℓ _ hC hpi ha ihf _ _ =>
    intro hw
    rcases ihf hw.app_fun with ⟨P, hP, hreach⟩ | hjt
    swap
    · exact absurd hC (hjt.ne_pi hS hL)
    obtain ⟨A', B', ℓ', hPpi, hpi', hAA', hsub⟩ := hreach.pi_inv hE hS hL hC hpi
    rcases hP.ne_or_intro with ⟨t', ht', hPI⟩ | ⟨T, hd, hPT, hT, hnc, hlam, -⟩
    · obtain ⟨⟨D', ℓ'', hA'D, hD'⟩, -, -⟩ := hpi'.pi_inv
      have ha' := Chk.conv hS hL ha hAA'.symm hA'D hD'
      refine .inl ⟨_, .ne (t := Term.app t' a) ?_ (.app hPI hPpi hpi' ha'),
        .sub (.of_sub (SubK.subst₀ hE (SubK.ctxConv₀ hS hL hsub hAA'.symm) ha'.inf_ann))
          (.subConv (RuleSet.DefEq.inst (RuleSet.DefEq.refl _)
            (RuleSet.DefEq.of_erase_eq (a := ann a A') (b := ann a A) rfl) 0))⟩
      simp only [Term.erase, ht']
    · have hhd : hd = .pi := RuleSet.DefEq.head_eq (hPT.symm.trans hS hL hPpi) hT rfl
        (fun c e ↦ absurd e (hnc c)) nofun
      obtain ⟨A₀, b₀, he⟩ := hlam hhd
      have hw' : S₀.Whnf (Term.app _ _) := hw
      rw [he] at hw'
      exact absurd hw' RuleSet.Whnf.not_app_lam
  | sigmaF hA hC₁ hB hC₂ _ _ =>
    intro _
    exact .inl ⟨_, .sigma rfl hA hC₁ hB hC₂, .refl⟩
  | infFst _ hC hsig ihp _ =>
    intro hw
    rcases ihp hw.fst_arg with ⟨P, hP, hreach⟩ | hjt
    swap
    · exact absurd hC (hjt.ne_sigma hS hL)
    have hPs := hreach.sigma_inv hE hS hL hC
    rcases hP.ne_or_intro with ⟨t', ht', hPI⟩ | ⟨T, hd, hPT, hT, hnc, -, hpair, -⟩
    · refine .inl ⟨_, .ne (t := Term.fst t') ?_ (.fst hPI hPs hsig), .refl⟩
      simp only [Term.erase, ht']
    · have hhd : hd = .sigma := RuleSet.DefEq.head_eq (hPT.symm.trans hS hL hPs) hT rfl
        (fun c e ↦ absurd e (hnc c)) nofun
      obtain ⟨a₀, b₀, he⟩ := hpair hhd
      have hw' : S₀.Whnf (Term.fst _) := hw
      rw [he] at hw'
      exact absurd hw' RuleSet.Whnf.not_fst_pair
  | @infSnd Γ p C A B ℓ _ hC hsig ihp _ =>
    intro hw
    rcases ihp hw.snd_arg with ⟨P, hP, hreach⟩ | hjt
    swap
    · exact absurd hC (hjt.ne_sigma hS hL)
    have hPs := hreach.sigma_inv hE hS hL hC
    rcases hP.ne_or_intro with ⟨t', ht', hPI⟩ | ⟨T, hd, hPT, hT, hnc, -, hpair, -⟩
    · have he : (Term.snd t').erase = (Term.snd p).erase := by simp only [Term.erase, ht']
      have he' : (Term.fst t').erase = (Term.fst p).erase := by simp only [Term.erase, ht']
      exact .inl ⟨_, .ne he (.snd hPI hPs hsig),
        .of_defEq (RuleSet.DefEq.inst (RuleSet.DefEq.refl _) (RuleSet.DefEq.of_erase_eq he') 0)⟩
    · have hhd : hd = .sigma := RuleSet.DefEq.head_eq (hPT.symm.trans hS hL hPs) hT rfl
        (fun c e ↦ absurd e (hnc c)) nofun
      obtain ⟨a₀, b₀, he⟩ := hpair hhd
      have hw' : S₀.Whnf (Term.snd _) := hw
      rw [he] at hw'
      exact absurd hw' RuleSet.Whnf.not_snd_pair
  | idF _ _ _ _ _ _ _ =>
    intro _
    exact .inl ⟨_, .ident, .refl⟩
  | infJ hC hT hpi ha hd hb hp _ _ _ _ _ _ =>
    intro _
    exact .inl ⟨_, .ne rfl (.jelim (.infJ hC hT hpi ha hd hb hp)), .refl⟩
  | infAnn _ _ _ _ iha => exact iha
  | chkLam _ _ hCpi _ _ _ _ _ _ _ _ _ =>
    intro _
    exact .inl ⟨_, .lam hCpi, .refl⟩
  | chkPair _ _ hCs _ _ _ _ _ _ _ =>
    intro _
    exact .inl ⟨_, .pair hCs, .refl⟩
  | chkRefl _ _ hCid _ _ _ _ _ _ _ =>
    intro _
    exact .inl ⟨_, .refl hCid, .refl⟩
  | chkSub _ _ _ hsub _ iha _ =>
    intro hw
    rcases iha hw with ⟨P, hP, hreach⟩ | hjt
    · exact .inl ⟨P, hP, .sub hreach hsub⟩
    · exact .inr (SubK.joinTarget_right hS hL hjt hsub)
  | chkSing hk _ _ hCs hs hl hT ha _ _ iha =>
    intro hw
    rcases iha hw with ⟨P, hP, hreach⟩ | ⟨hTD, hD⟩
    · exact .inl ⟨P, hP, .sing hk hreach hCs hs hl hT ha⟩
    · exact .inr (.mk (hCs.trans hS hL (RuleSet.DefEq.app
        (RuleSet.DefEq.app (RuleSet.DefEq.refl _) hTD) (RuleSet.DefEq.refl _))) (.sing hs hD))
  | chkJoin hk _ _ hCj hj hl hT₁ hT₂ hT _ _ _ _ iha =>
    intro hw
    rcases iha hw with ⟨P, hP, hreach⟩ | -
    · exact .inl ⟨P, hP, .join hk hreach hT hCj hj hl hT₁ hT₂⟩
    · exact .inr (.ofJoin hCj hj)
  | recEmptyF _ hw =>
    intro _
    exact .inl ⟨_, .recTy (.empty _) hw, .refl⟩
  | recConsF _ _ _ _ hR hRs hfresh _ _ =>
    intro _
    exact .inl
      ⟨_, .recTy (Term.IsRecTy.erase (.cons _ _ _ hRs hfresh)) (Inf.recTy_wf hRs hR), .refl⟩
  | @infProj Γ r C R A l w hk _ hCR hR hRs hf ihr _ =>
    intro hw
    rcases ihr hw.proj_arg with ⟨P, hP, hreach⟩ | hjt
    swap
    · exact .inr (hjt.recField hS hL hCR hRs hf)
    rcases hreach.recTy_inv hE hS hL hCR hRs hR with ⟨R₀, w₀, hR₀s, hR₀, hover, hsub⟩ | hjt
    swap
    · exact .inr (hjt.recField hS hL (RuleSet.DefEq.refl _) hRs hf)
    have hw₀ : w₀.WF U := Inf.recTy_wf hR₀s hR₀
    rcases hP.ne_or_intro with ⟨t', ht', hPI⟩ | ⟨T, hd, hPT, hT, hnc, -, -, hemp, hcons⟩
    · have ht₀ : Inf E S U k1 Γ (ann t' R₀) R₀ :=
        Chk.inf_ann (KType.chkSub ⟨_, _, hR₀, .sort (RuleSet.DefEq.refl _) hw₀⟩
          (hPI.inf hS hL) (hover.sub_recTy hS hL hk hR₀s))
      obtain ⟨B₀, hB₀, hsubB⟩ := SubK.rec_field_sub hE hS hL ht₀
        (RuleSet.DefEq.of_erase_eq (a := ann t' R₀) ht') hR₀s hRs hsub hf
      refine .inl ⟨B₀, .ne (t := Term.proj (ann t' R₀) l) ?_ (.proj hk hPI hover hR₀ hR₀s hB₀),
        .of_sub hsubB⟩
      simp only [Term.erase, ht']
    · exfalso
      have hcons' : ∀ l' a' r', r.erase = Term.rvalCons l' a' r' → False := by
        intro l' a' r' he
        have hw' : S₀.Whnf (Term.proj _ _) := hw
        rw [he] at hw'
        exact RuleSet.Whnf.not_proj_rvalCons hw'
      cases hover with
      | here hPR₀ =>
        obtain ⟨hd₀, hhd₀, hcase⟩ := RuleSet.DefEq.head?_isRecTy hR₀s
        have hhd : hd = hd₀ := RuleSet.DefEq.head_eq (hPT.symm.trans hS hL hPR₀) hT hhd₀
          (fun c e ↦ absurd e (hnc c))
          (fun c e ↦ by rcases hcase with rfl | ⟨l', rfl⟩ <;> cases e)
        subst hhd
        rcases hcase with rfl | ⟨l', rfl⟩
        · rcases hemp rfl with he | ⟨l', a', r', he⟩
          · cases hR₀s with
            | empty _ =>
              have hchk : Chk E S U k1 Γ Term.rvalEmpty (Term.recEmpty w₀) :=
                .chkRvalEmpty hk hR₀ (.sort (RuleSet.DefEq.refl _) hw₀) (RuleSet.DefEq.refl _)
                  hw₀
              obtain ⟨B₀, hB₀, -⟩ := SubK.rec_field_sub hE hS hL hchk.inf_ann
                (RuleSet.DefEq.of_erase_eq (a := ann Term.rvalEmpty (Term.recEmpty w₀))
                  he.symm) (.empty _) hRs hsub hf
              have hsome : (Term.recFieldType? (ann Term.rvalEmpty (Term.recEmpty w₀)) l
                  (Term.recEmpty w₀)).isSome := by rw [hB₀]; rfl
              rw [Term.recFieldType?_isSome_iff] at hsome
              simp [Term.recLabels] at hsome
            | cons _ _ _ _ _ => simp [Term.head?] at hhd₀
          · exact hcons' _ _ _ he
        · obtain ⟨l'', a', r', he⟩ := hcons _ rfl
          exact hcons' _ _ _ he
      | layer _ hPs hs _ _ _ _ =>
        exact hnc _ (RuleSet.DefEq.head_eq (hPT.symm.trans hS hL hPs) hT rfl
          (fun c e ↦ absurd e (hnc c)) (fun _ e ↦ by cases e; exact hs.arity))
  | chkRvalEmpty _ _ _ hCw _ _ =>
    intro _
    exact .inl ⟨_, .rvalEmpty hCw, .refl⟩
  | chkRvalConsHit _ _ _ hC hrec _ _ _ _ _ _ =>
    intro _
    obtain ⟨_, _, -, -, -, -, -, -, hRs, hfresh⟩ := Inf.recCons_inv hrec
    exact .inl ⟨_, .rvalCons hC (.cons _ _ _ hRs hfresh), .refl⟩
  | chkRvalConsExtra _ _ _ hCR _ hRs _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro _
    exact .inl ⟨_, .rvalCons hCR hRs, .refl⟩
  | chkClassMem hk _ _ hTcls hc _ =>
    intro _
    exact .inl ⟨_, .ne (t := ann (Term.const _ []) (Term.const _ [])) rfl (.cls hk hc),
      .of_defEq hTcls.symm⟩
  | _ => trivial

variable (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
include hE hS hL

/-- The main lemma for inference: a term that infers a type and whose erasure is a weak-head
normal form has a principal type, by the form of the erasure, from which the type is reached;
or the type is a join target. -/
theorem Inf.pform {S₀ : RuleSet} {Γ : Ctx} {t D : Term} (h : Inf E S U k1 Γ t D)
    (hw : S₀.Whnf t.erase) :
    (∃ P, PForm E S U k1 Γ t.erase P ∧ KReach E S U k1 Γ P D) ∨ E.IsJoinTarget S D :=
  h.pformMotive hE hS hL hw

/-- The main lemma for checking: a term that checks against a type and whose erasure is a
weak-head normal form has a principal type, by the form of the erasure, from which the type is
reached; or the type is a join target. -/
theorem Chk.pform {S₀ : RuleSet} {Γ : Ctx} {t D : Term} (h : Chk E S U k1 Γ t D)
    (hw : S₀.Whnf t.erase) :
    (∃ P, PForm E S U k1 Γ t.erase P ∧ KReach E S U k1 Γ P D) ∨ E.IsJoinTarget S D :=
  h.pformMotive hE hS hL hw

/-- The main lemma for a type: a universe, or `Class` in `K₁`, is not a join target, so a type
whose erasure is a weak-head normal form has a principal type, by the form of the erasure, from
which its type is reached. -/
theorem Inf.pform_type {S₀ : RuleSet} {Γ : Ctx} {X D : Term} {u : Level}
    (h : Inf E S U k1 Γ X D) (hD : E.TypeSort S U k1 D u) (hw : S₀.Whnf X.erase) :
    ∃ P, PForm E S U k1 Γ X.erase P ∧ KReach E S U k1 Γ P D :=
  (h.pform hE hS hL hw).resolve_right (hD.not_joinTarget hS hL)

/-! ### The interface of the type checker -/

/-- A term that infers a type and whose erasure is a neutral weak-head normal form: a term with
the same erasure infers a principal type by principal inference, from which the type is
reached; or the type is a join target. -/
theorem Inf.principal_ne {S₀ : RuleSet} {Γ : Ctx} {t D : Term} (h : Inf E S U k1 Γ t D)
    (hw : S₀.Whnf t.erase) (hne : t.erase.IsNe = true) :
    (∃ t' C, t'.erase = t.erase ∧ PInf E S U k1 Γ t' C ∧ KReach E S U k1 Γ C D) ∨
      E.IsJoinTarget S D := by
  rcases h.pform hE hS hL hw with ⟨P, hP, hreach⟩ | hjt
  · obtain ⟨t', ht', hPI⟩ := hP.of_isNe hne
    exact .inl ⟨t', P, ht', hPI, hreach⟩
  · exact .inr hjt

/-- A type whose erasure is a neutral weak-head normal form: the principal type of a term with
the same erasure is a universe, or `Class` in `K₁`, at a level below that of the type in the
order of cumulativity. -/
theorem Inf.principal_ne_sort {S₀ : RuleSet} {Γ : Ctx} {X D : Term} {u : Level}
    (h : Inf E S U k1 Γ X D) (hD : E.TypeSort S U k1 D u) (hw : S₀.Whnf X.erase)
    (hne : X.erase.IsNe = true) :
    ∃ t' C u', t'.erase = X.erase ∧ PInf E S U k1 Γ t' C ∧ E.TypeSort S U k1 C u' ∧
      u'.CumLe u := by
  obtain ⟨t', C, ht', hPI, hreach⟩ :=
    (h.principal_ne hE hS hL hw hne).resolve_right (hD.not_joinTarget hS hL)
  obtain ⟨u', hu', hle⟩ := hreach.typeSort_inv hE hS hL hD
  exact ⟨t', C, u', ht', hPI, hu', hle⟩

/-- A type whose erasure is a weak-head normal form: the erasure is neutral or a type former. -/
theorem Inf.principal_type_form {S₀ : RuleSet} {Γ : Ctx} {X D : Term} {u : Level}
    (h : Inf E S U k1 Γ X D) (hD : E.TypeSort S U k1 D u) (hw : S₀.Whnf X.erase) :
    X.erase.IsNe = true ∨ (∃ ℓ, X.erase = Term.sort ℓ) ∨ (∃ A B, X.erase = Term.pi A B) ∨
      (∃ A B, X.erase = Term.sigma A B) ∨ (∃ A a b, X.erase = Term.ident A a b) ∨
      ∃ w, X.erase.IsRecTy w := by
  obtain ⟨P, hP, hreach⟩ := h.pform_type hE hS hL hD hw
  obtain ⟨u', hu', -⟩ := hreach.typeSort_inv hE hS hL hD
  exact hP.type_form hS hL hu'

/-- A type whose erasure is a universe lies in no universe below the successor. -/
theorem Inf.principal_sort {Γ : Ctx} {X D : Term} {u ℓ : Level} (h : Inf E S U k1 Γ X D)
    (hD : E.TypeSort S U k1 D u) (he : X.erase = Term.sort ℓ) : (Level.succ ℓ).CumLe u := by
  obtain ⟨P, hP, hreach⟩ := h.pform_type hE hS hL (S₀ := S) hD (he ▸ RuleSet.whnf_sort ℓ)
  rw [he] at hP
  obtain rfl := hP.sort_inv
  exact hreach.sort_cumLe hE hS hL hD

/-- A type whose erasure is a `Π`-type: it has typed components with the erasures of those of
the erasure, and lies in no universe below the impredicative maximum of theirs. -/
theorem Inf.principal_pi {Γ : Ctx} {X D A₀ B₀ : Term} {u : Level} (h : Inf E S U k1 Γ X D)
    (hD : E.TypeSort S U k1 D u) (he : X.erase = Term.pi A₀ B₀) :
    ∃ A B C₁ C₂ ℓ₁ ℓ₂, A.erase = A₀ ∧ B.erase = B₀ ∧ Inf E S U k1 Γ A C₁ ∧
      E.TypeSort S U k1 C₁ ℓ₁ ∧ Inf E S U k1 (A :: Γ) B C₂ ∧ E.TypeSort S U k1 C₂ ℓ₂ ∧
      (Level.imax ℓ₁ ℓ₂).CumLe u := by
  obtain ⟨P, hP, hreach⟩ :=
    h.pform_type hE hS hL (S₀ := S) hD (he ▸ RuleSet.whnf_pi A₀ B₀)
  rw [he] at hP
  obtain ⟨A, B, C₁, C₂, ℓ₁, ℓ₂, hA₀, hB₀, hA, hC₁, hB, hC₂, rfl⟩ := hP.pi_inv
  exact ⟨A, B, C₁, C₂, ℓ₁, ℓ₂, hA₀, hB₀, hA, hC₁, hB, hC₂, hreach.sort_cumLe hE hS hL hD⟩

/-- A type whose erasure is a `Σ`-type: it has typed components with the erasures of those of
the erasure, and lies in no universe below the maximum of theirs. -/
theorem Inf.principal_sigma {Γ : Ctx} {X D A₀ B₀ : Term} {u : Level} (h : Inf E S U k1 Γ X D)
    (hD : E.TypeSort S U k1 D u) (he : X.erase = Term.sigma A₀ B₀) :
    ∃ A B C₁ C₂ ℓ₁ ℓ₂, A.erase = A₀ ∧ B.erase = B₀ ∧ Inf E S U k1 Γ A C₁ ∧
      E.TypeSort S U k1 C₁ ℓ₁ ∧ Inf E S U k1 (A :: Γ) B C₂ ∧ E.TypeSort S U k1 C₂ ℓ₂ ∧
      (Level.max ℓ₁ ℓ₂).CumLe u := by
  obtain ⟨P, hP, hreach⟩ :=
    h.pform_type hE hS hL (S₀ := S) hD (he ▸ RuleSet.whnf_sigma A₀ B₀)
  rw [he] at hP
  obtain ⟨A, B, C₁, C₂, ℓ₁, ℓ₂, hA₀, hB₀, hA, hC₁, hB, hC₂, rfl⟩ := hP.sigma_inv
  exact ⟨A, B, C₁, C₂, ℓ₁, ℓ₂, hA₀, hB₀, hA, hC₁, hB, hC₂, hreach.sort_cumLe hE hS hL hD⟩

/-- A type whose erasure is an identity type lies in no universe but `Sort 0`. -/
theorem Inf.principal_ident {Γ : Ctx} {X D A₀ a₀ b₀ : Term} {u : Level}
    (h : Inf E S U k1 Γ X D) (hD : E.TypeSort S U k1 D u)
    (he : X.erase = Term.ident A₀ a₀ b₀) : Level.zero.CumLe u := by
  obtain ⟨P, hP, hreach⟩ :=
    h.pform_type hE hS hL (S₀ := S) hD (he ▸ RuleSet.whnf_ident A₀ a₀ b₀)
  rw [he] at hP
  obtain rfl := hP.ident_inv
  exact hreach.sort_cumLe hE hS hL hD

/-- A type whose erasure is a record type of level `w` lies in no universe below the one two
above `w`. -/
theorem Inf.principal_recTy {Γ : Ctx} {X D : Term} {u w : Level} (h : Inf E S U k1 Γ X D)
    (hD : E.TypeSort S U k1 D u) (hR : X.erase.IsRecTy w) :
    (Level.succ (.succ w)).CumLe u := by
  have hw : ∀ {e : Term}, e.IsRecTy w → S.Whnf e := by
    intro e he
    cases he with
    | empty _ => exact RuleSet.whnf_recEmpty _
    | cons _ _ _ _ _ => exact RuleSet.whnf_recCons _ _ _
  obtain ⟨P, hP, hreach⟩ := h.pform_type hE hS hL hD (hw hR)
  obtain rfl := hP.recTy_inv hR
  exact hreach.sort_cumLe hE hS hL hD

/-- A term of type `Class` whose erasure is a weak-head normal form: the erasure is neutral, and
the principal type of a term with the same erasure is `Class`. -/
theorem Inf.principal_cls {S₀ : RuleSet} {Γ : Ctx} {X D : Term} {cls : Name}
    (h : Inf E S U k1 Γ X D) (hD : S.DefEq D (Term.const cls [])) (hc : E.KGCls S cls)
    (hw : S₀.Whnf X.erase) :
    X.erase.IsNe = true ∧
      ∃ t' C, t'.erase = X.erase ∧ PInf E S U k1 Γ t' C ∧ S.DefEq C (Term.const cls []) := by
  obtain ⟨P, hP, hreach⟩ :=
    (h.pform hE hS hL hw).resolve_right fun hjt ↦ hjt.ne_cls hS hL hc hD
  have hPc := hreach.cls_inv hE hS hL hD hc
  rcases hP.ne_or_intro with ⟨t', ht', hPI⟩ | ⟨T, hd, hPT, hT, hnc, -⟩
  · exact ⟨ht' ▸ hPI.isNe, t', P, ht', hPI, hPc⟩
  · exact absurd (RuleSet.DefEq.head_eq (hPT.symm.trans hS hL hPc) hT rfl
      (fun c e ↦ absurd e (hnc c)) (fun _ e ↦ by cases e; exact hc.arity)) (hnc _)

end Eigenius
