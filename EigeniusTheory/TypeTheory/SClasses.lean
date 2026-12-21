module

public import EigeniusTheory.TypeTheory.SUnitBoolNat

/-!
# A class system

Chapter 5, Sections 5.5, 5.6, and 5.8 (Rules `Class-Ent`, `Class-Sub`, and `Mem`) and Section 5.9
(`thm:kg-model`), for a test case.

The class system `people` declares `Entity`, the classes `Person` and `Agent` with
`Person ⊏ Agent`, the resource `alice`, a member of `Agent`, of type `Person`, and the formers of
joins and singletons with their eliminators. Declared after `Unit`, `Bool`, and `Nat`, its
environment is well formed and checked by the kernel (`peopleEnv_wf`, `peopleEnv_kchecked`).
`alice` infers `Person` by Rule `Const`, has the type `Agent` by Rule `Class-Sub`, which derives
the membership `alice : Agent` of Rule `Mem`, and the type `Entity` by Rule `Class-Ent`, in the
declarative system and in K₁ (`HasType.alice_agent`, `Chk.alice_agent`, `Chk.alice_entity`). It
has the singleton type `sing Person alice` by Rule `Sing-I` (`Chk.alice_sing`,
`HasType.alice_sing`) and the join `Person ∨ Agent` by Rule `Join-I` (`Chk.alice_join`), and the
join lies below `Agent` by Rule `Join-L` (`SubK.people_join`). Relative to a chain of
Grothendieck universes, no closed term of the declarative system has the type `Π P:Prop. P` in
the environment (`HasType.consistency_people`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-- The class system of the test case: `Person ⊏ Agent`, and `alice` of type `Person`. -/
def people : KGDecl where
  entity := "Entity"
  cls := "Class"
  join := "join"
  sing := "sing"
  ref := "ref"
  jcase := "jcase"
  singE := "singE"
  classes := ["Person", "Agent"]
  resources := ["alice"]
  anc C D := C = "Person" ∧ D = "Agent"
  resType _ := "Person"

/-- The environment of `Unit`, `Bool`, and `Nat` with the class system. -/
def peopleEnv : Env := dataEnv ++ [.kg people]

theorem people_wf : people.WF where
  nodup := by simp [KGDecl.names, people]
  resType _ _ := by simp [people]

theorem people_fresh : ∀ c ∈ people.names, dataEnv.find? c = none := by
  intro c hc
  simp only [people, KGDecl.names, List.cons_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false, false_or] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem peopleEnv_wf : peopleEnv.WF :=
  .kg dataEnv_wf people_fresh people_wf

theorem peopleEnv_kchecked : peopleEnv.KChecked :=
  .kg dataEnv_kchecked

theorem peopleEnv_find? {c : Name} (hc : c ∈ people.names) :
    peopleEnv.find? c = some (.kg people) :=
  Env.find?_append_singleton_new (d := .kg people) (people_fresh c hc) hc

theorem peopleEnv_type?_class {C : Name} (hC : C ∈ people.classes) :
    peopleEnv.type? C = some (0, sort (.succ .zero)) :=
  Env.type?_kg_class people_fresh hC

theorem peopleEnv_type?_entity : peopleEnv.type? "Entity" = some (0, sort (.succ .zero)) :=
  Env.type?_kg_entity people_fresh

theorem peopleEnv_type?_alice : peopleEnv.type? "alice" = some (0, const "Person" []) := by
  simp [Env.type?, peopleEnv_find? (c := "alice") (by simp [people, KGDecl.names]),
    Decl.typeOf?, people]

/-- `Person ⊑* Agent`. -/
theorem peopleEnv_anc : peopleEnv.KGAnc peopleEnv.rules "Person" "Agent" :=
  have h₁ := peopleEnv_find? (c := "Person") (by simp [people, KGDecl.names])
  have h₂ := peopleEnv_find? (c := "Agent") (by simp [people, KGDecl.names])
  ⟨people, h₁, h₂, people_wf, by simp [people], by simp [people], .single ⟨rfl, rfl⟩,
    Env.arity_kg h₁, Env.arity_kg h₂⟩

/-- `Person` is a class of the class system of `Entity`. -/
theorem peopleEnv_class : peopleEnv.KGClass peopleEnv.rules "Person" "Entity" :=
  have h₁ := peopleEnv_find? (c := "Person") (by simp [people, KGDecl.names])
  have h₂ := peopleEnv_find? (c := "Entity") (by simp [people, KGDecl.names])
  ⟨people, h₁, h₂, people_wf, by simp [people], rfl, by simp [people], Env.arity_kg h₁,
    Env.arity_kg h₂⟩

/-- `alice` infers its type `Person` (Rule `Const`). -/
theorem Inf.alice {U : Nat} {Γ : Ctx} :
    Inf peopleEnv peopleEnv.rules U true Γ (const "alice" []) (const "Person" []) :=
  .const peopleEnv_type?_alice rfl (by simp)

/-- `alice : Agent` in K₁, the membership of Rule `Mem`, by Rule `Class-Sub` from its type. -/
theorem Chk.alice_agent {U : Nat} {Γ : Ctx} :
    Chk peopleEnv peopleEnv.rules U true Γ (const "alice" []) (const "Agent" []) :=
  KType.chkSub (KType.const_set (peopleEnv_type?_class (by simp [people]))) Inf.alice
    (.subClassSub rfl (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) peopleEnv_anc)

/-- `alice : Entity` in K₁, by Rule `Class-Ent` from its type. -/
theorem Chk.alice_entity {U : Nat} {Γ : Ctx} :
    Chk peopleEnv peopleEnv.rules U true Γ (const "alice" []) (const "Entity" []) :=
  KType.chkSub (KType.const_set peopleEnv_type?_entity) Inf.alice
    (.subClassEnt rfl (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) peopleEnv_class)

/-- The join former of the class system is in force. -/
theorem peopleEnv_join : peopleEnv.KGJoin peopleEnv.rules "join" :=
  Env.kgJoin_append people_fresh people_wf

/-- The singleton former of the class system is in force. -/
theorem peopleEnv_sing : peopleEnv.KGSing peopleEnv.rules "sing" :=
  Env.kgSing_append people_fresh people_wf

/-- A class checks against `Set`. -/
theorem Chk.people_class {U : Nat} {Γ : Ctx} {C : Name} (hC : C ∈ people.classes) :
    Chk peopleEnv peopleEnv.rules U true Γ (const C []) (sort (.succ .zero)) :=
  Inf.chk_self (.const (peopleEnv_type?_class hC) rfl (by simp)) (KType.sort trivial)

/-- `alice` checks against its type `Person`. -/
theorem Chk.alice {U : Nat} {Γ : Ctx} :
    Chk peopleEnv peopleEnv.rules U true Γ (const "alice" []) (const "Person" []) :=
  Inf.chk_self Inf.alice (KType.const_set (peopleEnv_type?_class (by simp [people])))

/-- `alice : sing Person alice` in K₁, by Rule `Sing-I`. -/
theorem Chk.alice_sing {U : Nat} {Γ : Ctx} :
    Chk peopleEnv peopleEnv.rules U true Γ (const "alice" [])
      (mkSing "sing" .zero (const "Person" []) (const "alice" [])) :=
  .chkSing rfl (Inf.mkSing_sort (Env.rules_stable _) (Env.rules_levelCompat _) peopleEnv_sing
      trivial (Chk.people_class (by simp [people])) Chk.alice)
    (.sort (RuleSet.DefEq.refl _) trivial) (RuleSet.DefEq.refl _) peopleEnv_sing trivial
    (Chk.people_class (by simp [people])) Chk.alice

/-- `alice : Person ∨ Agent` in K₁, by Rule `Join-I`. -/
theorem Chk.alice_join {U : Nat} {Γ : Ctx} :
    Chk peopleEnv peopleEnv.rules U true Γ (const "alice" [])
      (mkJoin "join" .zero (const "Person" []) (const "Agent" [])) :=
  .chkJoin rfl (Inf.mkJoin_sort peopleEnv_join trivial (Chk.people_class (by simp [people]))
      (Chk.people_class (by simp [people])))
    (.sort (RuleSet.DefEq.refl _) trivial) (RuleSet.DefEq.refl _) peopleEnv_join trivial
    (Chk.people_class (by simp [people])) (Chk.people_class (by simp [people])) (Or.inl rfl)
    Chk.alice

/-- `Person ∨ Agent ⊑ Agent` in K₁, by Rule `Join-L` into the class `Agent`. -/
theorem SubK.people_join {U : Nat} {Γ : Ctx} :
    SubK peopleEnv peopleEnv.rules U true Γ
      (mkJoin "join" .zero (const "Person" []) (const "Agent" [])) (const "Agent" []) :=
  .subJoinL rfl (RuleSet.DefEq.refl _) peopleEnv_join trivial
    (Chk.people_class (by simp [people])) (Chk.people_class (by simp [people]))
    (.ofSet (RuleSet.DefEq.refl _) peopleEnv_anc.kgData_right peopleEnv_anc.type?_right)
    (.subClassSub rfl (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) peopleEnv_anc)
    (.subConv (RuleSet.DefEq.refl _))

/-- The record type `{who : C}` over a class `C` is formed at `Sort 2`. -/
theorem Inf.people_rec {U : Nat} {Γ : Ctx} {C : Name} (hC : C ∈ people.classes) :
    Inf peopleEnv peopleEnv.rules U true Γ (mkRecTy .zero [("who", const C [])])
      (sort (.succ (.succ .zero))) :=
  .recConsF rfl (.const (peopleEnv_type?_class hC) rfl (by simp))
    (.sort (RuleSet.DefEq.refl _) trivial) (le_refl _) (.recEmptyF rfl trivial) (.empty _)
    (by simp)

/-- `{who : Person} ∨ {who : Agent} ⊑ {who : Agent}` in K₁, by Rule `Join-L` into a record type
of graph data: the first component lies below it by `Rec-Sub`, with `Class-Sub` at the field,
and the second is the record type itself. -/
theorem SubK.people_join_rec {U : Nat} {Γ : Ctx} :
    SubK peopleEnv peopleEnv.rules U true Γ
      (mkJoin "join" (.succ .zero) (mkRecTy .zero [("who", const "Person" [])])
        (mkRecTy .zero [("who", const "Agent" [])]))
      (mkRecTy .zero [("who", const "Agent" [])]) := by
  have hRP := Inf.people_rec (U := U) (Γ := Γ) (C := "Person") (by simp [people])
  have hRA := Inf.people_rec (U := U) (Γ := Γ) (C := "Agent") (by simp [people])
  have hwf : (Level.succ (.succ .zero)).WF U := trivial
  refine .subJoinL rfl (RuleSet.DefEq.refl _) peopleEnv_join trivial
    (Inf.chk_self hRP (KType.sort hwf)) (Inf.chk_self hRA (KType.sort hwf)) ?_ ?_
    (.subConv (RuleSet.DefEq.refl _))
  · -- the record type on the right is graph data: its field type is a class
    exact .mk (RuleSet.DefEq.refl _)
      (.recCons (.set peopleEnv_anc.kgData_right peopleEnv_anc.type?_right) (.recEmpty _)
        (.empty _) (by simp))
  · refine .subRec rfl (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) hRP hRA (le_refl _)
      ?_ ?_
    · intro j l A' hj
      match j, hj with
      | 0, hj =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, -⟩ := hj
        simp
      | j + 1, hj => simp at hj
    · intro j l A' i A hj hi
      match j, i, hj, hi with
      | 0, 0, hj, hi =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj hi
        obtain ⟨rfl, rfl⟩ := hj
        obtain ⟨-, rfl⟩ := hi
        exact .subClassSub rfl (RuleSet.DefEq.refl _) (RuleSet.DefEq.refl _) peopleEnv_anc
      | 0, i + 1, _, hi => simp at hi
      | j + 1, _, hj, _ => simp at hj

/-- `alice : sing Person alice` in the declarative system, by Rule `Sing-I`. -/
theorem HasType.alice_sing {U : Nat} :
    HasType peopleEnv peopleEnv.rules U [] (const "alice" [])
      (mkSing "sing" .zero (const "Person" []) (const "alice" [])) :=
  .singI peopleEnv_sing (.const .empty peopleEnv_type?_alice rfl (by simp))
    (HasType.const_set .empty (peopleEnv_type?_class (by simp [people])))

/-- `alice : Agent` in the declarative system, by Rules `Sub` and `Class-Sub`. -/
theorem HasType.alice_agent {U : Nat} :
    HasType peopleEnv peopleEnv.rules U [] (const "alice" []) (const "Agent" []) :=
  .sub (.const .empty peopleEnv_type?_alice rfl (by simp)) (.subClassSub .empty peopleEnv_anc)
    (HasType.const_set .empty (peopleEnv_type?_class (by simp [people])))

/-- Theorem `thm:kg-model` for the class system of the test case, relative to a chain of
Grothendieck universes: no closed term of the declarative system has the type `Π P:Prop. P`. -/
theorem HasType.consistency_people
    (hV : ∃ V : Nat → ZFSet.{u}, (∀ n, IsGrothendieck (V n)) ∧ ∀ n, V n ∈ V (n + 1))
    (U : Nat) (a : Term) :
    ¬ HasType peopleEnv peopleEnv.rules U [] a (.pi (.sort .zero) (.bvar 0)) :=
  HasType.consistency_of_checked hV peopleEnv_wf peopleEnv_kchecked
    (fun c n A h ↦ by simp [peopleEnv, dataEnv] at h) U a

end Eigenius
