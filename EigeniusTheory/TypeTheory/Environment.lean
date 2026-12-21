module

public import EigeniusTheory.TypeTheory.Iota

/-!
# The global environment

Chapter 2, Section 2.7 (`def:mltt-environment`, Rules `δ` and `ι`).

A global environment is a sequence of declarations: axioms, which have a type and no body,
definitions, transparent or opaque, inductive declarations (`def:mltt-inductive`), which bind the
family, its constructors, and its recursor together, and the class systems of knowledge graphs
(Chapter 5), which bind `Entity`, the classes, the resources, and the formers of joins and
singletons with their eliminators, and carry no rules. Rules `Class-Ent` and `Class-Sub` read a
class system in force (`Env.KGClass`, `Env.KGAnc`), the rules of joins and singletons its formers
(`Env.KGJoin`, `Env.KGSing`), and Rules `Sing-Sub` and `Join-L` the types they lead into: graph
types, headed by its constants or record types (`Env.IsGraphType`), and among them graph data
(`Env.IsData`, `Env.IsJoinTarget`). The
first declaration binding a name is the one in force; well-formedness
requires the names to be distinct. The transparent definitions supply the `δ`-rule
`c.{ℓ̄} → t[ℓ̄/ū]`, and the inductive declarations in force supply their `ι`-rules, together the
rule set `Env.rules` of the environment. The `δ`-redexes carry no arguments, and the `ι`-rules are
stable with respect to any parallel reduction under which the constructors carry no rules, so the
rule set is stable; both commute with level equivalence. Confluence and the properties of
definitional equality therefore hold over every environment. The rules of a declaration fire only
when its bodies are closed and, for an inductive declaration, when it is closed, binds distinct
names, and is in force, which well-formedness (`fig:mltt-environment`) guarantees.
-/

@[expose] public section

namespace Eigenius

open Term

/-- The class system of a knowledge graph (Chapter 5, Sections 5.5 to 5.8): the type `Entity`,
the classes, declared subclassing `⊏`, and the resources, each with its own type, a class, which
Rules `Class-Ent` and `Class-Sub` (along `⊑*`, the reflexive-transitive closure of `⊏`) read;
and the formers of joins and singletons with their eliminators (Section 5.7). The classes and
`Entity` are types of `Set`. The type of a resource `r` is a class declared below the classes of
which `r` is a member, as the own class `C_r` of `def:kg-theory` is, so that Rule `Mem` is
`Class-Sub` from it. The joins are binary, `T₁ ∨ T₂`; the joins of more types are nested. -/
structure KGDecl where
  /-- The type `Entity` of the resources. -/
  entity : Name
  /-- The type `Class : Type₁` of declared classes (`def:kg-class-type`). -/
  cls : Name
  /-- The classes. -/
  classes : List Name
  /-- The resources. -/
  resources : List Name
  /-- Declared subclassing `C ⊏ D`, with the type of `r` below `C` for the memberships `r : C`. -/
  anc : Name → Name → Prop
  /-- The type of a resource, one of the classes: its own class `C_r` in `def:kg-theory`. -/
  resType : Name → Name
  /-- The join `T₁ ∨ T₂` of two types. -/
  join : Name
  /-- The singleton former: `sing A a` is the singleton `A_a` of the chapter, formed over `A`. -/
  sing : Name
  /-- The refinement former: `ref A C` is the meet `A ∧ C` (`def:kg-refinement`). -/
  ref : Name
  /-- The eliminator of the joins (Rule `Join-E`). -/
  jcase : Name
  /-- The eliminator of the singletons (Rule `Sing-E`). -/
  singE : Name

/-- The names a class system binds: `Entity`, `Class`, the formers of joins, singletons, and
refinements with their eliminators, the classes, and the resources. -/
def KGDecl.names (k : KGDecl) : List Name :=
  k.entity :: k.cls :: k.join :: k.sing :: k.ref :: k.jcase :: k.singE :: k.classes ++ k.resources

/-- A class system binds distinct names, and the type of each resource is one of its classes. -/
structure KGDecl.WF (k : KGDecl) : Prop where
  nodup : k.names.Nodup
  resType : ∀ r ∈ k.resources, k.resType r ∈ k.classes

theorem KGDecl.entity_mem_names (k : KGDecl) : k.entity ∈ k.names := by
  simp [KGDecl.names]

theorem KGDecl.cls_mem_names (k : KGDecl) : k.cls ∈ k.names := by
  simp [KGDecl.names]

theorem KGDecl.ref_mem_names (k : KGDecl) : k.ref ∈ k.names := by
  simp [KGDecl.names]

theorem KGDecl.mem_names_of_class {k : KGDecl} {C : Name} (h : C ∈ k.classes) : C ∈ k.names := by
  simp [KGDecl.names, h]

theorem KGDecl.mem_names_of_res {k : KGDecl} {r : Name} (h : r ∈ k.resources) : r ∈ k.names := by
  simp [KGDecl.names, h]

/-- The names of a class system are distinct. -/
structure KGDecl.Distinct (k : KGDecl) : Prop where
  entity_cls : k.entity ≠ k.cls
  entity_join : k.entity ≠ k.join
  entity_sing : k.entity ≠ k.sing
  entity_ref : k.entity ≠ k.ref
  entity_jcase : k.entity ≠ k.jcase
  entity_singE : k.entity ≠ k.singE
  entity_class : k.entity ∉ k.classes
  entity_res : k.entity ∉ k.resources
  cls_join : k.cls ≠ k.join
  cls_sing : k.cls ≠ k.sing
  cls_ref : k.cls ≠ k.ref
  cls_jcase : k.cls ≠ k.jcase
  cls_singE : k.cls ≠ k.singE
  cls_class : k.cls ∉ k.classes
  cls_res : k.cls ∉ k.resources
  join_sing : k.join ≠ k.sing
  join_ref : k.join ≠ k.ref
  join_jcase : k.join ≠ k.jcase
  join_singE : k.join ≠ k.singE
  join_class : k.join ∉ k.classes
  join_res : k.join ∉ k.resources
  sing_ref : k.sing ≠ k.ref
  sing_jcase : k.sing ≠ k.jcase
  sing_singE : k.sing ≠ k.singE
  sing_class : k.sing ∉ k.classes
  sing_res : k.sing ∉ k.resources
  ref_jcase : k.ref ≠ k.jcase
  ref_singE : k.ref ≠ k.singE
  ref_class : k.ref ∉ k.classes
  ref_res : k.ref ∉ k.resources
  jcase_singE : k.jcase ≠ k.singE
  jcase_class : k.jcase ∉ k.classes
  jcase_res : k.jcase ∉ k.resources
  singE_class : k.singE ∉ k.classes
  singE_res : k.singE ∉ k.resources
  res_class : ∀ r ∈ k.resources, r ∉ k.classes

namespace KGDecl.WF

variable {k : KGDecl} (h : k.WF)
include h

theorem distinct : k.Distinct := by
  have := h.nodup
  simp only [KGDecl.names, List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append,
    not_or] at this
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, ⟨h9, h10, h11, h12, h13, h14, h15⟩,
    ⟨h16, h17, h18, h19, h20, h21⟩, ⟨h22, h23, h24, h25, h26⟩,
    ⟨h27, h28, h29, h30⟩, ⟨h31, h32, h33⟩, ⟨h34, h35⟩, h36⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35,
    fun r hr hc ↦ List.disjoint_of_nodup_append h36 hc hr⟩

/-- `Entity` is not a class. -/
theorem entity_not_class : k.entity ∉ k.classes :=
  h.distinct.entity_class

/-- `Entity` is not a resource. -/
theorem entity_not_res : k.entity ∉ k.resources :=
  h.distinct.entity_res

/-- A resource is not a class. -/
theorem res_not_class {r : Name} (hr : r ∈ k.resources) : r ∉ k.classes :=
  h.distinct.res_class r hr

end KGDecl.WF

/-- `T₁ ∨ T₂` at the level `l`: the join `j` applied to the two types. -/
def Term.mkJoin (j : Name) (l : Level) (A B : Term) : Term :=
  app (app (const j [l]) A) B

/-- `sing A a` at the level `l`: the singleton former `s` applied to a type and its element. -/
def Term.mkSing (s : Name) (l : Level) (A a : Term) : Term :=
  app (app (const s [l]) A) a

/-- `A ∧ C` at the level `l`: the refinement former `r` applied to a type and a class. -/
def Term.mkRef (r : Name) (l : Level) (A C : Term) : Term :=
  app (app (const r [l]) A) C

/-- The iterated refinement `R ∧ ⋀ cs` of a record type `R` by a list of class names `cs`. -/
def Term.mkRefs (r : Name) (l : Level) (R : Term) : List Name → Term
  | [] => R
  | C :: cs => mkRef r l (mkRefs r l R cs) (const C [])

@[simp] theorem Term.liftN_mkJoin (j : Name) (l : Level) (A B : Term) (n k : Nat) :
    (mkJoin j l A B).liftN n k = mkJoin j l (A.liftN n k) (B.liftN n k) := rfl

@[simp] theorem Term.inst_mkJoin (j : Name) (l : Level) (A B e : Term) (k : Nat) :
    (mkJoin j l A B).inst e k = mkJoin j l (A.inst e k) (B.inst e k) := rfl

@[simp] theorem Term.instL_mkJoin (j : Name) (l : Level) (A B : Term) (ls : List Level) :
    (mkJoin j l A B).instL ls = mkJoin j (l.inst ls) (A.instL ls) (B.instL ls) := rfl

@[simp] theorem Term.liftN_mkSing (s : Name) (l : Level) (A a : Term) (n k : Nat) :
    (mkSing s l A a).liftN n k = mkSing s l (A.liftN n k) (a.liftN n k) := rfl

@[simp] theorem Term.inst_mkSing (s : Name) (l : Level) (A a e : Term) (k : Nat) :
    (mkSing s l A a).inst e k = mkSing s l (A.inst e k) (a.inst e k) := rfl

@[simp] theorem Term.instL_mkSing (s : Name) (l : Level) (A a : Term) (ls : List Level) :
    (mkSing s l A a).instL ls = mkSing s (l.inst ls) (A.instL ls) (a.instL ls) := rfl

@[simp] theorem Term.liftN_mkRef (r : Name) (l : Level) (A C : Term) (n k : Nat) :
    (mkRef r l A C).liftN n k = mkRef r l (A.liftN n k) (C.liftN n k) := rfl

@[simp] theorem Term.inst_mkRef (r : Name) (l : Level) (A C e : Term) (k : Nat) :
    (mkRef r l A C).inst e k = mkRef r l (A.inst e k) (C.inst e k) := rfl

@[simp] theorem Term.instL_mkRef (r : Name) (l : Level) (A C : Term) (ls : List Level) :
    (mkRef r l A C).instL ls = mkRef r (l.inst ls) (A.instL ls) (C.instL ls) := rfl

@[simp] theorem Term.liftN_mkRefs (r : Name) (l : Level) (R : Term) (cs : List Name) (n k : Nat) :
    (mkRefs r l R cs).liftN n k = mkRefs r l (R.liftN n k) cs := by
  induction cs with
  | nil => rfl
  | cons C cs ih => simp only [mkRefs, liftN_mkRef, ih]; rfl

@[simp] theorem Term.inst_mkRefs (r : Name) (l : Level) (R : Term) (cs : List Name) (e : Term)
    (k : Nat) : (mkRefs r l R cs).inst e k = mkRefs r l (R.inst e k) cs := by
  induction cs with
  | nil => rfl
  | cons C cs ih => simp only [mkRefs, inst_mkRef, ih]; rfl

@[simp] theorem Term.instL_mkRefs (r : Name) (l : Level) (R : Term) (cs : List Name)
    (ls : List Level) : (mkRefs r l R cs).instL ls = mkRefs r (l.inst ls) (R.instL ls) cs := by
  induction cs with
  | nil => rfl
  | cons C cs ih => simp only [mkRefs, instL_mkRef, ih]; rfl

theorem Term.levelWF_mkJoin {U : Nat} {j : Name} {l : Level} {A B : Term} (hl : l.WF U)
    (hA : A.LevelWF U) (hB : B.LevelWF U) : (mkJoin j l A B).LevelWF U :=
  ⟨⟨by simpa [LevelWF] using hl, hA⟩, hB⟩

theorem Term.levelWF_mkSing {U : Nat} {s : Name} {l : Level} {A a : Term} (hl : l.WF U)
    (hA : A.LevelWF U) (ha : a.LevelWF U) : (mkSing s l A a).LevelWF U :=
  ⟨⟨by simpa [LevelWF] using hl, hA⟩, ha⟩

theorem Term.levelWF_mkRef {U : Nat} {r : Name} {l : Level} {A C : Term} (hl : l.WF U)
    (hA : A.LevelWF U) (hC : C.LevelWF U) : (mkRef r l A C).LevelWF U :=
  ⟨⟨by simpa [LevelWF] using hl, hA⟩, hC⟩

theorem Term.levelWF_mkRefs {U : Nat} {r : Name} {l : Level} {R : Term} {cs : List Name}
    (hl : l.WF U) (hR : R.LevelWF U) : (mkRefs r l R cs).LevelWF U := by
  induction cs with
  | nil => exact hR
  | cons C cs ih => exact levelWF_mkRef hl ih (by simp [LevelWF])

theorem Term.closedN_mkJoin {j : Name} {l : Level} {A B : Term} {k : Nat} (hA : A.ClosedN k)
    (hB : B.ClosedN k) : (mkJoin j l A B).ClosedN k :=
  ⟨⟨trivial, hA⟩, hB⟩

theorem Term.closedN_mkSing {s : Name} {l : Level} {A a : Term} {k : Nat} (hA : A.ClosedN k)
    (ha : a.ClosedN k) : (mkSing s l A a).ClosedN k :=
  ⟨⟨trivial, hA⟩, ha⟩

theorem Term.closedN_mkRef {r : Name} {l : Level} {A C : Term} {k : Nat} (hA : A.ClosedN k)
    (hC : C.ClosedN k) : (mkRef r l A C).ClosedN k :=
  ⟨⟨trivial, hA⟩, hC⟩

theorem Term.closedN_mkRefs {r : Name} {l : Level} {R : Term} {cs : List Name} {k : Nat}
    (hR : R.ClosedN k) : (mkRefs r l R cs).ClosedN k := by
  induction cs with
  | nil => exact hR
  | cons C cs ih => exact closedN_mkRef ih trivial

/-- A property of two terms holds of a term that is one of them. -/
theorem Term.of_eq_or {P : Term → Prop} {T T₁ T₂ : Term} (h : T = T₁ ∨ T = T₂) (h₁ : P T₁)
    (h₂ : P T₂) : P T := by
  rcases h with rfl | rfl
  · exact h₁
  · exact h₂

@[simp] theorem Term.erase_mkJoin (j : Name) (l : Level) (A B : Term) :
    (mkJoin j l A B).erase = mkJoin j l A.erase B.erase := rfl

@[simp] theorem Term.erase_mkSing (s : Name) (l : Level) (A a : Term) :
    (mkSing s l A a).erase = mkSing s l A.erase a.erase := rfl

@[simp] theorem Term.erase_mkRef (r : Name) (l : Level) (A C : Term) :
    (mkRef r l A C).erase = mkRef r l A.erase C.erase := rfl

@[simp] theorem Term.erase_mkRefs (r : Name) (l : Level) (R : Term) (cs : List Name) :
    (mkRefs r l R cs).erase = mkRefs r l R.erase cs := by
  induction cs with
  | nil => rfl
  | cons C cs ih => simp only [mkRefs, erase_mkRef, ih]; rfl

theorem Term.mkJoin_eq_mkApp (j : Name) (l : Level) (A B : Term) :
    mkJoin j l A B = mkApp (const j [l]) [A, B] := rfl

theorem Term.mkSing_eq_mkApp (s : Name) (l : Level) (A a : Term) :
    mkSing s l A a = mkApp (const s [l]) [A, a] := rfl

theorem Term.mkRef_eq_mkApp (r : Name) (l : Level) (A C : Term) :
    mkRef r l A C = mkApp (const r [l]) [A, C] := rfl

namespace KGDecl

/-- The type of the join, `Π (T₁ T₂ : Sort (u+1)). Sort (u+1)`, at its level parameter `u`. -/
def joinType : Term :=
  pi (sort (.succ (.param 0))) (pi (sort (.succ (.param 0))) (sort (.succ (.param 0))))

/-- The type of the singleton former, `Π (A : Sort (u+1)) (a : A). Sort (u+1)`. -/
def singType : Term :=
  pi (sort (.succ (.param 0))) (pi (bvar 0) (sort (.succ (.param 0))))

/-- The type of the refinement former, `Π (A : Sort (u+1)) (C : Set). Sort (u+1)`. -/
def refType : Term :=
  pi (sort (.succ (.param 0))) (pi (sort (.succ .zero)) (sort (.succ (.param 0))))

/-- The type of Rule `Join-E`, `Π (T₁ T₂ : Sort (u+1)) (P : T₁ ∨ T₂ → Prop) (t : T₁ ∨ T₂)
(h₁ : Π x:T₁. P x) (h₂ : Π x:T₂. P x). P t`. -/
def jcaseType (k : KGDecl) : Term :=
  pi (sort (.succ (.param 0))) <| pi (sort (.succ (.param 0))) <|
  pi (pi (mkJoin k.join (.param 0) (bvar 1) (bvar 0)) (sort .zero)) <|
  pi (mkJoin k.join (.param 0) (bvar 2) (bvar 1)) <|
  pi (pi (bvar 3) (app (bvar 2) (bvar 0))) <|
  pi (pi (bvar 3) (app (bvar 3) (bvar 0))) <|
  app (bvar 3) (bvar 2)

/-- The type of Rule `Sing-E`, at the singleton: `Π (A : Sort (u+1)) (a : A) (x : sing A a).
Id (sing A a) x a`. -/
def singEType (k : KGDecl) : Term :=
  pi (sort (.succ (.param 0))) <| pi (bvar 0) <| pi (mkSing k.sing (.param 0) (bvar 1) (bvar 0)) <|
  ident (mkSing k.sing (.param 0) (bvar 2) (bvar 1)) (bvar 0) (bvar 1)

theorem joinType_closed : joinType.Closed := by
  simp [joinType, ClosedN]

theorem singType_closed : singType.Closed := by
  simp [singType, ClosedN]

theorem refType_closed : refType.Closed := by
  simp [refType, ClosedN]

theorem jcaseType_closed (k : KGDecl) : k.jcaseType.Closed := by
  simp [jcaseType, mkJoin, ClosedN]

theorem singEType_closed (k : KGDecl) : k.singEType.Closed := by
  simp [singEType, mkSing, ClosedN]

end KGDecl

/-- A declaration of the global environment (`def:mltt-environment`). -/
inductive Decl where
  /-- `axiom c.{ū} : A`, with the number of level parameters `ū`. -/
  | ax (c : Name) (nparams : Nat) (type : Term)
  /-- `def c.{ū} : A := t`, transparent when `transparent` holds and opaque otherwise. -/
  | defn (c : Name) (nparams : Nat) (type body : Term) (transparent : Bool)
  /-- An inductive declaration, binding the family, its constructors, and its recursor. -/
  | ind (d : IndDecl)
  /-- The class system of a knowledge graph, binding `Entity`, the classes, and the
  resources. -/
  | kg (k : KGDecl)

namespace Decl

/-- The names a declaration binds. -/
def names : Decl → List Name
  | ax c _ _ => [c]
  | defn c _ _ _ _ => [c]
  | ind d => d.names
  | kg k => k.names

/-- The level-parameter count and the type of a constant the declaration binds, as Rule `Const`
reads them: for an inductive declaration, the types of the family, the recursor, and the
constructors (`def:mltt-inductive`, `def:mltt-recursor`). -/
def typeOf? : Decl → Name → Option (Nat × Term)
  | ax c n A, c' => if c = c' then some (n, A) else none
  | defn c n A _ _, c' => if c = c' then some (n, A) else none
  | ind d, c' =>
      if d.name = c' then some (d.nlevels, d.familyType)
      else if d.recName = c' then some (d.recLevels, d.recType)
      else (d.ctors.find? fun k ↦ k.name = c').map fun k ↦ (d.nlevels, d.ctorType k)
  | kg k, c' =>
      if c' = k.entity ∨ c' ∈ k.classes then some (0, sort (.succ .zero))
      else if c' = k.cls then some (0, sort (.succ (.succ .zero)))
      else if c' ∈ k.resources then some (0, const (k.resType c') [])
      else if c' = k.join then some (1, KGDecl.joinType)
      else if c' = k.sing then some (1, KGDecl.singType)
      else if c' = k.ref then some (1, KGDecl.refType)
      else if c' = k.jcase then some (1, k.jcaseType)
      else if c' = k.singE then some (1, k.singEType)
      else none

/-- The body of a transparent definition of the constant. -/
def bodyOf? : Decl → Name → Option Term
  | defn c _ _ t true, c' => if c = c' then some t else none
  | _, _ => none

end Decl

/-- A global environment: a finite sequence of declarations (`def:mltt-environment`). -/
abbrev Env : Type := List Decl

namespace Env

/-- The declaration binding a constant, when there is one: the first in the sequence. -/
def find? (E : Env) (c : Name) : Option Decl :=
  List.find? (fun d ↦ decide (c ∈ d.names)) E

/-- The body of a transparent definition of the environment. -/
def body? (E : Env) (c : Name) : Option Term :=
  (E.find? c).bind fun d ↦ d.bodyOf? c

/-- The level-parameter count and the type of a constant, as Rule `Const` reads them. -/
def type? (E : Env) (c : Name) : Option (Nat × Term) :=
  (E.find? c).bind fun d ↦ d.typeOf? c

/-- `C` is a class of the class system in force, whose type of resources `e` is not a class,
neither of them with rules in `S` (Rule `Class-Ent`). -/
def KGClass (E : Env) (S : RuleSet) (C e : Name) : Prop :=
  ∃ k, E.find? C = some (.kg k) ∧ E.find? e = some (.kg k) ∧ k.WF ∧ C ∈ k.classes ∧ e = k.entity ∧
    e ∉ k.classes ∧ S.arity C = none ∧ S.arity e = none

/-- `C ⊑* D` for classes of the class system in force, neither of them with rules in `S` (Rule
`Class-Sub`). -/
def KGAnc (E : Env) (S : RuleSet) (C D : Name) : Prop :=
  ∃ k, E.find? C = some (.kg k) ∧ E.find? D = some (.kg k) ∧ k.WF ∧ C ∈ k.classes ∧ D ∈ k.classes ∧
    Relation.ReflTransGen k.anc C D ∧ S.arity C = none ∧ S.arity D = none

/-- The class systems in force in `E` are in force in `E'`, and their constants have no rules
in `S'`: an extension of the environment, with a rule set, that keeps Rules `Class-Ent` and
`Class-Sub`. -/
def KGLe (E E' : Env) (S' : RuleSet) : Prop :=
  ∀ c k, E.find? c = some (.kg k) → E'.find? c = some (.kg k) ∧ S'.arity c = none

theorem KGLe.trans {E E' E'' : Env} {S' S'' : RuleSet} (h : E.KGLe E' S')
    (h' : E'.KGLe E'' S'') : E.KGLe E'' S'' :=
  fun c k hc ↦ h' c k (h c k hc).1

theorem KGClass.mono {E E' : Env} {S S' : RuleSet} (h : E.KGLe E' S') {C e : Name}
    (hc : E.KGClass S C e) : E'.KGClass S' C e :=
  let ⟨k, h₁, h₂, hk, h₃, h₄, h₅, _, _⟩ := hc
  ⟨k, (h _ _ h₁).1, (h _ _ h₂).1, hk, h₃, h₄, h₅, (h _ _ h₁).2, (h _ _ h₂).2⟩

theorem KGClass.arity_class {E : Env} {S : RuleSet} {C e : Name} (h : E.KGClass S C e) :
    S.arity C = none :=
  h.choose_spec.2.2.2.2.2.2.1

theorem KGClass.arity_entity {E : Env} {S : RuleSet} {C e : Name} (h : E.KGClass S C e) :
    S.arity e = none :=
  h.choose_spec.2.2.2.2.2.2.2

theorem KGAnc.arity_left {E : Env} {S : RuleSet} {C D : Name} (h : E.KGAnc S C D) :
    S.arity C = none :=
  h.choose_spec.2.2.2.2.2.2.1

theorem KGAnc.arity_right {E : Env} {S : RuleSet} {C D : Name} (h : E.KGAnc S C D) :
    S.arity D = none :=
  h.choose_spec.2.2.2.2.2.2.2

/-- `⊑*` is transitive. -/
theorem KGAnc.trans {E : Env} {S : RuleSet} {C D D' : Name} (h : E.KGAnc S C D)
    (h' : E.KGAnc S D D') : E.KGAnc S C D' := by
  obtain ⟨k, h₁, h₂, hk, h₃, -, h₅, h₆, -⟩ := h
  obtain ⟨k', h₂', h₃', -, -, h₄', h₅', -, h₇'⟩ := h'
  rw [h₂] at h₂'
  cases h₂'
  exact ⟨k, h₁, h₃', hk, h₃, h₄', h₅.trans h₅', h₆, h₇'⟩

/-- A class below a class of a class system lies below its `Entity`. -/
theorem KGAnc.class_left {E : Env} {S : RuleSet} {C D e : Name} (h : E.KGAnc S C D)
    (h' : E.KGClass S D e) : E.KGClass S C e := by
  obtain ⟨k, h₁, h₂, hk, h₃, -, -, h₆, -⟩ := h
  obtain ⟨k', h₂', h₃', -, -, h₄', h₅', -, h₇'⟩ := h'
  rw [h₂] at h₂'
  cases h₂'
  exact ⟨k, h₁, h₃', hk, h₃, h₄', h₅', h₆, h₇'⟩

/-- `Entity` is not a class. -/
theorem KGClass.not_class_entity {E : Env} {S S' : RuleSet} {C e D : Name}
    (h : E.KGClass S C e) (h' : E.KGClass S' e D) : False := by
  obtain ⟨k, -, h₂, -, -, rfl, h₅, -⟩ := h
  obtain ⟨k', h₁', -, -, h₃', -⟩ := h'
  rw [h₂] at h₁'
  cases h₁'
  exact h₅ h₃'

/-- `Entity` is not a class. -/
theorem KGClass.not_anc_entity {E : Env} {S S' : RuleSet} {C e D : Name}
    (h : E.KGClass S C e) (h' : E.KGAnc S' e D) : False := by
  obtain ⟨k, -, h₂, -, -, rfl, h₅, -⟩ := h
  obtain ⟨k', h₁', -, -, h₃', -⟩ := h'
  rw [h₂] at h₁'
  cases h₁'
  exact h₅ h₃'

theorem KGAnc.mono {E E' : Env} {S S' : RuleSet} (h : E.KGLe E' S') {C D : Name}
    (hc : E.KGAnc S C D) : E'.KGAnc S' C D :=
  let ⟨k, h₁, h₂, hk, h₃, h₄, h₅, _, _⟩ := hc
  ⟨k, (h _ _ h₁).1, (h _ _ h₂).1, hk, h₃, h₄, h₅, (h _ _ h₁).2, (h _ _ h₂).2⟩

theorem KGClass.type?_class {E : Env} {S : RuleSet} {C e : Name} (h : E.KGClass S C e) :
    E.type? C = some (0, sort (.succ .zero)) := by
  obtain ⟨k, h₁, -, -, h₃, -⟩ := h
  simp [type?, h₁, Decl.typeOf?, h₃]

theorem KGClass.type?_entity {E : Env} {S : RuleSet} {C e : Name} (h : E.KGClass S C e) :
    E.type? e = some (0, sort (.succ .zero)) := by
  obtain ⟨k, -, h₂, -, -, rfl, -⟩ := h
  simp [type?, h₂, Decl.typeOf?]

theorem KGAnc.type?_left {E : Env} {S : RuleSet} {C D : Name} (h : E.KGAnc S C D) :
    E.type? C = some (0, sort (.succ .zero)) := by
  obtain ⟨k, h₁, -, -, h₃, -⟩ := h
  simp [type?, h₁, Decl.typeOf?, h₃]

theorem KGAnc.type?_right {E : Env} {S : RuleSet} {C D : Name} (h : E.KGAnc S C D) :
    E.type? D = some (0, sort (.succ .zero)) := by
  obtain ⟨k, -, h₂, -, -, h₄, -⟩ := h
  simp [type?, h₂, Decl.typeOf?, h₄]

/-- `j` is the join of a class system in force, with no rules in `S` (Rules `Join-I` and
`Join-L`). -/
def KGJoin (E : Env) (S : RuleSet) (j : Name) : Prop :=
  ∃ k, E.find? j = some (.kg k) ∧ k.WF ∧ j = k.join ∧ S.arity j = none

/-- `s` is the singleton former of a class system in force, with no rules in `S` (Rules `Sing-I`
and `Sing-Sub`). -/
def KGSing (E : Env) (S : RuleSet) (s : Name) : Prop :=
  ∃ k, E.find? s = some (.kg k) ∧ k.WF ∧ s = k.sing ∧ S.arity s = none

/-- `c` is a graph-type constant of a class system in force (excluding `Class`), with no rules
in `S`: the head of a graph type of the knowledge graph, the types that Rule `Sing-Sub` leads
into. -/
def KGConst (E : Env) (S : RuleSet) (c : Name) : Prop :=
  ∃ k, E.find? c = some (.kg k) ∧ c ≠ k.cls ∧ S.arity c = none

/-- `c` is a graph-type constant of a class system in force other than `Class` and the singleton
former, with no rules in `S`: the head of graph data that is neither a record type nor a
singleton (a class, `Entity`, a join, a refinement; `IsData`). -/
def KGData (E : Env) (S : RuleSet) (c : Name) : Prop :=
  ∃ k, E.find? c = some (.kg k) ∧ c ≠ k.cls ∧ c ≠ k.sing ∧ S.arity c = none

/-- `cls` is the type `Class` of a class system in force, with no rules in `S`
(`def:kg-class-type`). -/
def KGCls (E : Env) (S : RuleSet) (cls : Name) : Prop :=
  ∃ k, E.find? cls = some (.kg k) ∧ k.WF ∧ cls = k.cls ∧ S.arity cls = none

/-- `C` is a class of the class system in force whose class universe is `cls`
(`def:kg-class-type`). -/
def KGClassCls (E : Env) (S : RuleSet) (C cls : Name) : Prop :=
  ∃ k, E.find? C = some (.kg k) ∧ E.find? cls = some (.kg k) ∧ k.WF ∧ C ∈ k.classes ∧
    cls = k.cls ∧ S.arity C = none ∧ S.arity cls = none

/-- `cls` is the class universe and `e` is `Entity` of the same class system in force
(`def:kg-class-type`, Rule `A-Class-Var`). -/
def KGClassEnt (E : Env) (S : RuleSet) (cls e : Name) : Prop :=
  ∃ k, E.find? cls = some (.kg k) ∧ E.find? e = some (.kg k) ∧ k.WF ∧ cls = k.cls ∧
    e = k.entity ∧ S.arity cls = none ∧ S.arity e = none

/-- `r` is the refinement former of a class system in force, with no rules in `S`
(`def:kg-refinement`, Rule `Ref-Sub`). -/
def KGRef (E : Env) (S : RuleSet) (r : Name) : Prop :=
  ∃ k, E.find? r = some (.kg k) ∧ k.WF ∧ r = k.ref ∧ S.arity r = none

/-- `C` is a class of the class system in force whose refinement former is `r`. -/
def KGClassIn (E : Env) (S : RuleSet) (C r : Name) : Prop :=
  ∃ k, E.find? C = some (.kg k) ∧ E.find? r = some (.kg k) ∧ k.WF ∧ C ∈ k.classes ∧
    r = k.ref ∧ S.arity C = none ∧ S.arity r = none

/-- A graph type (`def:kg-graph-type`): a type definitionally equal to a constant of a class
system applied to arguments (a class, `Entity`, a join, a singleton, a refinement) or to a
record type. -/
inductive IsGraphType (E : Env) (S : RuleSet) (B : Term) : Prop
  | kgConst {c : Name} {ls : List Level} {as : List Term} :
      S.DefEq B (mkApp (const c ls) as) → E.KGConst S c → IsGraphType E S B
  | recTy {R : Term} {w : Level} :
      S.DefEq B R → R.IsRecTy w → IsGraphType E S B

/-- Graph data, as a syntactic form: `Entity` or a class, a join, a refinement, a singleton over
graph data, or a record type whose field types are graph data. No field read off a term of such
a type, at any depth, is a proof. -/
inductive IsData (E : Env) (S : RuleSet) : Term → Prop
  /-- `Entity` or a class: a constant of a class system declared at `Set`. -/
  | set {c : Name} : E.KGData S c → E.type? c = some (0, Term.sort (.succ .zero)) →
      IsData E S (Term.const c [])
  /-- A join, of any two types. -/
  | join {j : Name} {l : Level} {T₁ T₂ : Term} : E.KGJoin S j →
      IsData E S (Term.mkJoin j l T₁ T₂)
  /-- A refinement, of any type by any class. -/
  | ref {r : Name} {l : Level} {A C : Term} : E.KGRef S r → IsData E S (Term.mkRef r l A C)
  /-- A singleton over graph data. -/
  | sing {s : Name} {l : Level} {T b : Term} : E.KGSing S s → IsData E S T →
      IsData E S (Term.mkSing s l T b)
  /-- The empty record type. -/
  | recEmpty (w : Level) : IsData E S (Term.recEmpty w)
  /-- A field of graph data in front of a record type of graph data. -/
  | recCons {l : Name} {A R : Term} {w : Level} : IsData E S A → IsData E S R →
      R.IsRecTy w → l ∉ R.recLabels → IsData E S (Term.recCons l A R)

/-- A join target: a type definitionally equal to graph data (`IsData`), that is, to `Entity`, a
class, a join, a refinement, a singleton over graph data, or a record type whose field types
are, hereditarily, graph data. Rule `Join-L` leads into these. They are graph types, closed
upward under subsumption. A record type with a field that is not graph data (a `Π`-type, a
proposition, a universe, a neutral type) is a graph type and not a join target. -/
inductive IsJoinTarget (E : Env) (S : RuleSet) (B : Term) : Prop
  | mk {D : Term} : S.DefEq B D → E.IsData S D → IsJoinTarget E S B

/-- `D` is a universe at level `ℓ` well formed in scope `U`, or (in `K₁`) the class universe
`Class` at level `1` (`Set`, `def:kg-class-type`). -/
def TypeSort (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (D : Term) (ℓ : Level) : Prop :=
  (S.DefEq D (Term.sort ℓ) ∧ ℓ.WF U) ∨
  (k1 = true ∧ ℓ = .succ .zero ∧ ∃ cls, E.KGCls S cls ∧ S.DefEq D (Term.const cls []))

section Formers

variable {E E' : Env} {S S' : RuleSet}

theorem KGJoin.mono (h : E.KGLe E' S') {j : Name} (hj : E.KGJoin S j) : E'.KGJoin S' j :=
  let ⟨k, h₁, h₂, h₃, _⟩ := hj
  ⟨k, (h _ _ h₁).1, h₂, h₃, (h _ _ h₁).2⟩

theorem KGSing.mono (h : E.KGLe E' S') {s : Name} (hs : E.KGSing S s) : E'.KGSing S' s :=
  let ⟨k, h₁, h₂, h₃, _⟩ := hs
  ⟨k, (h _ _ h₁).1, h₂, h₃, (h _ _ h₁).2⟩

theorem KGConst.mono (h : E.KGLe E' S') {c : Name} (hc : E.KGConst S c) : E'.KGConst S' c :=
  let ⟨k, h₁, hne, _⟩ := hc
  ⟨k, (h _ _ h₁).1, hne, (h _ _ h₁).2⟩

theorem KGData.mono (h : E.KGLe E' S') {c : Name} (hc : E.KGData S c) : E'.KGData S' c :=
  let ⟨k, h₁, hne, hns, _⟩ := hc
  ⟨k, (h _ _ h₁).1, hne, hns, (h _ _ h₁).2⟩

theorem KGCls.mono (h : E.KGLe E' S') {cls : Name} (hc : E.KGCls S cls) : E'.KGCls S' cls :=
  let ⟨k, h₁, h₂, h₃, _⟩ := hc
  ⟨k, (h _ _ h₁).1, h₂, h₃, (h _ _ h₁).2⟩

theorem KGClassCls.mono (h : E.KGLe E' S') {C cls : Name} (hc : E.KGClassCls S C cls) :
    E'.KGClassCls S' C cls :=
  let ⟨k, h₁, h₂, h₃, h₄, h₅, _, _⟩ := hc
  ⟨k, (h _ _ h₁).1, (h _ _ h₂).1, h₃, h₄, h₅, (h _ _ h₁).2, (h _ _ h₂).2⟩

theorem KGClassEnt.mono (h : E.KGLe E' S') {cls e : Name} (hc : E.KGClassEnt S cls e) :
    E'.KGClassEnt S' cls e :=
  let ⟨k, h₁, h₂, h₃, h₄, h₅, _, _⟩ := hc
  ⟨k, (h _ _ h₁).1, (h _ _ h₂).1, h₃, h₄, h₅, (h _ _ h₁).2, (h _ _ h₂).2⟩

theorem KGRef.mono (h : E.KGLe E' S') {r : Name} (hr : E.KGRef S r) : E'.KGRef S' r :=
  let ⟨k, h₁, h₂, h₃, _⟩ := hr
  ⟨k, (h _ _ h₁).1, h₂, h₃, (h _ _ h₁).2⟩

theorem KGClassIn.mono (h : E.KGLe E' S') {C r : Name} (hc : E.KGClassIn S C r) :
    E'.KGClassIn S' C r :=
  let ⟨k, h₁, h₂, h₃, h₄, h₅, _, _⟩ := hc
  ⟨k, (h _ _ h₁).1, (h _ _ h₂).1, h₃, h₄, h₅, (h _ _ h₁).2, (h _ _ h₂).2⟩

theorem KGJoin.arity {j : Name} (h : E.KGJoin S j) : S.arity j = none :=
  h.choose_spec.2.2.2

theorem KGSing.arity {s : Name} (h : E.KGSing S s) : S.arity s = none :=
  h.choose_spec.2.2.2

theorem KGConst.arity {c : Name} (h : E.KGConst S c) : S.arity c = none :=
  h.choose_spec.2.2

theorem KGConst.ne_cls {c cls : Name} (hc : E.KGConst S c) (hcls : E.KGCls S' cls) : c ≠ cls := by
  rintro rfl
  obtain ⟨k, h₁, hne, -⟩ := hc
  obtain ⟨k', h₂, -, h₃, -⟩ := hcls
  rw [h₁] at h₂
  cases h₂
  exact hne h₃

theorem KGCls.arity {cls : Name} (h : E.KGCls S cls) : S.arity cls = none :=
  h.choose_spec.2.2.2

theorem KGRef.arity {r : Name} (h : E.KGRef S r) : S.arity r = none :=
  h.choose_spec.2.2.2

theorem KGRef.kgConst {r : Name} (h : E.KGRef S r) : E.KGConst S r :=
  let ⟨k, h₁, hk, hr, h₄⟩ := h
  ⟨k, h₁, hr ▸ hk.distinct.cls_ref.symm, h₄⟩

theorem KGClassEnt.kgCls {cls e : Name} (h : E.KGClassEnt S cls e) : E.KGCls S cls :=
  let ⟨k, h₁, _, h₃, h₄, _, h₆, _⟩ := h
  ⟨k, h₁, h₃, h₄, h₆⟩

theorem KGClassEnt.kgConst_entity {cls e : Name} (h : E.KGClassEnt S cls e) : E.KGConst S e :=
  let ⟨k, _, h₂, hk, _, he, _, h₇⟩ := h
  ⟨k, h₂, he ▸ hk.distinct.entity_cls, h₇⟩

theorem KGClassEnt.arity_cls {cls e : Name} (h : E.KGClassEnt S cls e) : S.arity cls = none :=
  h.choose_spec.2.2.2.2.2.1

theorem KGClassEnt.arity_entity {cls e : Name} (h : E.KGClassEnt S cls e) : S.arity e = none :=
  h.choose_spec.2.2.2.2.2.2

theorem KGClassEnt.type?_entity {cls e : Name} (h : E.KGClassEnt S cls e) :
    E.type? e = some (0, sort (.succ .zero)) := by
  obtain ⟨k, -, h₂, -, -, rfl, -⟩ := h
  simp [type?, h₂, Decl.typeOf?]

theorem KGClassEnt.not_class_entity {cls e D : Name}
    (h : E.KGClassEnt S cls e) (h' : E.KGClass S' e D) : False := by
  obtain ⟨k, -, h₂, hk, -, rfl, -⟩ := h
  obtain ⟨k', h₁', -, -, h₃', -⟩ := h'
  rw [h₂] at h₁'
  cases h₁'
  exact hk.entity_not_class h₃'

theorem KGClassEnt.not_anc_entity {cls e D : Name}
    (h : E.KGClassEnt S cls e) (h' : E.KGAnc S' e D) : False := by
  obtain ⟨k, -, h₂, hk, -, rfl, -⟩ := h
  obtain ⟨k', h₁', -, -, h₃', -⟩ := h'
  rw [h₂] at h₁'
  cases h₁'
  exact hk.entity_not_class h₃'

theorem KGClassCls.kgCls {C cls : Name} (h : E.KGClassCls S C cls) : E.KGCls S cls :=
  let ⟨k, _, h₂, h₃, _, h₅, _, h₇⟩ := h
  ⟨k, h₂, h₃, h₅, h₇⟩

theorem KGClassCls.type?_class {C cls : Name} (h : E.KGClassCls S C cls) :
    E.type? C = some (0, sort (.succ .zero)) := by
  obtain ⟨k, h₁, -, -, h₄, -⟩ := h
  simp [type?, h₁, Decl.typeOf?, h₄]

theorem KGClassIn.type?_class {C r : Name} (h : E.KGClassIn S C r) :
    E.type? C = some (0, sort (.succ .zero)) := by
  obtain ⟨k, h₁, -, -, h₄, -⟩ := h
  simp [type?, h₁, Decl.typeOf?, h₄]

theorem KGClassIn.arity_class {C r : Name} (h : E.KGClassIn S C r) : S.arity C = none :=
  h.choose_spec.2.2.2.2.2.1

theorem KGCls.type? {cls : Name} (h : E.KGCls S cls) :
    E.type? cls = some (0, sort (.succ (.succ .zero))) := by
  obtain ⟨k, h₁, hk, rfl, -⟩ := h
  have hd := hk.distinct
  simp [Env.type?, h₁, Decl.typeOf?, hd.entity_cls.symm, hd.cls_class]

theorem KGRef.type? {r : Name} (h : E.KGRef S r) : E.type? r = some (1, KGDecl.refType) := by
  obtain ⟨k, h₁, hk, rfl, -⟩ := h
  have hd := hk.distinct
  simp [Env.type?, h₁, Decl.typeOf?, hd.entity_ref.symm, hd.ref_class, hd.cls_ref.symm,
    hd.ref_res, hd.join_ref.symm, hd.sing_ref.symm]

theorem KGJoin.ne_ref {j r : Name} (hj : E.KGJoin S j) (hr : E.KGRef S' r) : j ≠ r := by
  rintro rfl
  obtain ⟨k, h₁, hk, rfl, -⟩ := hj
  obtain ⟨k', h₁', -, h₃', -⟩ := hr
  rw [h₁] at h₁'
  cases h₁'
  exact hk.distinct.join_ref h₃'

theorem KGSing.ne_ref {s r : Name} (hs : E.KGSing S s) (hr : E.KGRef S' r) : s ≠ r := by
  rintro rfl
  obtain ⟨k, h₁, hk, rfl, -⟩ := hs
  obtain ⟨k', h₁', -, h₃', -⟩ := hr
  rw [h₁] at h₁'
  cases h₁'
  exact hk.distinct.sing_ref h₃'

theorem KGJoin.kgConst {j : Name} (h : E.KGJoin S j) : E.KGConst S j :=
  let ⟨k, h₁, hk, hj, h₄⟩ := h
  ⟨k, h₁, hj ▸ hk.distinct.cls_join.symm, h₄⟩

theorem KGSing.kgConst {s : Name} (h : E.KGSing S s) : E.KGConst S s :=
  let ⟨k, h₁, hk, hs, h₄⟩ := h
  ⟨k, h₁, hs ▸ hk.distinct.cls_sing.symm, h₄⟩

theorem KGClass.kgConst_class {C e : Name} (h : E.KGClass S C e) : E.KGConst S C :=
  let ⟨k, h₁, _, hk, hC, _, _, h₆, _⟩ := h
  ⟨k, h₁, fun he ↦ hk.distinct.cls_class (he ▸ hC), h₆⟩

theorem KGClass.kgConst_entity {C e : Name} (h : E.KGClass S C e) : E.KGConst S e :=
  let ⟨k, _, h₂, hk, _, he, _, _, h₇⟩ := h
  ⟨k, h₂, he ▸ hk.distinct.entity_cls, h₇⟩

theorem KGAnc.kgConst_left {C D : Name} (h : E.KGAnc S C D) : E.KGConst S C :=
  let ⟨k, h₁, _, hk, hC, _, _, h₆, _⟩ := h
  ⟨k, h₁, fun he ↦ hk.distinct.cls_class (he ▸ hC), h₆⟩

theorem KGAnc.kgConst_right {C D : Name} (h : E.KGAnc S C D) : E.KGConst S D :=
  let ⟨k, _, h₂, hk, _, hD, _, _, h₇⟩ := h
  ⟨k, h₂, fun he ↦ hk.distinct.cls_class (he ▸ hD), h₇⟩

/-- The join of a class system is not a singleton former. -/
theorem KGJoin.ne_sing {j s : Name} (hj : E.KGJoin S j) (hs : E.KGSing S' s) : j ≠ s := by
  rintro rfl
  obtain ⟨k, h₁, hk, rfl, -⟩ := hj
  obtain ⟨k', h₁', -, h₃', -⟩ := hs
  rw [h₁] at h₁'
  cases h₁'
  exact hk.distinct.join_sing h₃'

theorem KGJoin.type? {j : Name} (h : E.KGJoin S j) : E.type? j = some (1, KGDecl.joinType) := by
  obtain ⟨k, h₁, hk, rfl, -⟩ := h
  have hd := hk.distinct
  simp [Env.type?, h₁, Decl.typeOf?, hd.entity_join.symm, hd.join_class, hd.cls_join.symm,
    hd.join_res]

theorem KGSing.type? {s : Name} (h : E.KGSing S s) : E.type? s = some (1, KGDecl.singType) := by
  obtain ⟨k, h₁, hk, rfl, -⟩ := h
  have hd := hk.distinct
  simp [Env.type?, h₁, Decl.typeOf?, hd.entity_sing.symm, hd.sing_class, hd.cls_sing.symm,
    hd.sing_res, hd.join_sing.symm]

theorem KGData.arity {c : Name} (h : E.KGData S c) : S.arity c = none :=
  h.choose_spec.2.2.2

theorem KGData.kgConst {c : Name} (h : E.KGData S c) : E.KGConst S c :=
  let ⟨k, h₁, hne, _, h₄⟩ := h
  ⟨k, h₁, hne, h₄⟩

/-- A constant that Rule `Join-L` leads into is not a singleton former. -/
theorem KGData.ne_sing {c s : Name} (hc : E.KGData S c) (hs : E.KGSing S' s) : c ≠ s := by
  rintro rfl
  obtain ⟨k, h₁, -, hns, -⟩ := hc
  obtain ⟨k', h₁', -, h₃', -⟩ := hs
  rw [h₁] at h₁'
  cases h₁'
  exact hns h₃'

theorem KGJoin.kgData {j : Name} (h : E.KGJoin S j) : E.KGData S j :=
  let ⟨k, h₁, hk, hj, h₄⟩ := h
  ⟨k, h₁, hj ▸ hk.distinct.cls_join.symm, hj ▸ hk.distinct.join_sing, h₄⟩

theorem KGRef.kgData {r : Name} (h : E.KGRef S r) : E.KGData S r :=
  let ⟨k, h₁, hk, hr, h₄⟩ := h
  ⟨k, h₁, hr ▸ hk.distinct.cls_ref.symm, hr ▸ hk.distinct.sing_ref.symm, h₄⟩

theorem KGClass.kgData_class {C e : Name} (h : E.KGClass S C e) : E.KGData S C :=
  let ⟨k, h₁, _, hk, hC, _, _, h₆, _⟩ := h
  ⟨k, h₁, fun he ↦ hk.distinct.cls_class (he ▸ hC), fun he ↦ hk.distinct.sing_class (he ▸ hC),
    h₆⟩

theorem KGClass.kgData_entity {C e : Name} (h : E.KGClass S C e) : E.KGData S e :=
  let ⟨k, _, h₂, hk, _, he, _, _, h₇⟩ := h
  ⟨k, h₂, he ▸ hk.distinct.entity_cls, he ▸ hk.distinct.entity_sing, h₇⟩

theorem KGAnc.kgData_left {C D : Name} (h : E.KGAnc S C D) : E.KGData S C :=
  let ⟨k, h₁, _, hk, hC, _, _, h₆, _⟩ := h
  ⟨k, h₁, fun he ↦ hk.distinct.cls_class (he ▸ hC), fun he ↦ hk.distinct.sing_class (he ▸ hC),
    h₆⟩

theorem KGAnc.kgData_right {C D : Name} (h : E.KGAnc S C D) : E.KGData S D :=
  let ⟨k, _, h₂, hk, _, hD, _, _, h₇⟩ := h
  ⟨k, h₂, fun he ↦ hk.distinct.cls_class (he ▸ hD), fun he ↦ hk.distinct.sing_class (he ▸ hD),
    h₇⟩

theorem KGClassEnt.kgData_entity {cls e : Name} (h : E.KGClassEnt S cls e) : E.KGData S e :=
  let ⟨k, _, h₂, hk, _, he, _, h₇⟩ := h
  ⟨k, h₂, he ▸ hk.distinct.entity_cls, he ▸ hk.distinct.entity_sing, h₇⟩

theorem IsGraphType.defEq_left (hS : S.Stable) (hL : S.LevelCompat) {A B : Term}
    (h : E.IsGraphType S B) (hAB : S.DefEq A B) : E.IsGraphType S A := by
  cases h with
  | kgConst hB hc => exact .kgConst (hAB.trans hS hL hB) hc
  | recTy hB hR => exact .recTy (hAB.trans hS hL hB) hR

theorem IsGraphType.liftN {B : Term} (h : E.IsGraphType S B) (n k : Nat) :
    E.IsGraphType S (B.liftN n k) := by
  cases h with
  | kgConst hB hc =>
    have h' := RuleSet.DefEq.liftN hB n k
    rw [Term.mkApp_liftN] at h'
    exact .kgConst h' hc
  | recTy hB hR => exact .recTy (RuleSet.DefEq.liftN hB n k) (hR.liftN n k)

theorem IsGraphType.inst {B : Term} (h : E.IsGraphType S B) (a : Term) (k : Nat) :
    E.IsGraphType S (B.inst a k) := by
  cases h with
  | kgConst hB hc =>
    have h' := RuleSet.DefEq.inst hB (RuleSet.DefEq.refl a) k
    rw [Term.mkApp_inst] at h'
    exact .kgConst h' hc
  | recTy hB hR => exact .recTy (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl a) k) (hR.inst a k)

theorem IsGraphType.ne_sort (hS : S.Stable) (hL : S.LevelCompat) {B : Term} {ℓ : Level}
    (h : E.IsGraphType S B) : ¬ S.DefEq B (Term.sort ℓ) := by
  intro hs
  cases h with
  | kgConst hB hc =>
    exact RuleSet.DefEq.ne_of_head_ne (hd := .const _) (hd' := .sort)
      (Term.head?_mkApp_const ..) rfl nofun (fun _ he ↦ by cases he; exact hc.arity) nofun
      (hB.symm.trans hS hL hs)
  | recTy hB hR =>
    exact RuleSet.DefEq.isRecTy_ne_former (hd := .sort) hR rfl nofun (fun _ ↦ nofun) nofun
      (hB.symm.trans hS hL hs)

theorem IsGraphType.ne_pi (hS : S.Stable) (hL : S.LevelCompat) {B A₁ B₁ : Term}
    (h : E.IsGraphType S B) : ¬ S.DefEq B (Term.pi A₁ B₁) := by
  intro hp
  cases h with
  | kgConst hB hc =>
    exact RuleSet.DefEq.ne_of_head_ne (hd := .const _) (hd' := .pi)
      (Term.head?_mkApp_const ..) rfl nofun (fun _ he ↦ by cases he; exact hc.arity) nofun
      (hB.symm.trans hS hL hp)
  | recTy hB hR =>
    exact RuleSet.DefEq.isRecTy_ne_former (hd := .pi) hR rfl nofun (fun _ ↦ nofun) nofun
      (hB.symm.trans hS hL hp)

theorem IsGraphType.ne_sigma (hS : S.Stable) (hL : S.LevelCompat) {B A₁ B₁ : Term}
    (h : E.IsGraphType S B) : ¬ S.DefEq B (Term.sigma A₁ B₁) := by
  intro hp
  cases h with
  | kgConst hB hc =>
    exact RuleSet.DefEq.ne_of_head_ne (hd := .const _) (hd' := .sigma)
      (Term.head?_mkApp_const ..) rfl nofun (fun _ he ↦ by cases he; exact hc.arity) nofun
      (hB.symm.trans hS hL hp)
  | recTy hB hR =>
    exact RuleSet.DefEq.isRecTy_ne_former (hd := .sigma) hR rfl nofun (fun _ ↦ nofun) nofun
      (hB.symm.trans hS hL hp)

/-- The declared type of a constant of a class system is kept by an extension that keeps the
class system. -/
theorem type?_of_kgLe (h : E.KGLe E' S') {c : Name} {k : KGDecl}
    (hc : E.find? c = some (.kg k)) : E'.type? c = E.type? c := by
  simp only [type?, hc, (h _ _ hc).1]

namespace IsData

/-- Graph data is a record type or has the head of a constant of a class system. -/
theorem isGraphType {D : Term} (h : E.IsData S D) : E.IsGraphType S D := by
  cases h with
  | set hc _ => exact .kgConst (as := []) (RuleSet.DefEq.refl _) hc.kgConst
  | join hj => exact .kgConst (as := [_, _]) (RuleSet.DefEq.refl _) hj.kgConst
  | ref hr => exact .kgConst (as := [_, _]) (RuleSet.DefEq.refl _) hr.kgConst
  | sing hs _ => exact .kgConst (as := [_, _]) (RuleSet.DefEq.refl _) hs.kgConst
  | recEmpty w => exact .recTy (RuleSet.DefEq.refl _) (.empty w)
  | recCons _ _ hR hl => exact .recTy (RuleSet.DefEq.refl _) (.cons _ _ _ hR hl)

theorem liftN {D : Term} (h : E.IsData S D) : ∀ n k, E.IsData S (D.liftN n k) := by
  induction h with
  | set hc ht => intro _ _; exact .set hc ht
  | join hj => intro _ _; exact .join hj
  | ref hr => intro _ _; exact .ref hr
  | sing hs _ ih => intro n k; exact .sing hs (ih n k)
  | recEmpty w => intro _ _; exact .recEmpty w
  | recCons _ _ hR hl ihA ihR =>
    intro n k
    exact .recCons (ihA n k) (ihR n (k + 1)) (hR.liftN n (k + 1))
      (by rwa [Term.recLabels_liftN])

theorem inst {D : Term} (h : E.IsData S D) : ∀ a k, E.IsData S (D.inst a k) := by
  induction h with
  | set hc ht => intro _ _; exact .set hc ht
  | join hj => intro _ _; exact .join hj
  | ref hr => intro _ _; exact .ref hr
  | sing hs _ ih => intro a k; exact .sing hs (ih a k)
  | recEmpty w => intro _ _; exact .recEmpty w
  | recCons _ _ hR hl ihA ihR =>
    intro a k
    exact .recCons (ihA a k) (ihR a (k + 1)) (hR.inst a (k + 1))
      (by rwa [hR.recLabels_inst])

theorem instL {D : Term} (h : E.IsData S D) (ls : List Level) : E.IsData S (D.instL ls) := by
  induction h with
  | set hc ht => exact .set hc ht
  | join hj => exact .join hj
  | ref hr => exact .ref hr
  | sing hs _ ih => exact .sing hs ih
  | recEmpty w => exact .recEmpty _
  | recCons _ _ hR hl ihA ihR =>
    exact .recCons ihA ihR (hR.instL ls) (by rwa [Term.recLabels_instL])

theorem rename {D : Term} (h : E.IsData S D) : ∀ ξ, E.IsData S (D.rename ξ) := by
  induction h with
  | set hc ht => intro _; exact .set hc ht
  | join hj => intro _; exact .join hj
  | ref hr => intro _; exact .ref hr
  | sing hs _ ih => intro ξ; exact .sing hs (ih ξ)
  | recEmpty w => intro _; exact .recEmpty w
  | recCons _ _ hR hl ihA ihR =>
    intro ξ
    exact .recCons (ihA ξ) (ihR (Term.upR ξ)) (hR.rename (Term.upR ξ))
      (by rwa [Term.recLabels_rename])

/-- Graph data of a class system is graph data in an extension that keeps the class system. -/
theorem mono (h : E.KGLe E' S') {D : Term} (hD : E.IsData S D) : E'.IsData S' D := by
  induction hD with
  | set hc ht =>
    refine .set (hc.mono h) ?_
    obtain ⟨k, hk, -⟩ := hc
    rw [type?_of_kgLe h hk]
    exact ht
  | join hj => exact .join (hj.mono h)
  | ref hr => exact .ref (hr.mono h)
  | sing hs _ ih => exact .sing (hs.mono h) ih
  | recEmpty w => exact .recEmpty w
  | recCons _ _ hR hl ihA ihR => exact .recCons ihA ihR hR hl

theorem instList : ∀ (es : List Term) {D : Term}, E.IsData S D → E.IsData S (D.instList es)
  | [], _, h => h
  | e :: es, _, h => instList es (h.inst e es.length)

/-- The type of a field of a record type of graph data, at any record, is graph data. -/
theorem recFieldTypeAux {D : Term} (h : E.IsData S D) :
    ∀ {r : Term} {l : Name} {es : List Term} {A : Term},
      Term.recFieldTypeAux r l es D = some A → E.IsData S A := by
  induction h with
  | set _ _ => intro r l es A h; simp [Term.recFieldTypeAux] at h
  | join _ => intro r l es A h; simp [Term.mkJoin, Term.recFieldTypeAux] at h
  | ref _ => intro r l es A h; simp [Term.mkRef, Term.recFieldTypeAux] at h
  | sing _ _ _ => intro r l es A h; simp [Term.mkSing, Term.recFieldTypeAux] at h
  | recEmpty w => intro r l es A h; simp [Term.recFieldTypeAux] at h
  | recCons hA _ _ _ _ ihR =>
    intro r l es A h
    rw [Term.recFieldTypeAux] at h
    split at h
    · cases h
      exact hA.instList es
    · exact ihR h

/-- The type of a field of a record type of graph data, at any record, is graph data. -/
theorem recFieldType? {D r A : Term} {l : Name} (h : E.IsData S D)
    (hf : Term.recFieldType? r l D = some A) : E.IsData S A :=
  h.recFieldTypeAux hf

end IsData

namespace IsJoinTarget

/-- `Entity` and a class are join targets. -/
theorem ofSet {B : Term} {c : Name} (hB : S.DefEq B (Term.const c [])) (hc : E.KGData S c)
    (ht : E.type? c = some (0, Term.sort (.succ .zero))) : E.IsJoinTarget S B :=
  .mk hB (.set hc ht)

/-- A join is a join target. -/
theorem ofJoin {B T₁ T₂ : Term} {j : Name} {l : Level} (hB : S.DefEq B (Term.mkJoin j l T₁ T₂))
    (hj : E.KGJoin S j) : E.IsJoinTarget S B :=
  .mk hB (.join hj)

/-- A refinement is a join target. -/
theorem ofRef {B A C : Term} {r : Name} {l : Level} (hB : S.DefEq B (Term.mkRef r l A C))
    (hr : E.KGRef S r) : E.IsJoinTarget S B :=
  .mk hB (.ref hr)

/-- A join target is a graph type. -/
theorem isGraphType {B : Term} (h : E.IsJoinTarget S B) : E.IsGraphType S B := by
  cases h with
  | mk hB hD =>
    cases hD with
    | set hc _ => exact .kgConst (as := []) hB hc.kgConst
    | join hj => exact .kgConst (as := [_, _]) hB hj.kgConst
    | ref hr => exact .kgConst (as := [_, _]) hB hr.kgConst
    | sing hs _ => exact .kgConst (as := [_, _]) hB hs.kgConst
    | recEmpty w => exact .recTy hB (.empty w)
    | recCons _ _ hR hl => exact .recTy hB (.cons _ _ _ hR hl)

theorem defEq_left (hS : S.Stable) (hL : S.LevelCompat) {A B : Term}
    (h : E.IsJoinTarget S B) (hAB : S.DefEq A B) : E.IsJoinTarget S A := by
  cases h with
  | mk hB hD => exact .mk (hAB.trans hS hL hB) hD

theorem liftN {B : Term} (h : E.IsJoinTarget S B) (n k : Nat) :
    E.IsJoinTarget S (B.liftN n k) := by
  cases h with
  | mk hB hD => exact .mk (RuleSet.DefEq.liftN hB n k) (hD.liftN n k)

theorem inst {B : Term} (h : E.IsJoinTarget S B) (a : Term) (k : Nat) :
    E.IsJoinTarget S (B.inst a k) := by
  cases h with
  | mk hB hD => exact .mk (RuleSet.DefEq.inst hB (RuleSet.DefEq.refl a) k) (hD.inst a k)

theorem ne_sort (hS : S.Stable) (hL : S.LevelCompat) {B : Term} {ℓ : Level}
    (h : E.IsJoinTarget S B) : ¬ S.DefEq B (Term.sort ℓ) :=
  h.isGraphType.ne_sort hS hL

theorem ne_pi (hS : S.Stable) (hL : S.LevelCompat) {B A₁ B₁ : Term}
    (h : E.IsJoinTarget S B) : ¬ S.DefEq B (Term.pi A₁ B₁) :=
  h.isGraphType.ne_pi hS hL

theorem ne_sigma (hS : S.Stable) (hL : S.LevelCompat) {B A₁ B₁ : Term}
    (h : E.IsJoinTarget S B) : ¬ S.DefEq B (Term.sigma A₁ B₁) :=
  h.isGraphType.ne_sigma hS hL

end IsJoinTarget

theorem TypeSort.sort {U : Nat} {k1 : Bool} {D : Term} {ℓ : Level}
    (hD : S.DefEq D (Term.sort ℓ)) (hℓ : ℓ.WF U) : E.TypeSort S U k1 D ℓ :=
  Or.inl ⟨hD, hℓ⟩

theorem TypeSort.cls {U : Nat} {k1 : Bool} {D : Term} {cls : Name}
    (hk : k1 = true) (hc : E.KGCls S cls) (hD : S.DefEq D (Term.const cls [])) :
    E.TypeSort S U k1 D (.succ .zero) :=
  Or.inr ⟨hk, rfl, cls, hc, hD⟩

theorem TypeSort.levelWF {U : Nat} {k1 : Bool} {D : Term} {ℓ : Level}
    (h : E.TypeSort S U k1 D ℓ) : ℓ.WF U := by
  rcases h with ⟨-, hℓ⟩ | ⟨-, rfl, -⟩
  · exact hℓ
  · trivial

theorem TypeSort.defEq_left (hS : S.Stable) (hL : S.LevelCompat) {U : Nat} {k1 : Bool}
    {D D' : Term} {ℓ : Level} (hD'D : S.DefEq D' D) (h : E.TypeSort S U k1 D ℓ) :
    E.TypeSort S U k1 D' ℓ := by
  rcases h with ⟨hD, hℓ⟩ | ⟨hk, rfl, cls, hc, hD⟩
  · exact Or.inl ⟨hD'D.trans hS hL hD, hℓ⟩
  · exact Or.inr ⟨hk, rfl, cls, hc, hD'D.trans hS hL hD⟩

theorem TypeSort.liftN {U : Nat} {k1 : Bool} {D : Term} {ℓ : Level}
    (h : E.TypeSort S U k1 D ℓ) (n k : Nat) : E.TypeSort S U k1 (D.liftN n k) ℓ := by
  rcases h with ⟨hD, hℓ⟩ | ⟨hk, rfl, cls, hc, hD⟩
  · exact Or.inl ⟨RuleSet.DefEq.liftN hD n k, hℓ⟩
  · exact Or.inr ⟨hk, rfl, cls, hc, RuleSet.DefEq.liftN hD n k⟩

theorem TypeSort.inst {U : Nat} {k1 : Bool} {D : Term} {ℓ : Level}
    (h : E.TypeSort S U k1 D ℓ) (a : Term) (k : Nat) : E.TypeSort S U k1 (D.inst a k) ℓ := by
  rcases h with ⟨hD, hℓ⟩ | ⟨hk, rfl, cls, hc, hD⟩
  · exact Or.inl ⟨RuleSet.DefEq.inst hD (RuleSet.DefEq.refl a) k, hℓ⟩
  · exact Or.inr ⟨hk, rfl, cls, hc, RuleSet.DefEq.inst hD (RuleSet.DefEq.refl a) k⟩

theorem TypeSort.unique (hS : S.Stable) (hL : S.LevelCompat) {U : Nat} {k1 : Bool}
    {D₁ D₂ : Term} {ℓ₁ ℓ₂ : Level} (hD : S.DefEq D₁ D₂)
    (h₁ : E.TypeSort S U k1 D₁ ℓ₁) (h₂ : E.TypeSort S U k1 D₂ ℓ₂) : ℓ₁ ≈ ℓ₂ := by
  rcases h₁ with ⟨h₁, -⟩ | ⟨-, rfl, cls₁, hc₁, h₁⟩ <;>
    rcases h₂ with ⟨h₂, -⟩ | ⟨-, rfl, cls₂, hc₂, h₂⟩
  · exact RuleSet.DefEq.sort_inj ((h₁.symm.trans hS hL hD).trans hS hL h₂)
  · exact absurd ((h₁.symm.trans hS hL hD).trans hS hL h₂)
      (RuleSet.DefEq.ne_of_head_ne (hd := .sort) (hd' := .const _) rfl rfl nofun nofun
        (fun _ he ↦ by cases he; exact hc₂.arity))
  · exact absurd ((h₁.symm.trans hS hL hD).trans hS hL h₂)
      (RuleSet.DefEq.ne_of_head_ne (hd := .const _) (hd' := .sort) rfl rfl nofun
        (fun _ he ↦ by cases he; exact hc₁.arity) nofun)
  · exact Setoid.refl _

theorem TypeSort.of_zero {U : Nat} {k1 : Bool} {D : Term} {ℓ : Level} {lv : Nat → Nat}
    (h : E.TypeSort S U k1 D ℓ) (hz : ℓ.eval lv = 0) : S.DefEq D (Term.sort ℓ) ∧ ℓ.WF U := by
  rcases h with h | ⟨-, rfl, -⟩
  · exact h
  · simp [Level.eval] at hz

end Formers

/-- The bodies of the transparent definitions are closed, as they are in every well-formed
environment. -/
def ClosedBodies (E : Env) : Prop :=
  ∀ c t, E.body? c = some t → t.Closed

/-- The declared types are closed, as they are in every well-formed environment, where a
declared type is checked in the empty context. -/
def ClosedTypes (E : Env) : Prop :=
  ∀ c n A, E.type? c = some (n, A) → A.Closed

/-- An inductive declaration is in force: it is the declaration binding its family, its
recursor, and each of its constructors. -/
def InForce (E : Env) (d : IndDecl) : Prop :=
  E.find? d.name = some (.ind d) ∧ E.find? d.recName = some (.ind d) ∧
  ∀ c ∈ d.ctors, E.find? c.name = some (.ind d)

/-- The `δ`-rule of an environment: `c.{ℓ̄} → t[ℓ̄/ū]` for a transparent definition with a
closed body. -/
def DeltaR (E : Env) (t u : Term) : Prop :=
  ∃ c ls body, E.body? c = some body ∧ body.Closed ∧ t = const c ls ∧ u = body.instL ls

/-- The `ι`-rules of an environment: those of the inductive declarations in force that are
closed and bind distinct names. -/
def IotaR (E : Env) (t u : Term) : Prop :=
  ∃ d : IndDecl, E.InForce d ∧ d.Closed ∧ d.NamesDistinct ∧ d.iotaR t u

/-- The arity of a constant with rules: `0` for a transparent definition, the recursor's arity
for a recursor. -/
def arity (E : Env) (c : Name) : Option Nat :=
  match E.find? c with
  | some (.defn _ _ _ _ true) => some 0
  | some (.ind d) => if c = d.recName then some d.recArity else none
  | _ => none

theorem find?_of_body? {E : Env} {c : Name} {body : Term} (h : E.body? c = some body) :
    ∃ n A, E.find? c = some (.defn c n A body true) := by
  unfold body? at h
  obtain ⟨d, hd, hb⟩ := Option.bind_eq_some_iff.mp h
  cases d with
  | defn c' n A t tr =>
    cases tr with
    | true =>
      simp only [Decl.bodyOf?] at hb
      split at hb
      · rename_i hc
        subst hc
        exact ⟨n, A, by rw [hd]; cases hb; rfl⟩
      · cases hb
    | false => simp [Decl.bodyOf?] at hb
  | ax _ _ _ => simp [Decl.bodyOf?] at hb
  | ind _ => simp [Decl.bodyOf?] at hb
  | kg _ => simp [Decl.bodyOf?] at hb

theorem arity_of_body? {E : Env} {c : Name} {body : Term} (h : E.body? c = some body) :
    E.arity c = some 0 := by
  obtain ⟨n, A, hf⟩ := find?_of_body? h
  simp [arity, hf]

theorem arity_rec {E : Env} {d : IndDecl} (h : E.InForce d) :
    E.arity d.recName = some d.recArity := by
  simp [arity, h.2.1]

/-- A constructor of a declaration in force, with distinct names, carries no rules. -/
theorem arity_ctor {E : Env} {d : IndDecl} (h : E.InForce d) (hd : d.NamesDistinct) {c : Ctor}
    (hc : c ∈ d.ctors) : E.arity c.name = none := by
  have hne : c.name ≠ d.recName := by
    intro heq
    have := hd
    simp only [IndDecl.NamesDistinct, IndDecl.names, List.nodup_cons, List.mem_cons,
      List.mem_map] at this
    exact this.2.1 ⟨c, hc, heq⟩
  simp [arity, h.2.2 c hc, hne]

/-- The rule set of an environment: `δ` and `ι` (Rules `δ` and `ι`). -/
def rules (E : Env) : RuleSet where
  R t u := E.DeltaR t u ∨ E.IotaR t u
  arity := E.arity
  shape := by
    rintro t u (⟨c, ls, body, hb, -, rfl, rfl⟩ | ⟨d, hin, -, -, hι⟩)
    · exact ⟨c, ls, [], rfl, arity_of_body? hb⟩
    · obtain ⟨ls, args, rfl, hlen⟩ := d.iotaR_shape hι
      exact ⟨_, ls, args, rfl, by rw [arity_rec hin, hlen]⟩
  det := by
    rintro t u u' (⟨c, ls, body, hb, -, rfl, rfl⟩ | ⟨d, hin, -, hdist, hι⟩)
      (⟨c', ls', body', hb', -, heq, rfl⟩ | ⟨d', hin', -, -, hι'⟩)
    · cases heq
      rw [hb] at hb'
      cases hb'
      rfl
    · obtain ⟨ls', args, heq, hlen⟩ := d'.iotaR_shape hι'
      obtain ⟨-, -, hargs⟩ := mkApp_const_inj (args := []) heq
      subst hargs
      simp [IndDecl.recArity] at hlen
    · obtain ⟨ls₁, args, heq₁, hlen⟩ := d.iotaR_shape hι
      obtain ⟨-, -, hargs⟩ := mkApp_const_inj (args := []) (heq.symm.trans heq₁)
      subst hargs
      simp [IndDecl.recArity] at hlen
    · obtain ⟨ls₁, args₁, heq₁, -⟩ := d.iotaR_shape hι
      obtain ⟨ls₂, args₂, heq₂, -⟩ := d'.iotaR_shape hι'
      obtain ⟨hname, -, -⟩ := mkApp_const_inj (heq₁.symm.trans heq₂)
      have : d = d' := by
        have h₁ := hin.2.1
        have h₂ := hin'.2.1
        rw [hname] at h₁
        rw [h₁] at h₂
        exact Decl.ind.inj (Option.some.inj h₂)
      subst this
      exact d.iotaR_det hdist hι hι'
  liftN := by
    rintro t u n k (⟨c, ls, body, hb, hcl, rfl, rfl⟩ | ⟨d, hin, hcl, hdist, hι⟩)
    · exact Or.inl ⟨c, ls, body, hb, hcl, rfl, hcl.instL.liftN_eq (Nat.zero_le _)⟩
    · exact Or.inr ⟨d, hin, hcl, hdist, d.iotaR_liftN hcl n k hι⟩
  inst := by
    rintro t u e k (⟨c, ls, body, hb, hcl, rfl, rfl⟩ | ⟨d, hin, hcl, hdist, hι⟩)
    · exact Or.inl ⟨c, ls, body, hb, hcl, rfl, hcl.instL.instN_eq (Nat.zero_le _)⟩
    · exact Or.inr ⟨d, hin, hcl, hdist, d.iotaR_inst hcl e k hι⟩
  instL := by
    rintro t u ls (⟨c, ls₀, body, hb, hcl, rfl, rfl⟩ | ⟨d, hin, hcl, hdist, hι⟩)
    · exact Or.inl ⟨c, ls₀.map (Level.inst ls), body, hb, hcl, rfl, instL_instL⟩
    · exact Or.inr ⟨d, hin, hcl, hdist, d.iotaR_instL ls hι⟩

/-- The `δ`-rule of a transparent definition with a closed body is a rule of the environment. -/
theorem rules_delta {E : Env} {c : Name} {body : Term} (hb : E.body? c = some body)
    (hcl : body.Closed) (ls : List Level) : E.rules.R (const c ls) (body.instL ls) :=
  Or.inl ⟨c, ls, body, hb, hcl, rfl, rfl⟩

/-- The rule set is stable: `δ`-redexes carry no arguments, and the `ι`-rules are stable with
respect to any parallel reduction under which the constructors carry no rules, which holds since
a constructor of a declaration in force binds no rules. -/
theorem rules_stable (E : Env) : E.rules.Stable := by
  intro c ls args args' u hR hargs
  rcases hR with ⟨c', ls', body, hb, hcl, heq, rfl⟩ | ⟨d, hin, hcl, hdist, hι⟩
  · obtain ⟨rfl, rfl, rfl⟩ := mkApp_const_inj (args' := []) heq
    obtain rfl : args' = [] := List.eq_nil_of_length_eq_zero hargs.length_eq.symm
    exact ⟨_, Or.inl ⟨c, ls, body, hb, hcl, rfl, rfl⟩, RuleSet.Par.refl _⟩
  · obtain ⟨ls₁, args₁, heq, -⟩ := d.iotaR_shape hι
    obtain ⟨rfl, rfl, rfl⟩ := mkApp_const_inj heq
    obtain ⟨u', hι', hu⟩ := d.iotaR_stable_wrt (S := E.rules)
      (fun k hk ↦ arity_ctor hin hdist hk) hι hargs
    exact ⟨u', Or.inr ⟨d, hin, hcl, hdist, hι'⟩, hu⟩

/-- The rule set commutes with level equivalence. -/
theorem rules_levelCompat (E : Env) : E.rules.LevelCompat := by
  intro t t' u hR ht
  rcases hR with ⟨c, ls, body, hb, hcl, rfl, rfl⟩ | ⟨d, hin, hcl, hdist, hι⟩
  · cases ht with
    | const _ hls =>
      exact ⟨_, Or.inl ⟨c, _, body, hb, hcl, rfl, rfl⟩, LEquiv.instL_congr_subst hls body⟩
  · obtain ⟨u', hι', hu⟩ := d.iotaR_levelCompat hι ht
    exact ⟨u', Or.inr ⟨d, hin, hcl, hdist, hι'⟩, hu⟩

/-- Confluence of reduction over an environment (`lem:mltt-confluence`). -/
theorem rules_confluent (E : Env) {a b c : Term} (hab : E.rules.RedStar a b)
    (hac : E.rules.RedStar a c) : ∃ d, E.rules.RedStar b d ∧ E.rules.RedStar c d :=
  RuleSet.confluent (rules_stable E) hab hac

/-- Definitional equality over an environment is an equivalence relation
(`lem:mltt-confluence`). -/
theorem rules_defEq_equivalence (E : Env) : Equivalence E.rules.DefEq :=
  RuleSet.DefEq.equivalence (rules_stable E) (rules_levelCompat E)

end Env

end Eigenius
