module

public import EigeniusTheory.TypeTheory.SUnitBoolNat
public import EigeniusTheory.Justification.Conservativity

/-!
# The interpretation `J` of the justification relation

Chapter 3, Sections 3.3 and 3.11 (`def:jl-code`, `def:jl-jterm`, `def:jl-jb`, `thm:jl-nonfactive`,
`thm:jl-conservative`), over the kernel of Chapter 2.

The kernel `K` is the environment `jEnv` of `Unit`, `Bool`, `Nat`, codes `Code` (labeled binary
trees over `Nat`, `leaf n` and `node n l r`), and justification terms `JTerm` with resource names
in `Nat`, each in `Set` with large elimination; it is well formed and checked by the kernel
(`jEnv_wf`, `jEnv_kchecked`). `K_JB` extends it by `JB : JTerm → Code → Prop` and finitely many
decision axioms `JB(j, c)` and `¬JB(j, c)` at constructor forms (`jbExt`), with distinct fresh
names and no pair decided both ways (`DecAx.Good`); a derivation of `K_JB` uses finitely many
decision rules, so this covers every derivation.

`J` is a Boolean decision: `J j c := isTrue (dec j c)`, where `dec` compares the code
`node 0 (enc j) c` with the codes of the positive pairs by structural equality (`eqNat`,
`eqCode`), `enc : JTerm → Code` is an injective encoding, and `isTrue` sends `tt` to `True` and
`ff` to `False` (`jJ`). Each is a closed term typed in `K` (`ty_jJ`), and on constructor trees it
computes by `β` and `ι` (`eqCode_eval`, `enc_eval`, `jJ_eval`): `J j c` reduces to `True` for a
positive pair and to `False` otherwise. A positive axiom is then proved by `λ P p. p` and a
negative one by `λ h. h` (`jb_hval`). The `ι`-steps are instances of the rule at closed arguments
(`iota_succ`, `iota_node`, …); the conversions between minor premises and the types the recursor
expects are decided by `β`-normalization (`RuleSet.DefEq.of_betaNF`).

With this interpretation, `HasType.conservative` and `HasType.consistency_conservative` apply
without hypotheses on `J`: `K_JB` is conservative over `K` for judgments whose type mentions no
new name (`HasType.jb_conservative`), consistent relative to a chain of Grothendieck universes
(`HasType.jb_consistent`), and non-factive (`HasType.jb_nonfactive`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-! ### The declarations -/

/-- Codes, `Code : Set`, labeled binary trees over `Nat` (`def:jl-code`): `leaf n` and
`node n l r`. -/
def codeDecl : IndDecl where
  name := "Code"
  recName := "recCode"
  nlevels := 0
  params := []
  indices := []
  level := .succ .zero
  largeElim := true
  ctors := [{ name := "leaf", args := [.plain (const "Nat" [])], indices := [] },
    { name := "node", args := [.recur [] [], .recur [] [], .plain (const "Nat" [])],
      indices := [] }]

/-- Justification terms, `JTerm : Set` (`def:jl-jterm`), with resource names in `Nat`. -/
def jtermDecl : IndDecl where
  name := "JTerm"
  recName := "recJTerm"
  nlevels := 0
  params := []
  indices := []
  level := .succ .zero
  largeElim := true
  ctors := [{ name := "jdecl", args := [.plain (const "Nat" [])], indices := [] },
    { name := "jobs", args := [.plain (const "Nat" [])], indices := [] },
    { name := "jver", args := [.plain (const "Nat" [])], indices := [] },
    { name := "japp", args := [.recur [] [], .recur [] []], indices := [] },
    { name := "jsum", args := [.recur [] [], .recur [] []], indices := [] },
    { name := "jinst", args := [.plain (const "Code" []), .recur [] []], indices := [] }]

/-- The environment of `Unit`, `Bool`, `Nat`, `Code`, and `JTerm`. -/
def jEnv : Env := dataEnv ++ [.ind codeDecl, .ind jtermDecl]

namespace JDecls

/-- A closed type declared at `Set` is a type in every well-formed context. -/
theorem set_typed {E : Env} {Γ : Ctx} {c : Name} (hΓ : WfCtx E E.rules 0 Γ)
    (h : E.type? c = some (0, sort (.succ .zero))) :
    HasType E E.rules 0 Γ (const c []) (sort (.succ .zero)) :=
  .const hΓ h rfl (by simp)

/-- The same in K₁. -/
theorem set_ktype {E : Env} {Γ : Ctx} {c : Name} (h : E.type? c = some (0, sort (.succ .zero))) :
    KType E E.rules 0 true Γ (const c []) :=
  ⟨_, _, .const h rfl (by simp), .sort (RuleSet.DefEq.refl _) (by decide)⟩

theorem set_inf {E : Env} {Γ : Ctx} {c : Name} (h : E.type? c = some (0, sort (.succ .zero))) :
    Inf E E.rules 0 true Γ (const c []) (sort (.succ .zero)) :=
  .const h rfl (by simp)

theorem set_le : (Level.succ .zero) ≤ (Level.succ .zero) ∨ (Level.succ .zero) ≈ Level.zero :=
  Or.inl (le_refl _)

/-! #### `Code` -/

theorem code_admissible : codeDecl.Admissible dataEnv where
  positive := by simp [IndDecl.Positive, codeDecl, CtorArg.Positive, Term.Mentions, Term.erase]
  nondep := by
    simp [IndDecl.Nondep, codeDecl, IndDecl.argsNondep, CtorArg.FreeOf, Term.TeleFree,
      CtorArg.IsRecur, Term.Occurs, Term.erase]
  family := ⟨_, .sort .empty (by decide)⟩
  ctors c hc := by
    have hN : (codeDecl.withFamily dataEnv).type? "Nat" = some (0, sort (.succ .zero)) := rfl
    have hC : (codeDecl.withFamily dataEnv).type? "Code" = some (0, sort (.succ .zero)) := rfl
    simp only [codeDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨.ext (set_typed .empty hN), ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl, trivial⟩
    · have h₁ : WfCtx _ _ 0 [const "Nat" []] := .ext (set_typed .empty hN)
      have h₂ : WfCtx _ _ 0 [const "Code" [], const "Nat" []] := .ext (set_typed h₁ hC)
      exact ⟨.ext (set_typed h₂ hC), ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl,
        ⟨⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩, ⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩,
          trivial⟩⟩
  universes c hc := by
    have hN : (codeDecl.withFamily dataEnv).type? "Nat" = some (0, sort (.succ .zero)) := rfl
    have hC : (codeDecl.withFamily dataEnv).type? "Code" = some (0, sort (.succ .zero)) := rfl
    simp only [codeDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨⟨_, set_typed .empty hN, set_le⟩, trivial⟩
    · have h₁ : WfCtx _ _ 0 [const "Nat" []] := .ext (set_typed .empty hN)
      have h₂ : WfCtx _ _ 0 [const "Code" [], const "Nat" []] := .ext (set_typed h₁ hC)
      exact ⟨⟨_, set_typed h₂ hC, set_le⟩, ⟨_, set_typed h₁ hC, set_le⟩,
        ⟨_, set_typed .empty hN, set_le⟩, trivial⟩
  elim _ := Or.inl (le_refl _)

theorem code_kchecked : codeDecl.KChecked dataEnv where
  family := ⟨_, _, .sort (by decide), .sort (RuleSet.DefEq.refl _) (by decide)⟩
  ctors c hc := by
    have hN : (codeDecl.withFamily dataEnv).type? "Nat" = some (0, sort (.succ .zero)) := rfl
    have hC : (codeDecl.withFamily dataEnv).type? "Code" = some (0, sort (.succ .zero)) := rfl
    simp only [codeDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨.cons .nil (set_ktype hN), ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl, trivial⟩
    · exact ⟨.cons (.cons (.cons .nil (set_ktype hN)) (set_ktype hC)) (set_ktype hC),
        ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl,
        ⟨⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩, ⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩,
          trivial⟩⟩
  universes c hc := by
    have hN : (codeDecl.withFamily dataEnv).type? "Nat" = some (0, sort (.succ .zero)) := rfl
    have hC : (codeDecl.withFamily dataEnv).type? "Code" = some (0, sort (.succ .zero)) := rfl
    simp only [codeDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨⟨_, _, set_inf hN, .sort (RuleSet.DefEq.refl _) (by decide), set_le⟩, trivial⟩
    · exact ⟨⟨_, _, set_inf hC, .sort (RuleSet.DefEq.refl _) (by decide), set_le⟩,
        ⟨_, _, set_inf hC, .sort (RuleSet.DefEq.refl _) (by decide), set_le⟩,
        ⟨_, _, set_inf hN, .sort (RuleSet.DefEq.refl _) (by decide), set_le⟩, trivial⟩
  elim _ := Or.inl (le_refl _)

/-! #### `JTerm` -/

/-- The environment before `JTerm`. -/
def codeEnv : Env := dataEnv ++ [.ind codeDecl]

theorem jterm_admissible : jtermDecl.Admissible codeEnv where
  positive := by simp [IndDecl.Positive, jtermDecl, CtorArg.Positive, Term.Mentions, Term.erase]
  nondep := by
    simp [IndDecl.Nondep, jtermDecl, IndDecl.argsNondep, CtorArg.FreeOf, Term.TeleFree,
      CtorArg.IsRecur, Term.Occurs, Term.erase]
  family := ⟨_, .sort .empty (by decide)⟩
  ctors c hc := by
    have hN : (jtermDecl.withFamily codeEnv).type? "Nat" = some (0, sort (.succ .zero)) := rfl
    have hC : (jtermDecl.withFamily codeEnv).type? "Code" = some (0, sort (.succ .zero)) := rfl
    have hJ : (jtermDecl.withFamily codeEnv).type? "JTerm" = some (0, sort (.succ .zero)) := rfl
    simp only [jtermDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hJ₁ : WfCtx _ _ 0 [const "JTerm" []] := .ext (set_typed .empty hJ)
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.ext (set_typed .empty hN), ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl, trivial⟩
    · exact ⟨.ext (set_typed .empty hN), ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl, trivial⟩
    · exact ⟨.ext (set_typed .empty hN), ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl, trivial⟩
    · exact ⟨.ext (set_typed hJ₁ hJ), ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl,
        ⟨⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩, ⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩,
          trivial⟩⟩
    · exact ⟨.ext (set_typed hJ₁ hJ), ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl,
        ⟨⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩, ⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩,
          trivial⟩⟩
    · exact ⟨.ext (set_typed hJ₁ hC), ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl,
        ⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩, trivial⟩
  universes c hc := by
    have hN : (jtermDecl.withFamily codeEnv).type? "Nat" = some (0, sort (.succ .zero)) := rfl
    have hC : (jtermDecl.withFamily codeEnv).type? "Code" = some (0, sort (.succ .zero)) := rfl
    have hJ : (jtermDecl.withFamily codeEnv).type? "JTerm" = some (0, sort (.succ .zero)) := rfl
    simp only [jtermDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hJ₁ : WfCtx _ _ 0 [const "JTerm" []] := .ext (set_typed .empty hJ)
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨_, set_typed .empty hN, set_le⟩, trivial⟩
    · exact ⟨⟨_, set_typed .empty hN, set_le⟩, trivial⟩
    · exact ⟨⟨_, set_typed .empty hN, set_le⟩, trivial⟩
    · exact ⟨⟨_, set_typed hJ₁ hJ, set_le⟩, ⟨_, set_typed .empty hJ, set_le⟩, trivial⟩
    · exact ⟨⟨_, set_typed hJ₁ hJ, set_le⟩, ⟨_, set_typed .empty hJ, set_le⟩, trivial⟩
    · exact ⟨⟨_, set_typed hJ₁ hC, set_le⟩, ⟨_, set_typed .empty hJ, set_le⟩, trivial⟩
  elim _ := Or.inl (le_refl _)

theorem jterm_kchecked : jtermDecl.KChecked codeEnv where
  family := ⟨_, _, .sort (by decide), .sort (RuleSet.DefEq.refl _) (by decide)⟩
  ctors c hc := by
    have hN : (jtermDecl.withFamily codeEnv).type? "Nat" = some (0, sort (.succ .zero)) := rfl
    have hC : (jtermDecl.withFamily codeEnv).type? "Code" = some (0, sort (.succ .zero)) := rfl
    have hJ : (jtermDecl.withFamily codeEnv).type? "JTerm" = some (0, sort (.succ .zero)) := rfl
    simp only [jtermDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.cons .nil (set_ktype hN), ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl, trivial⟩
    · exact ⟨.cons .nil (set_ktype hN), ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl, trivial⟩
    · exact ⟨.cons .nil (set_ktype hN), ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl, trivial⟩
    · exact ⟨.cons (.cons .nil (set_ktype hJ)) (set_ktype hJ),
        ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl,
        ⟨⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩, ⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩,
          trivial⟩⟩
    · exact ⟨.cons (.cons .nil (set_ktype hJ)) (set_ktype hJ),
        ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl,
        ⟨⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩, ⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩,
          trivial⟩⟩
    · exact ⟨.cons (.cons .nil (set_ktype hJ)) (set_ktype hC),
        ⟨by simp, fun i hi ↦ by simp at hi⟩, rfl,
        ⟨⟨by simp, fun i hi ↦ by simp at hi⟩, rfl⟩, trivial⟩
  universes c hc := by
    have hN : (jtermDecl.withFamily codeEnv).type? "Nat" = some (0, sort (.succ .zero)) := rfl
    have hC : (jtermDecl.withFamily codeEnv).type? "Code" = some (0, sort (.succ .zero)) := rfl
    have hJ : (jtermDecl.withFamily codeEnv).type? "JTerm" = some (0, sort (.succ .zero)) := rfl
    simp only [jtermDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨_, _, set_inf hN, .sort (RuleSet.DefEq.refl _) (by decide), set_le⟩, trivial⟩
    · exact ⟨⟨_, _, set_inf hN, .sort (RuleSet.DefEq.refl _) (by decide), set_le⟩, trivial⟩
    · exact ⟨⟨_, _, set_inf hN, .sort (RuleSet.DefEq.refl _) (by decide), set_le⟩, trivial⟩
    · exact ⟨⟨_, _, set_inf hJ, .sort (RuleSet.DefEq.refl _) (by decide), set_le⟩,
        ⟨_, _, set_inf hJ, .sort (RuleSet.DefEq.refl _) (by decide), set_le⟩, trivial⟩
    · exact ⟨⟨_, _, set_inf hJ, .sort (RuleSet.DefEq.refl _) (by decide), set_le⟩,
        ⟨_, _, set_inf hJ, .sort (RuleSet.DefEq.refl _) (by decide), set_le⟩, trivial⟩
    · exact ⟨⟨_, _, set_inf hC, .sort (RuleSet.DefEq.refl _) (by decide), set_le⟩,
        ⟨_, _, set_inf hJ, .sort (RuleSet.DefEq.refl _) (by decide), set_le⟩, trivial⟩
  elim _ := Or.inl (le_refl _)

end JDecls

open JDecls

/-- The environment of `Unit`, `Bool`, `Nat`, `Code`, and `JTerm` is well formed. -/
theorem jEnv_wf : jEnv.WF := by
  have h₁ : codeEnv.WF := .ind dataEnv_wf (fun c hc ↦ by
      simp only [codeDecl, IndDecl.names, List.map, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> rfl)
    (by simp [IndDecl.NamesDistinct, IndDecl.names, codeDecl]) code_admissible
  exact .ind h₁ (fun c hc ↦ by
      simp only [jtermDecl, IndDecl.names, List.map, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by simp [IndDecl.NamesDistinct, IndDecl.names, jtermDecl]) jterm_admissible

/-- The environment of `Unit`, `Bool`, `Nat`, `Code`, and `JTerm` is checked by the kernel, each
declaration over the ones before it. -/
theorem jEnv_kchecked : jEnv.KChecked :=
  .ind (E := codeEnv) (.ind (E := dataEnv) dataEnv_kchecked code_kchecked) jterm_kchecked

/-! ### Computation -/

theorem Term.ClosedN.liftN_any {t : Term} (h : t.Closed) (n k : Nat) : t.liftN n k = t :=
  h.liftN_eq (Nat.zero_le _)

theorem Term.ClosedN.inst_any {t : Term} (h : t.Closed) (e : Term) (k : Nat) : t.inst e k = t :=
  h.instN_eq (Nat.zero_le _)

theorem Term.ClosedN.any {t : Term} (h : t.Closed) (k : Nat) : t.ClosedN k :=
  h.mono (Nat.zero_le k)

/-! #### `β`-normalization by evaluation -/

/-- One `β`-step under `Π`, `λ`, and application, leftmost-outermost, if any. -/
def Term.betaStep : Term → Option Term
  | app (lam _ b) a => some (b.inst a)
  | app f a => match betaStep f with
    | some f' => some (app f' a)
    | none => (betaStep a).map (app f)
  | pi A B => match betaStep A with
    | some A' => some (pi A' B)
    | none => (betaStep B).map (pi A)
  | lam A b => match betaStep A with
    | some A' => some (lam A' b)
    | none => (betaStep b).map (lam A)
  | _ => none

/-- At most `n` `β`-steps. -/
def Term.betaNF : Nat → Term → Term
  | 0, t => t
  | n + 1, t => match t.betaStep with
    | some t' => betaNF n t'
    | none => t

theorem Term.red_of_betaStep {S : RuleSet} : ∀ {t t' : Term}, t.betaStep = some t' → S.Red t t'
  | app f a, t', h => by
    cases f with
    | lam A b =>
      simp only [betaStep, Option.some.injEq] at h
      subst h
      exact .beta A b a
    | _ =>
      simp only [betaStep] at h
      try split at h
      all_goals first
        | (obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
           exact .app₂ (red_of_betaStep ha))
        | (rename_i f' hf
           simp only [Option.some.injEq] at h
           subst h
           exact .app₁ (red_of_betaStep hf))
  | pi A B, t', h => by
    simp only [betaStep] at h
    split at h
    · rename_i A' hA
      simp only [Option.some.injEq] at h
      subst h
      exact .pi₁ (red_of_betaStep hA)
    · obtain ⟨B', hB, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .pi₂ (red_of_betaStep hB)
  | lam A b, t', h => by
    simp only [betaStep] at h
    split at h
    · rename_i A' hA
      simp only [Option.some.injEq] at h
      subst h
      exact .lam₁ (red_of_betaStep hA)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .lam₂ (red_of_betaStep hb)
  | bvar _, _, h | sort _, _, h | const _ _, _, h | sigma _ _, _, h | pair _ _, _, h
  | fst _, _, h | snd _, _, h | ident _ _ _, _, h | refl _, _, h | jelim _ _ _ _ _, _, h
  | ann _ _, _, h => by simp [betaStep] at h

theorem Term.redStar_betaNF {S : RuleSet} : ∀ (n : Nat) (t : Term), S.RedStar t (t.betaNF n)
  | 0, _ => .refl
  | n + 1, t => by
    simp only [betaNF]
    split
    · rename_i t' ht
      exact .head (red_of_betaStep ht) (redStar_betaNF n t')
    · exact .refl

/-- Two terms with one `β`-normal form are definitionally equal. -/
theorem RuleSet.DefEq.of_betaNF {S : RuleSet} (n : Nat) {a b : Term}
    (h : a.betaNF n = b.betaNF n) : S.DefEq a b :=
  ⟨_, _, Term.redStar_betaNF n a, Term.redStar_betaNF n b, h ▸ LEquiv.refl _⟩

namespace JComp

theorem inForce_bool : jEnv.InForce boolDecl :=
  ⟨rfl, rfl, fun c hc ↦ by
    simp only [boolDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl⟩

theorem inForce_nat : jEnv.InForce natDecl :=
  ⟨rfl, rfl, fun c hc ↦ by
    simp only [natDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl⟩

theorem inForce_code : jEnv.InForce codeDecl :=
  ⟨rfl, rfl, fun c hc ↦ by
    simp only [codeDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl⟩

theorem inForce_jterm : jEnv.InForce jtermDecl :=
  ⟨rfl, rfl, fun c hc ↦ by
    simp only [jtermDecl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩

theorem closed_bool : boolDecl.Closed := by
  simp [IndDecl.Closed, boolDecl, IndDecl.argsClosed, Term.TeleClosed]

theorem closed_nat : natDecl.Closed := by
  simp [IndDecl.Closed, natDecl, IndDecl.argsClosed, Term.TeleClosed, CtorArg.ClosedAt]

theorem closed_code : codeDecl.Closed := by
  simp [IndDecl.Closed, codeDecl, IndDecl.argsClosed, Term.TeleClosed, CtorArg.ClosedAt,
    Term.ClosedN]

theorem closed_jterm : jtermDecl.Closed := by
  simp [IndDecl.Closed, jtermDecl, IndDecl.argsClosed, Term.TeleClosed, CtorArg.ClosedAt,
    Term.ClosedN]

/-- The constructor `tt` as declared. -/
def ttCtor : Ctor := ⟨"tt", [], []⟩

/-- The constructor `ff` as declared. -/
def ffCtor : Ctor := ⟨"ff", [], []⟩

/-- The constructor `zero` as declared. -/
def zeroCtor : Ctor := ⟨"zero", [], []⟩

/-- The constructor `succ` as declared. -/
def succCtor : Ctor := ⟨"succ", [.recur [] []], []⟩

/-- The constructor `leaf` as declared. -/
def leafCtor : Ctor := ⟨"leaf", [.plain (const "Nat" [])], []⟩

/-- The constructor `node` as declared. -/
def nodeCtor : Ctor := ⟨"node", [.recur [] [], .recur [] [], .plain (const "Nat" [])], []⟩

/-- The constructor `jdecl` as declared. -/
def jdeclCtor : Ctor := ⟨"jdecl", [.plain (const "Nat" [])], []⟩

/-- The constructor `jobs` as declared. -/
def jobsCtor : Ctor := ⟨"jobs", [.plain (const "Nat" [])], []⟩

/-- The constructor `jver` as declared. -/
def jverCtor : Ctor := ⟨"jver", [.plain (const "Nat" [])], []⟩

/-- The constructor `japp` as declared. -/
def jappCtor : Ctor := ⟨"japp", [.recur [] [], .recur [] []], []⟩

/-- The constructor `jsum` as declared. -/
def jsumCtor : Ctor := ⟨"jsum", [.recur [] [], .recur [] []], []⟩

/-- The constructor `jinst` as declared. -/
def jinstCtor : Ctor := ⟨"jinst", [.plain (const "Code" []), .recur [] []], []⟩

theorem iota_tt (ℓ : Level) {M x y : Term} (hx : x.Closed) :
    jEnv.rules.Red
      (mkApp (const "recBool" [ℓ]) [M, x, y, const "tt" []])
      (x) := by
  have h' : jEnv.rules.Red
      (mkApp (const "recBool" [ℓ]) [M, x, y, const "tt" []])
      ((instL [ℓ] (boolDecl.template ttCtor 0)).instRev
        ([M, x, y] ++ boolDecl.forceFields ttCtor [] [])) :=
    RuleSet.Red.rule (Or.inr ⟨boolDecl, inForce_bool, closed_bool,
      by unfold IndDecl.NamesDistinct; decide,
      ⟨[ℓ], 0, by decide, [], M, [x, y], [], [], [], [], rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩⟩)
  have e : (instL [ℓ] (boolDecl.template ttCtor 0)).instRev
      ([M, x, y] ++ boolDecl.forceFields ttCtor [] []) =
      x := by
    simp [boolDecl, ttCtor, IndDecl.template, IndDecl.ihTermsFrom, IndDecl.forceFields,
      IndDecl.forceFieldsFrom, varsFrom, instRev, Term.inst, instVar, Term.instL, hx.liftN_any,
      hx.inst_any]
  rw [e] at h'
  exact h'

theorem iota_ff (ℓ : Level) {M x y : Term} (hy : y.Closed) :
    jEnv.rules.Red
      (mkApp (const "recBool" [ℓ]) [M, x, y, const "ff" []])
      (y) := by
  have h' : jEnv.rules.Red
      (mkApp (const "recBool" [ℓ]) [M, x, y, const "ff" []])
      ((instL [ℓ] (boolDecl.template ffCtor 1)).instRev
        ([M, x, y] ++ boolDecl.forceFields ffCtor [] [])) :=
    RuleSet.Red.rule (Or.inr ⟨boolDecl, inForce_bool, closed_bool,
      by unfold IndDecl.NamesDistinct; decide,
      ⟨[ℓ], 1, by decide, [], M, [x, y], [], [], [], [], rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩⟩)
  have e : (instL [ℓ] (boolDecl.template ffCtor 1)).instRev
      ([M, x, y] ++ boolDecl.forceFields ffCtor [] []) =
      y := by
    simp [boolDecl, ffCtor, IndDecl.template, IndDecl.ihTermsFrom, IndDecl.forceFields,
      IndDecl.forceFieldsFrom, varsFrom, instRev, Term.inst, instVar, Term.instL, hy.liftN_any]
  rw [e] at h'
  exact h'

theorem iota_zero (ℓ : Level) {M z s : Term} (hz : z.Closed) :
    jEnv.rules.Red
      (mkApp (const "recNat" [ℓ]) [M, z, s, const "zero" []])
      (z) := by
  have h' : jEnv.rules.Red
      (mkApp (const "recNat" [ℓ]) [M, z, s, const "zero" []])
      ((instL [ℓ] (natDecl.template zeroCtor 0)).instRev
        ([M, z, s] ++ natDecl.forceFields zeroCtor [] [])) :=
    RuleSet.Red.rule (Or.inr ⟨natDecl, inForce_nat, closed_nat,
      by unfold IndDecl.NamesDistinct; decide,
      ⟨[ℓ], 0, by decide, [], M, [z, s], [], [], [], [], rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩⟩)
  have e : (instL [ℓ] (natDecl.template zeroCtor 0)).instRev
      ([M, z, s] ++ natDecl.forceFields zeroCtor [] []) =
      z := by
    simp [natDecl, zeroCtor, IndDecl.template, IndDecl.ihTermsFrom, IndDecl.forceFields,
      IndDecl.forceFieldsFrom, varsFrom, instRev, Term.inst, instVar, Term.instL, hz.liftN_any,
      hz.inst_any]
  rw [e] at h'
  exact h'

theorem iota_succ (ℓ : Level) {M z s n : Term} (hM : M.Closed) (hz : z.Closed) (hs : s.Closed) :
    jEnv.rules.Red
      (mkApp (const "recNat" [ℓ]) [M, z, s, app (const "succ" []) n])
      (mkApp s [n, mkApp (const "recNat" [ℓ]) [M, z, s, n]]) := by
  have h' : jEnv.rules.Red
      (mkApp (const "recNat" [ℓ]) [M, z, s, app (const "succ" []) n])
      ((instL [ℓ] (natDecl.template succCtor 1)).instRev
        ([M, z, s] ++ natDecl.forceFields succCtor [] [n])) :=
    RuleSet.Red.rule (Or.inr ⟨natDecl, inForce_nat, closed_nat,
      by unfold IndDecl.NamesDistinct; decide,
      ⟨[ℓ], 1, by decide, [], M, [z, s], [], [], [], [n], rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩⟩)
  have e : (instL [ℓ] (natDecl.template succCtor 1)).instRev
      ([M, z, s] ++ natDecl.forceFields succCtor [] [n]) =
      mkApp s [n, mkApp (const "recNat" [ℓ]) [M, z, s, n]] := by
    simp [natDecl, succCtor, IndDecl.template, IndDecl.ihTermsFrom, IndDecl.forceFields,
      IndDecl.forceFieldsFrom, IndDecl.forceField, IndDecl.forcedIndex, varsFrom, Level.params,
      IndDecl.recLevels, List.range_succ, Term.mkApp, instRev, Term.inst, instVar, Term.instL,
      Level.inst, hM.liftN_any, hM.inst_any, hz.liftN_any, hz.inst_any, hs.liftN_any, hs.inst_any]
  rw [e] at h'
  exact h'

theorem iota_leaf (ℓ : Level) {M mL mN n : Term} (hmL : mL.Closed) :
    jEnv.rules.Red
      (mkApp (const "recCode" [ℓ]) [M, mL, mN, app (const "leaf" []) n])
      (app mL n) := by
  have h' : jEnv.rules.Red
      (mkApp (const "recCode" [ℓ]) [M, mL, mN, app (const "leaf" []) n])
      ((instL [ℓ] (codeDecl.template leafCtor 0)).instRev
        ([M, mL, mN] ++ codeDecl.forceFields leafCtor [] [n])) :=
    RuleSet.Red.rule (Or.inr ⟨codeDecl, inForce_code, closed_code,
      by unfold IndDecl.NamesDistinct; decide,
      ⟨[ℓ], 0, by decide, [], M, [mL, mN], [], [], [], [n], rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩⟩)
  have e : (instL [ℓ] (codeDecl.template leafCtor 0)).instRev
      ([M, mL, mN] ++ codeDecl.forceFields leafCtor [] [n]) =
      app mL n := by
    simp [codeDecl, leafCtor, IndDecl.template, IndDecl.ihTermsFrom, IndDecl.forceFields,
      IndDecl.forceFieldsFrom, IndDecl.forceField, IndDecl.forcedIndex, varsFrom, List.range_succ,
      Term.mkApp, instRev, Term.inst, instVar, Term.instL, hmL.liftN_any, hmL.inst_any]
  rw [e] at h'
  exact h'

theorem iota_node (ℓ : Level) {M mL mN n l r : Term} (hM : M.Closed) (hmL : mL.Closed)
    (hmN : mN.Closed) (hn : n.Closed) (hl : l.Closed) :
    jEnv.rules.Red
      (mkApp (const "recCode" [ℓ]) [M, mL, mN, mkApp (const "node" []) [n, l, r]])
      (mkApp mN [n, l, r, mkApp (const "recCode" [ℓ]) [M, mL, mN, l],
        mkApp (const "recCode" [ℓ]) [M, mL, mN, r]]) := by
  have h' : jEnv.rules.Red
      (mkApp (const "recCode" [ℓ]) [M, mL, mN, mkApp (const "node" []) [n, l, r]])
      ((instL [ℓ] (codeDecl.template nodeCtor 1)).instRev
        ([M, mL, mN] ++ codeDecl.forceFields nodeCtor [] [n, l, r])) :=
    RuleSet.Red.rule (Or.inr ⟨codeDecl, inForce_code, closed_code,
      by unfold IndDecl.NamesDistinct; decide,
      ⟨[ℓ], 1, by decide, [], M, [mL, mN], [], [], [], [n, l, r], rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩⟩)
  have e : (instL [ℓ] (codeDecl.template nodeCtor 1)).instRev
      ([M, mL, mN] ++ codeDecl.forceFields nodeCtor [] [n, l, r]) =
      mkApp mN [n, l, r, mkApp (const "recCode" [ℓ]) [M, mL, mN, l],
        mkApp (const "recCode" [ℓ]) [M, mL, mN, r]] := by
    simp [codeDecl, nodeCtor, IndDecl.template, IndDecl.ihTermsFrom, IndDecl.forceFields,
      IndDecl.forceFieldsFrom, IndDecl.forceField, IndDecl.forcedIndex, varsFrom, Level.params,
      IndDecl.recLevels, List.range_succ, Term.mkApp, instRev, Term.inst, instVar, Term.instL,
      Level.inst, hM.liftN_any, hM.inst_any, hmL.liftN_any, hmL.inst_any, hmN.liftN_any,
      hmN.inst_any, hn.liftN_any, hn.inst_any, hl.liftN_any, hl.inst_any]
  rw [e] at h'
  exact h'

theorem iota_jdecl (ℓ : Level) {M m₀ m₁ m₂ m₃ m₄ m₅ r : Term} (hm₀ : m₀.Closed) :
    jEnv.rules.Red
      (mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, app (const "jdecl" []) r])
      (app m₀ r) := by
  have h' : jEnv.rules.Red
      (mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, app (const "jdecl" []) r])
      ((instL [ℓ] (jtermDecl.template jdeclCtor 0)).instRev
        ([M, m₀, m₁, m₂, m₃, m₄, m₅] ++ jtermDecl.forceFields jdeclCtor [] [r])) :=
    RuleSet.Red.rule (Or.inr ⟨jtermDecl, inForce_jterm, closed_jterm,
      by unfold IndDecl.NamesDistinct; decide,
      ⟨[ℓ], 0, by decide, [], M, [m₀, m₁, m₂, m₃, m₄, m₅], [], [], [], [r], rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩⟩)
  have e : (instL [ℓ] (jtermDecl.template jdeclCtor 0)).instRev
      ([M, m₀, m₁, m₂, m₃, m₄, m₅] ++ jtermDecl.forceFields jdeclCtor [] [r]) =
      app m₀ r := by
    simp [jtermDecl, jdeclCtor, IndDecl.template, IndDecl.ihTermsFrom, IndDecl.forceFields,
      IndDecl.forceFieldsFrom, IndDecl.forceField, IndDecl.forcedIndex, varsFrom, List.range_succ,
      Term.mkApp, instRev, Term.inst, instVar, Term.instL, hm₀.liftN_any, hm₀.inst_any]
  rw [e] at h'
  exact h'

theorem iota_jobs (ℓ : Level) {M m₀ m₁ m₂ m₃ m₄ m₅ r : Term} (hm₁ : m₁.Closed) :
    jEnv.rules.Red
      (mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, app (const "jobs" []) r])
      (app m₁ r) := by
  have h' : jEnv.rules.Red
      (mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, app (const "jobs" []) r])
      ((instL [ℓ] (jtermDecl.template jobsCtor 1)).instRev
        ([M, m₀, m₁, m₂, m₃, m₄, m₅] ++ jtermDecl.forceFields jobsCtor [] [r])) :=
    RuleSet.Red.rule (Or.inr ⟨jtermDecl, inForce_jterm, closed_jterm,
      by unfold IndDecl.NamesDistinct; decide,
      ⟨[ℓ], 1, by decide, [], M, [m₀, m₁, m₂, m₃, m₄, m₅], [], [], [], [r], rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩⟩)
  have e : (instL [ℓ] (jtermDecl.template jobsCtor 1)).instRev
      ([M, m₀, m₁, m₂, m₃, m₄, m₅] ++ jtermDecl.forceFields jobsCtor [] [r]) =
      app m₁ r := by
    simp [jtermDecl, jobsCtor, IndDecl.template, IndDecl.ihTermsFrom, IndDecl.forceFields,
      IndDecl.forceFieldsFrom, IndDecl.forceField, IndDecl.forcedIndex, varsFrom, List.range_succ,
      Term.mkApp, instRev, Term.inst, instVar, Term.instL, hm₁.liftN_any, hm₁.inst_any]
  rw [e] at h'
  exact h'

theorem iota_jver (ℓ : Level) {M m₀ m₁ m₂ m₃ m₄ m₅ r : Term} (hm₂ : m₂.Closed) :
    jEnv.rules.Red
      (mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, app (const "jver" []) r])
      (app m₂ r) := by
  have h' : jEnv.rules.Red
      (mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, app (const "jver" []) r])
      ((instL [ℓ] (jtermDecl.template jverCtor 2)).instRev
        ([M, m₀, m₁, m₂, m₃, m₄, m₅] ++ jtermDecl.forceFields jverCtor [] [r])) :=
    RuleSet.Red.rule (Or.inr ⟨jtermDecl, inForce_jterm, closed_jterm,
      by unfold IndDecl.NamesDistinct; decide,
      ⟨[ℓ], 2, by decide, [], M, [m₀, m₁, m₂, m₃, m₄, m₅], [], [], [], [r], rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩⟩)
  have e : (instL [ℓ] (jtermDecl.template jverCtor 2)).instRev
      ([M, m₀, m₁, m₂, m₃, m₄, m₅] ++ jtermDecl.forceFields jverCtor [] [r]) =
      app m₂ r := by
    simp [jtermDecl, jverCtor, IndDecl.template, IndDecl.ihTermsFrom, IndDecl.forceFields,
      IndDecl.forceFieldsFrom, IndDecl.forceField, IndDecl.forcedIndex, varsFrom, List.range_succ,
      Term.mkApp, instRev, Term.inst, instVar, Term.instL, hm₂.liftN_any, hm₂.inst_any]
  rw [e] at h'
  exact h'

theorem iota_japp (ℓ : Level) {M m₀ m₁ m₂ m₃ m₄ m₅ a b : Term} (hM : M.Closed) (hm₀ : m₀.Closed)
    (hm₁ : m₁.Closed) (hm₂ : m₂.Closed) (hm₃ : m₃.Closed) (hm₄ : m₄.Closed) (hm₅ : m₅.Closed)
    (ha : a.Closed) :
    jEnv.rules.Red
      (mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, mkApp (const "japp" []) [a, b]])
      (mkApp m₃ [a, b, mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, a],
        mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, b]]) := by
  have h' : jEnv.rules.Red
      (mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, mkApp (const "japp" []) [a, b]])
      ((instL [ℓ] (jtermDecl.template jappCtor 3)).instRev
        ([M, m₀, m₁, m₂, m₃, m₄, m₅] ++ jtermDecl.forceFields jappCtor [] [a, b])) :=
    RuleSet.Red.rule (Or.inr ⟨jtermDecl, inForce_jterm, closed_jterm,
      by unfold IndDecl.NamesDistinct; decide,
      ⟨[ℓ], 3, by decide, [], M, [m₀, m₁, m₂, m₃, m₄, m₅], [], [], [], [a, b], rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩⟩)
  have e : (instL [ℓ] (jtermDecl.template jappCtor 3)).instRev
      ([M, m₀, m₁, m₂, m₃, m₄, m₅] ++ jtermDecl.forceFields jappCtor [] [a, b]) =
      mkApp m₃ [a, b, mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, a],
        mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, b]] := by
    simp [jtermDecl, jappCtor, IndDecl.template, IndDecl.ihTermsFrom, IndDecl.forceFields,
      IndDecl.forceFieldsFrom, IndDecl.forceField, IndDecl.forcedIndex, varsFrom, Level.params,
      IndDecl.recLevels, List.range_succ, Term.mkApp, instRev, Term.inst, instVar, Term.instL,
      Level.inst, hM.liftN_any, hM.inst_any, hm₀.liftN_any, hm₀.inst_any, hm₁.liftN_any,
      hm₁.inst_any, hm₂.liftN_any, hm₂.inst_any, hm₃.liftN_any, hm₃.inst_any, hm₄.liftN_any,
      hm₄.inst_any, hm₅.liftN_any, hm₅.inst_any, ha.liftN_any, ha.inst_any]
  rw [e] at h'
  exact h'

theorem iota_jsum (ℓ : Level) {M m₀ m₁ m₂ m₃ m₄ m₅ a b : Term} (hM : M.Closed) (hm₀ : m₀.Closed)
    (hm₁ : m₁.Closed) (hm₂ : m₂.Closed) (hm₃ : m₃.Closed) (hm₄ : m₄.Closed) (hm₅ : m₅.Closed)
    (ha : a.Closed) :
    jEnv.rules.Red
      (mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, mkApp (const "jsum" []) [a, b]])
      (mkApp m₄ [a, b, mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, a],
        mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, b]]) := by
  have h' : jEnv.rules.Red
      (mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, mkApp (const "jsum" []) [a, b]])
      ((instL [ℓ] (jtermDecl.template jsumCtor 4)).instRev
        ([M, m₀, m₁, m₂, m₃, m₄, m₅] ++ jtermDecl.forceFields jsumCtor [] [a, b])) :=
    RuleSet.Red.rule (Or.inr ⟨jtermDecl, inForce_jterm, closed_jterm,
      by unfold IndDecl.NamesDistinct; decide,
      ⟨[ℓ], 4, by decide, [], M, [m₀, m₁, m₂, m₃, m₄, m₅], [], [], [], [a, b], rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩⟩)
  have e : (instL [ℓ] (jtermDecl.template jsumCtor 4)).instRev
      ([M, m₀, m₁, m₂, m₃, m₄, m₅] ++ jtermDecl.forceFields jsumCtor [] [a, b]) =
      mkApp m₄ [a, b, mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, a],
        mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, b]] := by
    simp [jtermDecl, jsumCtor, IndDecl.template, IndDecl.ihTermsFrom, IndDecl.forceFields,
      IndDecl.forceFieldsFrom, IndDecl.forceField, IndDecl.forcedIndex, varsFrom, Level.params,
      IndDecl.recLevels, List.range_succ, Term.mkApp, instRev, Term.inst, instVar, Term.instL,
      Level.inst, hM.liftN_any, hM.inst_any, hm₀.liftN_any, hm₀.inst_any, hm₁.liftN_any,
      hm₁.inst_any, hm₂.liftN_any, hm₂.inst_any, hm₃.liftN_any, hm₃.inst_any, hm₄.liftN_any,
      hm₄.inst_any, hm₅.liftN_any, hm₅.inst_any, ha.liftN_any, ha.inst_any]
  rw [e] at h'
  exact h'

theorem iota_jinst (ℓ : Level) {M m₀ m₁ m₂ m₃ m₄ m₅ a c : Term} (hM : M.Closed) (hm₀ : m₀.Closed)
    (hm₁ : m₁.Closed) (hm₂ : m₂.Closed) (hm₃ : m₃.Closed) (hm₄ : m₄.Closed) (hm₅ : m₅.Closed)
    (ha : a.Closed) :
    jEnv.rules.Red
      (mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, mkApp (const "jinst" []) [a, c]])
      (mkApp m₅ [a, c, mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, a]]) := by
  have h' : jEnv.rules.Red
      (mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, mkApp (const "jinst" []) [a, c]])
      ((instL [ℓ] (jtermDecl.template jinstCtor 5)).instRev
        ([M, m₀, m₁, m₂, m₃, m₄, m₅] ++ jtermDecl.forceFields jinstCtor [] [a, c])) :=
    RuleSet.Red.rule (Or.inr ⟨jtermDecl, inForce_jterm, closed_jterm,
      by unfold IndDecl.NamesDistinct; decide,
      ⟨[ℓ], 5, by decide, [], M, [m₀, m₁, m₂, m₃, m₄, m₅], [], [], [], [a, c], rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩⟩)
  have e : (instL [ℓ] (jtermDecl.template jinstCtor 5)).instRev
      ([M, m₀, m₁, m₂, m₃, m₄, m₅] ++ jtermDecl.forceFields jinstCtor [] [a, c]) =
      mkApp m₅ [a, c, mkApp (const "recJTerm" [ℓ]) [M, m₀, m₁, m₂, m₃, m₄, m₅, a]] := by
    simp [jtermDecl, jinstCtor, IndDecl.template, IndDecl.ihTermsFrom, IndDecl.forceFields,
      IndDecl.forceFieldsFrom, IndDecl.forceField, IndDecl.forcedIndex, varsFrom, Level.params,
      IndDecl.recLevels, List.range_succ, Term.mkApp, instRev, Term.inst, instVar, Term.instL,
      Level.inst, hM.liftN_any, hM.inst_any, hm₀.liftN_any, hm₀.inst_any, hm₁.liftN_any,
      hm₁.inst_any, hm₂.liftN_any, hm₂.inst_any, hm₃.liftN_any, hm₃.inst_any, hm₄.liftN_any,
      hm₄.inst_any, hm₅.liftN_any, hm₅.inst_any, ha.liftN_any, ha.inst_any]
  rw [e] at h'
  exact h'

/-! #### Typing -/

/-- The kernel signature of `jEnv`. -/
def jSig : KSign := ⟨jEnv, jEnv_wf⟩

/-- Typing over `jEnv`. -/
abbrev JT (Γ : Ctx) (a A : Term) : Prop := KSign.HasType jSig Γ a A

/-- Application at a domain equal up to `β`. -/
theorem tyApp {Γ : Ctx} {f a A A' B : Term} (hf : JT Γ f (pi A B)) (ha : JT Γ a A')
    (h : A'.betaNF 64 = A.betaNF 64) : JT Γ (app f a) (B.inst a) := by
  obtain ⟨ℓ, hpi⟩ := Eigenius.HasType.valid_of_wf jEnv_wf hf
  obtain ⟨ℓ₁, -, hA, -⟩ := hpi.pi_inv
  exact .piE hf (.conv ha (RuleSet.DefEq.of_betaNF 64 h) hA)

/-- Conversion to a type equal up to `β`. -/
theorem tyConv {Γ : Ctx} {a A A' : Term} {ℓ : Level} (h : JT Γ a A')
    (hd : A'.betaNF 64 = A.betaNF 64) (hA : JT Γ A (sort ℓ)) : JT Γ a A :=
  .conv h (RuleSet.DefEq.of_betaNF 64 hd) hA

/-- A closed typing holds in every well-formed context. -/
theorem tyW {Γ : Ctx} {a A : Term} (hΓ : jSig.WfCtx Γ) (h : JT [] a A) : JT Γ a A :=
  KSign.HasType.weaken_closed hΓ h

abbrev tBool : Term := const "Bool" []
abbrev tNat : Term := const "Nat" []
abbrev tCode : Term := const "Code" []
abbrev tJ : Term := const "JTerm" []
abbrev ttT : Term := const "tt" []
abbrev ffT : Term := const "ff" []
abbrev zeroT : Term := const "zero" []
abbrev succT (n : Term) : Term := app (const "succ" []) n
abbrev leafT (n : Term) : Term := app (const "leaf" []) n
abbrev nodeT (n l r : Term) : Term := mkApp (const "node" []) [n, l, r]
abbrev recB (as : List Term) : Term := mkApp (const "recBool" [.succ .zero]) as
abbrev recN (as : List Term) : Term := mkApp (const "recNat" [.succ .zero]) as
abbrev recC (as : List Term) : Term := mkApp (const "recCode" [.succ .zero]) as
abbrev recJ (as : List Term) : Term := mkApp (const "recJTerm" [.succ .zero]) as

/-- `True`, `Π P:Prop. P → P`. -/
abbrev trueP : Term := pi (sort .zero) (pi (bvar 0) (bvar 1))
/-- `False`, `Π P:Prop. P`. -/
abbrev falseP : Term := pi (sort .zero) (bvar 0)

section Consts

variable {Γ : Ctx} (hΓ : jSig.WfCtx Γ)
include hΓ

theorem ty_prop : JT Γ (sort .zero) (sort (.succ .zero)) := .sort hΓ trivial

/-- A constant without level parameters at its declared type. -/
theorem tyC {c : Name} {A : Term} (h : jSig.1.type? c = some (0, A)) (hA : A.instL [] = A) :
    JT Γ (const c []) A := by
  have := Derivable.const (E := jSig.1) (S := jSig.1.rules) (U := 0) (c := c) (ls := []) hΓ h rfl
    (fun _ h ↦ by cases h)
  rwa [hA] at this

theorem ty_bool : JT Γ tBool (sort (.succ .zero)) := tyC hΓ rfl rfl
theorem ty_nat : JT Γ tNat (sort (.succ .zero)) := tyC hΓ rfl rfl
theorem ty_code : JT Γ tCode (sort (.succ .zero)) := tyC hΓ rfl rfl
theorem ty_jt : JT Γ tJ (sort (.succ .zero)) := tyC hΓ rfl rfl
theorem ty_tt : JT Γ ttT tBool := tyC hΓ rfl rfl
theorem ty_ff : JT Γ ffT tBool := tyC hΓ rfl rfl
theorem ty_zero : JT Γ zeroT tNat := tyC hΓ rfl rfl
theorem ty_succC : JT Γ (const "succ" []) (pi tNat tNat) := tyC hΓ rfl rfl
theorem ty_leafC : JT Γ (const "leaf" []) (pi tNat tCode) := tyC hΓ rfl rfl
theorem ty_nodeC : JT Γ (const "node" []) (pi tNat (pi tCode (pi tCode tCode))) := tyC hΓ rfl rfl

/-- A recursor at the level `1`. -/
theorem tyR {c : Name} {A : Term} (h : jSig.1.type? c = some (1, A)) :
    JT Γ (const c [.succ .zero]) (A.instL [.succ .zero]) :=
  Derivable.const (E := jSig.1) (S := jSig.1.rules) (U := 0) (c := c) (ls := [.succ .zero]) hΓ h
    rfl (by decide)

theorem ty_recB : JT Γ (const "recBool" [.succ .zero]) (boolDecl.recType.instL [.succ .zero]) :=
  tyR hΓ rfl
theorem ty_recN : JT Γ (const "recNat" [.succ .zero]) (natDecl.recType.instL [.succ .zero]) :=
  tyR hΓ rfl
theorem ty_recC : JT Γ (const "recCode" [.succ .zero]) (codeDecl.recType.instL [.succ .zero]) :=
  tyR hΓ rfl
theorem ty_recJ : JT Γ (const "recJTerm" [.succ .zero])
    (jtermDecl.recType.instL [.succ .zero]) :=
  tyR hΓ rfl

end Consts

/-! #### `Bool` and `Nat` -/

/-- `isTrue : Bool → Prop`, sending `tt` to `True` and `ff` to `False`. -/
def isTrue : Term := recB [lam tBool (sort .zero), trueP, falseP]
/-- `x || y`. -/
def bOr : Term := lam tBool (lam tBool (recB [lam tBool tBool, ttT, bvar 0, bvar 1]))
/-- `x && y`. -/
def bAnd : Term := lam tBool (lam tBool (recB [lam tBool tBool, bvar 0, ffT, bvar 1]))
/-- `isZero : Nat → Bool`. -/
def isZero : Term := recN [lam tNat tBool, ttT, lam tNat (lam tBool ffT)]
/-- The successor case of `eqNat`: `λ n ih m. case m of zero ↦ ff | succ m' ↦ ih m'`. -/
def eqNatSucc : Term :=
  lam tNat (lam (pi tNat tBool) (lam tNat
    (recN [lam tNat tBool, ffT, lam tNat (lam tBool (app (bvar 3) (bvar 1))), bvar 0])))
/-- `eqNat : Nat → Nat → Bool`. -/
def eqNat : Term := recN [lam tNat (pi tNat tBool), isZero, eqNatSucc]

theorem ty_trueP : JT [] trueP (sort .zero) := by
  have h₀ : jSig.WfCtx [sort .zero] := .ext (ty_prop .empty)
  have h₁ : jSig.WfCtx [bvar 0, sort .zero] := .ext (.var h₀ .zero)
  exact HasType.piProp (ty_prop .empty) (HasType.piProp (.var h₀ .zero) (.var h₁ (.succ .zero)))

theorem ty_falseP : JT [] falseP (sort .zero) :=
  HasType.piProp (ty_prop .empty) (.var (.ext (ty_prop .empty)) .zero)

theorem ty_isTrue : JT [] isTrue (pi tBool (sort .zero)) := by
  have hM : JT [] (lam tBool (sort .zero)) (pi tBool (sort (.succ .zero))) :=
    .piI (ty_prop (.ext (ty_bool .empty)))
  exact tyConv (tyApp (tyApp (tyApp (ty_recB .empty) hM rfl) ty_trueP rfl) ty_falseP rfl) rfl
    (Derivable.piF (ty_bool .empty) (ty_prop (.ext (ty_bool .empty))))

/-- The motive `λ _:T. X` of a closed type `X` in `Set`. -/
theorem ty_motive {Γ : Ctx} {T X : Term} (hT : JT Γ T (sort (.succ .zero)))
    (hX : JT [] X (sort (.succ .zero))) : JT Γ (lam T X) (pi T (sort (.succ .zero))) :=
  .piI (tyW (.ext hT) hX)

theorem ty_pi {Γ : Ctx} {A B : Term} (hA : JT Γ A (sort (.succ .zero)))
    (hB : JT [] B (sort (.succ .zero))) :
    JT Γ (pi A B) (sort (.imax (.succ .zero) (.succ .zero))) :=
  Derivable.piF hA (tyW (.ext hA) hB)

/-- A function type between types in `Set` is in `Set`. -/
theorem ty_piSet {Γ : Ctx} {A B : Term} (hA : JT Γ A (sort (.succ .zero)))
    (hB : JT [] B (sort (.succ .zero))) : JT Γ (pi A B) (sort (.succ .zero)) :=
  (ty_pi hA hB).conv (RuleSet.DefEq.sort (Level.imax_self _)) (.sort (HasType.wfCtx hA) trivial)

theorem wf₁ {A : Term} (hA : JT [] A (sort (.succ .zero))) : jSig.WfCtx [A] := .ext hA

theorem ty_bOr : JT [] bOr (pi tBool (pi tBool tBool)) := by
  have h₂ : jSig.WfCtx [tBool, tBool] := .ext (ty_bool (wf₁ (ty_bool .empty)))
  have h := tyApp (tyApp (tyApp (tyApp (ty_recB h₂) (ty_motive (ty_bool h₂) (ty_bool .empty)) rfl)
    (ty_tt h₂) rfl) (.var h₂ .zero) rfl) (.var h₂ (.succ .zero)) rfl
  exact .piI (.piI (tyConv h rfl (ty_bool h₂)))

theorem ty_bAnd : JT [] bAnd (pi tBool (pi tBool tBool)) := by
  have h₂ : jSig.WfCtx [tBool, tBool] := .ext (ty_bool (wf₁ (ty_bool .empty)))
  have h := tyApp (tyApp (tyApp (tyApp (ty_recB h₂) (ty_motive (ty_bool h₂) (ty_bool .empty)) rfl)
    (.var h₂ .zero) rfl) (ty_ff h₂) rfl) (.var h₂ (.succ .zero)) rfl
  exact .piI (.piI (tyConv h rfl (ty_bool h₂)))

theorem ty_isZero : JT [] isZero (pi tNat tBool) := by
  have h₂ : jSig.WfCtx [tBool, tNat] := .ext (ty_bool (wf₁ (ty_nat .empty)))
  have hs : JT [] (lam tNat (lam tBool ffT)) (pi tNat (pi tBool tBool)) := .piI (.piI (ty_ff h₂))
  exact tyConv (tyApp (tyApp (tyApp (ty_recN .empty) (ty_motive (ty_nat .empty) (ty_bool .empty))
    rfl) (ty_tt .empty) rfl) hs rfl) rfl (ty_pi (ty_nat .empty) (ty_bool .empty))

theorem ty_eqNatSucc : JT [] eqNatSucc (pi tNat (pi (pi tNat tBool) (pi tNat tBool))) := by
  have h₁ : jSig.WfCtx [tNat] := wf₁ (ty_nat .empty)
  have h₂ : jSig.WfCtx [pi tNat tBool, tNat] := .ext (ty_pi (ty_nat h₁) (ty_bool .empty))
  have h₃ : jSig.WfCtx [tNat, pi tNat tBool, tNat] := .ext (ty_nat h₂)
  have h₄ : jSig.WfCtx [tNat, tNat, pi tNat tBool, tNat] := .ext (ty_nat h₃)
  have h₅ : jSig.WfCtx [tBool, tNat, tNat, pi tNat tBool, tNat] := .ext (ty_bool h₄)
  have hih : JT [tBool, tNat, tNat, pi tNat tBool, tNat] (app (bvar 3) (bvar 1)) tBool :=
    .piE (.var h₅ (.succ (.succ (.succ .zero)))) (.var h₅ (.succ .zero))
  have hm : JT [tNat, pi tNat tBool, tNat] (lam tNat (lam tBool (app (bvar 3) (bvar 1))))
      (pi tNat (pi tBool tBool)) := .piI (.piI hih)
  have h := tyApp (tyApp (tyApp (tyApp (ty_recN h₃) (ty_motive (ty_nat h₃) (ty_bool .empty)) rfl)
    (ty_ff h₃) rfl) hm rfl) (.var h₃ .zero) rfl
  exact .piI (.piI (.piI (tyConv h rfl (ty_bool h₃))))

theorem ty_eqNat : JT [] eqNat (pi tNat (pi tNat tBool)) := by
  have hM : JT [] (lam tNat (pi tNat tBool)) (pi tNat (sort (.succ .zero))) :=
    .piI (ty_piSet (ty_nat (wf₁ (ty_nat .empty))) (ty_bool .empty))
  exact tyConv (tyApp (tyApp (tyApp (ty_recN .empty) hM rfl) ty_isZero rfl) ty_eqNatSucc rfl) rfl
    (ty_pi (ty_nat .empty) (ty_piSet (ty_nat .empty) (ty_bool .empty)))

/-! #### `Code`, the encoding of `JTerm`, and `J` -/

/-- The leaf case of `eqCode`: `λ n y. case y of leaf n' ↦ eqNat n n' | node … ↦ ff`. -/
def eqLeaf : Term :=
  lam tNat (lam tCode (recC [lam tCode tBool, lam tNat (mkApp eqNat [bvar 2, bvar 0]),
    lam tNat (lam tCode (lam tCode (lam tBool (lam tBool ffT)))), bvar 0]))

/-- The node case of `eqCode`: `λ n l r ihl ihr y. case y of leaf _ ↦ ff
| node n' l' r' ↦ eqNat n n' && ihl l' && ihr r'`. -/
def eqNode : Term :=
  lam tNat (lam tCode (lam tCode (lam (pi tCode tBool) (lam (pi tCode tBool) (lam tCode
    (recC [lam tCode tBool, lam tNat ffT,
      lam tNat (lam tCode (lam tCode (lam tBool (lam tBool
        (mkApp bAnd [mkApp eqNat [bvar 10, bvar 4],
          mkApp bAnd [app (bvar 7) (bvar 3), app (bvar 6) (bvar 2)]]))))),
      bvar 0]))))))

/-- `eqCode : Code → Code → Bool`, structural equality. -/
def eqCode : Term := recC [lam tCode (pi tCode tBool), eqLeaf, eqNode]

/-- The numeral `succ^k zero`. -/
def numT : Nat → Term
  | 0 => zeroT
  | k + 1 => succT (numT k)

/-- The encoding of a leaf `λ r. node k (leaf r) (leaf 0)`. -/
def encLeaf (k : Nat) : Term := lam tNat (nodeT (numT k) (leafT (bvar 0)) (leafT zeroT))
/-- The encoding of `japp` and `jsum`: `λ s t ihs iht. node k ihs iht`. -/
def encBin (k : Nat) : Term :=
  lam tJ (lam tJ (lam tCode (lam tCode (nodeT (numT k) (bvar 1) (bvar 0)))))
/-- The encoding of `jinst`: `λ j c ihj. node 5 ihj c`. -/
def encInst : Term := lam tJ (lam tCode (lam tCode (nodeT (numT 5) (bvar 0) (bvar 1))))
/-- `enc : JTerm → Code`, an injective encoding of justification terms as codes. -/
def enc : Term :=
  recJ [lam tJ tCode, encLeaf 0, encLeaf 1, encLeaf 2, encBin 3, encBin 4, encInst]

theorem ty_numT {Γ : Ctx} (hΓ : jSig.WfCtx Γ) : ∀ k, JT Γ (numT k) tNat
  | 0 => ty_zero hΓ
  | k + 1 => .piE (ty_succC hΓ) (ty_numT hΓ k)

theorem ty_leafT {Γ : Ctx} (hΓ : jSig.WfCtx Γ) {n : Term} (hn : JT Γ n tNat) :
    JT Γ (leafT n) tCode :=
  .piE (ty_leafC hΓ) hn

theorem ty_nodeT {Γ : Ctx} (hΓ : jSig.WfCtx Γ) {n l r : Term} (hn : JT Γ n tNat)
    (hl : JT Γ l tCode) (hr : JT Γ r tCode) : JT Γ (nodeT n l r) tCode :=
  .piE (.piE (.piE (ty_nodeC hΓ) hn) hl) hr

theorem ty_eqLeaf : JT [] eqLeaf (pi tNat (pi tCode tBool)) := by
  have h₂ : jSig.WfCtx [tCode, tNat] := .ext (ty_code (wf₁ (ty_nat .empty)))
  have h₃ : jSig.WfCtx [tNat, tCode, tNat] := .ext (ty_nat h₂)
  have hl : JT [tCode, tNat] (lam tNat (mkApp eqNat [bvar 2, bvar 0])) (pi tNat tBool) :=
    .piI (.piE (.piE (tyW h₃ ty_eqNat) (.var h₃ (.succ (.succ .zero)))) (.var h₃ .zero))
  have h₄ : jSig.WfCtx [tCode, tNat, tCode, tNat] := .ext (ty_code h₃)
  have h₅ : jSig.WfCtx [tCode, tCode, tNat, tCode, tNat] := .ext (ty_code h₄)
  have h₆ : jSig.WfCtx [tBool, tCode, tCode, tNat, tCode, tNat] := .ext (ty_bool h₅)
  have h₇ : jSig.WfCtx [tBool, tBool, tCode, tCode, tNat, tCode, tNat] := .ext (ty_bool h₆)
  have hn : JT [tCode, tNat] (lam tNat (lam tCode (lam tCode (lam tBool (lam tBool ffT)))))
      (pi tNat (pi tCode (pi tCode (pi tBool (pi tBool tBool))))) :=
    .piI (.piI (.piI (.piI (.piI (ty_ff h₇)))))
  have h := tyApp (tyApp (tyApp (tyApp (ty_recC h₂) (ty_motive (ty_code h₂) (ty_bool .empty)) rfl)
    hl rfl) hn rfl) (.var h₂ .zero) rfl
  exact .piI (.piI (tyConv h rfl (ty_bool h₂)))

theorem ty_eqNode : JT [] eqNode (pi tNat (pi tCode (pi tCode (pi (pi tCode tBool)
    (pi (pi tCode tBool) (pi tCode tBool)))))) := by
  have g₁ : jSig.WfCtx [tNat] := wf₁ (ty_nat .empty)
  have g₂ : jSig.WfCtx [tCode, tNat] := .ext (ty_code g₁)
  have g₃ : jSig.WfCtx [tCode, tCode, tNat] := .ext (ty_code g₂)
  have g₄ : jSig.WfCtx [pi tCode tBool, tCode, tCode, tNat] :=
    .ext (ty_piSet (ty_code g₃) (ty_bool .empty))
  have g₅ : jSig.WfCtx [pi tCode tBool, pi tCode tBool, tCode, tCode, tNat] :=
    .ext (ty_piSet (ty_code g₄) (ty_bool .empty))
  have g₆ : jSig.WfCtx [tCode, pi tCode tBool, pi tCode tBool, tCode, tCode, tNat] :=
    .ext (ty_code g₅)
  have g₇ : jSig.WfCtx (tNat :: [tCode, pi tCode tBool, pi tCode tBool, tCode, tCode, tNat]) :=
    .ext (ty_nat g₆)
  have g₈ : jSig.WfCtx
      (tCode :: tNat :: [tCode, pi tCode tBool, pi tCode tBool, tCode, tCode, tNat]) :=
    .ext (ty_code g₇)
  have g₉ : jSig.WfCtx (tCode :: tCode :: tNat ::
      [tCode, pi tCode tBool, pi tCode tBool, tCode, tCode, tNat]) := .ext (ty_code g₈)
  have g₁₀ : jSig.WfCtx (tBool :: tCode :: tCode :: tNat ::
      [tCode, pi tCode tBool, pi tCode tBool, tCode, tCode, tNat]) := .ext (ty_bool g₉)
  have g₁₁ : jSig.WfCtx (tBool :: tBool :: tCode :: tCode :: tNat ::
      [tCode, pi tCode tBool, pi tCode tBool, tCode, tCode, tNat]) := .ext (ty_bool g₁₀)
  have hEq : JT _ (mkApp eqNat [bvar 10, bvar 4]) tBool :=
    .piE (.piE (tyW g₁₁ ty_eqNat) (.var g₁₁ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ .zero))))))))))))
      (.var g₁₁ (.succ (.succ (.succ (.succ .zero)))))
  have hL : JT _ (app (bvar 7) (bvar 3)) tBool :=
    .piE (.var g₁₁ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (.var g₁₁ (.succ (.succ (.succ .zero))))
  have hR : JT _ (app (bvar 6) (bvar 2)) tBool :=
    .piE (.var g₁₁ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.var g₁₁ (.succ (.succ .zero)))
  have hBody : JT _ (mkApp bAnd [mkApp eqNat [bvar 10, bvar 4],
      mkApp bAnd [app (bvar 7) (bvar 3), app (bvar 6) (bvar 2)]]) tBool :=
    .piE (.piE (tyW g₁₁ ty_bAnd) hEq) (.piE (.piE (tyW g₁₁ ty_bAnd) hL) hR)
  have hn : JT [tCode, pi tCode tBool, pi tCode tBool, tCode, tCode, tNat] _
      (pi tNat (pi tCode (pi tCode (pi tBool (pi tBool tBool))))) :=
    .piI (.piI (.piI (.piI (.piI hBody))))
  have hl : JT [tCode, pi tCode tBool, pi tCode tBool, tCode, tCode, tNat] (lam tNat ffT)
      (pi tNat tBool) := .piI (ty_ff g₇)
  have h := tyApp (tyApp (tyApp (tyApp (ty_recC g₆) (ty_motive (ty_code g₆) (ty_bool .empty)) rfl)
    hl rfl) hn rfl) (.var g₆ .zero) rfl
  exact .piI (.piI (.piI (.piI (.piI (.piI (tyConv h rfl (ty_bool g₆)))))))

theorem ty_eqCode : JT [] eqCode (pi tCode (pi tCode tBool)) := by
  have hM : JT [] (lam tCode (pi tCode tBool)) (pi tCode (sort (.succ .zero))) :=
    .piI (ty_piSet (ty_code (wf₁ (ty_code .empty))) (ty_bool .empty))
  exact tyConv (tyApp (tyApp (tyApp (ty_recC .empty) hM rfl) ty_eqLeaf rfl) ty_eqNode rfl) rfl
    (ty_pi (ty_code .empty) (ty_piSet (ty_code .empty) (ty_bool .empty)))

theorem ty_encLeaf (k : Nat) : JT [] (encLeaf k) (pi tNat tCode) := by
  have h₁ : jSig.WfCtx [tNat] := wf₁ (ty_nat .empty)
  exact .piI (ty_nodeT h₁ (ty_numT h₁ k) (ty_leafT h₁ (.var h₁ .zero))
    (ty_leafT h₁ (ty_zero h₁)))

theorem ty_encBin (k : Nat) : JT [] (encBin k) (pi tJ (pi tJ (pi tCode (pi tCode tCode)))) := by
  have h₁ : jSig.WfCtx [tJ] := wf₁ (ty_jt .empty)
  have h₂ : jSig.WfCtx [tJ, tJ] := .ext (ty_jt h₁)
  have h₃ : jSig.WfCtx [tCode, tJ, tJ] := .ext (ty_code h₂)
  have h₄ : jSig.WfCtx [tCode, tCode, tJ, tJ] := .ext (ty_code h₃)
  exact .piI (.piI (.piI (.piI (ty_nodeT h₄ (ty_numT h₄ k) (.var h₄ (.succ .zero))
    (.var h₄ .zero)))))

theorem ty_encInst : JT [] encInst (pi tJ (pi tCode (pi tCode tCode))) := by
  have h₁ : jSig.WfCtx [tJ] := wf₁ (ty_jt .empty)
  have h₂ : jSig.WfCtx [tCode, tJ] := .ext (ty_code h₁)
  have h₃ : jSig.WfCtx [tCode, tCode, tJ] := .ext (ty_code h₂)
  exact .piI (.piI (.piI (ty_nodeT h₃ (ty_numT h₃ 5) (.var h₃ .zero) (.var h₃ (.succ .zero)))))

theorem ty_enc : JT [] enc (pi tJ tCode) :=
  tyConv (tyApp (tyApp (tyApp (tyApp (tyApp (tyApp (tyApp (ty_recJ .empty)
    (ty_motive (ty_jt .empty) (ty_code .empty)) rfl) (ty_encLeaf 0) rfl) (ty_encLeaf 1) rfl)
    (ty_encLeaf 2) rfl) (ty_encBin 3) rfl) (ty_encBin 4) rfl) ty_encInst rfl) rfl
    (ty_pi (ty_jt .empty) (ty_code .empty))

/-- The code of the pair `(j, c)`, `node 0 (enc j) c`, over `j` and `c`. -/
def pairBody : Term := nodeT zeroT (app enc (bvar 1)) (bvar 0)

/-- The decision of `(j, c)` against the codes `ps` of the positive pairs, over `j` and `c`:
`eqCode (pair j c) p₁ || ⋯ || eqCode (pair j c) pₙ || ff`. -/
def decBody (ps : List Term) : Term :=
  ps.foldr (fun p acc ↦ mkApp bOr [mkApp eqCode [pairBody, p], acc]) ffT

/-- `J := λ j c. isTrue (dec j c)` (`thm:jl-conservative`). -/
def jJ (ps : List Term) : Term := lam tJ (lam tCode (app isTrue (decBody ps)))

theorem ty_decBody (ps : List Term) (hps : ∀ p ∈ ps, JT [] p tCode) :
    JT [tCode, tJ] (decBody ps) tBool := by
  have h₂ : jSig.WfCtx [tCode, tJ] := .ext (ty_code (wf₁ (ty_jt .empty)))
  induction ps with
  | nil => exact ty_ff h₂
  | cons p ps ih =>
    have hpair : JT [tCode, tJ] pairBody tCode :=
      ty_nodeT h₂ (ty_zero h₂) (.piE (tyW h₂ ty_enc) (.var h₂ (.succ .zero))) (.var h₂ .zero)
    exact .piE (.piE (tyW h₂ ty_bOr) (.piE (.piE (tyW h₂ ty_eqCode) hpair)
      (tyW h₂ (hps p List.mem_cons_self))))
      (ih fun p' hp' ↦ hps p' (List.mem_cons_of_mem _ hp'))

theorem ty_jJ (ps : List Term) (hps : ∀ p ∈ ps, JT [] p tCode) :
    JT [] (jJ ps) (pi tJ (pi tCode (sort .zero))) := by
  have h₂ : jSig.WfCtx [tCode, tJ] := .ext (ty_code (wf₁ (ty_jt .empty)))
  exact .piI (.piI (.piE (tyW h₂ ty_isTrue) (ty_decBody ps hps)))

/-! #### Evaluation -/

/-- Closed terms typed in the empty context. -/
theorem cl {a A : Term} (h : JT [] a A) : a.Closed :=
  (Eigenius.HasType.closedN jSig.2.closedTypes h).1

/-- The Boolean constant of a Boolean. -/
def boolT : Bool → Term
  | true => ttT
  | false => ffT

theorem ty_boolT (b : Bool) : JT [] (boolT b) tBool := by
  cases b
  · exact ty_ff .empty
  · exact ty_tt .empty

abbrev RS (a b : Term) : Prop := jEnv.rules.RedStar a b

theorem rs_beta {A b x c : Term} (h : RS (b.inst x) c) : RS (app (lam A b) x) c :=
  .head (.beta A b x) h

theorem rs_app₁ {f f' a : Term} (h : RS f f') : RS (app f a) (app f' a) :=
  RuleSet.RedStar.app h .refl

theorem rs_app₂ {f a a' : Term} (h : RS a a') : RS (app f a) (app f a') :=
  RuleSet.RedStar.app .refl h

theorem rs_eq {a b b' : Term} (h : RS a b) (e : b = b') : RS a b' := e ▸ h

theorem isTrue_eval (b : Bool) : RS (app isTrue (boolT b)) (if b then trueP else falseP) := by
  cases b
  · exact .single (iota_ff _ (cl ty_falseP))
  · exact .single (iota_tt _ (cl ty_trueP))

theorem bOr_eval (x y : Bool) : RS (mkApp bOr [boolT x, boolT y]) (boolT (x || y)) := by
  cases x <;> cases y <;>
  exact .head (.app₁ (.beta _ _ _)) (.head (.beta _ _ _) (.single (by
    first
    | exact iota_ff _ (by simp [Term.ClosedN, boolT, Term.inst, instVar])
    | exact iota_tt _ (by simp [Term.ClosedN, boolT, Term.inst]))))

theorem bAnd_eval (x y : Bool) : RS (mkApp bAnd [boolT x, boolT y]) (boolT (x && y)) := by
  cases x <;> cases y <;>
  exact .head (.app₁ (.beta _ _ _)) (.head (.beta _ _ _) (.single (by
    first
    | exact iota_ff _ (by simp [Term.ClosedN, boolT, Term.inst])
    | exact iota_tt _ (by simp [Term.ClosedN, boolT, Term.inst, instVar]))))

theorem cl_numT : ∀ k, (numT k).Closed := fun k ↦ cl (ty_numT .empty k)


theorem isZero_eval : ∀ k, RS (app isZero (numT k)) (boolT (k == 0))
  | 0 => .single (iota_zero _ (cl (ty_tt .empty)))
  | k + 1 => .head (iota_succ _ (by simp [Term.ClosedN]) (cl (ty_tt .empty))
      (by simp [Term.ClosedN])) (.head (.app₁ (.beta _ _ _)) (.single (.beta _ _ _)))

/-- `eqNatSucc n ih m` reduces to the case analysis of `m`. -/
theorem eqNatSucc_app {n ih m : Term} (hih : ih.Closed) :
    RS (mkApp eqNatSucc [n, ih, m])
      (recN [lam tNat tBool, ffT, lam tNat (lam tBool (app ih (bvar 1))), m]) := by
  rw [eqNatSucc]
  refine rs_eq (.head (.app₁ (.app₁ (.beta _ _ _))) (.head (.app₁ (.beta _ _ _))
    (.single (.beta _ _ _)))) ?_
  simp [Term.inst, instVar, Term.ClosedN.liftN_any hih,
    Term.ClosedN.inst_any hih]

theorem eqNat_eval : ∀ a b, RS (mkApp eqNat [numT a, numT b]) (boolT (a == b))
  | 0, b => by
    refine rs_eq (.trans (rs_app₁ (.single (iota_zero _ (cl ty_isZero)))) (isZero_eval b)) ?_
    cases b <;> rfl
  | a + 1, b => by
    have hZ := cl ty_isZero
    have hS := cl ty_eqNatSucc
    have hA := cl_numT a
    have hR : (recN [lam tNat (pi tNat tBool), isZero, eqNatSucc, numT a]).Closed :=
      cl (.piE ty_eqNat (ty_numT .empty a))
    refine .trans (rs_app₁ (.single (iota_succ _ (by simp [Term.ClosedN]) hZ hS))) ?_
    refine .trans (eqNatSucc_app hR) ?_
    cases b with
    | zero => exact .single (iota_zero _ (cl (ty_ff .empty)))
    | succ b =>
      refine .head (iota_succ _ (by simp [Term.ClosedN]) (cl (ty_ff .empty))
        (by simp [Term.ClosedN, Term.ClosedN.any hZ, Term.ClosedN.any hS, Term.ClosedN.any hA])) ?_
      refine .head (.app₁ (.beta _ _ _)) (.head (.beta _ _ _) ?_)
      simp only [Term.inst, Term.mkApp, instVar, Nat.lt_irrefl, 
        Term.ClosedN.inst_any hZ, Term.ClosedN.inst_any hS, Term.ClosedN.inst_any hA,
        Term.ClosedN.liftN_any (cl_numT b), Term.ClosedN.inst_any (cl_numT b), Nat.zero_add,
        ↓reduceIte]
      exact eqNat_eval a b

/-- Codes as Lean trees. -/
inductive CTree where
  | leaf (n : Nat)
  | node (n : Nat) (l r : CTree)
  deriving DecidableEq

/-- The kernel term of a code. -/
def CTree.term : CTree → Term
  | leaf n => leafT (numT n)
  | node n l r => nodeT (numT n) l.term r.term

theorem ty_ctree : ∀ c : CTree, JT [] c.term tCode
  | .leaf n => ty_leafT .empty (ty_numT .empty n)
  | .node n l r => ty_nodeT .empty (ty_numT .empty n) (ty_ctree l) (ty_ctree r)

theorem cl_ctree (c : CTree) : c.term.Closed := cl (ty_ctree c)

theorem eqLeaf_app {n y : Term} (hn : n.Closed) :
    RS (mkApp eqLeaf [n, y]) (recC [lam tCode tBool, lam tNat (mkApp eqNat [n, bvar 0]),
      lam tNat (lam tCode (lam tCode (lam tBool (lam tBool ffT)))), y]) := by
  have hE := cl ty_eqNat
  rw [eqLeaf]
  refine rs_eq (.head (.app₁ (.beta _ _ _)) (.single (.beta _ _ _))) ?_
  simp [Term.inst, instVar, Term.ClosedN.liftN_any hn, Term.ClosedN.inst_any hn,
    Term.ClosedN.inst_any hE]

theorem eqNode_app {n l r il ir y : Term} (hn : n.Closed) (hil : il.Closed) (hir : ir.Closed) :
    RS (mkApp eqNode [n, l, r, il, ir, y]) (recC [lam tCode tBool, lam tNat ffT,
      lam tNat (lam tCode (lam tCode (lam tBool (lam tBool
        (mkApp bAnd [mkApp eqNat [n, bvar 4], mkApp bAnd [app il (bvar 3), app ir (bvar 2)]]))))),
      y]) := by
  have hE := cl ty_eqNat
  have hB := cl ty_bAnd
  rw [eqNode]
  refine rs_eq (.head (.app₁ (.app₁ (.app₁ (.app₁ (.app₁ (.beta _ _ _))))))
    (.head (.app₁ (.app₁ (.app₁ (.app₁ (.beta _ _ _)))))
    (.head (.app₁ (.app₁ (.app₁ (.beta _ _ _))))
    (.head (.app₁ (.app₁ (.beta _ _ _))) (.head (.app₁ (.beta _ _ _)) (.single (.beta _ _ _)))))))
    ?_
  simp [Term.inst, instVar, Term.ClosedN.liftN_any hn, Term.ClosedN.inst_any hn,
    Term.ClosedN.liftN_any hil, Term.ClosedN.inst_any hil, Term.ClosedN.liftN_any hir,
    Term.ClosedN.inst_any hir, Term.ClosedN.inst_any hE, 
    Term.ClosedN.inst_any hB]

theorem eqCode_eval : ∀ s t : CTree, RS (mkApp eqCode [s.term, t.term]) (boolT (decide (s = t)))
  | .leaf n, t => by
    have hE := cl ty_eqNat
    have hn := cl_numT n
    refine .trans (rs_app₁ (.single (iota_leaf _ (cl ty_eqLeaf)))) ?_
    refine .trans (eqLeaf_app hn) ?_
    cases t with
    | leaf m =>
      refine .head (iota_leaf _ (by simp [Term.ClosedN, Term.ClosedN.any hE, Term.ClosedN.any hn]))
        (.head (.beta _ _ _) ?_)
      simp only [Term.inst, Term.mkApp, instVar, Term.ClosedN.inst_any hE,
        Term.ClosedN.inst_any hn, Nat.lt_irrefl, ↓reduceIte, Term.liftN_zero]
      refine rs_eq (eqNat_eval n m) ?_
      by_cases h : n = m
      · simp [boolT, h]
      · simp [boolT, h, beq_eq_false_iff_ne.mpr h]
    | node m l r =>
      refine .head (iota_node _ (by simp [Term.ClosedN]) (by simp [Term.ClosedN,
        Term.ClosedN.any hE, Term.ClosedN.any hn]) (by simp [Term.ClosedN]) (cl_numT m)
        (cl_ctree l)) ?_
      refine rs_eq (.head (.app₁ (.app₁ (.app₁ (.app₁ (.beta _ _ _)))))
        (.head (.app₁ (.app₁ (.app₁ (.beta _ _ _))))
        (.head (.app₁ (.app₁ (.beta _ _ _))) (.head (.app₁ (.beta _ _ _))
        (.single (.beta _ _ _)))))) ?_
      simp [Term.inst, boolT]
  | .node n l r, t => by
    have hE := cl ty_eqNat
    have hB := cl ty_bAnd
    have hn := cl_numT n
    have hl : (recC [lam tCode (pi tCode tBool), eqLeaf, eqNode, l.term]).Closed :=
      cl (.piE ty_eqCode (ty_ctree l))
    have hr : (recC [lam tCode (pi tCode tBool), eqLeaf, eqNode, r.term]).Closed :=
      cl (.piE ty_eqCode (ty_ctree r))
    refine .trans (rs_app₁ (.single (iota_node _ (by simp [Term.ClosedN]) (cl ty_eqLeaf)
      (cl ty_eqNode) hn (cl_ctree l)))) ?_
    refine .trans (eqNode_app hn hl hr) ?_
    cases t with
    | leaf m =>
      refine .head (iota_leaf _ (by simp [Term.ClosedN])) (.head (.beta _ _ _) ?_)
      simp [Term.inst]
      exact .refl
    | node m l' r' =>
      have hLf := cl ty_eqLeaf
      have hNd := cl ty_eqNode
      have hcl := cl_ctree l
      have hcr := cl_ctree r
      have hm := cl_numT m
      have hcl' := cl_ctree l'
      have hcr' := cl_ctree r'
      refine .head (iota_node _ (by simp [Term.ClosedN]) (by simp [Term.ClosedN])
        (by simp [Term.ClosedN, Term.ClosedN.any hE, Term.ClosedN.any hB, Term.ClosedN.any hn,
          Term.ClosedN.any hLf, Term.ClosedN.any hNd, Term.ClosedN.any hcl,
          Term.ClosedN.any hcr]) hm hcl') ?_
      refine .head (.app₁ (.app₁ (.app₁ (.app₁ (.beta _ _ _)))))
        (.head (.app₁ (.app₁ (.app₁ (.beta _ _ _))))
        (.head (.app₁ (.app₁ (.beta _ _ _))) (.head (.app₁ (.beta _ _ _))
        (.head (.beta _ _ _) ?_))))
      simp only [Term.inst, Term.mkApp, instVar, Term.ClosedN.inst_any hE, Term.ClosedN.inst_any hB,
        Term.ClosedN.inst_any hn, Term.ClosedN.inst_any hLf, Term.ClosedN.inst_any hNd,
        Term.ClosedN.inst_any hcl, Term.ClosedN.inst_any hcr, Term.ClosedN.inst_any hm,
        Term.ClosedN.inst_any hcl', Term.ClosedN.inst_any hcr', Term.ClosedN.liftN_any hm,
        Term.ClosedN.liftN_any hcl', Term.ClosedN.liftN_any hcr', Nat.lt_irrefl,
        ↓reduceIte, Nat.reduceLT, Nat.reduceAdd]
      refine rs_eq (.trans (RuleSet.RedStar.app (RuleSet.RedStar.app .refl (eqNat_eval n m))
        (.trans (RuleSet.RedStar.app (RuleSet.RedStar.app .refl (eqCode_eval l l'))
          (eqCode_eval r r')) (bAnd_eval _ _))) (bAnd_eval _ _)) ?_
      by_cases h : n = m
      · simp [boolT, h]
      · simp [boolT, h, beq_eq_false_iff_ne.mpr h]

/-- Justification terms as Lean trees, with resource names in `Nat`. -/
inductive JTree where
  | decl (r : Nat)
  | obs (r : Nat)
  | ver (r : Nat)
  | app (s t : JTree)
  | sum (s t : JTree)
  | inst (j : JTree) (c : CTree)
  deriving DecidableEq

/-- The kernel term of a justification term. -/
def JTree.term : JTree → Term
  | decl r => Term.app (const "jdecl" []) (numT r)
  | obs r => Term.app (const "jobs" []) (numT r)
  | ver r => Term.app (const "jver" []) (numT r)
  | app s t => mkApp (const "japp" []) [s.term, t.term]
  | sum s t => mkApp (const "jsum" []) [s.term, t.term]
  | inst j c => mkApp (const "jinst" []) [j.term, c.term]

/-- The encoding of a justification term as a code, which `enc` computes. -/
def JTree.enc : JTree → CTree
  | decl r => .node 0 (.leaf r) (.leaf 0)
  | obs r => .node 1 (.leaf r) (.leaf 0)
  | ver r => .node 2 (.leaf r) (.leaf 0)
  | app s t => .node 3 s.enc t.enc
  | sum s t => .node 4 s.enc t.enc
  | inst j c => .node 5 j.enc c

theorem JTree.enc_injective : Function.Injective JTree.enc := by
  intro a b h
  induction a generalizing b with
  | decl r => cases b <;> simp_all [JTree.enc]
  | obs r => cases b <;> simp_all [JTree.enc]
  | ver r => cases b <;> simp_all [JTree.enc]
  | app s t ihs iht =>
    cases b
    case app s' t' =>
      simp only [JTree.enc, CTree.node.injEq, true_and] at h
      rw [ihs h.1, iht h.2]
    all_goals simp [JTree.enc] at h
  | sum s t ihs iht =>
    cases b
    case sum s' t' =>
      simp only [JTree.enc, CTree.node.injEq, true_and] at h
      rw [ihs h.1, iht h.2]
    all_goals simp [JTree.enc] at h
  | inst j c ih =>
    cases b
    case inst j' c' =>
      simp only [JTree.enc, CTree.node.injEq, true_and] at h
      rw [ih h.1, h.2]
    all_goals simp [JTree.enc] at h

theorem ty_jtree : ∀ j : JTree, JT [] j.term tJ
  | .decl r => .piE (tyC (A := pi tNat tJ) .empty rfl rfl) (ty_numT .empty r)
  | .obs r => .piE (tyC (A := pi tNat tJ) .empty rfl rfl) (ty_numT .empty r)
  | .ver r => .piE (tyC (A := pi tNat tJ) .empty rfl rfl) (ty_numT .empty r)
  | .app s t => .piE (.piE (tyC (A := pi tJ (pi tJ tJ)) .empty rfl rfl) (ty_jtree s)) (ty_jtree t)
  | .sum s t => .piE (.piE (tyC (A := pi tJ (pi tJ tJ)) .empty rfl rfl) (ty_jtree s)) (ty_jtree t)
  | .inst j c =>
    .piE (.piE (tyC (A := pi tJ (pi tCode tJ)) .empty rfl rfl) (ty_jtree j)) (ty_ctree c)

theorem cl_jtree (j : JTree) : j.term.Closed := cl (ty_jtree j)

theorem rs_nodeT {n l l' r r' : Term} (hl : RS l l') (hr : RS r r') :
    RS (nodeT n l r) (nodeT n l' r') :=
  RuleSet.RedStar.app (RuleSet.RedStar.app .refl hl) hr

theorem encLeaf_app (k : Nat) {r : Term} :
    RS (app (encLeaf k) r) (nodeT (numT k) (leafT r) (leafT zeroT)) := by
  rw [encLeaf]
  refine rs_eq (.single (.beta _ _ _)) ?_
  simp [Term.inst, Term.ClosedN.inst_any (cl_numT k)]

theorem encBin_app (k : Nat) {a b x y : Term} (hx : x.Closed) :
    RS (mkApp (encBin k) [a, b, x, y]) (nodeT (numT k) x y) := by
  rw [encBin]
  refine rs_eq (.head (.app₁ (.app₁ (.app₁ (.beta _ _ _)))) (.head (.app₁ (.app₁ (.beta _ _ _)))
    (.head (.app₁ (.beta _ _ _)) (.single (.beta _ _ _))))) ?_
  simp [Term.inst, instVar, Term.ClosedN.inst_any (cl_numT k), Term.ClosedN.liftN_any hx,
    Term.ClosedN.inst_any hx]

theorem encInst_app {a c x : Term} (hc : c.Closed) :
    RS (mkApp encInst [a, c, x]) (nodeT (numT 5) x c) := by
  rw [encInst]
  refine rs_eq (.head (.app₁ (.app₁ (.beta _ _ _))) (.head (.app₁ (.beta _ _ _))
    (.single (.beta _ _ _)))) ?_
  simp [Term.inst, instVar, Term.ClosedN.inst_any (cl_numT 5), Term.ClosedN.liftN_any hc,
    Term.ClosedN.inst_any hc]

theorem enc_eval : ∀ j : JTree, RS (app enc j.term) j.enc.term
  | .decl r => .trans (.single (iota_jdecl _ (cl (ty_encLeaf 0)))) (encLeaf_app 0)
  | .obs r => .trans (.single (iota_jobs _ (cl (ty_encLeaf 1)))) (encLeaf_app 1)
  | .ver r => .trans (.single (iota_jver _ (cl (ty_encLeaf 2)))) (encLeaf_app 2)
  | .app s t => by
    refine .trans (.single (iota_japp _ (by simp [Term.ClosedN]) (cl (ty_encLeaf 0))
      (cl (ty_encLeaf 1)) (cl (ty_encLeaf 2)) (cl (ty_encBin 3)) (cl (ty_encBin 4)) (cl ty_encInst)
      (cl_jtree s))) ?_
    exact .trans (encBin_app 3 (cl (.piE ty_enc (ty_jtree s))))
      (rs_nodeT (enc_eval s) (enc_eval t))
  | .sum s t => by
    refine .trans (.single (iota_jsum _ (by simp [Term.ClosedN]) (cl (ty_encLeaf 0))
      (cl (ty_encLeaf 1)) (cl (ty_encLeaf 2)) (cl (ty_encBin 3)) (cl (ty_encBin 4)) (cl ty_encInst)
      (cl_jtree s))) ?_
    exact .trans (encBin_app 4 (cl (.piE ty_enc (ty_jtree s))))
      (rs_nodeT (enc_eval s) (enc_eval t))
  | .inst j c => by
    refine .trans (.single (iota_jinst _ (by simp [Term.ClosedN]) (cl (ty_encLeaf 0))
      (cl (ty_encLeaf 1)) (cl (ty_encLeaf 2)) (cl (ty_encBin 3)) (cl (ty_encBin 4)) (cl ty_encInst)
      (cl_jtree j))) ?_
    exact .trans (encInst_app (cl_ctree c)) (rs_nodeT (enc_eval j) .refl)

/-- The decision of a pair code `q` against the codes `ps`. -/
def decWith (q : Term) (ps : List Term) : Term :=
  ps.foldr (fun p acc ↦ mkApp bOr [mkApp eqCode [q, p], acc]) ffT

theorem decWith_inst {ps : List Term} (hps : ∀ p ∈ ps, p.Closed) (q e : Term) (k : Nat) :
    (decWith q ps).inst e k = decWith (q.inst e k) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [decWith, List.foldr_cons] at ih ⊢
    rw [← ih fun p' hp' ↦ hps p' (List.mem_cons_of_mem _ hp')]
    simp [Term.inst, Term.ClosedN.inst_any (cl ty_bOr), Term.ClosedN.inst_any (cl ty_eqCode),
      Term.ClosedN.inst_any (hps p List.mem_cons_self)]

theorem rs_decWith {q q' : Term} (h : RS q q') (ps : List Term) :
    RS (decWith q ps) (decWith q' ps) := by
  induction ps with
  | nil => exact .refl
  | cons p ps ih =>
    exact RuleSet.RedStar.app (RuleSet.RedStar.app .refl
      (RuleSet.RedStar.app (RuleSet.RedStar.app .refl h) .refl)) ih

theorem decWith_eval (t : CTree) : ∀ cs : List CTree,
    RS (decWith t.term (cs.map CTree.term)) (boolT (decide (t ∈ cs)))
  | [] => .refl
  | c :: cs => by
    refine rs_eq (.trans (RuleSet.RedStar.app (RuleSet.RedStar.app .refl (eqCode_eval t c))
      (decWith_eval t cs)) (bOr_eval _ _)) ?_
    simp [List.mem_cons]

/-- `J` at the codes of the positive pairs `cs`, applied to `j` and `c`, is `True` if the code
of `(j, c)` is among them and `False` otherwise. -/
theorem jJ_eval (cs : List CTree) (j : JTree) (c : CTree) :
    RS (mkApp (jJ (cs.map CTree.term)) [j.term, c.term])
      (if CTree.node 0 j.enc c ∈ cs then trueP else falseP) := by
  have hps : ∀ p ∈ cs.map CTree.term, p.Closed := by
    intro p hp
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hp
    exact cl_ctree c'
  have hj := cl_jtree j
  have hc := cl_ctree c
  rw [jJ]
  refine .head (.app₁ (.beta _ _ _)) (.head (.beta _ _ _) ?_)
  have e : ((decBody (cs.map CTree.term)).inst j.term 1).inst c.term 0 =
      decWith (nodeT zeroT (app enc j.term) c.term) (cs.map CTree.term) := by
    rw [decBody, ← decWith, decWith_inst hps, decWith_inst hps]
    simp [pairBody, Term.inst, instVar, Term.ClosedN.inst_any (cl ty_enc),
      Term.ClosedN.liftN_any hj, Term.ClosedN.inst_any hj]
  simp only [Term.inst, Term.ClosedN.inst_any (cl ty_isTrue), e]
  refine .trans (rs_app₂ (rs_decWith (rs_nodeT (rs_app₂ .refl) .refl) _)) ?_
  refine .trans (rs_app₂ (rs_decWith (rs_nodeT (enc_eval j) .refl) _)) ?_
  refine rs_eq (.trans (rs_app₂ (decWith_eval (CTree.node 0 j.enc c) cs))
    (isTrue_eval _)) ?_
  simp

/-! #### Freshness -/

theorem bound_of_find? {E : Env} {x : Name} {d : Decl} (h : E.find? x = some d) :
    x ∈ E.boundNames :=
  List.mem_flatMap.mpr ⟨d, List.mem_of_find?_eq_some h, by
    simpa using List.find?_some h⟩

theorem bound_of_type? {E : Env} {x : Name} {y : Nat × Term} (h : E.type? x = some y) :
    x ∈ E.boundNames := by
  unfold Env.type? at h
  obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
  exact bound_of_find? hd

/-- Names that `jEnv` does not bind are fresh for it: its types mention only declared constants,
it has no definitions, and the right-hand side of each `ι`-rule mentions only its recursor. -/
theorem jEnv_freshFor {X : Name → Prop} (hX : ∀ c, X c → c ∉ jEnv.boundNames) :
    jEnv.FreshFor X where
  unbound c hc := List.find?_eq_none.mpr fun d hd hcd ↦
    hX c hc (List.mem_flatMap.mpr ⟨d, hd, by simpa using hcd⟩)
  type {c n A} h x hm hx := by
    obtain ⟨D, ℓ, hinf, -⟩ := jEnv_kchecked.ktyped jEnv_wf c n A h
    obtain ⟨y, hy⟩ := hinf.mentions hm
    exact hX x hx (bound_of_type? hy)
  body {c b} h := by
    unfold Env.body? at h
    obtain ⟨d, hd, hb⟩ := Option.bind_eq_some_iff.mp h
    have hmem := List.mem_of_find?_eq_some hd
    simp only [jEnv, dataEnv, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [Decl.bodyOf?] at hb
  template {d} hin k hk k₀ x hm hx := by
    have hmem := List.mem_of_find?_eq_some hin.1
    simp only [jEnv, dataEnv, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, Decl.ind.injEq] at hmem
    have hrec : d.recName ∈ jEnv.boundNames := bound_of_find? hin.2.1
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
    simp only [unitDecl, boolDecl, natDecl, codeDecl, jtermDecl, List.mem_cons,
      List.not_mem_nil, or_false] at hk <;>
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [IndDecl.template, IndDecl.ihTermsFrom, varsFrom, Term.Mentions, Level.params,
      IndDecl.recLevels, unitDecl, boolDecl, natDecl, codeDecl, jtermDecl, List.range_succ,
      Term.mkApp] at hm <;>
    exact hX x hx (by rw [← hm]; exact hrec)

/-! ### The extension `K_JB` and its interpretation -/

/-- The type of `JB`, `JTerm → Code → Prop`. -/
def jbType : Term := pi tJ (pi tCode (sort .zero))

/-- A decision axiom of `def:jl-jb` at constructor forms: `JB(j, c)` when `pos`, and
`¬JB(j, c)` otherwise. -/
structure DecAx where
  /-- The name of the axiom. -/
  name : Name
  /-- Whether the axiom is positive. -/
  pos : Bool
  /-- The justification term. -/
  j : JTree
  /-- The code. -/
  c : CTree

/-- `JB(j, c)`. -/
def jbApp (j : JTree) (c : CTree) : Term := mkApp (const "JB" []) [j.term, c.term]

/-- The type of a decision axiom. -/
def DecAx.type (a : DecAx) : Term := if a.pos then jbApp a.j a.c else pi (jbApp a.j a.c) falseP

/-- The declaration of a decision axiom. -/
def DecAx.decl (a : DecAx) : Decl := .ax a.name 0 a.type

/-- The extension by `JB` and the decision axioms. -/
def jbExt (axs : List DecAx) : Env := .ax "JB" 0 jbType :: axs.map DecAx.decl

/-- The codes `node 0 (enc j) c` of the pairs of the positive axioms. -/
def posCodes (axs : List DecAx) : List CTree :=
  (axs.filter (·.pos)).map fun a ↦ .node 0 a.j.enc a.c

/-- The interpretation of `JB`, `J` at the positive pairs. -/
def jbJ (axs : List DecAx) : Term := jJ ((posCodes axs).map CTree.term)

/-- The proof `λ P p. p` of `True`. -/
def trueProof : Term := lam (sort .zero) (lam (bvar 0) (bvar 0))

/-- The proof of a decision axiom at `J`: `λ P p. p` for a positive one, `λ h. h` for a negative
one. -/
def DecAx.proof (axs : List DecAx) (a : DecAx) : Term :=
  if a.pos then trueProof else lam (mkApp (jbJ axs) [a.j.term, a.c.term]) (bvar 0)

/-- The interpretation of the new constants: `JB` by `J`, each axiom by its proof. -/
def jbVal (axs : List DecAx) (c : Name) : Term :=
  if c = "JB" then jbJ axs else ((axs.find? (fun a ↦ a.name = c)).map (DecAx.proof axs)).getD
    (const c [])

/-- The decision axioms are well named and consistent: their names and `JB` are distinct and
fresh for `jEnv`, and no pair is decided both ways. -/
structure DecAx.Good (axs : List DecAx) : Prop where
  nodup : ("JB" :: axs.map DecAx.name).Nodup
  fresh : ∀ x ∈ "JB" :: axs.map DecAx.name, x ∉ jEnv.boundNames
  cons : ∀ a ∈ axs, ∀ b ∈ axs, a.pos = true → b.pos = false → a.j ≠ b.j ∨ a.c ≠ b.c

theorem jbExt_boundNames (axs : List DecAx) :
    (jbExt axs).boundNames = "JB" :: axs.map DecAx.name := by
  induction axs with
  | nil => rfl
  | cons a axs ih =>
    simp only [Env.boundNames, jbExt, List.map_cons, List.flatMap_cons] at ih ⊢
    simp only [Decl.names, DecAx.decl, List.singleton_append, List.cons.injEq, true_and] at ih ⊢
    exact ih

/-- The constants of the kernel terms of trees and of the type of `JB`. -/
def jConsts : List Name :=
  ["zero", "succ", "leaf", "node", "jdecl", "jobs", "jver", "japp", "jsum", "jinst", "JTerm",
    "Code"]

theorem jConsts_bound : ∀ x ∈ jConsts, x ∈ jEnv.boundNames := by decide

theorem mentions_numT {x : Name} : ∀ k, Mentions x (numT k) → x ∈ jConsts
  | 0, h => by simp [numT, Term.Mentions] at h; simp [jConsts, h]
  | k + 1, h => by
    simp only [numT, Term.Mentions] at h
    rcases h with h | h
    · simp [jConsts, h]
    · exact mentions_numT k h

theorem mentions_ctree {x : Name} : ∀ c : CTree, Mentions x c.term → x ∈ jConsts
  | .leaf n, h => by
    simp only [CTree.term, Term.Mentions] at h
    rcases h with h | h
    · simp [jConsts, h]
    · exact mentions_numT n h
  | .node n l r, h => by
    simp only [CTree.term, Term.mkApp, Term.Mentions] at h
    rcases h with ((h | h) | h) | h
    · simp [jConsts, h]
    · exact mentions_numT n h
    · exact mentions_ctree l h
    · exact mentions_ctree r h

theorem mentions_jtree {x : Name} : ∀ j : JTree, Mentions x j.term → x ∈ jConsts
  | .decl r, h | .obs r, h | .ver r, h => by
    simp only [JTree.term, Term.Mentions] at h
    rcases h with h | h
    · simp [jConsts, h]
    · exact mentions_numT r h
  | .app s t, h | .sum s t, h => by
    simp only [JTree.term, Term.mkApp, Term.Mentions] at h
    rcases h with (h | h) | h
    · simp [jConsts, h]
    · exact mentions_jtree s h
    · exact mentions_jtree t h
  | .inst j c, h => by
    simp only [JTree.term, Term.mkApp, Term.Mentions] at h
    rcases h with (h | h) | h
    · simp [jConsts, h]
    · exact mentions_jtree j h
    · exact mentions_ctree c h

variable {axs : List DecAx}

theorem find_jEnv_none (hG : DecAx.Good axs) {x : Name} (hx : x ∈ "JB" :: axs.map DecAx.name) :
    jEnv.find? x = none :=
  (jEnv_freshFor (X := (· ∈ "JB" :: axs.map DecAx.name)) hG.fresh).unbound x hx

/-- With distinct names, the first axiom named `a.name` is `a`. -/
theorem find?_name {a : DecAx} (hn : (axs.map DecAx.name).Nodup) (ha : a ∈ axs) :
    axs.find? (fun b ↦ decide (b.name = a.name)) = some a := by
  induction axs with
  | nil => cases ha
  | cons b axs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp
    · have hne : b.name ≠ a.name := fun h ↦ hn.1 (h ▸ List.mem_map_of_mem ha')
      simp [hne, ih hn.2 ha']

theorem type_JB (hG : DecAx.Good axs) : (jEnv ++ jbExt axs).type? "JB" = some (0, jbType) := by
  unfold Env.type? Env.find?
  rw [List.find?_append]
  have h := find_jEnv_none hG List.mem_cons_self
  unfold Env.find? at h
  rw [h]
  simp [jbExt, Decl.names, Decl.typeOf?]

theorem type_ax (hG : DecAx.Good axs) {a : DecAx} (ha : a ∈ axs) :
    (jEnv ++ jbExt axs).type? a.name = some (0, a.type) := by
  have hn := List.nodup_cons.mp hG.nodup
  have hne : a.name ≠ "JB" := fun h ↦ hn.1 (h ▸ List.mem_map_of_mem ha)
  unfold Env.type? Env.find?
  rw [List.find?_append]
  have h := find_jEnv_none hG (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))
  unfold Env.find? at h
  rw [h]
  have hf := find?_name hn.2 ha
  have hf' : axs.find? ((fun d ↦ decide (a.name ∈ d.names)) ∘ DecAx.decl) = some a := by
    rw [← hf]
    congr 1
    funext b
    simp [DecAx.decl, Decl.names, eq_comm]
  have hhead : decide (a.name ∈ (Decl.ax "JB" 0 jbType).names) = false := by
    simp [Decl.names, hne]
  have hext : List.find? (fun d ↦ decide (a.name ∈ d.names)) (jbExt axs) = some a.decl := by
    rw [jbExt, List.find?_cons, hhead, List.find?_map, hf']
    rfl
  rw [Option.none_or, hext]
  simp [DecAx.decl, Decl.typeOf?]

theorem jbVal_JB : jbVal axs "JB" = jbJ axs := by simp [jbVal]

theorem jbVal_ax (hG : DecAx.Good axs) {a : DecAx} (ha : a ∈ axs) :
    jbVal axs a.name = a.proof axs := by
  have hn := List.nodup_cons.mp hG.nodup
  have hne : a.name ≠ "JB" := fun h ↦ hn.1 (h ▸ List.mem_map_of_mem ha)
  simp [jbVal, hne, find?_name hn.2 ha]

theorem ty_posCodes : ∀ p ∈ (posCodes axs).map CTree.term, JT [] p tCode := by
  intro p hp
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
  exact ty_ctree c

theorem ty_jbJ : JT [] (jbJ axs) jbType := ty_jJ _ ty_posCodes

theorem ty_trueProof : JT [] trueProof trueP := by
  have h₀ : jSig.WfCtx [sort .zero] := .ext (ty_prop .empty)
  have h₁ : jSig.WfCtx [bvar 0, sort .zero] := .ext (.var h₀ .zero)
  exact .piI (.piI (.var h₁ .zero))

theorem interp_fix (hG : DecAx.Good axs) :
    ∀ c ∈ jConsts, ∀ ls, interpMap (jbExt axs) (jbVal axs) c ls = const c ls := by
  intro c hc ls
  refine interpMap_of_not ?_ ls
  rw [jbExt_boundNames]
  exact fun h ↦ hG.fresh c h (jConsts_bound c hc)

theorem mapC_jtree (hG : DecAx.Good axs) (j : JTree) :
    j.term.mapC (interpMap (jbExt axs) (jbVal axs)) = j.term :=
  Term.mapC_eq_self (X := (· ∉ jConsts)) (fun c ls hc ↦ interp_fix hG c (not_not.mp hc) ls)
    (fun _ hm h ↦ h (mentions_jtree j hm))

theorem mapC_ctree (hG : DecAx.Good axs) (c : CTree) :
    c.term.mapC (interpMap (jbExt axs) (jbVal axs)) = c.term :=
  Term.mapC_eq_self (X := (· ∉ jConsts)) (fun c ls hc ↦ interp_fix hG c (not_not.mp hc) ls)
    (fun _ hm h ↦ h (mentions_ctree c hm))

theorem mapC_jbApp (hG : DecAx.Good axs) (j : JTree) (c : CTree) :
    (jbApp j c).mapC (interpMap (jbExt axs) (jbVal axs)) = mkApp (jbJ axs) [j.term, c.term] := by
  have hJB : "JB" ∈ (jbExt axs).boundNames := by rw [jbExt_boundNames]; exact List.mem_cons_self
  simp only [jbApp, Term.mapC_mkApp, Term.mapC, interpMap_of_mem hJB, jbVal_JB, List.map_cons,
    List.map_nil, mapC_jtree hG, mapC_ctree hG]

theorem mapC_jbType (hG : DecAx.Good axs) :
    jbType.mapC (interpMap (jbExt axs) (jbVal axs)) = jbType := by
  simp [jbType, Term.mapC, interp_fix hG "JTerm" (by decide), interp_fix hG "Code" (by decide)]

theorem posCodes_mem {a : DecAx} (ha : a ∈ axs) (hp : a.pos = true) :
    CTree.node 0 a.j.enc a.c ∈ posCodes axs :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨ha, by simpa using hp⟩)

theorem posCodes_not_mem (hG : DecAx.Good axs) {a : DecAx} (ha : a ∈ axs) (hp : a.pos = false) :
    CTree.node 0 a.j.enc a.c ∉ posCodes axs := by
  intro hm
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
  obtain ⟨hb, hbp⟩ := List.mem_filter.mp hb
  simp only [CTree.node.injEq, true_and] at he
  rcases hG.cons b hb a ha (by simpa using hbp) hp with h | h
  · exact h (JTree.enc_injective he.1)
  · exact h he.2

/-- The interpretation types each new constant at its translated type (the hypothesis `hval` of
`HasType.conservative`). -/
theorem jb_hval (hG : DecAx.Good axs) {c : Name} {A : Term}
    (h : (jEnv ++ jbExt axs).type? c = some (0, A)) (hc : c ∈ (jbExt axs).boundNames) :
    HasType jEnv jEnv.rules 0 [] (jbVal axs c) (A.mapC (interpMap (jbExt axs) (jbVal axs))) := by
  rw [jbExt_boundNames] at hc
  rcases List.mem_cons.mp hc with rfl | hc
  · rw [type_JB hG] at h
    cases h
    rw [mapC_jbType hG, jbVal_JB]
    exact ty_jbJ
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    rw [type_ax hG ha] at h
    cases h
    rw [jbVal_ax hG ha]
    have hX : JT [] (mkApp (jbJ axs) [a.j.term, a.c.term]) (sort .zero) :=
      .piE (.piE ty_jbJ (ty_jtree a.j)) (ty_ctree a.c)
    have hev := jJ_eval (posCodes axs) a.j a.c
    cases hp : a.pos
    · simp only [DecAx.type, DecAx.proof, hp, Bool.false_eq_true, ite_false, Term.mapC,
        mapC_jbApp hG]
      simp only [posCodes_not_mem hG ha hp, ↓reduceIte] at hev
      have hXc := cl hX
      have hid : JT [] (lam (mkApp (jbJ axs) [a.j.term, a.c.term]) (bvar 0))
          (pi (mkApp (jbJ axs) [a.j.term, a.c.term]) (mkApp (jbJ axs) [a.j.term, a.c.term])) := by
        have := Derivable.piI (Derivable.var (.ext hX) Ctx.Lookup.zero)
        rwa [hXc.lift_eq] at this
      exact .conv hid (RuleSet.DefEq.pi (RuleSet.DefEq.refl _) (RuleSet.DefEq.of_redStar hev))
        (HasType.piProp hX (tyW (.ext hX) ty_falseP))
    · simp only [DecAx.type, DecAx.proof, hp, ite_true, mapC_jbApp hG]
      simp only [posCodes_mem ha hp, ↓reduceIte] at hev
      exact .conv ty_trueProof (RuleSet.DefEq.of_redStar hev).symm hX

theorem jb_typed (hG : DecAx.Good axs) {c : Name} (hc : c ∈ (jbExt axs).boundNames) :
    ∃ A, HasType jEnv jEnv.rules 0 [] (jbVal axs c) A := by
  have hc' := hc
  rw [jbExt_boundNames] at hc'
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact ⟨_, jb_hval hG (type_JB hG) hc⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc'
    exact ⟨_, jb_hval hG (type_ax hG ha) hc⟩

theorem jb_hcl (hG : DecAx.Good axs) : ∀ c ∈ (jbExt axs).boundNames, (jbVal axs c).Closed :=
  fun _ hc ↦ let ⟨_, h⟩ := jb_typed hG hc; cl h

theorem instL_of_wf0 {t : Term} (h : t.LevelWF 0) (ls : List Level) : t.instL ls = t := by
  rw [instL_eq_instL_params h ls]
  exact instL_params h

theorem jb_hlvl (hG : DecAx.Good axs) :
    ∀ c ∈ (jbExt axs).boundNames, ∀ ls, (jbVal axs c).instL ls = jbVal axs c :=
  fun _ hc ls ↦ let ⟨_, h⟩ := jb_typed hG hc; instL_of_wf0 (Derivable.levelWF h).2.1 ls

theorem jb_hax : ∀ d ∈ jbExt axs, ∃ c A, d = .ax c 0 A := by
  intro d hd
  simp only [jbExt, List.mem_cons, List.mem_map] at hd
  rcases hd with rfl | ⟨a, -, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem jEnv_noax : ∀ c n A, Decl.ax c n A ∉ jEnv := by
  intro c n A h
  simp [jEnv, dataEnv] at h

theorem jb_freshFor (hG : DecAx.Good axs) : jEnv.FreshFor (· ∈ (jbExt axs).boundNames) :=
  jEnv_freshFor fun c hc ↦ by
    rw [jbExt_boundNames] at hc
    exact hG.fresh c hc

theorem instL_numT (ls : List Level) : ∀ k, (numT k).instL ls = numT k
  | 0 => rfl
  | k + 1 => by simp [numT, Term.instL, instL_numT ls k]

theorem instL_ctree (ls : List Level) : ∀ c : CTree, c.term.instL ls = c.term
  | .leaf n => by simp [CTree.term, Term.instL, instL_numT]
  | .node n l r => by simp [CTree.term, Term.instL, instL_numT, instL_ctree ls l, instL_ctree ls r]

theorem instL_jtree (ls : List Level) : ∀ j : JTree, j.term.instL ls = j.term
  | .decl r | .obs r | .ver r => by simp [JTree.term, Term.instL, instL_numT]
  | .app s t | .sum s t => by simp [JTree.term, Term.instL, instL_jtree ls s, instL_jtree ls t]
  | .inst j c => by simp [JTree.term, Term.instL, instL_jtree ls j, instL_ctree]

end JComp

open JComp

/-- Proposition `thm:jl-conservative` over `jEnv`, without hypotheses on `J`: the extension by
`JB` and finitely many consistent decision axioms is conservative for the judgments whose type
mentions no new name; the new constants are interpreted by `J` and the proofs of the axioms. -/
theorem HasType.jb_conservative {axs : List DecAx} (hG : DecAx.Good axs) {U : Nat} {t φ : Term}
    (h : HasType (jEnv ++ jbExt axs) (jEnv ++ jbExt axs).rules U [] t φ)
    (hφ : ∀ c, Mentions c φ → c ∉ (jbExt axs).boundNames) :
    HasType jEnv jEnv.rules U [] (t.mapC (interpMap (jbExt axs) (jbVal axs))) φ :=
  HasType.conservative jEnv_wf jb_hax (jb_freshFor hG) (jbVal axs) (jb_hcl hG) (jb_hlvl hG)
    (fun h hc ↦ jb_hval hG h hc) h hφ

/-- Proposition `thm:jl-conservative`, the consistency of `K_JB`, relative to a chain of
Grothendieck universes and without hypotheses on `J`. -/
theorem HasType.jb_consistent
    (hV : ∃ V : Nat → ZFSet.{u}, (∀ n, IsGrothendieck (V n)) ∧ ∀ n, V n ∈ V (n + 1))
    {axs : List DecAx} (hG : DecAx.Good axs) (U : Nat) (t : Term) :
    ¬ HasType (jEnv ++ jbExt axs) (jEnv ++ jbExt axs).rules U [] t (pi (sort .zero) (bvar 0)) :=
  HasType.consistency_conservative hV jEnv_wf jEnv_kchecked jEnv_noax jb_hax (jb_freshFor hG)
    (jbVal axs) (jb_hcl hG) (jb_hlvl hG) (fun h hc ↦ jb_hval hG h hc) U t

/-- Theorem `thm:jl-nonfactive` over `jEnv`, without hypotheses on `J`: for a positive decision
axiom `JB(j, c)` and a closed proposition `P₀` that mentions no new name and has no closed proof
in `jEnv`, `JB(j, c) ⇒ P₀` has no closed proof in `K_JB`. -/
theorem HasType.jb_nonfactive {axs : List DecAx} (hG : DecAx.Good axs) {a : DecAx}
    (ha : a ∈ axs) (hp : a.pos = true) {U : Nat} {P₀ : Term} (hP₀ : P₀.Closed)
    (hnew : ∀ c, Mentions c P₀ → c ∉ (jbExt axs).boundNames)
    (hP : ∀ t, ¬ HasType jEnv jEnv.rules U [] t P₀) (f : Term) :
    ¬ HasType (jEnv ++ jbExt axs) (jEnv ++ jbExt axs).rules U [] f (pi (jbApp a.j a.c) P₀) := by
  have hwf : WfCtx (jEnv ++ jbExt axs) (jEnv ++ jbExt axs).rules U [] := .empty
  have hc := Derivable.const (U := U) (ls := []) hwf (type_ax hG ha) rfl (fun _ h ↦ by cases h)
  simp only [DecAx.type, hp, ite_true, jbApp, Term.instL, Term.mkApp, 
    List.map_nil, instL_jtree, instL_ctree] at hc
  exact HasType.nonfactive jEnv_wf jb_hax (jb_freshFor hG) (jbVal axs) (jb_hcl hG) (jb_hlvl hG)
    (fun h hc ↦ jb_hval hG h hc) hc hP₀ hnew hP f

end Eigenius
