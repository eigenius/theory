module

public import EigeniusTheory.Checking.WeakHead
public import EigeniusTheory.TypeTheory.Environment

/-!
# The rules of an environment and weak-head reduction

Chapter 6, Section 6.2 (`def:checking-wh`).

The rules of an environment have the shape that weak-head reduction relies on (`Env.rules_whShape`):
`δ` carries no arguments, and an `ι`-redex is the recursor applied to its arguments with a
constructor term in the last of them, the major premise, and every application of the recursor to
as many arguments whose last argument applies the same constructor to as many arguments is a
redex, since Rule `ι` matches the other arguments as variables (`def:mltt-recursor`). So the
strategy of `def:checking-wh` is a weak-head normalization strategy for the conversion test over
every environment (`Env.whStrategy`), and its normal forms are weak-head normal forms
(`Env.whStrategy_nf_whnf`).
-/

@[expose] public section

namespace Eigenius

open Term

/-- A list of length `n₁ + 1 + n₂ + n₃` splits as `ps ++ C :: ms ++ is` with the lengths. -/
theorem List.exists_split4 {α : Type} {n₁ n₂ n₃ : Nat} :
    ∀ {l : List α}, l.length = n₁ + 1 + n₂ + n₃ →
      ∃ ps C ms is, l = ps ++ C :: ms ++ is ∧ ps.length = n₁ ∧ ms.length = n₂ ∧
        is.length = n₃ := by
  intro l hl
  obtain ⟨C, rest, hrest⟩ : ∃ C rest, l.drop n₁ = C :: rest := by
    cases h : l.drop n₁ with
    | nil => have := congrArg List.length h; simp at this; omega
    | cons C rest => exact ⟨C, rest, rfl⟩
  have hlen : rest.length = n₂ + n₃ := by
    have := congrArg List.length hrest
    simp at this
    omega
  refine ⟨l.take n₁, C, rest.take n₂, rest.drop n₂, ?_, by simp; omega, by simp; omega,
    by simp; omega⟩
  conv_lhs => rw [← List.take_append_drop n₁ l, hrest, ← List.take_append_drop n₂ rest]
  simp

/-- A list of length `n₁ + n₂` splits as `ps ++ as` with the lengths. -/
theorem List.exists_split2 {α : Type} {n₁ n₂ : Nat} {l : List α} (hl : l.length = n₁ + n₂) :
    ∃ ps as, l = ps ++ as ∧ ps.length = n₁ ∧ as.length = n₂ :=
  ⟨l.take n₁, l.drop n₁, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩

namespace Env

theorem redexArgs_eq (ps : List Term) (C : Term) (ms is : List Term) (last : Term) :
    IndDecl.redexArgs ps C ms is last = (ps ++ C :: ms ++ is) ++ [last] := by
  simp [IndDecl.redexArgs]

/-- An `ι`-redex, read as an application of a partial application to its last argument. -/
theorem iotaR_app {d : IndDecl} {c : Name} {ls : List Level} {as : List Term} {a u : Term}
    (h : d.iotaR (app (mkApp (const c ls) as) a) u) :
    ∃ (k₀ : Nat) (hk : k₀ < d.ctors.length) (ps : List Term) (C : Term) (ms is : List Term)
      (ls' : List Level) (ps' as' : List Term),
      ls.length = d.recLevels ∧ ps.length = d.params.length ∧ ms.length = d.ctors.length ∧
      is.length = d.indices.length ∧ ps'.length = d.params.length ∧
      as'.length = (d.ctors[k₀]'hk).args.length ∧ c = d.recName ∧
      as = ps ++ C :: ms ++ is ∧ a = mkApp (const (d.ctors[k₀]'hk).name ls') (ps' ++ as') := by
  obtain ⟨ls₁, k₀, hk, ps, C, ms, is, ls', ps', as', hls, hps, hms, his, hps', has, he, -⟩ := h
  rw [redexArgs_eq, mkApp_concat] at he
  injection he with hf ha
  obtain ⟨rfl, rfl, rfl⟩ := mkApp_const_inj hf
  exact ⟨k₀, hk, ps, C, ms, is, ls', ps', as', hls, hps, hms, his, hps', has, rfl, rfl, ha⟩

/-- The rules of an environment have the shape that weak-head reduction relies on. -/
theorem rules_whShape (E : Env) : E.rules.WHShape where
  last := by
    intro c ls as a u h
    rcases h with ⟨c', ls', body, -, -, he, -⟩ | ⟨d, hin, -, hdist, hι⟩
    · cases he
    · obtain ⟨k₀, hk, -, -, -, -, ls', ps', as', -, -, -, -, -, -, -, -, rfl⟩ := iotaR_app hι
      exact ⟨_, ls', ps' ++ as', rfl, arity_ctor hin hdist (List.getElem_mem hk)⟩
  stable := by
    intro c ls as as₂ k ls' bs bs₂ u h hlen hlen'
    rcases h with ⟨c', ls'', body, -, -, he, -⟩ | ⟨d, hin, hcl, hdist, hι⟩
    · cases he
    · obtain ⟨k₀, hk, ps, C, ms, is, ls₁, ps', as', hls, hps, hms, his, hps', has, rfl, rfl,
        ha⟩ := iotaR_app hι
      obtain ⟨hk', rfl, rfl⟩ := mkApp_const_inj ha
      obtain ⟨ps₂, C₂, ms₂, is₂, rfl, hps₂, hms₂, his₂⟩ :=
        List.exists_split4 (n₁ := ps.length) (n₂ := ms.length) (n₃ := is.length)
          (by rw [hlen]; simp; omega)
      obtain ⟨ps₂', as₂', rfl, hps₂', has₂'⟩ :=
        List.exists_split2 (n₁ := ps'.length) (n₂ := as'.length) (by rw [hlen']; simp)
      refine ⟨_, Or.inr ⟨d, hin, hcl, hdist, ls, k₀, hk, ps₂, C₂, ms₂, is₂, ls', ps₂', as₂',
        hls, hps₂.trans hps, hms₂.trans hms, his₂.trans his, hps₂'.trans hps',
        has₂'.trans has, ?_, rfl⟩⟩
      rw [redexArgs_eq, mkApp_concat, hk']

/-- The weak-head normalization strategy of `def:checking-wh` over an environment. -/
def whStrategy (E : Env) : RuleSet.WHStrategy E.rules :=
  RuleSet.whStrategy (rules_whShape E)

/-- The normal forms of the strategy of `def:checking-wh` are weak-head normal forms. -/
theorem whStrategy_nf_whnf (E : Env) {t w : Term} (h : E.whStrategy.nf t w) : E.rules.Whnf w :=
  h.2

end Env

end Eigenius
