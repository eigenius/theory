module

public import EigeniusTheory.TypeTheory.Reduction

/-!
# Confluence

Chapter 2, Section 2.9.3 (`lem:mltt-confluence`, first clause).

Parallel reduction has the diamond property for every rule set that is *stable*: when the
arguments of a redex reduce in parallel, the result is again a redex, and its reduct is a parallel
reduct of the original reduct. This is where the left-linearity and the non-overlap of `δ` and
`ι` enter. The redexes of `β`, the projections, annotation erasure, and `Id-ι` are headed by an
abstraction, a pair, an annotation, or `J`, so they never overlap with a constant application,
and the remaining critical pairs close by induction. Confluence of one-step reduction follows by
the Church–Rosser argument, since parallel reduction lies between one-step and many-step
reduction.
-/

@[expose] public section

namespace Eigenius

open Term

namespace Term

/-- The shapes a rule redex can have: a constant or an application. -/
def IsConstOrApp : Term → Prop
  | const _ _ => True
  | app _ _ => True
  | _ => False

theorem mkApp_const_isConstOrApp (c : Name) (ls : List Level) (args : List Term) :
    IsConstOrApp (mkApp (const c ls) args) := by
  induction args using List.reverseRecOn with
  | nil => exact trivial
  | append_singleton as a _ => rw [mkApp_concat]; exact trivial

/-- A constant application is not a term of any other shape. -/
theorem mkApp_const_ne {c : Name} {ls : List Level} {args : List Term} {t : Term}
    (ht : ¬ IsConstOrApp t) : mkApp (const c ls) args ≠ t :=
  fun e ↦ ht (by subst e; exact mkApp_const_isConstOrApp c ls args)

end Term

namespace RuleSet

variable {S : RuleSet}

/-- A rule set is stable when parallel reduction of the arguments of a redex gives a redex whose
reduct is a parallel reduct of the original reduct. `δ` is stable because its redexes carry no
arguments. The `ι`-rule of `def:mltt-recursor` is stable because its right-hand side is built
from the arguments of its left-hand side, which it matches as variables. -/
def Stable (S : RuleSet) : Prop :=
  ∀ {c : Name} {ls : List Level} {args args' : List Term} {u : Term},
    S.R (mkApp (Term.const c ls) args) u → S.ParArgs args args' →
    ∃ u', S.R (mkApp (Term.const c ls) args') u' ∧ S.Par u u'

/-! ### Argument lists -/

theorem ParArgs.nil : S.ParArgs [] [] :=
  ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

theorem ParArgs.length_eq {as as' : List Term} (h : S.ParArgs as as') : as.length = as'.length :=
  h.1

theorem ParArgs.append_singleton {as as' : List Term} {a a' : Term} (h : S.ParArgs as as')
    (ha : S.Par a a') : S.ParArgs (as ++ [a]) (as' ++ [a']) := by
  obtain ⟨hlen, h⟩ := h
  refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
  by_cases hlt : i < as.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left (hlen ▸ hlt)]
    exact h i hlt
  · have hi' : i = as.length := by simp at hi; omega
    subst hi'
    simp [hlen, ha]

theorem ParArgs.of_append_singleton {as : List Term} {a : Term} {bs : List Term}
    (h : S.ParArgs (as ++ [a]) bs) :
    ∃ as' a', bs = as' ++ [a'] ∧ S.ParArgs as as' ∧ S.Par a a' := by
  obtain ⟨hlen, h⟩ := h
  induction bs using List.reverseRecOn with
  | nil => simp at hlen
  | append_singleton as' a' _ =>
    have hlen' : as.length = as'.length := by simpa using hlen
    refine ⟨as', a', rfl, ⟨hlen', fun i hi ↦ ?_⟩, ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi, List.getElem_append_left (hlen' ▸ hi)] at this
    · have := h as.length (by simp)
      simpa [hlen'] using this

/-- Parallel reduction of the arguments gives parallel reduction of the application. -/
theorem Par.mkApp_of_parArgs {f : Term} : ∀ {as as' : List Term}, S.ParArgs as as' →
    S.Par (mkApp f as) (mkApp f as') := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro as' h
    obtain ⟨hlen, -⟩ := h
    have : as' = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst this
    exact Par.refl _
  | append_singleton as a ih =>
    intro as' h
    obtain ⟨as', a', rfl, has, ha⟩ := ParArgs.of_append_singleton h
    rw [mkApp_concat, mkApp_concat]
    exact Par.app (ih has) ha

/-- Pointwise diamonds on the arguments give a diamond on the argument lists. -/
theorem ParArgs.diamond {args args₁ args₂ : List Term} (hlen₁ : args.length = args₁.length)
    (ih : ∀ i (hi : i < args.length) {u : Term}, S.Par args[i] u →
      ∃ w, S.Par (args₁[i]'(hlen₁ ▸ hi)) w ∧ S.Par u w)
    (h₂ : S.ParArgs args args₂) :
    ∃ args₃, S.ParArgs args₁ args₃ ∧ S.ParArgs args₂ args₃ := by
  obtain ⟨hlen₂, h₂⟩ := h₂
  let w : Fin args.length → Term := fun i ↦ Classical.choose (ih i i.2 (h₂ i i.2))
  have hw : ∀ i : Fin args.length,
      S.Par (args₁[i.1]'(hlen₁ ▸ i.2)) (w i) ∧ S.Par (args₂[i.1]'(hlen₂ ▸ i.2)) (w i) :=
    fun i ↦ Classical.choose_spec (ih i i.2 (h₂ i i.2))
  refine ⟨List.ofFn w, ⟨by simp [hlen₁], fun i hi ↦ ?_⟩, ⟨by simp [hlen₂], fun i hi ↦ ?_⟩⟩
  · rw [List.getElem_ofFn]
    exact (hw ⟨i, hlen₁ ▸ hi⟩).1
  · rw [List.getElem_ofFn]
    exact (hw ⟨i, hlen₂ ▸ hi⟩).2

/-! ### Inversion of parallel reduction by the shape of the source -/

theorem Par.bvar_inv {i : Nat} {t₂ : Term} (h : S.Par (Term.bvar i) t₂) : t₂ = Term.bvar i := by
  generalize ht : Term.bvar i = t at h
  cases h <;> try cases ht
  · rfl
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.sort_inv {ℓ : Level} {t₂ : Term} (h : S.Par (Term.sort ℓ) t₂) : t₂ = Term.sort ℓ := by
  generalize ht : Term.sort ℓ = t at h
  cases h <;> try cases ht
  · rfl
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.const_inv {c : Name} {ls : List Level} {t₂ : Term} (h : S.Par (Term.const c ls) t₂) :
    t₂ = Term.const c ls ∨ S.R (Term.const c ls) t₂ := by
  generalize ht : Term.const c ls = t at h
  cases h <;> try cases ht
  · exact Or.inl rfl
  · rename_i hlen hargs hR
    obtain ⟨rfl, rfl, rfl⟩ := mkApp_const_inj (args := []) ht
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    exact Or.inr hR

theorem Par.pi_inv {A B t₂ : Term} (h : S.Par (Term.pi A B) t₂) :
    ∃ A' B', t₂ = Term.pi A' B' ∧ S.Par A A' ∧ S.Par B B' := by
  generalize ht : Term.pi A B = t at h
  cases h <;> try cases ht
  · exact ⟨_, _, rfl, ‹_›, ‹_›⟩
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.lam_inv {A b t₂ : Term} (h : S.Par (Term.lam A b) t₂) :
    ∃ A' b', t₂ = Term.lam A' b' ∧ S.Par A A' ∧ S.Par b b' := by
  generalize ht : Term.lam A b = t at h
  cases h <;> try cases ht
  · exact ⟨_, _, rfl, ‹_›, ‹_›⟩
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.sigma_inv {A B t₂ : Term} (h : S.Par (Term.sigma A B) t₂) :
    ∃ A' B', t₂ = Term.sigma A' B' ∧ S.Par A A' ∧ S.Par B B' := by
  generalize ht : Term.sigma A B = t at h
  cases h <;> try cases ht
  · exact ⟨_, _, rfl, ‹_›, ‹_›⟩
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.pair_inv {a b t₂ : Term} (h : S.Par (Term.pair a b) t₂) :
    ∃ a' b', t₂ = Term.pair a' b' ∧ S.Par a a' ∧ S.Par b b' := by
  generalize ht : Term.pair a b = t at h
  cases h <;> try cases ht
  · exact ⟨_, _, rfl, ‹_›, ‹_›⟩
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.ident_inv {A a b t₂ : Term} (h : S.Par (Term.ident A a b) t₂) :
    ∃ A' a' b', t₂ = Term.ident A' a' b' ∧ S.Par A A' ∧ S.Par a a' ∧ S.Par b b' := by
  generalize ht : Term.ident A a b = t at h
  cases h <;> try cases ht
  · exact ⟨_, _, _, rfl, ‹_›, ‹_›, ‹_›⟩
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.refl_inv {a t₂ : Term} (h : S.Par (Term.refl a) t₂) :
    ∃ a', t₂ = Term.refl a' ∧ S.Par a a' := by
  generalize ht : Term.refl a = t at h
  cases h <;> try cases ht
  · exact ⟨_, rfl, ‹_›⟩
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.fst_inv {p t₂ : Term} (h : S.Par (Term.fst p) t₂) :
    (∃ p', t₂ = Term.fst p' ∧ S.Par p p') ∨ (∃ a b, p = Term.pair a b ∧ S.Par a t₂) := by
  generalize ht : Term.fst p = t at h
  cases h <;> try cases ht
  · exact Or.inl ⟨_, rfl, ‹_›⟩
  · exact Or.inr ⟨_, _, rfl, ‹_›⟩
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.snd_inv {p t₂ : Term} (h : S.Par (Term.snd p) t₂) :
    (∃ p', t₂ = Term.snd p' ∧ S.Par p p') ∨ (∃ a b, p = Term.pair a b ∧ S.Par b t₂) := by
  generalize ht : Term.snd p = t at h
  cases h <;> try cases ht
  · exact Or.inl ⟨_, rfl, ‹_›⟩
  · exact Or.inr ⟨_, _, rfl, ‹_›⟩
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.ann_inv {a A t₂ : Term} (h : S.Par (Term.ann a A) t₂) :
    (∃ a' A', t₂ = Term.ann a' A' ∧ S.Par a a' ∧ S.Par A A') ∨ S.Par a t₂ := by
  generalize ht : Term.ann a A = t at h
  cases h <;> try cases ht
  · exact Or.inl ⟨_, _, rfl, ‹_›, ‹_›⟩
  · exact Or.inr ‹_›
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.jelim_inv {a C d b p t₂ : Term} (h : S.Par (Term.jelim a C d b p) t₂) :
    (∃ a' C' d' b' p', t₂ = Term.jelim a' C' d' b' p' ∧ S.Par a a' ∧ S.Par C C' ∧
      S.Par d d' ∧ S.Par b b' ∧ S.Par p p') ∨
    (∃ a₀, p = Term.refl a₀ ∧ S.Par d t₂) := by
  generalize ht : Term.jelim a C d b p = t at h
  cases h <;> try cases ht
  · exact Or.inl ⟨_, _, _, _, _, rfl, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
  · exact Or.inr ⟨_, rfl, ‹_›⟩
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.recEmpty_inv {w : Level} {t₂ : Term} (h : S.Par (Term.recEmpty w) t₂) :
    t₂ = Term.recEmpty w := by
  generalize ht : Term.recEmpty w = t at h
  cases h <;> try cases ht
  · rfl
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.recCons_inv {l : Name} {A R t₂ : Term} (h : S.Par (Term.recCons l A R) t₂) :
    ∃ A' R', t₂ = Term.recCons l A' R' ∧ S.Par A A' ∧ S.Par R R' := by
  generalize ht : Term.recCons l A R = t at h
  cases h <;> try cases ht
  · exact ⟨_, _, rfl, ‹_›, ‹_›⟩
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.rvalEmpty_inv {t₂ : Term} (h : S.Par Term.rvalEmpty t₂) :
    t₂ = Term.rvalEmpty := by
  generalize ht : Term.rvalEmpty = t at h
  cases h <;> try cases ht
  · rfl
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.rvalCons_inv {l : Name} {a r t₂ : Term} (h : S.Par (Term.rvalCons l a r) t₂) :
    ∃ a' r', t₂ = Term.rvalCons l a' r' ∧ S.Par a a' ∧ S.Par r r' := by
  generalize ht : Term.rvalCons l a r = t at h
  cases h <;> try cases ht
  · exact ⟨_, _, rfl, ‹_›, ‹_›⟩
  · exact absurd ht.symm (mkApp_const_ne nofun)

theorem Par.proj_inv {r : Term} {l : Name} {t₂ : Term} (h : S.Par (Term.proj r l) t₂) :
    (∃ r', t₂ = Term.proj r' l ∧ S.Par r r') ∨
    (∃ a r₀, r = Term.rvalCons l a r₀ ∧ S.Par a t₂) ∨
    (∃ k a r₀ r', k ≠ l ∧ r = Term.rvalCons k a r₀ ∧ t₂ = Term.proj r' l ∧ S.Par r₀ r') := by
  generalize ht : Term.proj r l = t at h
  cases h <;> try cases ht
  · exact Or.inl ⟨_, rfl, ‹_›⟩
  · exact Or.inr (Or.inl ⟨_, _, rfl, ‹_›⟩)
  · exact Or.inr (Or.inr ⟨_, _, _, _, ‹_›, rfl, rfl, ‹_›⟩)
  · exact absurd ht.symm (mkApp_const_ne nofun)

/-- Inversion at an application: a congruence, a `β`-step, or a rule step on the spine. -/
theorem Par.app_inv {f a t₂ : Term} (h : S.Par (Term.app f a) t₂) :
    (∃ f' a', t₂ = Term.app f' a' ∧ S.Par f f' ∧ S.Par a a') ∨
    (∃ A b b' a', f = Term.lam A b ∧ t₂ = b'.inst a' ∧ S.Par b b' ∧ S.Par a a') ∨
    (∃ c ls as args', f = mkApp (Term.const c ls) as ∧ S.ParArgs (as ++ [a]) args' ∧
      S.R (mkApp (Term.const c ls) args') t₂) := by
  generalize ht : Term.app f a = t at h
  cases h <;> try cases ht
  · exact Or.inl ⟨_, _, rfl, ‹_›, ‹_›⟩
  · exact Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, ‹_›, ‹_›⟩)
  · rename_i hlen hargs hR
    obtain ⟨as, rfl, rfl⟩ := mkApp_const_eq_app ht.symm
    exact Or.inr (Or.inr ⟨_, _, as, _, rfl, ⟨hlen, hargs⟩, hR⟩)

/-! ### Spines -/

/-- A parallel reduct of a constant application below the constant's arity is a constant
application with parallel-reduced arguments: no rule fires on a proper prefix of a redex. -/
theorem Par.spine_prefix {t t₂ : Term} (h : S.Par t t₂) : ∀ {c : Name} {ls : List Level}
    {as : List Term} {n : Nat}, t = mkApp (Term.const c ls) as → S.arity c = some n →
    as.length < n → ∃ as', t₂ = mkApp (Term.const c ls) as' ∧ S.ParArgs as as' := by
  induction h with
  | const c ls =>
    intro c' ls' as n ht _ _
    obtain ⟨rfl, rfl, rfl⟩ := mkApp_const_inj (args := []) ht
    exact ⟨[], rfl, ParArgs.nil⟩
  | app _ ha ih =>
    intro c ls as n ht har hlt
    obtain ⟨as₀, rfl, rfl⟩ := mkApp_const_eq_app ht.symm
    obtain ⟨as₀', rfl, has₀⟩ := ih rfl har (by simp at hlt; omega)
    exact ⟨as₀' ++ [_], (mkApp_concat ..).symm, has₀.append_singleton ha⟩
  | beta _ _ _ _ =>
    intro c ls as n ht _ _
    obtain ⟨as₀, -, h⟩ := mkApp_const_eq_app ht.symm
    exact absurd h.symm mkApp_const_ne_lam
  | rule hlen _ hR _ =>
    intro c' ls' as n ht har hlt
    obtain ⟨rfl, rfl, rfl⟩ := mkApp_const_inj ht
    obtain ⟨_, _, _, heq, har'⟩ := S.shape hR
    obtain ⟨rfl, rfl, rfl⟩ := mkApp_const_inj heq
    rw [har] at har'
    simp only [Option.some.injEq] at har'
    omega
  | _ =>
    intro c ls as n ht _ _
    exact absurd ht.symm (mkApp_const_ne nofun)

/-- A parallel reduct of a constant application of the constant's arity: a rule step on the
parallel-reduced arguments, or a constant application with parallel-reduced arguments. -/
theorem Par.spine_full {c : Name} {ls : List Level} {args : List Term} {t₂ : Term}
    (h : S.Par (mkApp (Term.const c ls) args) t₂) (har : S.arity c = some args.length) :
    (∃ args', S.ParArgs args args' ∧ S.R (mkApp (Term.const c ls) args') t₂) ∨
    (∃ args', t₂ = mkApp (Term.const c ls) args' ∧ S.ParArgs args args') := by
  induction args using List.reverseRecOn with
  | nil =>
    rcases Par.const_inv h with rfl | hR
    · exact Or.inr ⟨[], rfl, ParArgs.nil⟩
    · exact Or.inl ⟨[], ParArgs.nil, hR⟩
  | append_singleton as a _ =>
    rw [mkApp_concat] at h
    rcases Par.app_inv h with ⟨f', a', rfl, hf, ha⟩ | ⟨A, b, b', a', hlam, -, -, -⟩ |
      ⟨c', ls', as', args', heq, hargs, hR⟩
    · obtain ⟨as', rfl, has⟩ := hf.spine_prefix rfl har (by simp)
      exact Or.inr ⟨as' ++ [a'], (mkApp_concat ..).symm, has.append_singleton ha⟩
    · exact absurd hlam mkApp_const_ne_lam
    · obtain ⟨rfl, rfl, rfl⟩ := mkApp_const_inj heq
      exact Or.inl ⟨args', hargs, hR⟩

/-! ### The diamond property -/

/-- Parallel reduction has the diamond property for every stable rule set. -/
theorem Par.diamond (hS : S.Stable) {t t₁ t₂ : Term} (h₁ : S.Par t t₁) (h₂ : S.Par t t₂) :
    ∃ v, S.Par t₁ v ∧ S.Par t₂ v := by
  induction h₁ generalizing t₂ with
  | bvar i => exact ⟨_, Par.refl _, h₂.bvar_inv ▸ Par.refl _⟩
  | sort ℓ => exact ⟨_, Par.refl _, h₂.sort_inv ▸ Par.refl _⟩
  | const c ls =>
    rcases h₂.const_inv with rfl | hR
    · exact ⟨_, Par.refl _, Par.refl _⟩
    · exact ⟨t₂, Par.rule' (args := []) (args' := []) ParArgs.nil hR, Par.refl _⟩
  | pi _ _ ih₁ ih₂ =>
    obtain ⟨A₂, B₂, rfl, hA, hB⟩ := h₂.pi_inv
    obtain ⟨A₃, hA₁, hA₂⟩ := ih₁ hA
    obtain ⟨B₃, hB₁, hB₂⟩ := ih₂ hB
    exact ⟨_, .pi hA₁ hB₁, .pi hA₂ hB₂⟩
  | lam _ _ ih₁ ih₂ =>
    obtain ⟨A₂, b₂, rfl, hA, hb⟩ := h₂.lam_inv
    obtain ⟨A₃, hA₁, hA₂⟩ := ih₁ hA
    obtain ⟨b₃, hb₁, hb₂⟩ := ih₂ hb
    exact ⟨_, .lam hA₁ hb₁, .lam hA₂ hb₂⟩
  | sigma _ _ ih₁ ih₂ =>
    obtain ⟨A₂, B₂, rfl, hA, hB⟩ := h₂.sigma_inv
    obtain ⟨A₃, hA₁, hA₂⟩ := ih₁ hA
    obtain ⟨B₃, hB₁, hB₂⟩ := ih₂ hB
    exact ⟨_, .sigma hA₁ hB₁, .sigma hA₂ hB₂⟩
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨a₂, b₂, rfl, ha, hb⟩ := h₂.pair_inv
    obtain ⟨a₃, ha₁, ha₂⟩ := ih₁ ha
    obtain ⟨b₃, hb₁, hb₂⟩ := ih₂ hb
    exact ⟨_, .pair ha₁ hb₁, .pair ha₂ hb₂⟩
  | ident _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨A₂, a₂, b₂, rfl, hA, ha, hb⟩ := h₂.ident_inv
    obtain ⟨A₃, hA₁, hA₂⟩ := ih₁ hA
    obtain ⟨a₃, ha₁, ha₂⟩ := ih₂ ha
    obtain ⟨b₃, hb₁, hb₂⟩ := ih₃ hb
    exact ⟨_, .ident hA₁ ha₁ hb₁, .ident hA₂ ha₂ hb₂⟩
  | reflC _ ih =>
    obtain ⟨a₂, rfl, ha⟩ := h₂.refl_inv
    obtain ⟨a₃, ha₁, ha₂⟩ := ih ha
    exact ⟨_, .reflC ha₁, .reflC ha₂⟩
  | ann _ _ ih₁ ih₂ =>
    rcases h₂.ann_inv with ⟨a₂, A₂, rfl, ha, hA⟩ | ha
    · obtain ⟨a₃, ha₁, ha₂⟩ := ih₁ ha
      obtain ⟨A₃, hA₁, hA₂⟩ := ih₂ hA
      exact ⟨_, .ann ha₁ hA₁, .ann ha₂ hA₂⟩
    · obtain ⟨a₃, ha₁, ha₂⟩ := ih₁ ha
      exact ⟨_, .annE ha₁, ha₂⟩
  | annE _ ih =>
    rcases h₂.ann_inv with ⟨a₂, A₂, rfl, ha, -⟩ | ha
    · obtain ⟨a₃, ha₁, ha₂⟩ := ih ha
      exact ⟨_, ha₁, .annE ha₂⟩
    · exact ih ha
  | fst hp ih =>
    rcases h₂.fst_inv with ⟨p₂, rfl, hp₂⟩ | ⟨a, b, rfl, ha⟩
    · obtain ⟨p₃, hp₁, hp₂⟩ := ih hp₂
      exact ⟨_, .fst hp₁, .fst hp₂⟩
    · obtain ⟨a', b', rfl, -, -⟩ := hp.pair_inv
      obtain ⟨w, hw₁, hw₂⟩ := ih (Par.pair ha (Par.refl b))
      obtain ⟨a₃, b₃, rfl, ha₃, -⟩ := hw₁.pair_inv
      obtain ⟨a₃', b₃', heq, ha₃', -⟩ := hw₂.pair_inv
      cases heq
      exact ⟨a₃, .fstPair ha₃, ha₃'⟩
  | fstPair _ ih =>
    rcases h₂.fst_inv with ⟨p₂, rfl, hp⟩ | ⟨a₀, b₀, heq, ha⟩
    · obtain ⟨a₂, b₂, rfl, ha, -⟩ := hp.pair_inv
      obtain ⟨a₃, ha₁, ha₂⟩ := ih ha
      exact ⟨_, ha₁, .fstPair ha₂⟩
    · cases heq
      exact ih ha
  | snd hp ih =>
    rcases h₂.snd_inv with ⟨p₂, rfl, hp₂⟩ | ⟨a, b, rfl, hb⟩
    · obtain ⟨p₃, hp₁, hp₂⟩ := ih hp₂
      exact ⟨_, .snd hp₁, .snd hp₂⟩
    · obtain ⟨a', b', rfl, -, -⟩ := hp.pair_inv
      obtain ⟨w, hw₁, hw₂⟩ := ih (Par.pair (Par.refl a) hb)
      obtain ⟨a₃, b₃, rfl, -, hb₃⟩ := hw₁.pair_inv
      obtain ⟨a₃', b₃', heq, -, hb₃'⟩ := hw₂.pair_inv
      cases heq
      exact ⟨b₃, .sndPair hb₃, hb₃'⟩
  | sndPair _ ih =>
    rcases h₂.snd_inv with ⟨p₂, rfl, hp⟩ | ⟨a₀, b₀, heq, hb⟩
    · obtain ⟨a₂, b₂, rfl, -, hb⟩ := hp.pair_inv
      obtain ⟨b₃, hb₁, hb₂⟩ := ih hb
      exact ⟨_, hb₁, .sndPair hb₂⟩
    · cases heq
      exact ih hb
  | jelim _ _ _ _ hp ih₀ ih₁ ih₂ ih₃ ih₄ =>
    rcases h₂.jelim_inv with ⟨a₂, C₂, d₂, b₂, p₂, rfl, ha, hC, hd, hb, hp₂⟩ | ⟨a, rfl, hd⟩
    · obtain ⟨a₃, ha₁, ha₂⟩ := ih₀ ha
      obtain ⟨C₃, hC₁, hC₂⟩ := ih₁ hC
      obtain ⟨d₃, hd₁, hd₂⟩ := ih₂ hd
      obtain ⟨b₃, hb₁, hb₂⟩ := ih₃ hb
      obtain ⟨p₃, hp₁, hp₂⟩ := ih₄ hp₂
      exact ⟨_, .jelim ha₁ hC₁ hd₁ hb₁ hp₁, .jelim ha₂ hC₂ hd₂ hb₂ hp₂⟩
    · obtain ⟨a', rfl, -⟩ := hp.refl_inv
      obtain ⟨d₃, hd₁, hd₂⟩ := ih₂ hd
      exact ⟨_, .jRefl hd₁, hd₂⟩
  | jRefl _ ih =>
    rcases h₂.jelim_inv with ⟨a₂, C₂, d₂, b₂, p₂, rfl, -, -, hd, -, hp⟩ | ⟨a₀, -, hd⟩
    · obtain ⟨a', rfl, -⟩ := hp.refl_inv
      obtain ⟨d₃, hd₁, hd₂⟩ := ih hd
      exact ⟨_, hd₁, .jRefl hd₂⟩
    · exact ih hd
  | recEmpty w => exact ⟨_, Par.refl _, h₂.recEmpty_inv ▸ Par.refl _⟩
  | recCons _ _ ih₁ ih₂ =>
    obtain ⟨A₂, R₂, rfl, hA, hR⟩ := h₂.recCons_inv
    obtain ⟨A₃, hA₁, hA₂⟩ := ih₁ hA
    obtain ⟨R₃, hR₁, hR₂⟩ := ih₂ hR
    exact ⟨_, .recCons hA₁ hR₁, .recCons hA₂ hR₂⟩
  | rvalEmpty => exact ⟨_, Par.refl _, h₂.rvalEmpty_inv ▸ Par.refl _⟩
  | rvalCons _ _ ih₁ ih₂ =>
    obtain ⟨a₂, r₂, rfl, ha, hr⟩ := h₂.rvalCons_inv
    obtain ⟨a₃, ha₁, ha₂⟩ := ih₁ ha
    obtain ⟨r₃, hr₁, hr₂⟩ := ih₂ hr
    exact ⟨_, .rvalCons ha₁ hr₁, .rvalCons ha₂ hr₂⟩
  | proj hr ih =>
    rcases h₂.proj_inv with ⟨r₂, rfl, hr₂⟩ | ⟨a, r₀, rfl, ha⟩ | ⟨k, a, r₀, r₂, hne, rfl, rfl, hr₂⟩
    · obtain ⟨r₃, hr₁, hr₂⟩ := ih hr₂
      exact ⟨_, .proj hr₁, .proj hr₂⟩
    · obtain ⟨a', r', rfl, -, -⟩ := hr.rvalCons_inv
      obtain ⟨w, hw₁, hw₂⟩ := ih (Par.rvalCons ha (Par.refl r₀))
      obtain ⟨a₃, r₃, rfl, ha₃, -⟩ := hw₁.rvalCons_inv
      obtain ⟨a₃', r₃', heq, ha₃', -⟩ := hw₂.rvalCons_inv
      cases heq
      exact ⟨a₃, .projHit ha₃, ha₃'⟩
    · obtain ⟨a', r', rfl, -, -⟩ := hr.rvalCons_inv
      obtain ⟨w, hw₁, hw₂⟩ := ih (Par.rvalCons (Par.refl a) hr₂)
      obtain ⟨a₃, r₃, rfl, -, hr₃⟩ := hw₁.rvalCons_inv
      obtain ⟨a₃', r₃', heq, -, hr₃'⟩ := hw₂.rvalCons_inv
      cases heq
      exact ⟨.proj r₃ _, .projMiss hne hr₃, .proj hr₃'⟩
  | projHit _ ih =>
    rcases h₂.proj_inv with ⟨r₂, rfl, hr⟩ | ⟨a₀, r₀, heq, ha⟩ | ⟨k, a₀, r₀, r₂, hne, heq, rfl, -⟩
    · obtain ⟨a₂, r₂', rfl, ha, -⟩ := hr.rvalCons_inv
      obtain ⟨a₃, ha₁, ha₂⟩ := ih ha
      exact ⟨_, ha₁, .projHit ha₂⟩
    · cases heq
      exact ih ha
    · cases heq
      exact absurd rfl hne
  | projMiss hne _ ih =>
    rcases h₂.proj_inv with ⟨r₂, rfl, hr⟩ | ⟨a₀, r₀, heq, -⟩ | ⟨k', a₀, r₀, r₂, _, heq, rfl, hr⟩
    · obtain ⟨a₂, r₂', rfl, -, hr'⟩ := hr.rvalCons_inv
      obtain ⟨r₃, hr₁, hr₂⟩ := ih hr'
      exact ⟨.proj r₃ _, .proj hr₁, .projMiss hne hr₂⟩
    · cases heq
      exact absurd rfl hne
    · cases heq
      obtain ⟨r₃, hr₁, hr₂⟩ := ih hr
      exact ⟨.proj r₃ _, .proj hr₁, .proj hr₂⟩
  | beta _ _ ih₁ ih₂ =>
    rcases h₂.app_inv with ⟨f₂, a₂, rfl, hf, ha⟩ | ⟨A', b₀, b₂, a₂, heq, rfl, hb, ha⟩ |
      ⟨c, ls, as, args', heq, -, -⟩
    · obtain ⟨A₂, b₂, rfl, -, hb⟩ := hf.lam_inv
      obtain ⟨b₃, hb₁, hb₂⟩ := ih₁ hb
      obtain ⟨a₃, ha₁, ha₂⟩ := ih₂ ha
      exact ⟨_, Par.inst hb₁ ha₁ 0, .beta hb₂ ha₂⟩
    · cases heq
      obtain ⟨b₃, hb₁, hb₂⟩ := ih₁ hb
      obtain ⟨a₃, ha₁, ha₂⟩ := ih₂ ha
      exact ⟨_, Par.inst hb₁ ha₁ 0, Par.inst hb₂ ha₂ 0⟩
    · exact absurd heq.symm mkApp_const_ne_lam
  | app hf ha ih₁ ih₂ =>
    rcases h₂.app_inv with ⟨f₂, a₂, rfl, hf₂, ha₂⟩ | ⟨A, b, b₂, a₂, rfl, rfl, hb, ha₂⟩ |
      ⟨c, ls, as, args', rfl, hargs, hR⟩
    · obtain ⟨f₃, hf₁, hf₃⟩ := ih₁ hf₂
      obtain ⟨a₃, ha₁, ha₃⟩ := ih₂ ha₂
      exact ⟨_, .app hf₁ ha₁, .app hf₃ ha₃⟩
    · obtain ⟨A₁, b₁, rfl, -, hb₁⟩ := hf.lam_inv
      obtain ⟨w, hw₁, hw₂⟩ := ih₁ (Par.lam (Par.refl A) hb)
      obtain ⟨A₃, b₃, rfl, -, hb₃⟩ := hw₁.lam_inv
      obtain ⟨A₃', b₃', heq, -, hb₃'⟩ := hw₂.lam_inv
      cases heq
      obtain ⟨a₃, ha₁, ha₃⟩ := ih₂ ha₂
      exact ⟨_, .beta hb₃ ha₁, Par.inst hb₃' ha₃ 0⟩
    · -- a rule fired on the spine `as ++ [a]`; its head reduces to a spine as well
      obtain ⟨as', a'', rfl, has, ha''⟩ := ParArgs.of_append_singleton hargs
      obtain ⟨_, _, _, heq, har⟩ := S.shape hR
      obtain ⟨rfl, rfl, rfl⟩ := mkApp_const_inj heq
      have har' : S.arity c = some (as.length + 1) := by simpa [has.length_eq] using har
      obtain ⟨as₁, rfl, has₁⟩ := hf.spine_prefix rfl har' (by omega)
      obtain ⟨w, hw₁, hw₂⟩ := ih₁ (Par.mkApp_of_parArgs has)
      obtain ⟨as₃, rfl, has₃⟩ :=
        hw₁.spine_prefix rfl har' (by have := has₁.length_eq; omega)
      obtain ⟨as₃', heq₃, has₃'⟩ :=
        hw₂.spine_prefix rfl har' (by have := has.length_eq; omega)
      obtain ⟨-, -, rfl⟩ := mkApp_const_inj heq₃
      obtain ⟨a₃, ha₁, ha₃⟩ := ih₂ ha''
      obtain ⟨u₃, hR₃, hu⟩ := hS hR (has₃'.append_singleton ha₃)
      refine ⟨u₃, ?_, hu⟩
      rw [← mkApp_concat]
      exact Par.rule' (has₃.append_singleton ha₁) hR₃
  | rule hlen hargs hR ih =>
    rename_i c ls args args' u'
    obtain ⟨_, _, _, heq, har⟩ := S.shape hR
    obtain ⟨rfl, rfl, rfl⟩ := mkApp_const_inj heq
    have har₀ : S.arity c = some args.length := by rw [har, hlen]
    rcases h₂.spine_full har₀ with ⟨args₂, hargs₂, hR₂⟩ | ⟨args₂, rfl, hargs₂⟩
    · obtain ⟨args₃, h₁₃, h₂₃⟩ := ParArgs.diamond hlen (fun i hi _ hu ↦ ih i hi hu) hargs₂
      obtain ⟨u₃, hR₃, hu⟩ := hS hR h₁₃
      obtain ⟨u₃', hR₃', hu'⟩ := hS hR₂ h₂₃
      obtain rfl := S.det hR₃ hR₃'
      exact ⟨u₃, hu, hu'⟩
    · obtain ⟨args₃, h₁₃, h₂₃⟩ := ParArgs.diamond hlen (fun i hi _ hu ↦ ih i hi hu) hargs₂
      obtain ⟨u₃, hR₃, hu⟩ := hS hR h₁₃
      exact ⟨u₃, hu, Par.rule' h₂₃ hR₃⟩

/-! ### Confluence of one-step reduction -/

open Relation

/-- Many-step reduction is the reflexive-transitive closure of parallel reduction. -/
theorem RedStar.iff_parStar {a b : Term} : S.RedStar a b ↔ ReflTransGen S.Par a b := by
  constructor
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ h ih => exact ih.tail h.toPar
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ h ih => exact ih.trans h.toRedStar

/-- Confluence of reduction (`lem:mltt-confluence`, first clause), for every stable rule set. -/
theorem confluent (hS : S.Stable) {a b c : Term} (hab : S.RedStar a b) (hac : S.RedStar a c) :
    ∃ d, S.RedStar b d ∧ S.RedStar c d := by
  rw [RedStar.iff_parStar] at hab hac
  obtain ⟨d, hbd, hcd⟩ := Relation.church_rosser (r := S.Par)
    (fun _ _ _ h₁ h₂ ↦
      let ⟨d, hd₁, hd₂⟩ := Par.diamond hS h₁ h₂
      ⟨d, ReflGen.single hd₁, ReflTransGen.single hd₂⟩) hab hac
  exact ⟨d, RedStar.iff_parStar.mpr hbd, RedStar.iff_parStar.mpr hcd⟩

end RuleSet

end Eigenius
