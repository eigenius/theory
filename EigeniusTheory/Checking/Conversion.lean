module

public import EigeniusTheory.TypeTheory.DefEq

/-!
# Weak-head normal forms and the conversion test

Chapter 6, Sections 6.1 to 6.3 (`lem:checking-whnf-stable`, `cor:checking-whnf-join`,
`def:checking-conv`, `thm:checking-conv`).

A term is in weak-head normal form, read through the property that `lem:checking-whnf-stable`
states of it, when every reduct of it is taken componentwise: it has the outermost former of the
term, the same variable, universe, or constant, and components that are reducts of those of the
term (`Rigid`). Two definitionally equal weak-head normal forms have one outermost former,
equivalent levels, and definitionally equal components (`Rigid.join`, `cor:checking-whnf-join`),
and conversely (`Rigid.defEq_iff`).

Strong normalization is accessibility along reduction (`SN`). It passes to reducts and to
immediate subterms, and on a strongly normalizing term the order "a reduct or an immediate
subterm" is accessible (`SN.acc_desc`), which is the measure of the termination argument of
`thm:checking-conv` (3).

The conversion test of `def:checking-conv` runs over a weak-head normalization strategy, a
deterministic relation from a term to a weak-head normal form among its reducts that is defined
on every strongly normalizing term (`WHStrategy`). Its run on two terms (`ConvRun`) normalizes
both, compares their outermost forms and their atoms, and runs on the pairs of components. A run
that answers `true` relates definitionally equal terms and a run that answers `false`
definitionally distinct ones (`ConvRun.correct`, `thm:checking-conv` (1) and (2)), and on two
strongly normalizing terms a run exists (`ConvRun.total`, (3)). Levels are compared as
propositions in `ConvRun`; `AtomEq` is constructively decidable via `prop:mltt-levels`
(`Term.decidableAtomEq`), which `ConvRun.total` uses.
-/

@[expose] public section

namespace Eigenius

open Term Relation

namespace List

variable {α : Type} {R R₁ R₂ R₃ : α → α → Prop}

theorem forall₂_refl' (hR : ∀ a, R a a) : ∀ l : List α, List.Forall₂ R l l
  | [] => .nil
  | a :: l => .cons (hR a) (forall₂_refl' hR l)

theorem forall₂_length_eq : ∀ {l l' : List α}, List.Forall₂ R l l' → l.length = l'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [forall₂_length_eq h]

/-- Three pointwise relations along a zigzag `l₁ — l₂ — l₃ — l₄` compose pointwise. -/
theorem forall₂_zigzag (h : ∀ {a b c d}, R₁ a b → R₂ b c → R₃ d c → R a d) :
    ∀ {l₁ l₂ l₃ l₄ : List α}, List.Forall₂ R₁ l₁ l₂ → List.Forall₂ R₂ l₂ l₃ →
      List.Forall₂ R₃ l₄ l₃ → List.Forall₂ R l₁ l₄
  | _, _, _, _, .nil, .nil, .nil => .nil
  | _, _, _, _, .cons h₁ t₁, .cons h₂ t₂, .cons h₃ t₃ =>
    .cons (h h₁ h₂ h₃) (forall₂_zigzag h t₁ t₂ t₃)

end List

namespace Term

/-- The outermost former of a term, as an index. -/
def formIdx : Term → Nat
  | bvar _ => 0
  | sort _ => 1
  | const _ _ => 2
  | pi _ _ => 3
  | lam _ _ => 4
  | app _ _ => 5
  | sigma _ _ => 6
  | pair _ _ => 7
  | fst _ => 8
  | snd _ => 9
  | ident _ _ _ => 10
  | refl _ => 11
  | jelim _ _ _ _ _ => 12
  | ann _ _ => 13
  | recEmpty _ => 14
  | recCons _ _ _ => 15
  | rvalEmpty => 16
  | rvalCons _ _ _ => 17
  | proj _ _ => 18

/-- The label attached to a labeled record former or projection, if any. -/
def label? : Term → Option Name
  | recCons l _ _ | rvalCons l _ _ | proj _ l => some l
  | _ => none

/-- The immediate subterms of a term, in order. -/
def comps : Term → List Term
  | bvar _ | sort _ | const _ _ | recEmpty _ | rvalEmpty => []
  | pi A B | lam A B | app A B | sigma A B | pair A B | ann A B
  | recCons _ A B | rvalCons _ A B => [A, B]
  | fst p | snd p | refl p | proj p _ => [p]
  | ident A a b => [A, a, b]
  | jelim a C d b p => [a, C, d, b, p]

/-- The data of variables, universes, constants, and record labels/levels, compared up to level
equivalence; every other pair of terms agrees on it. -/
def AtomEq : Term → Term → Prop
  | bvar i, bvar j => i = j
  | sort ℓ, sort ℓ' => ℓ ≈ ℓ'
  | const c ls, const c' ls' => c = c' ∧ Pointwise (· ≈ ·) ls ls'
  | recEmpty w, recEmpty w' => w ≈ w'
  | recCons l _ _, recCons l' _ _ => l = l'
  | rvalCons l _ _, rvalCons l' _ _ => l = l'
  | proj _ l, proj _ l' => l = l'
  | _, _ => True

/-- Atom comparison up to level equivalence is decidable (`prop:mltt-levels`). -/
instance decidableAtomEq (t u : Term) : Decidable (AtomEq t u) := by
  cases t with
  | bvar i =>
    cases u with
    | bvar j => exact inferInstanceAs (Decidable (i = j))
    | _ => exact isTrue trivial
  | sort ℓ =>
    cases u with
    | sort ℓ' => exact inferInstanceAs (Decidable (ℓ ≈ ℓ'))
    | _ => exact isTrue trivial
  | const c ls =>
    cases u with
    | const c' ls' =>
      exact inferInstanceAs (Decidable (c = c' ∧ Pointwise (· ≈ · : Level → Level → Prop) ls ls'))
    | _ => exact isTrue trivial
  | recEmpty w =>
    cases u with
    | recEmpty w' => exact inferInstanceAs (Decidable (w ≈ w'))
    | _ => exact isTrue trivial
  | recCons l _ _ =>
    cases u with
    | recCons l' _ _ => exact inferInstanceAs (Decidable (l = l'))
    | _ => exact isTrue trivial
  | rvalCons l _ _ =>
    cases u with
    | rvalCons l' _ _ => exact inferInstanceAs (Decidable (l = l'))
    | _ => exact isTrue trivial
  | proj _ l =>
    cases u with
    | proj _ l' => exact inferInstanceAs (Decidable (l = l'))
    | _ => exact isTrue trivial
  | _ => exact isTrue (by cases u <;> trivial)

/-- An immediate subterm is smaller. -/
theorem sizeOf_lt_of_mem_comps {s t : Term} (h : s ∈ t.comps) : sizeOf s < sizeOf t := by
  cases t <;> simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    (try rcases h with rfl | rfl | rfl | rfl | rfl) <;> simp <;> omega

/-- A term without components is a variable, a universe, a constant, an empty record type, or an
empty record value. -/
theorem comps_eq_nil {t : Term} (h : t.comps = []) :
    (∃ i, t = bvar i) ∨ (∃ ℓ, t = sort ℓ) ∨ (∃ c ls, t = const c ls) ∨
      (∃ w, t = recEmpty w) ∨ t = rvalEmpty := by
  cases t <;> simp [comps] at h ⊢

/-- Terms with components that have the same outermost former and label agree on their atoms. -/
theorem atomEq_of_comps_ne_nil {t u : Term} (h : t.comps ≠ []) (hf : t.formIdx = u.formIdx)
    (hl : t.label? = u.label?) : AtomEq t u := by
  cases t <;> cases u <;> simp only [comps, formIdx, label?, AtomEq] at h hf hl ⊢ <;>
    first | contradiction | omega | exact Option.some.inj hl

/-- Level equivalence keeps the outermost former, the label, the atoms up to equivalence, and
relates the components. -/
theorem LEquiv.comps {t u : Term} (h : LEquiv t u) :
    t.formIdx = u.formIdx ∧ t.label? = u.label? ∧ AtomEq t u ∧
      List.Forall₂ LEquiv t.comps u.comps := by
  cases h <;> simp_all [formIdx, label?, AtomEq, Term.comps]

end Term

namespace RuleSet

variable {S : RuleSet}

/-! ### Weak-head normal forms -/

/-- `u` is a componentwise reduct of `w`: it has the outermost former and label of `w`, it is `w`
when `w` has no components, and each component of `w` reduces to the corresponding component of
`u`. -/
def CompRed (S : RuleSet) (w u : Term) : Prop :=
  w.formIdx = u.formIdx ∧ w.label? = u.label? ∧ (w.comps = [] → u = w) ∧
    List.Forall₂ S.RedStar w.comps u.comps

/-- A weak-head normal form, read through `lem:checking-whnf-stable`: every reduct is taken
componentwise. -/
def Rigid (S : RuleSet) (w : Term) : Prop :=
  ∀ u, S.RedStar w u → S.CompRed w u

theorem CompRed.refl (w : Term) : S.CompRed w w :=
  ⟨rfl, rfl, fun _ ↦ rfl, List.forall₂_refl' (fun _ ↦ ReflTransGen.refl) _⟩

/-- A normal form is a weak-head normal form. -/
theorem Rigid.of_normal {w : Term} (h : ∀ u, ¬ S.Red w u) : S.Rigid w := by
  intro u hu
  cases hu using ReflTransGen.head_induction_on with
  | refl => exact CompRed.refl _
  | head hstep _ => exact absurd hstep (h _)

/-- `cor:checking-whnf-join`: definitionally equal weak-head normal forms have one outermost
former, their atoms agree up to level equivalence, and their components are definitionally
equal. -/
theorem Rigid.join {w₁ w₂ : Term} (h₁ : S.Rigid w₁) (h₂ : S.Rigid w₂) (h : S.DefEq w₁ w₂) :
    w₁.formIdx = w₂.formIdx ∧ AtomEq w₁ w₂ ∧ List.Forall₂ S.DefEq w₁.comps w₂.comps := by
  obtain ⟨u₁, u₂, hu₁, hu₂, hu⟩ := h
  obtain ⟨hf₁, hl₁, ha₁, hc₁⟩ := h₁ u₁ hu₁
  obtain ⟨hf₂, hl₂, ha₂, hc₂⟩ := h₂ u₂ hu₂
  obtain ⟨hf, hl, ha, hc⟩ := hu.comps
  have hfw : w₁.formIdx = w₂.formIdx := hf₁.trans (hf.trans hf₂.symm)
  have hlw : w₁.label? = w₂.label? := hl₁.trans (hl.trans hl₂.symm)
  refine ⟨hfw, ?_, ?_⟩
  · by_cases hn : w₁.comps = []
    · have hn₂ : w₂.comps = [] := by
        have := List.forall₂_length_eq hc₁
        have := List.forall₂_length_eq hc
        have := List.forall₂_length_eq hc₂
        rw [hn] at *
        exact List.eq_nil_of_length_eq_zero (by simp_all)
      rw [← ha₁ hn, ← ha₂ hn₂]
      exact ha
    · exact atomEq_of_comps_ne_nil hn hfw hlw
  · exact List.forall₂_zigzag (fun h₁ h₂ h₃ ↦ ⟨_, _, h₁, h₃, h₂⟩) hc₁ hc hc₂

/-- Terms with one outermost former, agreeing atoms, and definitionally equal components are
definitionally equal (`lem:mltt-confluence`, closure of `≡` under the formers). -/
theorem DefEq.of_comps {w₁ w₂ : Term} (hf : w₁.formIdx = w₂.formIdx) (ha : AtomEq w₁ w₂)
    (hc : List.Forall₂ S.DefEq w₁.comps w₂.comps) : S.DefEq w₁ w₂ := by
  cases w₁ <;> cases w₂ <;> simp only [formIdx] at hf <;> (try omega) <;>
    simp only [AtomEq, comps] at ha hc <;> (try simp at hc)
  all_goals first
    | (subst ha; exact DefEq.refl _)
    | exact DefEq.refl _
    | exact DefEq.sort ha
    | (obtain ⟨rfl, h⟩ := ha; exact DefEq.const _ h)
    | exact DefEq.pi hc.1 hc.2
    | exact DefEq.lam hc.1 hc.2
    | exact DefEq.app hc.1 hc.2
    | exact DefEq.sigma hc.1 hc.2
    | exact DefEq.pair hc.1 hc.2
    | exact DefEq.fst hc
    | exact DefEq.snd hc
    | exact DefEq.ident hc.1 hc.2.1 hc.2.2
    | exact DefEq.reflC hc
    | exact DefEq.jelim hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
    | exact DefEq.ann hc.1 hc.2
    | exact DefEq.recEmpty ha
    | (subst ha; exact DefEq.recCons _ hc.1 hc.2)
    | (subst ha; exact DefEq.rvalCons _ hc.1 hc.2)
    | (subst ha; exact DefEq.proj _ hc)

/-- `cor:checking-whnf-join` and its converse: two weak-head normal forms are definitionally
equal exactly when they have one outermost former, agreeing atoms, and definitionally equal
components. -/
theorem Rigid.defEq_iff {w₁ w₂ : Term} (h₁ : S.Rigid w₁) (h₂ : S.Rigid w₂) :
    S.DefEq w₁ w₂ ↔
      w₁.formIdx = w₂.formIdx ∧ AtomEq w₁ w₂ ∧ List.Forall₂ S.DefEq w₁.comps w₂.comps :=
  ⟨Rigid.join h₁ h₂, fun ⟨hf, ha, hc⟩ ↦ DefEq.of_comps hf ha hc⟩

/-! ### Strong normalization -/

/-- Strong normalization: no infinite reduction sequence starts at the term. -/
def SN (S : RuleSet) (t : Term) : Prop :=
  Acc (fun u t ↦ S.Red t u) t

theorem SN.red {t u : Term} (h : S.SN t) (hu : S.Red t u) : S.SN u :=
  h.inv hu

theorem SN.redStar {t u : Term} (h : S.SN t) (hu : S.RedStar t u) : S.SN u := by
  induction hu with
  | refl => exact h
  | tail _ hs ih => exact ih.red hs

/-- A step of a component is a step of the term (the compatible closure of the rules). -/
theorem Red.of_mem_comps {s t s' : Term} (hs : s ∈ t.comps) (h : S.Red s s') :
    ∃ t', S.Red t t' ∧ s' ∈ t'.comps := by
  cases t with
  | bvar _ | sort _ | const _ _ | recEmpty _ | rvalEmpty => simp [comps] at hs
  | pi A B =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨_, .pi₁ h, by simp [comps]⟩
    · exact ⟨_, .pi₂ h, by simp [comps]⟩
  | lam A b =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨_, .lam₁ h, by simp [comps]⟩
    · exact ⟨_, .lam₂ h, by simp [comps]⟩
  | app f a =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨_, .app₁ h, by simp [comps]⟩
    · exact ⟨_, .app₂ h, by simp [comps]⟩
  | sigma A B =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨_, .sigma₁ h, by simp [comps]⟩
    · exact ⟨_, .sigma₂ h, by simp [comps]⟩
  | pair a b =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨_, .pair₁ h, by simp [comps]⟩
    · exact ⟨_, .pair₂ h, by simp [comps]⟩
  | fst p =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨_, .fst₁ h, by simp [comps]⟩
  | snd p =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨_, .snd₁ h, by simp [comps]⟩
  | ident A a b =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨_, .ident₁ h, by simp [comps]⟩
    · exact ⟨_, .ident₂ h, by simp [comps]⟩
    · exact ⟨_, .ident₃ h, by simp [comps]⟩
  | refl a =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨_, .refl₁ h, by simp [comps]⟩
  | jelim a C d b p =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, .jelim₀ h, by simp [comps]⟩
    · exact ⟨_, .jelim₁ h, by simp [comps]⟩
    · exact ⟨_, .jelim₂ h, by simp [comps]⟩
    · exact ⟨_, .jelim₃ h, by simp [comps]⟩
    · exact ⟨_, .jelim₄ h, by simp [comps]⟩
  | ann a A =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨_, .ann₁ h, by simp [comps]⟩
    · exact ⟨_, .ann₂ h, by simp [comps]⟩
  | recCons l A R =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨_, .recCons₁ h, by simp [comps]⟩
    · exact ⟨_, .recCons₂ h, by simp [comps]⟩
  | rvalCons l a r =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨_, .rvalCons₁ h, by simp [comps]⟩
    · exact ⟨_, .rvalCons₂ h, by simp [comps]⟩
  | proj r l =>
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨_, .proj₁ h, by simp [comps]⟩

/-- An immediate subterm of a strongly normalizing term is strongly normalizing. -/
theorem SN.of_mem_comps {s t : Term} (h : S.SN t) (hs : s ∈ t.comps) : S.SN s := by
  induction h generalizing s with
  | intro t _ ih =>
    refine Acc.intro s fun s' hs' ↦ ?_
    obtain ⟨t', ht', hs''⟩ := Red.of_mem_comps hs hs'
    exact ih t' ht' hs''

/-- One step down: a reduct or an immediate subterm. -/
def Desc (S : RuleSet) (s t : Term) : Prop :=
  S.Red t s ∨ s ∈ t.comps

/-- A step of a subterm is a step of the term. -/
theorem Red.of_subterm {s t s' : Term} (hs : ReflTransGen (fun s t ↦ s ∈ t.comps) s t)
    (h : S.Red s s') : ∃ t', S.Red t t' ∧ ReflTransGen (fun s t ↦ s ∈ t.comps) s' t' := by
  induction hs with
  | refl => exact ⟨s', h, .refl⟩
  | tail _ hu ih =>
    obtain ⟨u', hu', hsu⟩ := ih
    obtain ⟨t', ht', hut⟩ := Red.of_mem_comps hu hu'
    exact ⟨t', ht', hsu.tail hut⟩

/-- On a strongly normalizing term the order "a reduct or an immediate subterm" is accessible:
the measure of `thm:checking-conv` (3). -/
theorem SN.acc_desc {t : Term} (h : S.SN t) : Acc S.Desc t := by
  have key : ∀ t, S.SN t → ∀ n s, sizeOf s = n →
      ReflTransGen (fun s t ↦ s ∈ t.comps) s t → Acc S.Desc s := by
    intro t ht
    induction ht with
    | intro t _ ih =>
      intro n
      induction n using Nat.strongRecOn with
      | _ n ihn =>
        intro s hsz hs
        refine Acc.intro s fun s' hs' ↦ ?_
        rcases hs' with hred | hsub
        · obtain ⟨t', ht', hs''⟩ := Red.of_subterm hs hred
          exact ih t' ht' _ s' rfl hs''
        · exact ihn _ (hsz ▸ sizeOf_lt_of_mem_comps hsub) s' rfl (ReflTransGen.head hsub hs)
  exact key t h _ t rfl .refl

/-- A component of a reduct lies below the term. -/
theorem transGen_desc {a w s : Term} (hw : S.RedStar a w) (hs : s ∈ w.comps) :
    TransGen S.Desc s a := by
  induction hw using ReflTransGen.head_induction_on with
  | refl => exact .single (Or.inr hs)
  | head hstep _ ih => exact ih.tail (Or.inl hstep)

/-! ### The conversion test -/

/-- A weak-head normalization strategy (`def:checking-wh`, read through its properties): a
deterministic relation from a term to a weak-head normal form among its reducts, defined on every
strongly normalizing term. -/
structure WHStrategy (S : RuleSet) where
  /-- `nf t w`: the strategy normalizes `t` to `w`. -/
  nf : Term → Term → Prop
  det : ∀ {t w w'}, nf t w → nf t w' → w = w'
  red : ∀ {t w}, nf t w → S.RedStar t w
  rigid : ∀ {t w}, nf t w → S.Rigid w
  total : ∀ {t}, S.SN t → ∃ w, nf t w

mutual

/-- The run of the conversion test on two terms, with its answer (`def:checking-conv`): both
terms are normalized by the strategy, their outermost forms and their atoms are compared, and
the test runs on the pairs of components. -/
inductive ConvRun (W : WHStrategy S) : Term → Term → Bool → Prop
  /-- The outermost forms differ. -/
  | form {a b w₁ w₂ : Term} : W.nf a w₁ → W.nf b w₂ → w₁.formIdx ≠ w₂.formIdx →
      ConvRun W a b false
  /-- The atoms differ. -/
  | atom {a b w₁ w₂ : Term} : W.nf a w₁ → W.nf b w₂ → w₁.formIdx = w₂.formIdx →
      ¬ AtomEq w₁ w₂ → ConvRun W a b false
  /-- The components are compared. -/
  | comps {a b w₁ w₂ : Term} {r : Bool} : W.nf a w₁ → W.nf b w₂ → w₁.formIdx = w₂.formIdx →
      AtomEq w₁ w₂ → ConvRuns W w₁.comps w₂.comps r → ConvRun W a b r

/-- The runs on the pairs of components of two lists, with the conjunction of their answers. -/
inductive ConvRuns (W : WHStrategy S) : List Term → List Term → Bool → Prop
  | nil : ConvRuns W [] [] true
  | cons {a b : Term} {as bs : List Term} {r rs : Bool} : ConvRun W a b r →
      ConvRuns W as bs rs → ConvRuns W (a :: as) (b :: bs) (r && rs)

end

variable {W : WHStrategy S}

/-- Definitional equality of two terms is that of their weak-head normal forms. -/
theorem defEq_iff_of_nf (hS : S.Stable) (hL : S.LevelCompat) {a b w₁ w₂ : Term}
    (h₁ : W.nf a w₁) (h₂ : W.nf b w₂) : S.DefEq a b ↔ S.DefEq w₁ w₂ := by
  have e₁ := DefEq.of_redStar (W.red h₁)
  have e₂ := DefEq.of_redStar (W.red h₂)
  exact ⟨fun h ↦ (e₁.symm.trans hS hL h).trans hS hL e₂,
    fun h ↦ (e₁.trans hS hL h).trans hS hL e₂.symm⟩

mutual

/-- `thm:checking-conv` (1) and (2): a run answers `true` exactly when the two terms are
definitionally equal. -/
theorem ConvRun.correct (hS : S.Stable) (hL : S.LevelCompat) :
    ∀ {a b : Term} {r : Bool}, ConvRun W a b r → (r = true ↔ S.DefEq a b)
  | _, _, _, .form h₁ h₂ hf => by
    rw [defEq_iff_of_nf hS hL h₁ h₂, Rigid.defEq_iff (W.rigid h₁) (W.rigid h₂)]
    simp [hf]
  | _, _, _, .atom h₁ h₂ hf ha => by
    rw [defEq_iff_of_nf hS hL h₁ h₂, Rigid.defEq_iff (W.rigid h₁) (W.rigid h₂)]
    simp [ha]
  | _, _, _, .comps h₁ h₂ hf ha hr => by
    rw [defEq_iff_of_nf hS hL h₁ h₂, Rigid.defEq_iff (W.rigid h₁) (W.rigid h₂),
      ConvRuns.correct hS hL hr]
    simp [hf, ha]

/-- The runs on the pairs of components answer `true` exactly when the components are
pairwise definitionally equal. -/
theorem ConvRuns.correct (hS : S.Stable) (hL : S.LevelCompat) :
    ∀ {as bs : List Term} {r : Bool}, ConvRuns W as bs r → (r = true ↔ List.Forall₂ S.DefEq as bs)
  | _, _, _, .nil => by simp
  | _, _, _, .cons h hs => by
    rw [Bool.and_eq_true, ConvRun.correct hS hL h, ConvRuns.correct hS hL hs]
    simp

end

theorem length_comps_of_formIdx {t u : Term} (h : t.formIdx = u.formIdx) :
    t.comps.length = u.comps.length := by
  cases t <;> cases u <;> simp_all [formIdx, comps]

theorem ConvRuns.total {l₁ l₂ : List Term} (hlen : l₁.length = l₂.length)
    (h : ∀ x ∈ l₁, ∀ y ∈ l₂, ∃ r, ConvRun W x y r) : ∃ r, ConvRuns W l₁ l₂ r := by
  induction l₁ generalizing l₂ with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    exact ⟨true, .nil⟩
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons y ys =>
      obtain ⟨r, hr⟩ := h x (by simp) y (by simp)
      obtain ⟨rs, hrs⟩ := ih (by simpa using hlen) fun x' hx' y' hy' ↦
        h x' (by simp [hx']) y' (by simp [hy'])
      exact ⟨_, .cons hr hrs⟩

/-- `thm:checking-conv` (3): on two strongly normalizing terms the run exists. -/
theorem ConvRun.total {a b : Term} (ha : S.SN a) (hb : S.SN b) : ∃ r, ConvRun W a b r := by
  have hacc : Acc (TransGen S.Desc) a := (SN.acc_desc ha).transGen
  induction hacc generalizing b with
  | intro a _ ih =>
    obtain ⟨w₁, h₁⟩ := W.total ha
    obtain ⟨w₂, h₂⟩ := W.total hb
    if hf : w₁.formIdx = w₂.formIdx then
      if hat : AtomEq w₁ w₂ then
        obtain ⟨r, hr⟩ := ConvRuns.total (W := W) (length_comps_of_formIdx hf)
          fun x hx y hy ↦ ih x (transGen_desc (W.red h₁) hx)
            ((ha.redStar (W.red h₁)).of_mem_comps hx) ((hb.redStar (W.red h₂)).of_mem_comps hy)
        exact ⟨r, .comps h₁ h₂ hf hat hr⟩
      else
        exact ⟨false, .atom h₁ h₂ hf hat⟩
    else
      exact ⟨false, .form h₁ h₂ hf⟩

end RuleSet

end Eigenius
