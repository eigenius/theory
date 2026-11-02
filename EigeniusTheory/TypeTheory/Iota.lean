module

public import EigeniusTheory.TypeTheory.Inductive
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.GetD

/-!
# The `ι`-rules of an inductive declaration

Chapter 2, Section 2.6 (Rule `ι`, `def:mltt-recursor`) and Section 2.9.3
(`lem:mltt-confluence`).

The `ι`-rule of a constructor fires on the recursor applied to the parameters, the motive, the
minor premises, the indices, and a term headed by the constructor, and rewrites it to the
instance of the constructor's template under the arguments matched: the parameters, the
motive, the minor premises, and the fields, a field that is one of the constructor's result
indices, at the type of that index, replaced by the corresponding index argument of the
recursor (`IndDecl.forceFields`, the index-forcing reading of Rule `ι`), so that the right-hand
side reads only what the left-hand side fixes. The index arguments of the recursor and the
parameter arguments of the constructor term are matched as variables, which makes the rule
left-linear, as the chapter's reading of the rule fixes.
The relation `IndDecl.iotaR` has the closure properties a rule set needs (`RuleSet`): its
redexes are applications of the recursor at the recursor's arity, each redex has one reduct
when the declaration binds distinct names, and it is closed under lifting, substitution, and
level substitution when the declaration is closed, since the right-hand side is an instance of
a closed template. It is stable with respect to the parallel reduction of any rule set in
which the constructors carry no rules (`iotaR_stable_wrt`), and it commutes with level
equivalence (`iotaR_levelCompat`); the environment's rule set joins these rules to `δ`.
-/

@[expose] public section

namespace Eigenius

open Term

/-! ### Pointwise relations on appended lists -/

namespace Pointwise

variable {α : Type} {R : α → α → Prop}

theorem cons_inv {a : α} {l m : List α} (h : Pointwise R (a :: l) m) :
    ∃ a' l', m = a' :: l' ∧ R a a' ∧ Pointwise R l l' := by
  obtain ⟨hlen, h⟩ := h
  cases m with
  | nil => simp at hlen
  | cons a' l' =>
    refine ⟨a', l', rfl, h 0 (by simp), ⟨by simpa using hlen, fun i hi ↦ ?_⟩⟩
    have := h (i + 1) (by simp; omega)
    rwa [List.getElem_cons_succ, List.getElem_cons_succ] at this

theorem cons {a a' : α} {l l' : List α} (ha : R a a') (h : Pointwise R l l') :
    Pointwise R (a :: l) (a' :: l') := by
  obtain ⟨hlen, h⟩ := h
  refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
  cases i with
  | zero => simpa using ha
  | succ i => simpa using h i (by simpa using hi)

theorem append {l₂ l₂' : List α} (h₂ : Pointwise R l₂ l₂') :
    ∀ {l₁ l₁' : List α}, Pointwise R l₁ l₁' → Pointwise R (l₁ ++ l₂) (l₁' ++ l₂')
  | [], l₁', h₁ => by
    obtain ⟨hlen, -⟩ := h₁
    cases l₁' with
    | nil => simpa using h₂
    | cons _ _ => simp at hlen
  | a :: l₁, _, h₁ => by
    obtain ⟨a', l₁', rfl, ha, h₁⟩ := h₁.cons_inv
    simpa using cons ha (append h₂ h₁)

theorem of_append {l₂ : List α} : ∀ {l₁ m : List α}, Pointwise R (l₁ ++ l₂) m →
    ∃ m₁ m₂, m = m₁ ++ m₂ ∧ Pointwise R l₁ m₁ ∧ Pointwise R l₂ m₂
  | [], m, h => ⟨[], m, rfl, nil, by simpa using h⟩
  | a :: l₁, m, h => by
    obtain ⟨a', m', rfl, ha, h'⟩ := (by simpa using h : Pointwise R (a :: (l₁ ++ l₂)) m).cons_inv
    obtain ⟨m₁, m₂, rfl, h₁, h₂⟩ := of_append h'
    exact ⟨a' :: m₁, m₂, rfl, cons ha h₁, h₂⟩

theorem singleton {a a' : α} (ha : R a a') : Pointwise R [a] [a'] :=
  cons ha nil

theorem singleton_inv {a : α} {m : List α} (h : Pointwise R [a] m) : ∃ a', m = [a'] ∧ R a a' := by
  obtain ⟨a', l', rfl, ha, h⟩ := h.cons_inv
  obtain ⟨hlen, -⟩ := h
  cases l' with
  | nil => exact ⟨a', rfl, ha⟩
  | cons _ _ => simp at hlen

end Pointwise

/-! ### Closedness of telescopes, spines, and templates -/

namespace Term

theorem ClosedN.mkApp {f : Term} {k : Nat} (hf : ClosedN f k) :
    ∀ {as : List Term}, (∀ a ∈ as, ClosedN a k) → ClosedN (mkApp f as) k
  | [], _ => hf
  | a :: as, h =>
    ClosedN.mkApp (f := app f a) ⟨hf, h a (by simp)⟩ fun b hb ↦ h b (by simp [hb])

theorem ClosedN.pis : ∀ {Θ : List Term} {T : Term} {k : Nat}, TeleClosed Θ k →
    ClosedN T (Θ.length + k) → ClosedN (pis Θ T) k
  | [], T, k, _, hT => by simpa using hT
  | A :: Θ, T, k, hΘ, hT => by
    obtain ⟨hA, hΘ⟩ := hΘ
    exact ClosedN.pis (Θ := Θ) (T := pi A T) hΘ ⟨hA, by simpa [Nat.add_right_comm] using hT⟩

theorem ClosedN.lams : ∀ {Θ : List Term} {t : Term} {k : Nat}, TeleClosed Θ k →
    ClosedN t (Θ.length + k) → ClosedN (lams Θ t) k
  | [], t, k, _, ht => by simpa using ht
  | A :: Θ, t, k, hΘ, ht => by
    obtain ⟨hA, hΘ⟩ := hΘ
    exact ClosedN.lams (Θ := Θ) (t := lam A t) hΘ ⟨hA, by simpa [Nat.add_right_comm] using ht⟩

theorem varsFrom_closed (j n : Nat) : ∀ a ∈ varsFrom j n, ClosedN a (j + n) := by
  intro a ha
  simp only [varsFrom, List.mem_map, List.mem_reverse, List.mem_range] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  show i + j < j + n
  omega

theorem TeleClosed.liftTele {n k : Nat} : ∀ {Θ : List Term} {j : Nat}, TeleClosed Θ j →
    TeleClosed (liftTele n k Θ) (j + n)
  | [], _, _ => trivial
  | B :: Θ, j, ⟨hB, hΘ⟩ => by
    refine ⟨?_, TeleClosed.liftTele hΘ⟩
    have := hB.liftN (n := n) (j := k + Θ.length)
    simpa [Nat.add_assoc] using this

theorem TeleClosed.mono : ∀ {Θ : List Term} {j j' : Nat}, j ≤ j' → TeleClosed Θ j →
    TeleClosed Θ j'
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, ⟨hB, hΘ⟩ => ⟨hB.mono (by omega), TeleClosed.mono h hΘ⟩

theorem ClosedN.pis_inv : ∀ {Θ : List Term} {T : Term} {k : Nat},
    ClosedN (Term.pis Θ T) k → TeleClosed Θ k ∧ ClosedN T (Θ.length + k)
  | [], T, k, h => ⟨trivial, by simpa using h⟩
  | A :: Θ, T, k, h => by
    obtain ⟨hΘ, hAT⟩ := ClosedN.pis_inv (Θ := Θ) (T := pi A T) h
    obtain ⟨hA, hT⟩ := hAT
    exact ⟨⟨hA, hΘ⟩, by simpa [Nat.add_right_comm] using hT⟩

theorem ClosedN.mkApp_inv {f : Term} {k : Nat} :
    ∀ {as : List Term}, ClosedN (Term.mkApp f as) k → ClosedN f k ∧ ∀ a ∈ as, ClosedN a k
  | [], h => ⟨h, by simp⟩
  | a :: as, h => by
    obtain ⟨⟨hf, ha⟩, hrest⟩ := ClosedN.mkApp_inv (f := app f a) h
    refine ⟨hf, fun b hb ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hrest b hb

theorem TeleClosed.append_singleton {k : Nat} :
    ∀ {l : List Term} {x : Term}, TeleClosed (l ++ [x]) k ↔ ClosedN x k ∧ TeleClosed l (k + 1)
  | [], x => by simp [TeleClosed]
  | B :: l, x => by
    simp only [List.cons_append, TeleClosed, List.length_append, List.length_singleton,
      TeleClosed.append_singleton (l := l), Nat.add_assoc, Nat.add_comm 1]
    exact ⟨fun ⟨hB, hx, hl⟩ ↦ ⟨hx, hB, hl⟩, fun ⟨hx, hB, hl⟩ ↦ ⟨hB, hx, hl⟩⟩

end Term

namespace IndDecl

variable (d : IndDecl)

/-- Closedness of constructor arguments walked from the outermost, after `nearlier` earlier
ones. -/
def argsClosedFrom (p : Nat) : Nat → List CtorArg → Prop
  | _, [] => True
  | nearlier, a :: rest => a.ClosedAt p nearlier ∧ argsClosedFrom p (nearlier + 1) rest

theorem argsClosedFrom_append_singleton (p : Nat) :
    ∀ {k : Nat} {xs : List CtorArg} {a : CtorArg}, argsClosedFrom p k (xs ++ [a]) ↔
    argsClosedFrom p k xs ∧ a.ClosedAt p (k + xs.length)
  | k, [], a => by simp [argsClosedFrom]
  | k, x :: xs, a => by
    simp only [List.cons_append, argsClosedFrom, List.length_cons,
      argsClosedFrom_append_singleton p (k := k + 1) (xs := xs), Nat.add_assoc, Nat.add_comm 1]
    exact ⟨fun ⟨hx, hxs, ha⟩ ↦ ⟨⟨hx, hxs⟩, ha⟩, fun ⟨⟨hx, hxs⟩, ha⟩ ↦ ⟨hx, hxs, ha⟩⟩

/-- Closedness innermost first gives closedness outermost first. -/
theorem argsClosed.rev (p : Nat) : ∀ {as : List CtorArg}, argsClosed p as →
    argsClosedFrom p 0 as.reverse
  | [], _ => trivial
  | a :: rest, ⟨ha, hrest⟩ => by
    rw [List.reverse_cons, argsClosedFrom_append_singleton]
    exact ⟨argsClosed.rev p hrest, by simpa using ha⟩

/-- The induction-hypothesis terms of a template are closed in the pattern context. -/
theorem ihTermsFrom_closed {m : Nat} : ∀ {as : List CtorArg} {nearlier : Nat},
    argsClosedFrom d.params.length nearlier as → nearlier + as.length = m →
    ∀ t ∈ d.ihTermsFrom m as nearlier, ClosedN t (d.params.length + 1 + d.ctors.length + m)
  | [], _, _, _, _, ht => by simp [ihTermsFrom] at ht
  | .plain _ :: rest, nearlier, ⟨_, hrest⟩, hm, t, ht =>
    ihTermsFrom_closed hrest (by simp at hm; omega) t ht
  | .recur Θ idx :: rest, nearlier, ⟨⟨hΘ, hidx⟩, hrest⟩, hm, t, ht => by
    simp only [ihTermsFrom, List.mem_cons] at ht
    rcases ht with rfl | ht
    · have hm' : nearlier + rest.length + 1 = m := by simp at hm; omega
      set p := d.params.length
      set n := d.ctors.length
      set r := Θ.length
      refine ClosedN.lams ?_ ?_
      · have h₁ : TeleClosed (liftTele (n + 1) nearlier Θ) (nearlier + p + (n + 1)) :=
          TeleClosed.liftTele hΘ
        have h₂ := TeleClosed.liftTele (n := rest.length + 1) (k := 0) h₁
        exact TeleClosed.mono (by omega) h₂
      · simp only [liftTele_length]
        refine ClosedN.mkApp (f := Term.const d.recName (Level.params d.recLevels))
          (k := r + (p + 1 + n + m)) (by simp [ClosedN]) ?_
        intro a ha
        simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha
        rcases ha with (((ha | rfl) | ha) | ⟨s, hs, rfl⟩) | rfl
        · exact (varsFrom_closed _ _ a ha).mono (by omega)
        · show r + m + n < r + (p + 1 + n + m); omega
        · exact (varsFrom_closed _ _ a ha).mono (by omega)
        · have h₁ := (hidx s hs).liftN (n := n + 1) (j := r + nearlier)
          have h₂ := h₁.liftN (n := rest.length + 1) (j := r)
          exact h₂.mono (by omega)
        · refine ClosedN.mkApp (f := Term.bvar (r + rest.length)) (k := r + (p + 1 + n + m))
            (by simp only [ClosedN]; omega) ?_
          intro a ha
          exact (varsFrom_closed 0 r a ha).mono (by omega)
    · exact ihTermsFrom_closed hrest (by simp at hm; omega) t ht

/-- The template of a constructor of a closed declaration is closed in the pattern context. -/
theorem template_closed (hd : d.Closed) {c : Ctor} (hc : c ∈ d.ctors) (k₀ : Nat) :
    ClosedN (d.template c k₀) (d.patternLength c) := by
  obtain ⟨-, -, hcs⟩ := hd
  obtain ⟨hargs, -⟩ := hcs c hc
  unfold template patternLength
  refine ClosedN.mkApp (show _ < _ by omega) ?_
  intro a ha
  simp only [List.mem_append] at ha
  rcases ha with ha | ha
  · exact (varsFrom_closed 0 c.args.length a ha).mono (by omega)
  · have := d.ihTermsFrom_closed (argsClosed.rev _ hargs) (by simp) a ha
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-! ### Closedness of the declared types -/

/-- The argument types of a constructor form a closed telescope over the parameters. -/
theorem argTypes_closed : ∀ {as : List CtorArg}, argsClosed d.params.length as →
    TeleClosed (d.argTypes as) d.params.length
  | [], _ => trivial
  | a :: rest, ⟨ha, hrest⟩ => by
    refine ⟨?_, argTypes_closed hrest⟩
    rw [argTypes_length]
    cases a with
    | plain B => exact ha
    | recur Θ idx =>
      obtain ⟨hΘ, hidx⟩ := ha
      refine ClosedN.pis hΘ (ClosedN.mkApp (by simp [self, ClosedN]) ?_)
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact (varsFrom_closed _ _ a ha).mono (by omega)
      · exact (hidx a ha).mono (by omega)

/-- Closedness of the argument types gives closedness of the arguments' data. -/
theorem argsClosed_of_argTypes : ∀ {as : List CtorArg},
    TeleClosed (d.argTypes as) d.params.length → argsClosed d.params.length as
  | [], _ => trivial
  | a :: rest, ⟨ha, hrest⟩ => by
    rw [argTypes_length] at ha
    refine ⟨?_, argsClosed_of_argTypes hrest⟩
    cases a with
    | plain B => exact ha
    | recur Θ idx =>
      obtain ⟨hΘ, hbody⟩ := ClosedN.pis_inv ha
      obtain ⟨-, hidx⟩ := ClosedN.mkApp_inv hbody
      exact ⟨hΘ, fun s hs ↦ by
        simpa [Nat.add_assoc] using hidx s (List.mem_append_right _ hs)⟩

theorem familyType_closed (hd : d.Closed) : ClosedN d.familyType 0 :=
  ClosedN.pis hd.1 (ClosedN.pis (by simpa using hd.2.1) (by simp [ClosedN]))

theorem ctorType_closed (hd : d.Closed) {c : Ctor} (hc : c ∈ d.ctors) :
    ClosedN (d.ctorType c) 0 := by
  obtain ⟨hp, -, hcs⟩ := hd
  obtain ⟨hargs, hidx⟩ := hcs c hc
  refine ClosedN.pis hp (ClosedN.pis (by simpa using d.argTypes_closed hargs) ?_)
  rw [argTypes_length]
  refine ClosedN.mkApp (by simp [self, ClosedN]) ?_
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact (varsFrom_closed _ _ a ha).mono (by omega)
  · exact (hidx a ha).mono (by omega)

theorem motiveType_closed (hd : d.Closed) : ClosedN d.motiveType d.params.length := by
  refine ClosedN.pis hd.2.1 ⟨ClosedN.mkApp (by simp [self, ClosedN]) ?_, by simp [ClosedN]⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact (varsFrom_closed _ _ a ha).mono (by omega)
  · exact (varsFrom_closed _ _ a ha).mono (by omega)

/-- The induction hypotheses of a constructor form a closed telescope over the arguments, the
motive and earlier minor premises, and the parameters. -/
theorem ihTypesFrom_closed {nC m : Nat} : ∀ {as : List CtorArg} {nearlier q : Nat},
    argsClosedFrom d.params.length nearlier as → nearlier + as.length = m →
    TeleClosed (ihTypesFrom nC as nearlier q) (q + m + nC + d.params.length)
  | [], _, _, _, _ => trivial
  | .plain _ :: rest, nearlier, q, ⟨_, hrest⟩, hm =>
    ihTypesFrom_closed (as := rest) (nearlier := nearlier + 1) (q := q) hrest
      (by simp at hm; omega)
  | .recur Θ idx :: rest, nearlier, q, ⟨⟨hΘ, hidx⟩, hrest⟩, hm => by
    have hm' : nearlier + rest.length + 1 = m := by simp at hm; omega
    set p := d.params.length
    set r := Θ.length
    simp only [ihTypesFrom]
    rw [TeleClosed.append_singleton]
    refine ⟨?_, ?_⟩
    · refine ClosedN.pis ?_ ?_
      · have h₁ : TeleClosed (liftTele nC nearlier Θ) (nearlier + p + nC) :=
          TeleClosed.liftTele hΘ
        have h₂ := TeleClosed.liftTele (n := q + rest.length + 1) (k := 0) h₁
        exact TeleClosed.mono (by omega) h₂
      · simp only [liftTele_length]
        refine ClosedN.mkApp (f := Term.bvar _) (k := r + (q + m + nC + p))
          (by simp only [ClosedN]; omega) ?_
        intro a ha
        simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha
        rcases ha with ⟨s, hs, rfl⟩ | rfl
        · have h₁ := (hidx s hs).liftN (n := nC) (j := r + nearlier)
          have h₂ := h₁.liftN (n := q + rest.length + 1) (j := r)
          exact h₂.mono (by omega)
        · refine ClosedN.mkApp (f := Term.bvar (r + q + rest.length))
            (k := r + (q + m + nC + p)) (by simp only [ClosedN]; omega) ?_
          intro a ha
          exact (varsFrom_closed 0 r a ha).mono (by omega)
    · have := ihTypesFrom_closed (nC := nC) (m := m) (q := q + 1) hrest
        (by simp at hm; omega)
      exact TeleClosed.mono (by omega) this

/-- A minor premise is closed over the earlier minor premises, the motive, and the
parameters. -/
theorem minorType_closed (hd : d.Closed) {c : Ctor} (hc : c ∈ d.ctors) (k₀ : Nat) :
    ClosedN (d.minorType c k₀) (k₀ + 1 + d.params.length) := by
  obtain ⟨-, -, hcs⟩ := hd
  obtain ⟨hargs, hidx⟩ := hcs c hc
  unfold minorType
  simp only
  refine ClosedN.pis ?_ ?_
  · have := TeleClosed.liftTele (n := k₀ + 1) (k := 0) (d.argTypes_closed hargs)
    exact TeleClosed.mono (by omega) this
  · simp only [liftTele_length, argTypes_length]
    refine ClosedN.pis ?_ ?_
    · have := d.ihTypesFrom_closed (nC := k₀ + 1) (m := c.args.length) (q := 0)
        (argsClosed.rev d.params.length hargs) (by simp)
      exact TeleClosed.mono (by omega) this
    · refine ClosedN.mkApp (f := Term.bvar _)
        (k := (ihTypesFrom (k₀ + 1) c.args.reverse 0 0).length +
          (c.args.length + (k₀ + 1 + d.params.length)))
        (by simp only [ClosedN]; omega) ?_
      intro a ha
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha
      rcases ha with ⟨t, ht, rfl⟩ | rfl
      · have h₁ := (hidx t ht).liftN (n := k₀ + 1) (j := c.args.length)
        have h₂ := h₁.liftN (n := (ihTypesFrom (k₀ + 1) c.args.reverse 0 0).length) (j := 0)
        exact h₂.mono (by omega)
      · refine ClosedN.mkApp (by simp [ClosedN]) ?_
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact (varsFrom_closed _ _ a ha).mono (by omega)
        · exact (varsFrom_closed _ _ a ha).mono (by omega)

@[simp] theorem minorsFrom_length : ∀ (cs : List Ctor) (k₀ : Nat),
    (d.minorsFrom cs k₀).length = cs.length
  | [], _ => rfl
  | _ :: cs, k₀ => by simp [minorsFrom, minorsFrom_length cs (k₀ + 1)]

theorem minorsFrom_closed (hd : d.Closed) : ∀ {cs : List Ctor} {k₀ : Nat},
    (∀ c ∈ cs, c ∈ d.ctors) → TeleClosed (d.minorsFrom cs k₀) (k₀ + 1 + d.params.length)
  | [], _, _ => trivial
  | c :: cs, k₀, hcs => by
    simp only [minorsFrom]
    rw [TeleClosed.append_singleton]
    refine ⟨d.minorType_closed hd (hcs c (by simp)) k₀, ?_⟩
    have := minorsFrom_closed hd (cs := cs) (k₀ := k₀ + 1) fun c hc ↦ hcs c (by simp [hc])
    exact TeleClosed.mono (by omega) this

/-- The type of the recursor is closed. -/
theorem recType_closed (hd : d.Closed) : ClosedN d.recType 0 := by
  unfold recType
  simp only
  refine ClosedN.pis hd.1 ⟨d.motiveType_closed hd, ?_⟩
  refine ClosedN.pis (TeleClosed.mono (by omega) (d.minorsFrom_closed hd fun _ hc ↦ hc)) ?_
  rw [minorsFrom_length]
  refine ClosedN.pis (TeleClosed.mono (by omega)
    (TeleClosed.liftTele (n := d.ctors.length + 1) (k := 0) hd.2.1)) ?_
  simp only [liftTele_length]
  refine ⟨ClosedN.mkApp (by simp [self, ClosedN]) ?_,
    ClosedN.mkApp (by simp only [ClosedN]; omega) ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (varsFrom_closed _ _ a ha).mono (by omega)
    · exact (varsFrom_closed _ _ a ha).mono (by omega)
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (varsFrom_closed _ _ a ha).mono (by omega)
    · simp only [List.mem_singleton] at ha
      subst ha
      simp [ClosedN]

/-! ### Forced fields -/

/-- The index position that forces the `l`-th field of the constructor `c`, in application
order: the first result index that erases to the field's variable, provided that the field's
type, read over all the fields, erases to the type of that index at the result indices before
it. Rule `ι` reads a forced field off the corresponding index argument of the recursor, so that
its right-hand side reads only what its left-hand side fixes (`def:mltt-recursor`). -/
def forcedIndex (c : Ctor) (l : Nat) : Option Nat :=
  (List.range c.indices.length).find? fun i ↦
    decide ((c.indices.getD i (sort .zero)).erase = bvar (c.args.length - 1 - l)) &&
      decide (((d.argType l (c.args.getD (c.args.length - 1 - l) (.plain (sort .zero)))).liftN
          (c.args.length - l) 0).erase =
        (((d.indices.getD (d.indices.length - 1 - i) (sort .zero)).liftN c.args.length i).instRev
          (c.indices.take i)).erase)

/-- The `l`-th field `a` of a constructor term as Rule `ι` reads it, at the index arguments `is`
of the redex: the index argument at its forcing position, or the field itself. -/
def forceField (c : Ctor) (is : List Term) (l : Nat) (a : Term) : Term :=
  match d.forcedIndex c l with
  | some i => is.getD i a
  | none => a

/-- The fields of a constructor term from the `l`-th on, as Rule `ι` reads them. -/
def forceFieldsFrom (c : Ctor) (is : List Term) : Nat → List Term → List Term
  | _, [] => []
  | l, a :: as => d.forceField c is l a :: forceFieldsFrom c is (l + 1) as

/-- The fields of a constructor term as Rule `ι` reads them. -/
def forceFields (c : Ctor) (is as : List Term) : List Term :=
  d.forceFieldsFrom c is 0 as

@[simp] theorem forceFieldsFrom_length (c : Ctor) (is : List Term) :
    ∀ (l : Nat) (as : List Term), (d.forceFieldsFrom c is l as).length = as.length
  | _, [] => rfl
  | l, _ :: as => by simp [forceFieldsFrom, forceFieldsFrom_length c is (l + 1) as]

@[simp] theorem forceFields_length (c : Ctor) (is as : List Term) :
    (d.forceFields c is as).length = as.length :=
  d.forceFieldsFrom_length c is 0 as

theorem forceFieldsFrom_getElem (c : Ctor) (is : List Term) :
    ∀ (l : Nat) (as : List Term) (j : Nat) (hj : j < as.length),
      (d.forceFieldsFrom c is l as)[j]'(by simpa using hj) = d.forceField c is (l + j) as[j]
  | _, [], _, hj => absurd hj (Nat.not_lt_zero _)
  | l, _ :: _, 0, _ => rfl
  | l, _ :: as, j + 1, hj => by
    simp only [forceFieldsFrom, List.getElem_cons_succ]
    rw [forceFieldsFrom_getElem c is (l + 1) as j (by simpa using hj), Nat.add_right_comm,
      Nat.add_assoc]

theorem forceFields_getElem (c : Ctor) (is as : List Term) (j : Nat) (hj : j < as.length) :
    (d.forceFields c is as)[j]'(by simpa using hj) = d.forceField c is j as[j] := by
  have h := d.forceFieldsFrom_getElem c is 0 as j hj
  rw [Nat.zero_add] at h
  exact h

theorem forceField_map (c : Ctor) (F : Term → Term) (is : List Term) (l : Nat) (a : Term) :
    F (d.forceField c is l a) = d.forceField c (is.map F) l (F a) := by
  unfold forceField
  split
  · exact (List.getD_map is a F).symm
  · rfl

theorem forceFieldsFrom_map (c : Ctor) (F : Term → Term) (is : List Term) :
    ∀ (l : Nat) (as : List Term),
      (d.forceFieldsFrom c is l as).map F = d.forceFieldsFrom c (is.map F) l (as.map F)
  | _, [] => rfl
  | l, a :: as => by
    simp only [forceFieldsFrom, List.map_cons, d.forceField_map c F is l a,
      forceFieldsFrom_map c F is (l + 1) as]

theorem forceFields_map (c : Ctor) (F : Term → Term) (is as : List Term) :
    (d.forceFields c is as).map F = d.forceFields c (is.map F) (as.map F) :=
  d.forceFieldsFrom_map c F is 0 as

theorem forceField_pointwise {R : Term → Term → Prop} (c : Ctor) {is is' : List Term}
    (his : Pointwise R is is') (l : Nat) {a a' : Term} (ha : R a a') :
    R (d.forceField c is l a) (d.forceField c is' l a') := by
  obtain ⟨hlen, hall⟩ := his
  unfold forceField
  split
  · rename_i i _
    by_cases hi : i < is.length
    · rw [List.getD_eq_getElem is a hi, List.getD_eq_getElem is' a' (hlen ▸ hi)]
      exact hall i hi
    · rw [List.getD_eq_default is a (by omega), List.getD_eq_default is' a' (by omega)]
      exact ha
  · exact ha

theorem forceFieldsFrom_pointwise {R : Term → Term → Prop} (c : Ctor) {is is' : List Term}
    (his : Pointwise R is is') : ∀ (l : Nat) {as as' : List Term}, Pointwise R as as' →
      Pointwise R (d.forceFieldsFrom c is l as) (d.forceFieldsFrom c is' l as')
  | _, [], as', h => by
    obtain ⟨hlen, -⟩ := h
    cases as' with
    | nil => exact Pointwise.nil
    | cons _ _ => simp at hlen
  | l, a :: as, _, h => by
    obtain ⟨a', as', rfl, ha, h'⟩ := h.cons_inv
    exact Pointwise.cons (d.forceField_pointwise c his l ha)
      (forceFieldsFrom_pointwise c his (l + 1) h')

theorem forceFields_pointwise {R : Term → Term → Prop} (c : Ctor) {is is' as as' : List Term}
    (his : Pointwise R is is') (has : Pointwise R as as') :
    Pointwise R (d.forceFields c is as) (d.forceFields c is' as') :=
  d.forceFieldsFrom_pointwise c his 0 has

/-- A forcing position is a result index that erases to the field's variable, with the field's
type erasing to the type of that index at the earlier result indices. -/
theorem forcedIndex_spec {c : Ctor} {l i : Nat} (h : d.forcedIndex c l = some i) :
    i < c.indices.length ∧
      (c.indices.getD i (sort .zero)).erase = bvar (c.args.length - 1 - l) ∧
      ((d.argType l (c.args.getD (c.args.length - 1 - l) (.plain (sort .zero)))).liftN
          (c.args.length - l) 0).erase =
        (((d.indices.getD (d.indices.length - 1 - i) (sort .zero)).liftN c.args.length i).instRev
          (c.indices.take i)).erase := by
  unfold forcedIndex at h
  have hmem := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨List.mem_range.mp hmem, hp.1, hp.2⟩

/-! ### The rule relation -/

/-- The arguments of a redex of the recursor: the parameters, the motive, the minor premises,
the indices, and the constructor term. -/
def redexArgs (ps : List Term) (C : Term) (ms is : List Term) (last : Term) : List Term :=
  ps ++ C :: ms ++ is ++ [last]

/-- The `ι`-rule relation of a declaration (Rule `ι`, `def:mltt-recursor`): the recursor at
levels `ls`, applied to parameters, a motive, one minor premise per constructor, indices, and a
constructor term `c_k p̄' ā`, rewrites to the template of `c_k` at the levels `ls`, instantiated
by the parameters, the motive, the minor premises, and the fields `ā` as the rule reads them,
each forced field replaced by its index argument (`forceFields`). The index arguments and the
parameter arguments of the constructor term are matched as variables. -/
def iotaR (t u : Term) : Prop :=
  ∃ (ls : List Level) (k₀ : Nat) (hk : k₀ < d.ctors.length) (ps : List Term) (C : Term)
    (ms is : List Term) (ls' : List Level) (ps' as : List Term),
    ls.length = d.recLevels ∧ ps.length = d.params.length ∧ ms.length = d.ctors.length ∧
    is.length = d.indices.length ∧ ps'.length = d.params.length ∧
    as.length = (d.ctors[k₀]'hk).args.length ∧
    t = mkApp (const d.recName ls)
      (redexArgs ps C ms is (mkApp (const (d.ctors[k₀]'hk).name ls') (ps' ++ as))) ∧
    u = ((d.template (d.ctors[k₀]'hk) k₀).instL ls).instRev
      (ps ++ C :: ms ++ d.forceFields (d.ctors[k₀]'hk) is as)

theorem redexArgs_length (ps : List Term) (C : Term) (ms is : List Term) (last : Term) :
    (redexArgs ps C ms is last).length = ps.length + 1 + ms.length + is.length + 1 := by
  simp [redexArgs]; omega

/-- A redex is an application of the recursor at its arity. -/
theorem iotaR_shape {t u : Term} (h : d.iotaR t u) :
    ∃ ls args, t = mkApp (const d.recName ls) args ∧ args.length = d.recArity := by
  obtain ⟨ls, k₀, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, -, -, rfl, -⟩ := h
  exact ⟨ls, _, rfl, by rw [redexArgs_length, hps, hms, his]; rfl⟩

/-- Splitting the arguments of a redex by their lengths. -/
theorem redexArgs_inj {ps ps₂ : List Term} {C C₂ : Term} {ms ms₂ is is₂ : List Term}
    {last last₂ : Term} (h : redexArgs ps C ms is last = redexArgs ps₂ C₂ ms₂ is₂ last₂)
    (hps : ps.length = ps₂.length) (his : is.length = is₂.length) :
    ps = ps₂ ∧ C = C₂ ∧ ms = ms₂ ∧ is = is₂ ∧ last = last₂ := by
  unfold redexArgs at h
  obtain ⟨h₁, hlast⟩ := List.append_inj' h rfl
  obtain ⟨h₂, his'⟩ := List.append_inj' h₁ his
  obtain ⟨hps', h₃⟩ := List.append_inj h₂ hps
  obtain ⟨hC, hms'⟩ := List.cons.inj h₃
  exact ⟨hps', hC, hms', his', (List.cons.inj hlast).1⟩

/-- Each redex has one reduct, when the constructors have distinct names. -/
theorem iotaR_det (hd : d.NamesDistinct) {t u u' : Term} (h : d.iotaR t u) (h' : d.iotaR t u') :
    u = u' := by
  obtain ⟨ls, k₀, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, hps', has, rfl, rfl⟩ := h
  obtain ⟨ls₂, k₂, hk₂, ps₂, C₂, ms₂, is₂, ls₂', ps₂', as₂, hls₂, hps₂, -, his₂, hps₂',
    has₂, heq, rfl⟩ := h'
  obtain ⟨-, rfl, hargs⟩ := mkApp_const_inj heq
  obtain ⟨rfl, rfl, rfl, rfl, hlast⟩ :=
    redexArgs_inj hargs (hps.trans hps₂.symm) (his.trans his₂.symm)
  obtain ⟨hname, rfl, hfields⟩ := mkApp_const_inj hlast
  have hnodup : (d.ctors.map Ctor.name).Nodup := by
    have := hd
    simp only [NamesDistinct, names, List.nodup_cons] at this
    exact this.2.2
  have hk' : k₀ = k₂ := by
    have hname' : (d.ctors.map Ctor.name)[k₀]'(by simpa using hk) =
        (d.ctors.map Ctor.name)[k₂]'(by simpa using hk₂) := by
      simpa [List.getElem_map] using hname
    exact (List.Nodup.getElem_inj_iff hnodup).mp hname'
  subst hk'
  obtain ⟨rfl, rfl⟩ := List.append_inj hfields (hps'.trans hps₂'.symm)
  rfl

theorem redexArgs_map (F : Term → Term) (ps : List Term) (C : Term) (ms is : List Term)
    (last : Term) : (redexArgs ps C ms is last).map F =
      redexArgs (ps.map F) (F C) (ms.map F) (is.map F) (F last) := by
  simp [redexArgs]

/-- The length of the arguments of a template's instance is the pattern length. -/
theorem patternLength_eq {k₀ : Nat} (hk : k₀ < d.ctors.length) {ps : List Term} {C : Term}
    {ms as : List Term} (hps : ps.length = d.params.length) (hms : ms.length = d.ctors.length)
    (has : as.length = (d.ctors[k₀]'hk).args.length) :
    (ps ++ C :: ms ++ as).length = d.patternLength (d.ctors[k₀]'hk) := by
  simp [patternLength, hps, hms, has]
  omega

/-- The template at the levels of a redex is closed in the pattern context. -/
theorem template_instL_closed (hd : d.Closed) {k₀ : Nat} (hk : k₀ < d.ctors.length)
    (ls : List Level) :
    ClosedN ((d.template (d.ctors[k₀]'hk) k₀).instL ls) (d.patternLength (d.ctors[k₀]'hk)) :=
  (d.template_closed hd (List.getElem_mem hk) k₀).instL

/-- Closure under lifting. -/
theorem iotaR_liftN (hd : d.Closed) (n k : Nat) {t u : Term} (h : d.iotaR t u) :
    d.iotaR (t.liftN n k) (u.liftN n k) := by
  obtain ⟨ls, k₀, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, hps', has, rfl, rfl⟩ := h
  refine ⟨ls, k₀, hk, ps.map (liftN n · k), C.liftN n k, ms.map (liftN n · k),
    is.map (liftN n · k), ls', ps'.map (liftN n · k), as.map (liftN n · k), hls, by simp [hps],
    by simp [hms], by simp [his], by simp [hps'], by simp [has], ?_, ?_⟩
  · rw [mkApp_liftN, redexArgs_map, mkApp_liftN, List.map_append]
    rfl
  · rw [instRev_liftN_of_closed]
    · simp [List.map_append, List.map_cons, forceFields_map]
    · rw [d.patternLength_eq hk hps hms (by rw [forceFields_length]; exact has)]
      exact d.template_instL_closed hd hk ls

/-- Closure under substitution. -/
theorem iotaR_inst (hd : d.Closed) (e : Term) (k : Nat) {t u : Term} (h : d.iotaR t u) :
    d.iotaR (t.inst e k) (u.inst e k) := by
  obtain ⟨ls, k₀, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, hps', has, rfl, rfl⟩ := h
  refine ⟨ls, k₀, hk, ps.map (inst · e k), C.inst e k, ms.map (inst · e k),
    is.map (inst · e k), ls', ps'.map (inst · e k), as.map (inst · e k), hls, by simp [hps],
    by simp [hms], by simp [his], by simp [hps'], by simp [has], ?_, ?_⟩
  · rw [mkApp_inst, redexArgs_map, mkApp_inst, List.map_append]
    rfl
  · rw [instRev_inst_of_closed]
    · simp [List.map_append, List.map_cons, forceFields_map]
    · rw [d.patternLength_eq hk hps hms (by rw [forceFields_length]; exact has)]
      exact d.template_instL_closed hd hk ls

/-- Closure under level substitution. -/
theorem iotaR_instL (ls₂ : List Level) {t u : Term} (h : d.iotaR t u) :
    d.iotaR (t.instL ls₂) (u.instL ls₂) := by
  obtain ⟨ls, k₀, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, hps', has, rfl, rfl⟩ := h
  refine ⟨ls.map (Level.inst ls₂), k₀, hk, ps.map (instL ls₂), C.instL ls₂, ms.map (instL ls₂),
    is.map (instL ls₂), ls'.map (Level.inst ls₂), ps'.map (instL ls₂), as.map (instL ls₂),
    by simp [hls], by simp [hps], by simp [hms], by simp [his], by simp [hps'], by simp [has],
    ?_, ?_⟩
  · rw [mkApp_instL, redexArgs_map, mkApp_instL, List.map_append]
    rfl
  · rw [instRev_instL, instL_instL]
    simp [List.map_append, List.map_cons, forceFields_map]

end IndDecl

namespace RuleSet

variable {S : RuleSet}

/-- A parallel reduct of an application of a constant that carries no rules is an
application of the constant to parallel reducts of the arguments. -/
theorem Par.spine_none {c : Name} (hc : S.arity c = none) {ls : List Level} :
    ∀ {as : List Term} {t₂ : Term}, S.Par (mkApp (Term.const c ls) as) t₂ →
    ∃ as', t₂ = mkApp (Term.const c ls) as' ∧ S.ParArgs as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro t₂ h
    rcases Par.const_inv h with rfl | hR
    · exact ⟨[], rfl, ParArgs.refl _⟩
    · obtain ⟨_, _, _, heq', har⟩ := S.shape hR
      obtain ⟨rfl, -, -⟩ := mkApp_const_inj (args := []) heq'
      rw [hc] at har
      cases har
  | append_singleton as a ih =>
    intro t₂ h
    rw [mkApp_concat] at h
    rcases Par.app_inv h with ⟨f', a', rfl, hf, ha⟩ | ⟨A, b, b', a', hlam, -, -, -⟩ |
      ⟨c', ls', as₀, args', heq, -, hR⟩
    · obtain ⟨as', rfl, has⟩ := ih hf
      exact ⟨as' ++ [a'], (mkApp_concat _ _ _).symm, has.append_singleton ha⟩
    · exact absurd hlam mkApp_const_ne_lam
    · obtain ⟨rfl, -, -⟩ := mkApp_const_inj heq
      obtain ⟨_, _, _, heq', har⟩ := S.shape hR
      obtain ⟨rfl, -, -⟩ := mkApp_const_inj heq'
      rw [hc] at har
      cases har

end RuleSet

namespace IndDecl

variable (d : IndDecl)

/-- Stability of the `ι`-rules with respect to the parallel reduction of a rule set in which
the constructors carry no rules: the arguments of a redex reduce in parallel to the arguments of
a redex, and the reducts are parallel reducts, since the right-hand side is an instance of the
template under the arguments. -/
theorem iotaR_stable_wrt {S : RuleSet} (hc : ∀ c ∈ d.ctors, S.arity c.name = none)
    {ls : List Level} {args args' : List Term} {u : Term}
    (h : d.iotaR (mkApp (const d.recName ls) args) u) (hargs : S.ParArgs args args') :
    ∃ u', d.iotaR (mkApp (const d.recName ls) args') u' ∧ S.Par u u' := by
  obtain ⟨ls₀, k₀, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, hps', has, heq, rfl⟩ := h
  obtain ⟨-, rfl, rfl⟩ := mkApp_const_inj heq
  unfold redexArgs at hargs
  obtain ⟨m₁, m₂, rfl, h₁, h₂⟩ := Pointwise.of_append hargs
  obtain ⟨last', rfl, hlast⟩ := Pointwise.singleton_inv h₂
  obtain ⟨m₁₁, is', rfl, h₁₁, his'⟩ := Pointwise.of_append h₁
  obtain ⟨ps₁, m₁₂, rfl, hps₁, h₁₂⟩ := Pointwise.of_append h₁₁
  obtain ⟨C', ms', rfl, hC, hms'⟩ := Pointwise.cons_inv h₁₂
  obtain ⟨fields', rfl, hfields⟩ := RuleSet.Par.spine_none (hc _ (List.getElem_mem hk)) hlast
  obtain ⟨ps₂, as', rfl, hps₂, has'⟩ := Pointwise.of_append hfields
  refine ⟨_, ⟨ls, k₀, hk, ps₁, C', ms', is', ls', ps₂, as', hls,
    hps₁.length_eq.symm.trans hps, hms'.length_eq.symm.trans hms, his'.length_eq.symm.trans his,
    hps₂.length_eq.symm.trans hps', has'.length_eq.symm.trans has, rfl, rfl⟩, ?_⟩
  obtain ⟨hlen, hall⟩ := Pointwise.append (R := S.Par) (d.forceFields_pointwise _ his' has')
    (Pointwise.append (Pointwise.cons hC hms') hps₁)
  exact RuleSet.Par.instRev (RuleSet.Par.refl _) hlen hall

/-- The `ι`-rules commute with level equivalence. -/
theorem iotaR_levelCompat {t t' u : Term} (h : d.iotaR t u) (ht : LEquiv t t') :
    ∃ u', d.iotaR t' u' ∧ LEquiv u u' := by
  obtain ⟨ls, k₀, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, hps', has, rfl, rfl⟩ := h
  obtain ⟨ls₂, args', rfl, hls₂, hargs⟩ := LEquiv.mkApp_const_inv ht
  unfold redexArgs at hargs
  obtain ⟨m₁, m₂, rfl, h₁, h₂⟩ := Pointwise.of_append hargs
  obtain ⟨last', rfl, hlast⟩ := Pointwise.singleton_inv h₂
  obtain ⟨m₁₁, is', rfl, h₁₁, his'⟩ := Pointwise.of_append h₁
  obtain ⟨ps₁, m₁₂, rfl, hps₁, h₁₂⟩ := Pointwise.of_append h₁₁
  obtain ⟨C', ms', rfl, hC, hms'⟩ := Pointwise.cons_inv h₁₂
  obtain ⟨ls₂', fields', rfl, -, hfields⟩ := LEquiv.mkApp_const_inv hlast
  obtain ⟨ps₂, as', rfl, hps₂, has'⟩ := Pointwise.of_append hfields
  refine ⟨_, ⟨ls₂, k₀, hk, ps₁, C', ms', is', ls₂', ps₂, as', hls₂.length_eq.symm.trans hls,
    hps₁.length_eq.symm.trans hps, hms'.length_eq.symm.trans hms, his'.length_eq.symm.trans his,
    hps₂.length_eq.symm.trans hps', has'.length_eq.symm.trans has, rfl, rfl⟩, ?_⟩
  obtain ⟨hlen, hall⟩ := Pointwise.append (R := LEquiv) (d.forceFields_pointwise _ his' has')
    (Pointwise.append (Pointwise.cons hC hms') hps₁)
  exact LEquiv.instRev (LEquiv.instL_congr_subst hls₂ _) hlen hall

end IndDecl

end Eigenius
