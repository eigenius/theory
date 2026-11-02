module

public import EigeniusTheory.Institutions.KernelSign
public import EigeniusTheory.TypeTheory.SConsistency

/-!
# Conservativity of the justification extension

Chapter 3, Section 3.11 (`thm:jl-conservative`) and Section 3.3 (`thm:jl-nonfactive`), over the
kernel of Chapter 2.

The extension `K_JB` of the kernel theory adds the constant `JB` and the decision rules of
`def:jl-jb`, which are axioms at closed data; a derivation uses finitely many of them, so it is a
derivation over the environment extended by `JB` and finitely many axioms. The chapter's proof
replaces `JB` by a term `J` of the kernel theory that satisfies these axioms. The replacement is a
signature morphism of Chapter 4 from the extended environment to the environment
(`KSigMor.interpAx`): it interprets each new constant by a closed term of the environment, `JB`
by `J` and each axiom by its proof at `J`, and fixes the other constants. The rules of the
extended environment are those of the environment (`Env.rules_append_ax`), and since the new
names are fresh for it, the morphism fixes them (`Env.rules_mapC`). The translation lemma then
gives a derivation over the environment of every judgment that mentions no new name
(`HasType.conservative`). With the consistency theorem of Chapter 2, the extension of an
environment without axioms that the kernel checks is consistent, relative to a chain of
Grothendieck universes (`HasType.consistency_conservative`). Non-factivity follows: a proposition
that mentions no new name and has no closed proof in the environment has none in the extension
(`HasType.not_ext_of_not`), so a proof of `JB(λ, ⌜P₀⌝) ⇒ P₀`, applied to the decision axiom,
cannot exist (`HasType.nonfactive`), nor a term of `Π j c. JB(j, c) ⇒ Dec(c)` with
`Dec(⌜P₀⌝) ≡ P₀` (`HasType.nonfactive_pi`).

Here `J` and the proofs of the decision axioms are the interpretation `val` of the theorems,
with their typings as hypotheses; `KernelJ` constructs them for the kernel of `Bool`, `Nat`,
`Code`, and `JTerm`, where `J` is a Boolean decision, and discharges the hypotheses.
-/

@[expose] public section

namespace Eigenius

universe u

open Term

/-- The names an environment binds. -/
def Env.boundNames (ext : Env) : List Name :=
  ext.flatMap Decl.names

section

variable {E ext : Env}

/-- In an extension by axioms, a name the environment binds is found there, and any other name
is found among the axioms. -/
theorem Env.find?_append_ax (hax : ∀ d ∈ ext, ∃ c n A, d = .ax c n A) {c : Name} {d : Decl}
    (h : (E ++ ext).find? c = some d) :
    E.find? c = some d ∨ (E.find? c = none ∧ d ∈ ext ∧ ∃ n A, d = .ax c n A) := by
  unfold Env.find? at h ⊢
  rw [List.find?_append] at h
  cases hE : List.find? (fun d ↦ decide (c ∈ d.names)) E with
  | some d' =>
    rw [hE, Option.some_or] at h
    exact Or.inl (by rw [h])
  | none =>
    rw [hE, Option.none_or] at h
    have hmem := List.mem_of_find?_eq_some h
    have hc := List.find?_some h
    obtain ⟨c', n, A, rfl⟩ := hax d hmem
    simp only [Decl.names, List.mem_singleton, decide_eq_true_eq] at hc
    exact Or.inr ⟨rfl, hmem, n, A, by rw [hc]⟩

/-- An extension by axioms keeps the types of the names the environment binds. -/
theorem Env.type?_append_of_find? {c : Name} (h : E.find? c ≠ none) :
    (E ++ ext).type? c = E.type? c := by
  unfold Env.type? Env.find?
  rw [List.find?_append]
  cases hE : List.find? (fun d ↦ decide (c ∈ d.names)) E with
  | some d => rfl
  | none => exact absurd hE (by simpa [Env.find?] using h)

/-- An extension by axioms adds no rules. -/
theorem Env.rules_append_ax (hax : ∀ d ∈ ext, ∃ c n A, d = .ax c n A) {t u : Term}
    (h : (E ++ ext).rules.R t u) : E.rules.R t u := by
  rcases h with ⟨c, ls, body, hb, hbc, rfl, rfl⟩ | ⟨d, hin, hdc, hdist, hι⟩
  · refine Or.inl ⟨c, ls, body, ?_, hbc, rfl, rfl⟩
    unfold Env.body? at hb ⊢
    obtain ⟨d, hd, hbd⟩ := Option.bind_eq_some_iff.mp hb
    rcases Env.find?_append_ax hax hd with hd' | ⟨-, -, n, A, rfl⟩
    · rw [hd']
      exact hbd
    · simp [Decl.bodyOf?] at hbd
  · refine Or.inr ⟨d, ?_, hdc, hdist, hι⟩
    have key : ∀ c, (E ++ ext).find? c = some (.ind d) → E.find? c = some (.ind d) :=
      fun c h ↦ by
        rcases Env.find?_append_ax hax h with h' | ⟨-, -, n, A, h'⟩
        · exact h'
        · cases h'
    exact ⟨key _ hin.1, key _ hin.2.1, fun k hk ↦ key _ (hin.2.2 k hk)⟩

end

/-- The assignment that interprets the names an extension binds by `val` and fixes the other
constants. -/
def interpMap (ext : Env) (val : Name → Term) (c : Name) (ls : List Level) : Term :=
  if c ∈ ext.boundNames then val c else const c ls

theorem interpMap_of_not {ext : Env} {val : Name → Term} {c : Name} (h : c ∉ ext.boundNames)
    (ls : List Level) : interpMap ext val c ls = const c ls := by
  simp [interpMap, h]

theorem interpMap_of_mem {ext : Env} {val : Name → Term} {c : Name} (h : c ∈ ext.boundNames)
    (ls : List Level) : interpMap ext val c ls = val c := by
  simp [interpMap, h]

/-- The assignment commutes with level instantiation when the interpretations have no level
parameters. -/
theorem interpMap_nat {ext : Env} {val : Name → Term}
    (hlvl : ∀ c ∈ ext.boundNames, ∀ ls, (val c).instL ls = val c) (c : Name)
    (ls ls' : List Level) :
    interpMap ext val c (ls.map (Level.inst ls')) = (interpMap ext val c ls).instL ls' := by
  by_cases h : c ∈ ext.boundNames
  · rw [interpMap_of_mem h, interpMap_of_mem h, hlvl c h]
  · rw [interpMap_of_not h, interpMap_of_not h]
    rfl

/-- The images are closed when the interpretations are. -/
theorem interpMap_closed {ext : Env} {val : Name → Term}
    (hcl : ∀ c ∈ ext.boundNames, (val c).Closed) (c : Name) (ls : List Level) :
    (interpMap ext val c ls).Closed := by
  by_cases h : c ∈ ext.boundNames
  · rw [interpMap_of_mem h]
    exact hcl c h
  · rw [interpMap_of_not h]
    trivial

section

variable {E ext : Env} (hW : E.WF) (hax : ∀ d ∈ ext, ∃ c A, d = .ax c 0 A)
  (hF : E.FreshFor (· ∈ ext.boundNames)) (val : Name → Term)
  (hcl : ∀ c ∈ ext.boundNames, (val c).Closed)
  (hlvl : ∀ c ∈ ext.boundNames, ∀ ls, (val c).instL ls = val c)
  (hval : ∀ {c A}, (E ++ ext).type? c = some (0, A) → c ∈ ext.boundNames →
    HasType E E.rules 0 [] (val c) (A.mapC (interpMap ext val)))

include hax hF hcl hlvl hval in
/-- The signature morphism of an extension by axioms that interprets each new constant `c` by a
closed term `val c` of the environment, at the type that its declaration gives under the
interpretation, and fixes the other constants (Proposition `thm:jl-conservative`). -/
def KSigMor.interpAx : KSigMor (E ++ ext) E where
  map := interpMap ext val
  closed := interpMap_closed hcl
  nat := interpMap_nat hlvl
  lequiv c ls ls' h := by
    by_cases hc : c ∈ ext.boundNames
    · rw [interpMap_of_mem hc, interpMap_of_mem hc]
      exact LEquiv.refl _
    · rw [interpMap_of_not hc, interpMap_of_not hc]
      exact .const c h
  type := fun {c n A} hc {U ls} hlen hls ↦ by
    have hax' : ∀ d ∈ ext, ∃ c n A, d = .ax c n A := fun d hd ↦
      let ⟨c, A, h⟩ := hax d hd; ⟨c, 0, A, h⟩
    cases hEc : E.find? c with
    | some d₀ =>
      have hne : E.find? c ≠ none := by rw [hEc]; simp
      have hEt : E.type? c = some (n, A) := by rwa [← Env.type?_append_of_find? hne]
      have hcX : c ∉ ext.boundNames := fun hX ↦ hne (hF.unbound c hX)
      rw [interpMap_of_not hcX, Term.mapC_eq_self (fun c' ls' h ↦ interpMap_of_not h ls')
        fun x hm ↦ hF.type hEt x (Term.mentions_instL.mp hm)]
      exact .const .empty hEt hlen hls
    | none =>
      have hfind : ∃ d, (E ++ ext).find? c = some d := by
        unfold Env.type? at hc
        obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp hc
        exact ⟨d, hd⟩
      obtain ⟨d, hd⟩ := hfind
      rcases Env.find?_append_ax hax' hd with hd' | ⟨-, hmem, n', A', rfl⟩
      · rw [hEc] at hd'
        cases hd'
      · have hcX : c ∈ ext.boundNames :=
          List.mem_flatMap.mpr ⟨_, hmem, by simp [Decl.names]⟩
        have hn : n' = 0 := by
          obtain ⟨c'', A'', h''⟩ := hax _ hmem
          cases h''
          rfl
        subst hn
        have hty : (E ++ ext).type? c = some (0, A') := by
          simp [Env.type?, hd, Decl.typeOf?]
        rw [hty] at hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
        obtain rfl : ls = [] := List.eq_nil_of_length_eq_zero hlen
        have h := Derivable.instL (U' := U) (ls := []) (fun _ h ↦ by cases h) (hval hty hcX)
        dsimp only [Judgment.instL] at h
        rw [hlvl c hcX, ← Term.mapC_instL (interpMap_nat hlvl)] at h
        rw [interpMap_of_mem hcX]
        exact h
  rules h := by
    have hax' : ∀ d ∈ ext, ∃ c n A, d = .ax c n A := fun d hd ↦
      let ⟨c, A, h⟩ := hax d hd; ⟨c, 0, A, h⟩
    exact RuleSet.DefEq.of_red (.rule (Env.rules_mapC hF (fun c ls h ↦ interpMap_of_not h ls)
      (interpMap_closed hcl) (Env.rules_append_ax hax' h)))
  kg ls h := by
    have hax' : ∀ d ∈ ext, ∃ c n A, d = .ax c n A := fun d hd ↦
      let ⟨c, A, h⟩ := hax d hd; ⟨c, 0, A, h⟩
    rcases Env.find?_append_ax hax' h with h' | ⟨-, -, n, A, h'⟩
    · exact interpMap_of_not (fun hX ↦ by rw [hF.unbound _ hX] at h'; cases h') ls
    · cases h'
  kgLe c k h := by
    have hax' : ∀ d ∈ ext, ∃ c n A, d = .ax c n A := fun d hd ↦
      let ⟨c, A, h⟩ := hax d hd; ⟨c, 0, A, h⟩
    rcases Env.find?_append_ax hax' h with h' | ⟨-, -, n, A, h'⟩
    · exact ⟨h', Env.arity_kg h'⟩
    · cases h'

include hW hax hF hcl hlvl hval in
/-- Proposition `thm:jl-conservative`: a judgment of an extension by axioms that an
interpretation in the environment satisfies, about a term of a type that mentions no new name,
holds in the environment, with the new constants of the term interpreted. -/
theorem HasType.conservative {U : Nat} {t φ : Term}
    (h : HasType (E ++ ext) (E ++ ext).rules U [] t φ)
    (hφ : ∀ c, Mentions c φ → c ∉ ext.boundNames) :
    HasType E E.rules U [] (t.mapC (interpMap ext val)) φ := by
  have h' := Derivable.mapC (KSigMor.interpAx hax hF val hcl hlvl hval) hW.closedTypes h
  have hφ' : φ.mapC (interpMap ext val) = φ :=
    Term.mapC_eq_self (fun c ls hc ↦ interpMap_of_not hc ls) hφ
  change Derivable E E.rules U (.typ [] (t.mapC (interpMap ext val)) (φ.mapC (interpMap ext val)))
    at h'
  rwa [hφ'] at h'

include hW hax hF hcl hlvl hval in
/-- A proposition that mentions no new name and has no closed proof in the environment has none
in the extension. -/
theorem HasType.not_ext_of_not {U : Nat} {P₀ : Term}
    (hnew : ∀ c, Mentions c P₀ → c ∉ ext.boundNames) (hP : ∀ t, ¬ HasType E E.rules U [] t P₀)
    (t : Term) : ¬ HasType (E ++ ext) (E ++ ext).rules U [] t P₀ := fun h ↦
  hP _ (HasType.conservative hW hax hF val hcl hlvl hval h hnew)

include hW hax hF hcl hlvl hval in
/-- Theorem `thm:jl-nonfactive`, over the kernel of Chapter 2: if `φ₀` has a closed proof `p` in
the extension, as `JB(λ, ⌜P₀⌝)` has the decision axiom, and the closed proposition `P₀` mentions
no new name and has no closed proof in the environment, then `φ₀ ⇒ P₀` has no closed proof in the
extension. -/
theorem HasType.nonfactive {U : Nat} {φ₀ P₀ p : Term}
    (hp : HasType (E ++ ext) (E ++ ext).rules U [] p φ₀) (hP₀ : P₀.Closed)
    (hnew : ∀ c, Mentions c P₀ → c ∉ ext.boundNames) (hP : ∀ t, ¬ HasType E E.rules U [] t P₀)
    (f : Term) : ¬ HasType (E ++ ext) (E ++ ext).rules U [] f (pi φ₀ P₀) := fun hf ↦ by
  have h := Derivable.piE hf hp
  rw [ClosedN.instN_eq hP₀ (Nat.zero_le _)] at h
  exact HasType.not_ext_of_not hW hax hF val hcl hlvl hval hnew hP _ h

include hW hax hF hcl hlvl hval in
/-- Theorem `thm:jl-nonfactive`, second claim: with `JB(j₀, c₀)` proved by `p` in the extension
and `Dec(c₀) ≡ P₀` for a closed family `Dec`, no closed term has the type
`Π (j : JTerm) (c : jlCode). JB(j, c) ⇒ Dec(c)`. -/
theorem HasType.nonfactive_pi {U : Nat} {jb dec jt code j₀ c₀ P₀ p : Term} {ℓ : Level}
    (hjb : jb.Closed) (hdec : dec.Closed) (hcode : code.Closed) (hj₀ : j₀.Closed)
    (hc₀ : c₀.Closed) (hj : HasType (E ++ ext) (E ++ ext).rules U [] j₀ jt)
    (hc : HasType (E ++ ext) (E ++ ext).rules U [] c₀ code)
    (hp : HasType (E ++ ext) (E ++ ext).rules U [] p (app (app jb j₀) c₀))
    (hD : (E ++ ext).rules.DefEq (app dec c₀) P₀)
    (hP₀ty : HasType (E ++ ext) (E ++ ext).rules U [] P₀ (sort ℓ))
    (hnew : ∀ c, Mentions c P₀ → c ∉ ext.boundNames) (hP : ∀ t, ¬ HasType E E.rules U [] t P₀)
    (g : Term) :
    ¬ HasType (E ++ ext) (E ++ ext).rules U [] g
      (pi jt (pi code (pi (app (app jb (bvar 1)) (bvar 0)) (app dec (bvar 1))))) := fun hg ↦ by
  have h₁ := Derivable.piE hg hj
  simp [Term.inst, instVar, ClosedN.instN_eq hcode (Nat.zero_le _),
    ClosedN.instN_eq hjb (Nat.zero_le _), ClosedN.instN_eq hdec (Nat.zero_le _),
    ClosedN.liftN_eq hj₀ (Nat.zero_le _)] at h₁
  have h₂ := Derivable.piE h₁ hc
  simp [Term.inst, instVar, ClosedN.instN_eq hjb (Nat.zero_le _),
    ClosedN.instN_eq hdec (Nat.zero_le _), ClosedN.instN_eq hj₀ (Nat.zero_le _),
    ClosedN.liftN_eq hc₀ (Nat.zero_le _)] at h₂
  have h₃ := Derivable.piE h₂ hp
  simp [Term.inst, ClosedN.instN_eq hdec (Nat.zero_le _),
    ClosedN.instN_eq hc₀ (Nat.zero_le _)] at h₃
  exact HasType.not_ext_of_not hW hax hF val hcl hlvl hval hnew hP _ (.conv h₃ hD hP₀ty)

end

/-- Proposition `thm:jl-conservative`, the consistency of the extension: relative to a chain of
Grothendieck universes, an extension by axioms that an interpretation satisfies, of a
well-formed environment without axioms that the kernel checks, has no closed term of the type
`Π P:Prop. P`. -/
theorem HasType.consistency_conservative
    (hV : ∃ V : Nat → ZFSet.{u}, (∀ n, IsGrothendieck (V n)) ∧ ∀ n, V n ∈ V (n + 1))
    {E ext : Env} (hW : E.WF) (hKC : E.KChecked) (hnoax : ∀ c n A, Decl.ax c n A ∉ E)
    (hax : ∀ d ∈ ext, ∃ c A, d = .ax c 0 A) (hF : E.FreshFor (· ∈ ext.boundNames))
    (val : Name → Term) (hcl : ∀ c ∈ ext.boundNames, (val c).Closed)
    (hlvl : ∀ c ∈ ext.boundNames, ∀ ls, (val c).instL ls = val c)
    (hval : ∀ {c A}, (E ++ ext).type? c = some (0, A) → c ∈ ext.boundNames →
      HasType E E.rules 0 [] (val c) (A.mapC (interpMap ext val)))
    (U : Nat) (t : Term) :
    ¬ HasType (E ++ ext) (E ++ ext).rules U [] t (pi (sort .zero) (bvar 0)) := fun h ↦
  HasType.consistency_of_checked hV hW hKC hnoax U _
    (HasType.conservative hW hax hF val hcl hlvl hval h fun c hc ↦ by simp [Mentions] at hc)

end Eigenius
