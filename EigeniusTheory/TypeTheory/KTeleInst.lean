module

public import EigeniusTheory.TypeTheory.KSpine
public import EigeniusTheory.TypeTheory.IndAnnotation

/-!
# Instantiation of telescopes by annotated arguments

Chapter 2, Section 2.9.3 (`def:mltt-k0`, the convention on substitution, and
`lem:mltt-k0-annotated` (2)).

A substitution `B[a/x]` in a rule whose premise checks `a` against `A` is read as
`B[(a : A)/x]`, so that the substitution instance is typable. The same convention applies to
the simultaneous instantiation of a telescope: the arguments are annotated by the entries of
the telescope instantiated by the annotated earlier arguments (`Term.annotateArgs`). When the
telescope is well formed and the arguments check against its entries up to definitional
equality (`KArgsDefEq`), the annotations are types and the arguments check against them
(`KArgsDefEq.annotate`), so the annotated arguments infer the entries, and a judgment under
the telescope instantiates by them (`Bidir.instRevTele`): the context above the telescope and
the terms of the judgment are instantiated at their depth (`Term.instRevTele`,
`Term.instRevAt`). Abstraction over a telescope checks against the `Π`-telescope (`Chk.lams`).
-/

@[expose] public section

namespace Eigenius

open Term

/-! ### Simultaneous substitution into telescopes -/

namespace Term

/-- A telescope, innermost first, instantiated at depth `k` by `as`: each entry at the depth
of the entries below it. -/
def instRevTele (as : List Term) (k : Nat) : List Term → List Term
  | [] => []
  | B :: Θ => instRevAt B as (k + Θ.length) :: instRevTele as k Θ

@[simp] theorem instRevTele_nil (as : List Term) (k : Nat) : instRevTele as k [] = [] := rfl

@[simp] theorem instRevTele_cons (as : List Term) (k : Nat) (B : Term) (Θ : List Term) :
    instRevTele as k (B :: Θ) = instRevAt B as (k + Θ.length) :: instRevTele as k Θ := rfl

@[simp] theorem instRevTele_length (as : List Term) (k : Nat) :
    ∀ Θ : List Term, (instRevTele as k Θ).length = Θ.length
  | [] => rfl
  | _ :: Θ => by simp [instRevTele_length as k Θ]

theorem instRevTele_getElem (as : List Term) (k : Nat) :
    ∀ (Θ : List Term) (i : Nat) (hi : i < Θ.length),
    (instRevTele as k Θ)[i]'(by simp [hi]) = instRevAt Θ[i] as (k + (Θ.length - 1 - i))
  | B :: Θ, 0, _ => by simp
  | B :: Θ, i + 1, hi => by
    have hi' : i < Θ.length := by simpa using hi
    have e : (B :: Θ).length - 1 - (i + 1) = Θ.length - 1 - i := by simp; omega
    simp only [instRevTele_cons, List.getElem_cons_succ, e]
    exact instRevTele_getElem as k Θ i hi'

theorem instRevTele_append (as : List Term) (k : Nat) : ∀ (Θ₁ Θ₂ : List Term),
    instRevTele as k (Θ₁ ++ Θ₂) = instRevTele as (k + Θ₂.length) Θ₁ ++ instRevTele as k Θ₂
  | [], Θ₂ => rfl
  | B :: Θ₁, Θ₂ => by
    simp only [List.cons_append, instRevTele_cons, instRevTele_append as k Θ₁ Θ₂,
      List.length_append]
    rw [Nat.add_assoc, Nat.add_comm Θ₁.length]

@[simp] theorem instRevTele_nil_terms (k : Nat) : ∀ Θ : List Term, instRevTele [] k Θ = Θ
  | [] => rfl
  | B :: Θ => by simp [instRevTele_nil_terms k Θ]

/-- A single substitution at depth `k` into a telescope. -/
def instTeleAt (a : Term) (k : Nat) : List Term → List Term
  | [] => []
  | B :: Θ => B.inst a (k + Θ.length) :: instTeleAt a k Θ

@[simp] theorem instTeleAt_nil (a : Term) (k : Nat) : instTeleAt a k [] = [] := rfl

@[simp] theorem instTeleAt_cons (a : Term) (k : Nat) (B : Term) (Θ : List Term) :
    instTeleAt a k (B :: Θ) = B.inst a (k + Θ.length) :: instTeleAt a k Θ := rfl

@[simp] theorem instTeleAt_length (a : Term) (k : Nat) :
    ∀ Θ : List Term, (instTeleAt a k Θ).length = Θ.length
  | [] => rfl
  | _ :: Θ => by simp [instTeleAt_length a k Θ]

theorem instTeleAt_zero (a : Term) : ∀ Θ : List Term, instTeleAt a 0 Θ = instTele a Θ
  | [] => rfl
  | B :: Θ => by simp [instTeleAt_zero a Θ]

theorem instTele_append (a : Term) : ∀ (Θ₁ Θ₂ : List Term),
    instTele a (Θ₁ ++ Θ₂) = instTeleAt a Θ₂.length Θ₁ ++ instTele a Θ₂
  | [], Θ₂ => rfl
  | B :: Θ₁, Θ₂ => by
    simp only [List.cons_append, instTele_cons, instTeleAt_cons, instTele_append a Θ₁ Θ₂,
      List.length_append]
    rw [Nat.add_comm Θ₁.length]

theorem instRevTele_cons_eq (e : Term) (es : List Term) (k : Nat) : ∀ Θ : List Term,
    instRevTele (e :: es) k Θ = instRevTele es k (instTeleAt e (k + es.length) Θ)
  | [] => rfl
  | B :: Θ => by
    simp only [instRevTele_cons, instTeleAt_cons, instRevAt_cons, instTeleAt_length,
      instRevTele_cons_eq e es k Θ]
    rw [Nat.add_right_comm]

theorem instRevAt_pis (as : List Term) : ∀ (Θ : List Term) (T : Term) (k : Nat),
    instRevAt (pis Θ T) as k = pis (instRevTele as k Θ) (instRevAt T as (k + Θ.length))
  | [], T, k => by simp
  | B :: Θ, T, k => by
    rw [pis_cons, instRevAt_pis as Θ (pi B T) k, instRevAt_pi, instRevTele_cons, pis_cons,
      List.length_cons, Nat.add_assoc]

theorem instRev_pis (as : List Term) (Θ : List Term) (T : Term) :
    instRev (pis Θ T) as = pis (instRevTele as 0 Θ) (instRevAt T as Θ.length) := by
  rw [instRev_eq_instRevAt, instRevAt_pis, Nat.zero_add]

theorem instRevAt_lam : ∀ (as : List Term) (A b : Term) (k : Nat),
    instRevAt (lam A b) as k = lam (instRevAt A as k) (instRevAt b as (k + 1))
  | [], _, _, _ => rfl
  | a :: as, A, b, k => by
    simp only [instRevAt_cons, Term.inst, Nat.add_right_comm k]
    exact instRevAt_lam as _ _ k

theorem instRevAt_lams (as : List Term) : ∀ (Θ : List Term) (t : Term) (k : Nat),
    instRevAt (lams Θ t) as k = lams (instRevTele as k Θ) (instRevAt t as (k + Θ.length))
  | [], t, k => by simp
  | B :: Θ, t, k => by
    rw [lams_cons, instRevAt_lams as Θ (lam B t) k, instRevAt_lam, instRevTele_cons, lams_cons,
      List.length_cons, Nat.add_assoc]

theorem instRevAt_ann : ∀ (as : List Term) (a A : Term) (k : Nat),
    instRevAt (ann a A) as k = ann (instRevAt a as k) (instRevAt A as k)
  | [], _, _, _ => rfl
  | b :: as, a, A, k => by
    simp only [instRevAt_cons, Term.inst]
    exact instRevAt_ann as _ _ k

/-! ### Annotated arguments -/

/-- The first `i` of the arguments `as` annotated by the entries of the telescope `Θ`,
innermost first: the `j`-th argument from the outside is annotated by the `j`-th entry from
the outside instantiated by the annotated earlier arguments. -/
def annotateArgsN (Θ as : List Term) : Nat → List Term
  | 0 => []
  | i + 1 =>
      annotateArgsN Θ as i ++
        [ann (as.getD i (sort .zero))
          ((Θ.getD (Θ.length - 1 - i) (sort .zero)).instRev (annotateArgsN Θ as i))]

@[simp] theorem annotateArgsN_zero (Θ as : List Term) : annotateArgsN Θ as 0 = [] := rfl

theorem annotateArgsN_succ (Θ as : List Term) (i : Nat) :
    annotateArgsN Θ as (i + 1) = annotateArgsN Θ as i ++
      [ann (as.getD i (sort .zero))
        ((Θ.getD (Θ.length - 1 - i) (sort .zero)).instRev (annotateArgsN Θ as i))] := rfl

/-- The arguments annotated by the entries of the telescope. -/
def annotateArgs (Θ as : List Term) : List Term :=
  annotateArgsN Θ as as.length

@[simp] theorem annotateArgsN_length (Θ as : List Term) :
    ∀ i : Nat, (annotateArgsN Θ as i).length = i
  | 0 => rfl
  | i + 1 => by simp [annotateArgsN_succ, annotateArgsN_length Θ as i]

@[simp] theorem annotateArgs_length (Θ as : List Term) : (annotateArgs Θ as).length = as.length :=
  annotateArgsN_length Θ as as.length

theorem annotateArgsN_take (Θ as : List Term) :
    ∀ {i j : Nat}, j ≤ i → (annotateArgsN Θ as i).take j = annotateArgsN Θ as j
  | 0, j, h => by rw [Nat.le_zero.mp h]; rfl
  | i + 1, j, h => by
    rcases Nat.lt_or_eq_of_le h with h' | rfl
    · rw [annotateArgsN_succ, List.take_append_of_le_length (by simp; omega)]
      exact annotateArgsN_take Θ as (Nat.le_of_lt_succ h')
    · rw [List.take_of_length_le (by simp)]

theorem annotateArgs_take (Θ as : List Term) {i : Nat} (h : i ≤ as.length) :
    (annotateArgs Θ as).take i = annotateArgsN Θ as i :=
  annotateArgsN_take Θ as h

theorem annotateArgsN_getElem (Θ as : List Term) :
    ∀ (i j : Nat) (hj : j < i) (hj' : j < as.length) (hΘ : Θ.length - 1 - j < Θ.length),
    (annotateArgsN Θ as i)[j]'(by simp [hj]) =
      ann as[j] (Θ[Θ.length - 1 - j].instRev (annotateArgsN Θ as j))
  | 0, j, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | i + 1, j, hj, hj', hΘ => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · rw [List.getElem_of_eq (annotateArgsN_succ Θ as i) (by simp; omega),
        List.getElem_append_left (by simp [h])]
      exact annotateArgsN_getElem Θ as i j h hj' hΘ
    · rw [List.getElem_of_eq (annotateArgsN_succ Θ as j) (by simp),
        List.getElem_append_right (by simp)]
      simp [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hΘ]

theorem annotateArgs_getElem (Θ as : List Term) (j : Nat) (hj : j < as.length)
    (hΘ : Θ.length - 1 - j < Θ.length) :
    (annotateArgs Θ as)[j]'(by simp [hj]) =
      ann as[j] (Θ[Θ.length - 1 - j].instRev (annotateArgsN Θ as j)) :=
  annotateArgsN_getElem Θ as as.length j hj hj hΘ

theorem map_erase_annotateArgsN (Θ as : List Term) :
    ∀ {i : Nat}, i ≤ as.length → (annotateArgsN Θ as i).map erase = (as.take i).map erase
  | 0, _ => rfl
  | i + 1, h => by
    rw [annotateArgsN_succ, List.map_append, map_erase_annotateArgsN Θ as (Nat.le_of_succ_le h),
      List.take_succ_eq_append_getElem h, List.map_append]
    simp [List.getElem?_eq_getElem h]

theorem map_erase_annotateArgs (Θ as : List Term) :
    (annotateArgs Θ as).map erase = as.map erase := by
  rw [annotateArgs, map_erase_annotateArgsN Θ as (Nat.le_refl _), List.take_length]

end Term

/-! ### Judgments under an instantiated telescope -/

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-- Terms inferring the entries of a telescope instantiated by the earlier terms. -/
structure KArgsInf (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (Θ : List Term)
    (es : List Term) : Prop where
  len : es.length = Θ.length
  inf : ∀ (i : Nat) (hi : i < es.length),
    Inf E S U k1 Γ es[i] ((Θ[Θ.length - 1 - i]'(by omega)).instRev (es.take i))

/-- The judgment `j` after the simultaneous substitution of `es` at depth `k`, in the context
`Γ'`. -/
def KJudgment.instRevTo (es : List Term) (k : Nat) (Γ' : Ctx) : KJudgment → KJudgment
  | .inf _ b B => .inf Γ' (instRevAt b es k) (instRevAt B es k)
  | .chk _ b B => .chk Γ' (instRevAt b es k) (instRevAt B es k)
  | .sub _ A B => .sub Γ' (instRevAt A es k) (instRevAt B es k)

theorem KJudgment.instRevTo_nil (k : Nat) (j : KJudgment) : j.instRevTo [] k j.ctxOf = j := by
  cases j <;> simp [KJudgment.instRevTo, KJudgment.ctxOf]

theorem KJudgment.substTo_instRevTo (e : Term) (es : List Term) (k : Nat) (Γ₁ Γ₂ : Ctx)
    (j : KJudgment) :
    (j.substTo e (k + es.length) Γ₁).instRevTo es k Γ₂ = j.instRevTo (e :: es) k Γ₂ := by
  cases j <;> simp [KJudgment.substTo, KJudgment.instRevTo, instRevAt_cons]

theorem KJudgment.ctxOf_substTo (e : Term) (k : Nat) (Γ' : Ctx) (j : KJudgment) :
    (j.substTo e k Γ').ctxOf = Γ' := by
  cases j <;> rfl

/-- Substitution for the entry `A` below the telescope `Δ`. -/
theorem Ctx.SubstAt.tele (a A : Term) (Γ : Ctx) :
    ∀ Δ : Ctx, Ctx.SubstAt a A Γ Δ.length (Δ ++ A :: Γ) (instTele a Δ ++ Γ)
  | [] => .zero
  | B :: Δ => by
    rw [List.cons_append, List.length_cons, instTele_cons, List.cons_append]
    exact .succ (Ctx.SubstAt.tele a A Γ Δ)

/-- A judgment under a telescope `Θ`, instantiated by terms inferring the entries of `Θ`: the
context above `Θ` and the terms are instantiated at their depth
(`lem:mltt-k0-annotated` (2), for a telescope). -/
theorem Bidir.instRevTele (hE : E.ClosedTypes) :
    ∀ {es Θ : List Term} {Δ Γ : Ctx} {j : KJudgment}, KArgsInf E S U k1 Γ Θ es →
    j.ctxOf = Δ ++ Θ ++ Γ → Bidir E S U k1 j →
    Bidir E S U k1 (j.instRevTo es Δ.length (instRevTele es 0 Δ ++ Γ))
  | [], Θ, Δ, Γ, j, hes, hctx, h => by
    cases Θ with
    | nil =>
      rw [List.append_nil] at hctx
      rw [instRevTele_nil_terms, ← hctx, KJudgment.instRevTo_nil]
      exact h
    | cons => have := hes.len; simp at this
  | e :: es, Θ, Δ, Γ, j, hes, hctx, h => by
    rcases Θ.eq_nil_or_concat with rfl | ⟨Θ', A, rfl⟩
    · have := hes.len; simp at this
    have hlen := hes.len
    rw [List.concat_eq_append] at hlen hctx hes
    rw [List.length_cons, List.length_append, List.length_singleton] at hlen
    have hlen₀ : es.length = Θ'.length := by omega
    have he : Inf E S U k1 Γ e A := by
      have := hes.inf 0 (by simp)
      have hidx : (Θ' ++ [A]).length - 1 - 0 = Θ'.length := by simp
      simp only [List.take_zero, instRev_nil, hidx, List.getElem_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem_cons_zero] at this
      exact this
    have hctx' : j.ctxOf = (Δ ++ Θ') ++ A :: Γ := by rw [hctx]; simp
    have hsub := Ctx.SubstAt.tele e A Γ (Δ ++ Θ')
    rw [← hctx'] at hsub
    have h₁ := Bidir.substAt hE h hsub he
    have hes' : KArgsInf E S U k1 Γ (instTele e Θ') es := by
      refine ⟨by rw [instTele_length]; exact hlen₀, fun i hi ↦ ?_⟩
      have := hes.inf (i + 1) (by simpa using hi)
      have hidx : (Θ' ++ [A]).length - 1 - (i + 1) = Θ'.length - 1 - i := by simp; omega
      simp only [List.take_succ_cons, instRev_cons, hidx, List.getElem_cons_succ] at this
      rw [List.getElem_append_left (by omega)] at this
      have hti : (es.take i).length = i := List.length_take_of_le (by omega)
      rw [hti] at this
      have hidx' : (instTele e Θ').length - 1 - i = Θ'.length - 1 - i := by
        rw [instTele_length]
      rw [getElem_congr_idx hidx', instTele_getElem e Θ' _ (by omega)]
      have heq : Θ'.length - 1 - (Θ'.length - 1 - i) = i := by omega
      rw [heq]
      exact this
    have hctx₁ : (j.substTo e (Δ ++ Θ').length (instTele e (Δ ++ Θ') ++ Γ)).ctxOf =
        instTeleAt e Θ'.length Δ ++ instTele e Θ' ++ Γ := by
      rw [KJudgment.ctxOf_substTo, instTele_append, List.append_assoc]
    have ih := Bidir.instRevTele hE hes' hctx₁ h₁
    rw [instTeleAt_length] at ih
    have hk : (Δ ++ Θ').length = Δ.length + es.length := by simp; omega
    rw [hk, KJudgment.substTo_instRevTo] at ih
    rw [instRevTele_cons_eq, Nat.zero_add, hlen₀]
    exact ih

theorem Inf.instRevTele (hE : E.ClosedTypes) {Θ es : List Term} {Δ Γ : Ctx} {b B : Term}
    (hes : KArgsInf E S U k1 Γ Θ es) (h : Inf E S U k1 (Δ ++ Θ ++ Γ) b B) :
    Inf E S U k1 (instRevTele es 0 Δ ++ Γ) (instRevAt b es Δ.length) (instRevAt B es Δ.length) :=
  Bidir.instRevTele hE hes rfl h

theorem Chk.instRevTele (hE : E.ClosedTypes) {Θ es : List Term} {Δ Γ : Ctx} {b B : Term}
    (hes : KArgsInf E S U k1 Γ Θ es) (h : Chk E S U k1 (Δ ++ Θ ++ Γ) b B) :
    Chk E S U k1 (instRevTele es 0 Δ ++ Γ) (instRevAt b es Δ.length) (instRevAt B es Δ.length) :=
  Bidir.instRevTele hE hes rfl h

theorem RuleSet.DefEq.instRevAt {S : RuleSet} {t t' : Term} (h : S.DefEq t t') :
    ∀ (as : List Term) (k : Nat), S.DefEq (instRevAt t as k) (instRevAt t' as k)
  | [], k => by simpa using h
  | a :: as, k => by
    rw [instRevAt_cons, instRevAt_cons]
    exact RuleSet.DefEq.instRevAt (RuleSet.DefEq.inst h (RuleSet.DefEq.refl a) _) as k

theorem KType.instRevTele (hE : E.ClosedTypes) {Θ es : List Term} {Δ Γ : Ctx} {B : Term}
    (hes : KArgsInf E S U k1 Γ Θ es) (h : KType E S U k1 (Δ ++ Θ ++ Γ) B) :
    KType E S U k1 (instRevTele es 0 Δ ++ Γ) (instRevAt B es Δ.length) := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := h
  refine ⟨_, ℓ, hD.instRevTele hE hes, ?_⟩
  rcases hDℓ with ⟨hDs, hℓ⟩ | ⟨hk, rfl, cls, hc, hDc⟩
  · refine Or.inl ⟨?_, hℓ⟩
    have := hDs.instRevAt es Δ.length
    rwa [instRevAt_sort] at this
  · refine Or.inr ⟨hk, rfl, cls, hc, ?_⟩
    have := hDc.instRevAt es Δ.length
    have hconst : ∀ (as : List Term) (k : Nat),
        instRevAt (Term.const cls []) as k = Term.const cls [] := by
      intro as
      induction as with
      | nil => intro _; rfl
      | cons a as ih => intro k; rw [instRevAt_cons]; simpa [Term.inst] using ih k
    rwa [hconst] at this

/-- A well-formed context above a telescope stays well formed after instantiating the
telescope. -/
theorem KWfCtx.instRevTele (hE : E.ClosedTypes) {Θ es : List Term} {Γ : Ctx}
    (hes : KArgsInf E S U k1 Γ Θ es) :
    ∀ {Δ : Ctx}, KWfCtx E S U k1 (Δ ++ Θ ++ Γ) → KWfCtx E S U k1 (instRevTele es 0 Δ ++ Γ)
  | [], h => by
    have := KWfCtx.drop h Θ.length
    rwa [List.nil_append, List.drop_left] at this
  | A :: Δ, h => by
    rw [List.cons_append] at h
    cases h with
    | cons hΔ hA =>
      rw [instRevTele_cons, List.cons_append, Nat.zero_add]
      exact .cons (KWfCtx.instRevTele hE hes hΔ) (hA.instRevTele hE hes)

/-- Instantiation at the base, for a type under the telescope. -/
theorem KType.instRev_of_kargsInf (hE : E.ClosedTypes) {Θ es : List Term} {Γ : Ctx} {B : Term}
    (hes : KArgsInf E S U k1 Γ Θ es) (h : KType E S U k1 (Θ ++ Γ) B) :
    KType E S U k1 Γ (B.instRev es) := by
  have := KType.instRevTele hE hes (Δ := []) h
  rwa [instRevTele_nil, List.nil_append, List.length_nil, ← instRev_eq_instRevAt] at this

/-! ### Abstraction over a telescope -/

/-- A term checked under a well-formed telescope against a type abstracts to the
`λ`-telescope, checked against the `Π`-telescope. -/
theorem Chk.lams : ∀ {Θ : List Term} {Γ : Ctx} {t T : Term}, KWfCtx E S U k1 (Θ ++ Γ) →
    KType E S U k1 (Θ ++ Γ) T → Chk E S U k1 (Θ ++ Γ) t T →
    Chk E S U k1 Γ (lams Θ t) (pis Θ T)
  | [], _, _, _, _, _, h => h
  | A :: Θ, Γ, t, T, hΓ, hT, h => by
    rw [lams_cons, pis_cons]
    rw [List.cons_append] at hΓ hT h
    cases hΓ with
    | cons hΘΓ hA =>
      refine Chk.lams (Θ := Θ) hΘΓ (hA.pi hT) ?_
      obtain ⟨D, ℓ₀, hD, hDℓ⟩ := hA.pi hT
      obtain ⟨ℓ, hpi⟩ := (hA.pi hT).pi_sort
      obtain ⟨C', ℓ', hA', hC'⟩ := hA
      exact .chkLam hD hDℓ (RuleSet.DefEq.refl _) hpi hA' hC' (RuleSet.DefEq.refl _) h

/-! ### The annotated arguments are typed -/

/-- Arguments typed against a well-formed telescope up to definitional equality, annotated by
the entries instantiated by the annotated earlier arguments: the annotations are types, and
the arguments check against them. -/
theorem KArgsDefEq.annotate (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Γ : Ctx} {Θ as : List Term} (hΘ : KWfCtx E S U k1 (Θ ++ Γ)) (hlen : as.length = Θ.length)
    (h : KArgsDefEq E S U k1 Γ Θ as) :
    ∀ (i : Nat) (hi : i < as.length),
      KType E S U k1 Γ ((Θ[Θ.length - 1 - i]'(by omega)).instRev (annotateArgsN Θ as i)) ∧
      Chk E S U k1 Γ as[i] ((Θ[Θ.length - 1 - i]'(by omega)).instRev (annotateArgsN Θ as i)) := by
  intro i
  refine Nat.strongRecOn i ?_
  intro i ih hi
  have hΘi : Θ.length - 1 - i < Θ.length := by omega
  have hinf : KArgsInf E S U k1 Γ (Θ.drop (Θ.length - i)) (annotateArgsN Θ as i) := by
    refine ⟨by simp; omega, fun j hj ↦ ?_⟩
    rw [annotateArgsN_length] at hj
    have hj' : j < as.length := by omega
    have hΘj : Θ.length - 1 - j < Θ.length := by omega
    rw [annotateArgsN_getElem Θ as i j hj hj' hΘj, annotateArgsN_take Θ as (Nat.le_of_lt hj)]
    have hidx : (Θ.drop (Θ.length - i)).length - 1 - j = i - 1 - j := by simp; omega
    rw [getElem_congr_idx hidx, List.getElem_drop]
    have hidx' : Θ.length - i + (i - 1 - j) = Θ.length - 1 - j := by omega
    rw [getElem_congr_idx hidx']
    exact Chk.inf_ann (ih j hj hj').2
  have hent : KType E S U k1 (Θ.drop (Θ.length - i) ++ Γ) Θ[Θ.length - 1 - i] := by
    have hk : Θ.length - 1 - i + 1 = Θ.length - i := by omega
    have hsplit : Θ ++ Γ = Θ.take (Θ.length - 1 - i) ++
        Θ[Θ.length - 1 - i] :: (Θ.drop (Θ.length - i) ++ Γ) := by
      rw [← hk, ← List.cons_append, ← List.drop_eq_getElem_cons hΘi, ← List.append_assoc,
        List.take_append_drop]
    rw [hsplit] at hΘ
    exact KWfCtx.entry' hΘ
  have hK : KType E S U k1 Γ (Θ[Θ.length - 1 - i].instRev (annotateArgsN Θ as i)) :=
    KType.instRev_of_kargsInf hE hinf hent
  refine ⟨hK, ?_⟩
  obtain ⟨B, hB, hBe⟩ := h.typed i hi
  refine hB.conv' hS hL (hBe.trans hS hL (RuleSet.DefEq.of_erase_eq ?_)) hK
  rw [erase_instRev, erase_instRev, map_erase_annotateArgsN Θ as (Nat.le_of_lt hi)]

/-- The annotated arguments infer the entries instantiated by the annotated earlier ones. -/
theorem KArgsDefEq.annotate_inf (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Γ : Ctx} {Θ as : List Term} (hΘ : KWfCtx E S U k1 (Θ ++ Γ)) (hlen : as.length = Θ.length)
    (h : KArgsDefEq E S U k1 Γ Θ as) : KArgsInf E S U k1 Γ Θ (annotateArgs Θ as) := by
  refine ⟨by rw [annotateArgs_length, hlen], fun i hi ↦ ?_⟩
  rw [annotateArgs_length] at hi
  have hΘi : Θ.length - 1 - i < Θ.length := by omega
  rw [annotateArgs_getElem Θ as i hi hΘi, annotateArgs_take Θ as (Nat.le_of_lt hi)]
  exact Chk.inf_ann (KArgsDefEq.annotate hE hS hL hΘ hlen h i hi).2

end Eigenius
