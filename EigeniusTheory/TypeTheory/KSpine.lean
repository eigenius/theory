module

public import EigeniusTheory.TypeTheory.KTelescopes

/-!
# Application spines in K₀ and K₁

Chapter 2, Section 2.9.3 (`def:mltt-k0`, Rule `Inf-App`).

Inversion of an application spine headed by a constant: each argument checks against the
corresponding entry of the declared type's telescope, instantiated by the earlier arguments,
up to definitional equality, and the spine infers the remaining telescope instantiated by the
arguments, up to definitional equality (`Inf.const_spine_inv`). Conversely, a head whose
inferred type erases to a `Π`-telescope, applied to arguments checked against the entries up
to definitional equality, infers a type erasing to the instance of the body
(`Inf.mkApp_of_defEq`), the form of `Inf.mkApp_of_kargsTyped` with the arguments typed up to
joinability rather than erasure: the entries instantiated by the annotated earlier arguments
are types, against which the arguments are converted.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-! ### Inversion -/

theorem Inf.lam_inv {Γ : Ctx} {A b T : Term} (h : Inf E S U k1 Γ (lam A b) T) :
    ∃ B C ℓ, T = pi A B ∧ Inf E S U k1 Γ A C ∧ S.DefEq C (Term.sort ℓ) ∧ ℓ.WF U ∧
      Inf E S U k1 (A :: Γ) b B := by
  cases h with
  | infLam hA hC hℓ hb => exact ⟨_, _, _, rfl, hA, hC, hℓ, hb⟩

theorem Inf.const_inv {Γ : Ctx} {c : Name} {ls : List Level} {T : Term}
    (h : Inf E S U k1 Γ (Term.const c ls) T) :
    ∃ n A, E.type? c = some (n, A) ∧ ls.length = n ∧ (∀ l ∈ ls, l.WF U) ∧ T = A.instL ls := by
  cases h with
  | const hc hlen hls => exact ⟨_, _, hc, hlen, hls, rfl⟩

/-- Inversion of `Inf-App`. -/
theorem Inf.app_inv {Γ : Ctx} {f a T : Term} (h : Inf E S U k1 Γ (app f a) T) :
    ∃ C A B ℓ, Inf E S U k1 Γ f C ∧ S.DefEq C (pi A B) ∧ Inf E S U k1 Γ (pi A B) (Term.sort ℓ) ∧
      Chk E S U k1 Γ a A ∧ T = B.inst (ann a A) := by
  cases h with
  | infApp hf hCpi hpi ha => exact ⟨_, _, _, _, hf, hCpi, hpi, ha, rfl⟩

/-- Arguments typed against a telescope up to definitional equality: each checks against a
type joinable with the entry instantiated by the earlier arguments. -/
structure KArgsDefEq (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (Γ : Ctx) (Θ : List Term)
    (as : List Term) : Prop where
  len : as.length ≤ Θ.length
  typed : ∀ (i : Nat) (hi : i < as.length), ∃ B, Chk E S U k1 Γ as[i] B ∧
    S.DefEq B ((Θ[Θ.length - 1 - i]'(by omega)).instRev (as.take i))

/-- Inversion of an application spine headed by a constant: the arguments check against the
entries of the declared type's telescope instantiated by the earlier arguments, and the spine
infers the remaining telescope instantiated by the arguments, both up to definitional
equality. -/
theorem Inf.const_spine_inv (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {c : Name}
    {ls : List Level} {n : Nat} {A : Term} (hc : E.type? c = some (n, A)) {Θ : List Term}
    {R : Term} (hA : A.instL ls = Term.pis Θ R) :
    ∀ {args : List Term} {T : Term}, Inf E S U k1 Γ (mkApp (Term.const c ls) args) T →
    args.length ≤ Θ.length → KArgsDefEq E S U k1 Γ Θ args ∧
    S.DefEq T ((Term.pis (Θ.take (Θ.length - args.length)) R).instRev args) := by
  intro args
  induction args using List.reverseRecOn with
  | nil =>
    intro T h hlen
    obtain ⟨n', A', hc', -, -, rfl⟩ := Inf.const_inv h
    rw [hc] at hc'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc')
    refine ⟨⟨hlen, fun i hi ↦ absurd hi (by simp)⟩, ?_⟩
    simp only [List.length_nil, Nat.sub_zero, List.take_length, instRev_nil]
    rw [hA]
    exact RuleSet.DefEq.refl _
  | append_singleton args a ih =>
    intro T h hlen
    rw [mkApp_concat] at h
    obtain ⟨C, A', B', ℓ, hf, hCpi, hpi, ha, rfl⟩ := Inf.app_inv h
    have hlt : args.length < Θ.length := by
      rw [List.length_append, List.length_singleton] at hlen; omega
    obtain ⟨hargs, hC⟩ := ih hf (Nat.le_of_lt hlt)
    have htake : Θ.take (Θ.length - args.length) =
        Θ.take (Θ.length - args.length - 1) ++ [Θ[Θ.length - args.length - 1]'(by omega)] := by
      have := List.take_succ_eq_append_getElem (l := Θ) (i := Θ.length - args.length - 1)
        (by omega)
      rwa [show Θ.length - args.length - 1 + 1 = Θ.length - args.length by omega] at this
    rw [htake, pis_append_singleton, instRev_pi] at hC
    obtain ⟨hA'E, hB'rest⟩ := RuleSet.DefEq.pi_inj (hCpi.symm.trans hS hL hC)
    have e : Θ.length - args.length - 1 = Θ.length - 1 - args.length := by omega
    rw [getElem_congr_idx e] at hA'E
    refine ⟨⟨hlen, fun i hi ↦ ?_⟩, ?_⟩
    · rcases Nat.lt_or_ge i args.length with hi' | hi'
      · obtain ⟨B, hB, hBe⟩ := hargs.typed i hi'
        refine ⟨B, ?_, ?_⟩
        · rw [List.getElem_append_left hi']; exact hB
        · rw [List.take_append_of_le_length (Nat.le_of_lt hi')]; exact hBe
      · have hi'' : i = args.length := by
          rw [List.length_append, List.length_singleton] at hi; omega
        subst hi''
        refine ⟨A', ?_, ?_⟩
        · simpa using ha
        · simpa only [List.take_left] using hA'E
    · rw [List.length_append, List.length_singleton]
      have e' : Θ.take (Θ.length - (args.length + 1)) =
          Θ.take (Θ.length - args.length - 1) := by
        congr 1
      rw [e', instRev_eq_instRevAt, instRevAt_append_singleton]
      exact RuleSet.DefEq.inst hB'rest (RuleSet.DefEq.of_red (.annE a A')) 0

/-! ### Typing of a spine from arguments typed up to definitional equality -/

/-- A head whose inferred type erases to `Π Θ. R`, applied to arguments that check against the
entries of `Θ` instantiated by the earlier arguments up to definitional equality, infers a type
that erases to the instance of `R`: the instantiated entries, read from the type the partial
application infers, are types, against which the arguments convert. -/
theorem Inf.mkApp_of_defEq (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) :
    ∀ (as : List Term) {Γ : Ctx} {Θ : List Term} {R f P : Term},
    as.length = Θ.length → Inf E S U k1 Γ f P → KType E S U k1 Γ P →
    P.erase = (Term.pis Θ R).erase → KArgsDefEq E S U k1 Γ Θ as →
    ∃ T', Inf E S U k1 Γ (mkApp f as) T' ∧ KType E S U k1 Γ T' ∧ T'.erase = (R.instRev as).erase
  | [], Γ, Θ, R, f, P, hlen, hf, hP, he, _ => by
    cases Θ with
    | nil => exact ⟨P, hf, hP, by simpa using he⟩
    | cons => simp at hlen
  | a :: as, Γ, Θ, R, f, P, hlen, hf, hP, he, hargs => by
    rcases Θ.eq_nil_or_concat with rfl | ⟨Θ', A, rfl⟩
    · simp at hlen
    rw [List.concat_eq_append] at hlen he hargs
    rw [pis_append_singleton] at he
    rw [List.length_cons, List.length_append, List.length_singleton] at hlen
    obtain ⟨B, hB, hBA⟩ : ∃ B, Chk E S U k1 Γ a B ∧ S.DefEq B A := by
      obtain ⟨B, hB, hBA⟩ := hargs.typed 0 (by simp)
      have hidx : (Θ' ++ [A]).length - 1 - 0 = Θ'.length := by simp
      simp only [List.take_zero, instRev_nil, hidx,
        List.getElem_append_right (Nat.le_refl _), Nat.sub_self] at hBA
      exact ⟨B, by simpa using hB, hBA⟩
    obtain ⟨A₀, B₀, hs, hA₀, hB₀⟩ := stripAnn_eq_pi_of_erase he
    obtain ⟨ℓ, hpi⟩ := hP.pi_of_stripAnn hs
    obtain ⟨hA₀K, hB₀K, -⟩ := hpi.pi_inv
    have ha' : Chk E S U k1 Γ a A₀ :=
      hB.conv' hS hL (hBA.trans hS hL (RuleSet.DefEq.of_erase_eq hA₀.symm)) hA₀K
    have hg := Bidir.infApp hf (hs ▸ RuleSet.DefEq.stripAnn P) hpi ha'
    have hgK : KType E S U k1 Γ (B₀.inst (ann a A₀)) := hB₀K.subst₀ hE ha'.inf_ann
    have hge : (B₀.inst (ann a A₀)).erase =
        (Term.pis (instTele a Θ') (R.inst a Θ'.length)).erase := by
      rw [← inst_pis, erase_inst, erase_ann, hB₀, erase_inst]
    have hlen' : as.length = (instTele a Θ').length := by rw [instTele_length]; omega
    have hargs' : KArgsDefEq E S U k1 Γ (instTele a Θ') as := by
      refine ⟨Nat.le_of_eq hlen', fun i hi ↦ ?_⟩
      obtain ⟨B, hB, hBe⟩ := hargs.typed (i + 1) (by simpa using hi)
      have hidx : (Θ' ++ [A]).length - 1 - (i + 1) = Θ'.length - 1 - i := by simp; omega
      simp only [List.take_succ_cons, instRev_cons, hidx] at hBe
      rw [List.getElem_append_left (by omega)] at hBe
      have hti : (as.take i).length = i := List.length_take_of_le (by omega)
      rw [hti] at hBe
      refine ⟨B, by simpa using hB, ?_⟩
      have hidx' : (instTele a Θ').length - 1 - i = Θ'.length - 1 - i := by
        rw [instTele_length]
      rw [getElem_congr_idx hidx', instTele_getElem a Θ' _ (by omega)]
      have heq : Θ'.length - 1 - (Θ'.length - 1 - i) = i := by omega
      rw [heq]
      exact hBe
    obtain ⟨T', hT', hT'K, hTe⟩ := Inf.mkApp_of_defEq hE hS hL as hlen' hg hgK hge hargs'
    refine ⟨T', by rwa [mkApp], hT'K, ?_⟩
    rw [hTe, instRev_cons]
    have hl : as.length = Θ'.length := by omega
    rw [hl]

end Eigenius
