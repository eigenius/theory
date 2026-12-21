module

public import EigeniusTheory.TypeTheory.KTeleInst
public import EigeniusTheory.TypeTheory.KRecursor

/-!
# Typing of the `ι`-reducts in K₀

Chapter 2, Section 2.9.3 (`lem:mltt-k0-annotated` (3), the case of Rule `ι`).

The right-hand side of Rule `ι` is the template of the constructor over the pattern context of
the fields, the minor premises, the motive, and the parameters (`IndDecl.template`),
instantiated by the matched arguments, a forced field replaced by its index argument
(`IndDecl.forceFields`). Under the substitution convention of `def:mltt-k0`, the arguments are
annotated by the entries of the pattern context instantiated by the annotated earlier arguments
(`Term.annotateArgs`), so the reduct is the template instantiated by annotated arguments. A
forced field agrees with the field by the injectivity of the applied family, and its index
argument checks against the field's type, since that type erases to the type of the index at
the earlier result indices, which agree with the earlier index arguments
(`Term.instRev_instRev`). The template is typed once, in the pattern context
(`IndDecl.template_inf`): the minor premise is a variable, applied to the field variables and to
the induction hypotheses, each an abstraction over the recursive field's telescope of the
recursor applied to the parameters, the motive, the minor premises, the indices, and the field.
The typing of the reduct then follows by instantiating this judgment (`Bidir.instRevTele`), and
its type is joinable with the type of the redex.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

@[simp] theorem Term.varsFrom_zero (k : Nat) : varsFrom k 0 = [] := by simp [varsFrom]

namespace IndDecl

variable (d : IndDecl)

/-! ### The telescopes of the declaration -/

/-- The minor premises, the motive, and the parameters: the context below the fields of the
pattern context, and the outer part of the recursor's telescope. -/
def baseTele : List Term :=
  d.minorsFrom d.ctors 0 ++ [d.motiveType] ++ d.params

/-- The major premise of the recursor's type, `D p̄ ī`, over the indices, the minor premises,
the motive, and the parameters. -/
def majorType : Term :=
  mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
    varsFrom 0 d.indices.length)

/-- The telescope of the recursor's type, innermost first: the major premise, the indices, the
minor premises, the motive, and the parameters. -/
def recTele : List Term :=
  ([d.majorType] ++ liftTele (d.ctors.length + 1) 0 d.indices) ++ d.baseTele

/-- The body of the recursor's type, `C ī x`. -/
def recBody : Term :=
  mkApp (bvar (1 + d.indices.length + d.ctors.length)) (varsFrom 1 d.indices.length ++ [bvar 0])

theorem recType_eq : d.recType = pis d.recTele d.recBody := by
  simp only [recType, recTele, recBody, baseTele, majorType, pis_append, pis_cons, pis_nil]

@[simp] theorem baseTele_length : d.baseTele.length = d.ctors.length + 1 + d.params.length := by
  simp [baseTele]; omega

@[simp] theorem recTele_length : d.recTele.length = d.recArity := by
  simp [recTele, recArity]; omega

/-- The telescope of a constructor's type, innermost first: the fields and the parameters. -/
def ctorTele (c : Ctor) : List Term :=
  d.argTypes c.args ++ d.params

/-- The body of a constructor's type, `D p̄ t̄`. -/
def ctorBody (c : Ctor) : Term :=
  mkApp d.self (varsFrom c.args.length d.params.length ++ c.indices)

theorem ctorType_eq (c : Ctor) : d.ctorType c = pis (d.ctorTele c) (d.ctorBody c) := by
  simp only [ctorType, ctorTele, ctorBody, pis_append]

/-- The pattern context of Rule `ι` as a telescope, innermost first: the fields over the minor
premises, the motive, and the parameters. -/
def patTele (c : Ctor) : List Term :=
  liftTele (d.ctors.length + 1) 0 (d.argTypes c.args) ++ d.baseTele

@[simp] theorem patTele_length (c : Ctor) : (d.patTele c).length = d.patternLength c := by
  simp [patTele, patternLength]; omega

/-- The minor premise of the `j`-th constructor, in the list of minor premises. -/
theorem minorsFrom_getElem : ∀ (cs : List Ctor) (k₀ j : Nat) (hj : j < cs.length),
    (d.minorsFrom cs k₀)[cs.length - 1 - j]'(by simp; omega) = d.minorType cs[j] (k₀ + j)
  | c :: cs, k₀, 0, _ => by
    simp only [minorsFrom, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero,
      List.getElem_cons_zero]
    rw [List.getElem_append_right (by simp)]
    simp
  | c :: cs, k₀, j + 1, hj => by
    have hj' : j < cs.length := by simpa using hj
    simp only [minorsFrom]
    rw [List.getElem_of_eq (show d.minorsFrom cs (k₀ + 1) ++ [d.minorType c k₀] =
      d.minorsFrom cs (k₀ + 1) ++ [d.minorType c k₀] from rfl) (by simp; omega),
      List.getElem_append_left (by simp; omega)]
    have e : (c :: cs).length - 1 - (j + 1) = cs.length - 1 - j := by simp; omega
    rw [getElem_congr_idx e, minorsFrom_getElem cs (k₀ + 1) j hj', List.getElem_cons_succ]
    congr 1
    omega

/-- The minor premise of the `k`-th constructor, in the pattern context of its own
constructor. -/
theorem patTele_getElem_minor {k : Nat} (hk : k < d.ctors.length) :
    (d.patTele (d.ctors[k]))[(d.ctors[k]).args.length + (d.ctors.length - 1 - k)]'(by
      simp [patternLength]; omega) = d.minorType (d.ctors[k]) k := by
  rw [List.getElem_of_eq (show d.patTele (d.ctors[k]) =
    liftTele (d.ctors.length + 1) 0 (d.argTypes (d.ctors[k]).args) ++
      (d.minorsFrom d.ctors 0 ++ ([d.motiveType] ++ d.params)) by simp [patTele, baseTele])
    (by simp [patternLength]; omega)]
  rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)]
  have e : (d.ctors[k]).args.length + (d.ctors.length - 1 - k) -
      (liftTele (d.ctors.length + 1) 0 (d.argTypes (d.ctors[k]).args)).length =
      d.ctors.length - 1 - k := by simp
  rw [getElem_congr_idx e, minorsFrom_getElem d d.ctors 0 k hk, Nat.zero_add]

/-- The pattern context is well formed when the recursor's and the constructor's types are
types. -/
theorem patTele_wf (hE : E.ClosedTypes) (hrec : KType E S d.recLevels k1 [] d.recType)
    {c : Ctor} (hctor : KType E S d.nlevels k1 [] (d.ctorType c)) :
    KWfCtx E S d.recLevels k1 (d.patTele c) := by
  have hU : d.nlevels ≤ d.recLevels := Nat.le_add_right _ _
  rw [recType_eq] at hrec
  obtain ⟨hrecΓ, -⟩ := KType.pis_inv .nil hrec
  rw [List.append_nil, recTele] at hrecΓ
  have hΔ := KWfCtx.drop hrecΓ ([d.majorType] ++ liftTele (d.ctors.length + 1) 0 d.indices).length
  rw [List.drop_left] at hΔ
  rw [ctorType_eq] at hctor
  obtain ⟨hctorΓ, -⟩ := KType.pis_inv .nil hctor
  rw [List.append_nil, ctorTele] at hctorΓ
  have hΘ := hctorΓ.monoU hU
  have := KWfCtx.weakenMid hE (Δ := d.minorsFrom d.ctors 0 ++ [d.motiveType]) (Γ := d.params)
    (by simpa [baseTele, List.append_assoc] using hΔ) hΘ
  simpa [patTele, baseTele, List.append_assoc] using this

/-! ### The minor premise applied to the fields -/

/-- The telescope of induction hypotheses of the `k`-th constructor's minor premise. -/
def ihTele (c : Ctor) (k : Nat) : List Term :=
  IndDecl.ihTypesFrom (k + 1) c.args.reverse 0 0

/-- The result of the `k`-th constructor's minor premise, `C t̄_k (c_k p̄ ȳ)`, under the fields
and the induction hypotheses. -/
def minorBody (c : Ctor) (k : Nat) : Term :=
  mkApp (bvar ((ihTele c k).length + c.args.length + k))
    (c.indices.map (fun t ↦ (t.liftN (k + 1) c.args.length).liftN (ihTele c k).length 0) ++
      [mkApp (const c.name (Level.params d.nlevels))
        (varsFrom ((ihTele c k).length + c.args.length + (k + 1)) d.params.length ++
          varsFrom (ihTele c k).length c.args.length)])

theorem minorType_eq (c : Ctor) (k : Nat) :
    d.minorType c k = pis (liftTele (k + 1) 0 (d.argTypes c.args))
      (pis (ihTele c k) (d.minorBody c k)) := rfl

/-- The minor premises split at the `k`-th constructor. -/
theorem minorsFrom_split {k : Nat} (hk : k < d.ctors.length) :
    d.minorsFrom d.ctors 0 = (d.minorsFrom (d.ctors.drop (k + 1)) (k + 1) ++
      [d.minorType (d.ctors[k]) k]) ++ d.minorsFrom (d.ctors.take k) 0 := by
  conv_lhs => rw [← List.take_append_drop k d.ctors, List.drop_eq_getElem_cons hk]
  rw [minorsFrom_append, minorsFrom, List.length_take_of_le (Nat.le_of_lt hk), Nat.zero_add]

/-- The minor premise of the `k`-th constructor applied to the field variables, in the pattern
context: it infers a type erasing to the telescope of induction hypotheses over the result,
lifted over the later minor premises. -/
theorem template_head_inf (hE : E.ClosedTypes) {k : Nat} (hk : k < d.ctors.length)
    (hpat : KWfCtx E S d.recLevels k1 (d.patTele (d.ctors[k]))) :
    ∃ T₁, Inf E S d.recLevels k1 (d.patTele (d.ctors[k]))
      (mkApp (bvar ((d.ctors[k]).args.length + (d.ctors.length - 1 - k)))
        (varsFrom 0 (d.ctors[k]).args.length)) T₁ ∧
      KType E S d.recLevels k1 (d.patTele (d.ctors[k])) T₁ ∧
      T₁.erase = ((pis (ihTele (d.ctors[k]) k) (d.minorBody (d.ctors[k]) k)).liftN
        (d.ctors.length - k) (d.ctors[k]).args.length).erase := by
  set c := d.ctors[k] with hc
  set n := d.ctors.length with hn
  set m := c.args.length with hm
  set Γ₀ : Ctx := d.minorsFrom (d.ctors.take k) 0 ++ [d.motiveType] ++ d.params with hΓ₀
  set Δ : Ctx := d.minorsFrom (d.ctors.drop (k + 1)) (k + 1) with hΔ
  have hpatEq : d.patTele c = liftTele Δ.length 0 (liftTele (k + 1 + 1) 0 (d.argTypes c.args)) ++
      Δ ++ [] ++ (d.minorType c k :: Γ₀) := by
    rw [patTele, baseTele, d.minorsFrom_split hk, liftTele_liftTele, hΓ₀, hΔ]
    simp only [List.append_nil, minorsFrom_length, List.length_drop, List.append_assoc,
      List.cons_append]
    congr 2
    omega
  have hΓ : KWfCtx E S d.recLevels k1 (d.minorType c k :: Γ₀) := by
    have := KWfCtx.drop hpat (liftTele Δ.length 0 (liftTele (k + 1 + 1) 0 (d.argTypes c.args)) ++
      Δ ++ []).length
    rwa [hpatEq, List.drop_left] at this
  have hf : Inf E S d.recLevels k1 (d.minorType c k :: Γ₀) (bvar 0) (d.minorType c k).lift :=
    .var .zero
  have hP : KType E S d.recLevels k1 (d.minorType c k :: Γ₀) (d.minorType c k).lift :=
    KWfCtx.lookup hE hΓ .zero
  have he : (d.minorType c k).lift.erase =
      (pis (liftTele (k + 1 + 1) 0 (d.argTypes c.args) ++ [])
        ((pis (ihTele c k) (d.minorBody c k)).liftN 1 m)).erase := by
    rw [List.append_nil, minorType_eq]
    show ((pis _ _).liftN 1 0).erase = _
    rw [liftN_pis, liftTele_liftTele, Nat.zero_add, liftTele_length, argTypes_length]
  obtain ⟨T', hT', hT'K, hTe⟩ := Inf.app_vars_mid hE Δ hf hP he
  have hΔl : Δ.length = n - 1 - k := by rw [hΔ, minorsFrom_length, List.length_drop]; omega
  refine ⟨T', ?_, ?_, ?_⟩
  · rw [hpatEq]
    convert hT' using 2
    · simp [Term.liftN, liftVar_base', hm]; omega
    · simp [hm]
  · rw [hpatEq]; exact hT'K
  · rw [hTe, liftTele_length, argTypes_length, ← hm, liftN'_liftN' (Nat.le_refl m) (by omega),
      hΔl]
    congr 2
    omega

end IndDecl

/-! ### Lifting and substitution identities -/

namespace Term

/-- Lifts at different depths commute, the lower one moving the higher. -/
theorem liftTele_comm (n₁ n₂ k₁ k₂ : Nat) (h : k₂ ≤ k₁) : ∀ Θ : List Term,
    liftTele n₂ k₂ (liftTele n₁ k₁ Θ) = liftTele n₁ (n₂ + k₁) (liftTele n₂ k₂ Θ)
  | [] => rfl
  | B :: Θ => by
    simp only [liftTele_cons, liftTele_length, liftTele_comm n₁ n₂ k₁ k₂ h Θ]
    rw [liftN'_comm B n₁ n₂ (k₁ + Θ.length) (k₂ + Θ.length) (by omega)]
    congr 2
    omega

/-- Substitution at depth `k` and above commutes with lifting at a depth below it. -/
theorem instRevAt_liftN_comm (t : Term) (b : Nat) : ∀ (L : List Term) (j k : Nat), k ≤ j →
    (instRevAt t L j).liftN b k = instRevAt (t.liftN b k) L (b + j)
  | [], j, k, _ => by simp
  | a :: L, j, k, h => by
    rw [instRevAt_cons, instRevAt_cons, instRevAt_liftN_comm (t.inst a (j + L.length)) b L j k h,
      liftN_instN_lo b t a (j + L.length) k (by omega), Nat.add_assoc]

/-- Substitution at depth `k` cancels a lifting by the number of terms at `k`. -/
theorem instRevAt_liftN_cancel' (t : Term) : ∀ (as : List Term) (k : Nat),
    instRevAt (t.liftN as.length k) as k = t
  | [], k => by simp
  | a :: as, k => by
    rw [instRevAt_cons, List.length_cons,
      ← liftN'_liftN' (e := t) (n1 := as.length) (n2 := 1) (k1 := k) (k2 := k + as.length)
        (Nat.le_add_right _ _) (by omega), inst_liftN]
    exact instRevAt_liftN_cancel' t as k

/-- Substitution through a gap: a term lifted over `B.length` entries at the depth of `L₂`,
instantiated by `L₁ ++ B ++ L₂`, is the term instantiated by `L₁ ++ L₂`. -/
theorem instRevAt_liftN_gap (t : Term) (L₁ B L₂ : List Term) (k : Nat) :
    instRevAt (t.liftN B.length (k + L₂.length)) (L₁ ++ B ++ L₂) k =
      instRevAt t (L₁ ++ L₂) k := by
  rw [instRevAt_append, instRevAt_append, instRevAt_append t L₁ L₂ k]
  congr 1
  rw [show k + L₂.length + B.length = B.length + (k + L₂.length) by omega,
    ← instRevAt_liftN_comm t B.length L₁ (k + L₂.length) (k + L₂.length) (Nat.le_refl _),
    instRevAt_liftN_cancel']

theorem instRev_liftN_gap (t : Term) (L₁ B L₂ : List Term) :
    instRev (t.liftN B.length L₂.length) (L₁ ++ B ++ L₂) = instRev t (L₁ ++ L₂) := by
  rw [instRev_eq_instRevAt, instRev_eq_instRevAt, ← Nat.zero_add L₂.length, instRevAt_liftN_gap]

/-- Substituting `Ys` and then `Zs` is substituting `Zs` under the variables of `Ys` and then
the terms of `Ys` instantiated by `Zs`. -/
theorem instRev_instRev : ∀ (Zs : List Term) (t : Term) (Ys : List Term),
    instRev (instRev t Ys) Zs = instRev (instRevAt t Zs Ys.length) (Ys.map (instRev · Zs))
  | [], t, Ys => by simp
  | z :: Zs, t, Ys => by
    rw [instRev_cons, instRev_inst, instRev_instRev Zs, instRevAt_cons, List.length_map,
      List.map_map, Nat.add_comm Zs.length]
    rfl

end Term

namespace IndDecl

variable (d : IndDecl)

/-! ### Induction hypotheses -/

/-- The induction hypothesis of a recursive field with telescope `Θ` and indices `idx`, after
`nearlier` earlier fields, before `restLen` later fields, with `q` earlier hypotheses, over `nC`
entries below the fields: `Π Θ. C s̄ (y θ̄)` (`def:mltt-recursor`, the entry of
`IndDecl.ihTypesFrom`). -/
def ihType (nC : Nat) (Θ idx : List Term) (nearlier restLen q : Nat) : Term :=
  pis (liftTele (q + restLen + 1) 0 (liftTele nC nearlier Θ))
    (mkApp (bvar (Θ.length + q + restLen + 1 + nearlier + nC - 1))
      (idx.map (fun s ↦ (s.liftN nC (Θ.length + nearlier)).liftN (q + restLen + 1) Θ.length) ++
        [mkApp (bvar (Θ.length + q + restLen)) (varsFrom 0 Θ.length)]))

theorem ihTypesFrom_recur (nC : Nat) (Θ idx : List Term) (rest : List CtorArg)
    (nearlier q : Nat) :
    IndDecl.ihTypesFrom nC (.recur Θ idx :: rest) nearlier q =
      IndDecl.ihTypesFrom nC rest (nearlier + 1) (q + 1) ++
        [ihType nC Θ idx nearlier rest.length q] := rfl

/-- The induction hypothesis of a recursive field, as the term of Rule `ι` (the entry of
`IndDecl.ihTermsFrom`): the recursor applied to the parameters, the motive, the minor
premises, the field's indices, and the field, abstracted over the field's telescope. -/
def ihTerm (m : Nat) (Θ idx : List Term) (nearlier restLen : Nat) : Term :=
  lams (liftTele (restLen + 1) 0 (liftTele (d.ctors.length + 1) nearlier Θ))
    (mkApp (const d.recName (Level.params d.recLevels))
      (varsFrom (Θ.length + m + d.ctors.length + 1) d.params.length ++
        [bvar (Θ.length + m + d.ctors.length)] ++ varsFrom (Θ.length + m) d.ctors.length ++
        idx.map (fun s ↦ (s.liftN (d.ctors.length + 1) (Θ.length + nearlier)).liftN
          (restLen + 1) Θ.length) ++
        [mkApp (bvar (Θ.length + restLen)) (varsFrom 0 Θ.length)]))

theorem ihTermsFrom_recur (m : Nat) (Θ idx : List Term) (rest : List CtorArg) (nearlier : Nat) :
    d.ihTermsFrom m (.recur Θ idx :: rest) nearlier =
      d.ihTerm m Θ idx nearlier rest.length :: d.ihTermsFrom m rest (nearlier + 1) := rfl

/-- The induction hypothesis with `q` earlier hypotheses is the one with none, lifted over
them. -/
theorem ihType_lift (nC : Nat) (Θ idx : List Term) (nearlier restLen q : Nat) (hnC : 1 ≤ nC) :
    ihType nC Θ idx nearlier restLen q = (ihType nC Θ idx nearlier restLen 0).liftN q 0 := by
  unfold ihType
  rw [liftN_pis, liftTele_liftTele, liftTele_length, liftTele_length, Nat.zero_add, liftN_mkApp,
    List.map_append, List.map_map, List.map_cons, List.map_nil, liftN_mkApp,
    map_liftN_varsFrom_of_ge (Nat.le_refl _)]
  simp only [Nat.add_zero, Nat.zero_add]
  have h1 : liftN q (bvar (Θ.length + restLen + 1 + nearlier + nC - 1)) Θ.length =
      bvar (Θ.length + q + restLen + 1 + nearlier + nC - 1) := by
    simp only [Term.liftN,
      liftVar_le (show Θ.length ≤ Θ.length + restLen + 1 + nearlier + nC - 1 by omega)]
    congr 1
    omega
  have h2 : liftN q (bvar (Θ.length + restLen)) Θ.length = bvar (Θ.length + q + restLen) := by
    simp only [Term.liftN, liftVar_le (show Θ.length ≤ Θ.length + restLen by omega)]
    congr 1
    omega
  rw [h1, h2]
  have h3 : restLen + 1 + q = q + restLen + 1 := by omega
  rw [h3]
  congr 3
  apply List.map_congr_left
  intro s _
  simp only [Function.comp]
  rw [liftN'_liftN' (Nat.le_refl _) (Nat.le_add_left _ _)]
  congr 1
  omega

end IndDecl

/-! ### Helpers: closed telescopes, lookups, argument lists -/

namespace Term

theorem TeleClosed.getElem : ∀ {Θ : List Term} {k : Nat}, TeleClosed Θ k →
    ∀ (i : Nat) (hi : i < Θ.length), ClosedN Θ[i] (Θ.length - 1 - i + k)
  | B :: Θ, k, ⟨hB, hΘ⟩, 0, _ => by simpa using hB
  | B :: Θ, k, ⟨_, hΘ⟩, i + 1, hi => by
    have hi' : i < Θ.length := by simpa using hi
    have e : (B :: Θ).length - 1 - (i + 1) = Θ.length - 1 - i := by simp; omega
    rw [List.getElem_cons_succ, e]
    exact TeleClosed.getElem hΘ i hi'

/-- Lifting a closed telescope at or above its base is the identity. -/
theorem liftTele_eq_of_closed {Θ : List Term} {j : Nat} (h : TeleClosed Θ j) (n : Nat) {k : Nat}
    (hk : j ≤ k) : liftTele n k Θ = Θ := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [liftTele_getElem _ _ _ _ hi']
  exact (h.getElem i hi').liftN_eq (by omega)

/-- The variables of a segment, substituted into the terms substituted for them. -/
theorem map_instRev_varsFrom_segment {as : List Term} {j p : Nat} (h : j + p ≤ as.length) :
    (varsFrom j p).map (instRev · as) = (as.drop (as.length - j - p)).take p := by
  apply List.ext_getElem (by simp; omega)
  intro i hi hi'
  have hi₀ : i < p := by simpa using hi
  rw [List.getElem_map, varsFrom_getElem _ _ _ hi₀, instRev_eq_instRevAt,
    instRevAt_bvar_mem as (Nat.zero_le _) (by omega), liftN_zero, List.getElem_take,
    List.getElem_drop]
  congr 1
  omega

end Term

/-- The recursor of a declaration in force, with distinct names, is declared at the
recursor's type. -/
theorem Env.type?_rec_of_inForce {E : Env} {d : IndDecl} (h : E.InForce d)
    (hd : d.NamesDistinct) : E.type? d.recName = some (d.recLevels, d.recType) := by
  have hne : d.name ≠ d.recName := by
    intro heq
    have := hd
    simp only [IndDecl.NamesDistinct, IndDecl.names, List.nodup_cons, List.mem_cons] at this
    exact this.1 (Or.inl heq)
  simp [Env.type?, h.2.1, Decl.typeOf?, hne]

/-- The family of a declaration in force is declared at the family's type. -/
theorem Env.type?_name_of_inForce {E : Env} {d : IndDecl} (h : E.InForce d) :
    E.type? d.name = some (d.nlevels, d.familyType) := by
  simp [Env.type?, h.1, Decl.typeOf?]

/-- A constructor of a declaration in force, with distinct names, is declared at the
constructor's type. -/
theorem Env.type?_ctor_of_inForce {E : Env} {d : IndDecl} (h : E.InForce d)
    (hd : d.NamesDistinct) {c : Ctor} (hc : c ∈ d.ctors) :
    E.type? c.name = some (d.nlevels, d.ctorType c) := by
  have hd' := hd
  simp only [IndDecl.NamesDistinct, IndDecl.names, List.nodup_cons, List.mem_cons,
    List.mem_map] at hd'
  have hne₁ : d.name ≠ c.name := fun heq ↦ hd'.1 (Or.inr ⟨c, hc, heq.symm⟩)
  have hne₂ : d.recName ≠ c.name := fun heq ↦ hd'.2.1 ⟨c, hc, heq.symm⟩
  simp [Env.type?, h.2.2 c hc, Decl.typeOf?, hne₁, hne₂, Ctor.find?_name hd'.2.2 hc]

/-- The family of a declaration in force, with distinct names, carries no rules. -/
theorem Env.arity_name {E : Env} {d : IndDecl} (h : E.InForce d) (hd : d.NamesDistinct) :
    E.arity d.name = none := by
  have hne : d.name ≠ d.recName := by
    intro heq
    have := hd
    simp only [IndDecl.NamesDistinct, IndDecl.names, List.nodup_cons, List.mem_cons] at this
    exact this.1 (Or.inl heq)
  simp [Env.arity, h.1, hne]

/-- Arguments typed against a telescope up to definitional equality, extended by one. -/
theorem KArgsDefEq.append_singleton {Γ : Ctx} {Θ as : List Term} (h : KArgsDefEq E S U k1 Γ Θ as)
    (hlt : as.length < Θ.length) {a B : Term} (ha : Chk E S U k1 Γ a B)
    (hB : S.DefEq B ((Θ[Θ.length - 1 - as.length]'(by omega)).instRev as)) :
    KArgsDefEq E S U k1 Γ Θ (as ++ [a]) := by
  refine ⟨by simp; omega, fun i hi ↦ ?_⟩
  rcases Nat.lt_or_ge i as.length with hi' | hi'
  · obtain ⟨B', hB', hB'e⟩ := h.typed i hi'
    refine ⟨B', by rwa [List.getElem_append_left hi'], ?_⟩
    rwa [List.take_append_of_le_length (Nat.le_of_lt hi')]
  · have hi'' : i = as.length := by simp at hi; omega
    subst hi''
    refine ⟨B, by simpa using ha, ?_⟩
    simpa only [List.take_left] using hB

/-- Arguments typed against the outer part of a telescope. -/
theorem KArgsDefEq.of_append_outer {Γ : Ctx} {Θ₁ Θ₂ as : List Term}
    (h : KArgsDefEq E S U k1 Γ Θ₂ as) : KArgsDefEq E S U k1 Γ (Θ₁ ++ Θ₂) as := by
  refine ⟨by simp; have := h.len; omega, fun i hi ↦ ?_⟩
  obtain ⟨B, hB, hBe⟩ := h.typed i hi
  refine ⟨B, hB, ?_⟩
  have hlen := h.len
  rw [List.getElem_append_right (by simp; omega)]
  have e : (Θ₁ ++ Θ₂).length - 1 - i - Θ₁.length = Θ₂.length - 1 - i := by simp; omega
  rw [getElem_congr_idx e]
  exact hBe

/-- Arguments typed up to erasure are typed up to definitional equality. -/
theorem KArgsTyped.toDefEq {Γ : Ctx} {Θ as : List Term} (h : KArgsTyped E S U k1 Γ Θ as) :
    KArgsDefEq E S U k1 Γ Θ as :=
  ⟨h.len, fun i hi ↦ by
    obtain ⟨A, hAe, hA⟩ := h.typed i hi
    exact ⟨A, hA, RuleSet.DefEq.of_erase_eq hAe⟩⟩

namespace IndDecl

variable (d : IndDecl)

/-! ### The telescope of a recursive field in the pattern context -/

/-- The field `nearlier` from the outside of the argument list, as an entry of the argument
types. -/
theorem argTypes_getElem_rev (as : List CtorArg) {nearlier : Nat} (h : nearlier < as.length) :
    (d.argTypes as)[as.length - 1 - nearlier]'(by simp; omega) =
      d.argType nearlier (as.reverse[nearlier]'(by simpa using h)) := by
  rw [argTypes_getElem _ _ _ (by omega), List.getElem_reverse]
  congr 1
  omega

/-- The telescope of a recursive field, lifted into the pattern context, is well formed
there. -/
theorem ihTele_wf (hE : E.ClosedTypes) {c : Ctor}
    (hctorΓ : KWfCtx E S d.recLevels k1 (d.argTypes c.args ++ d.params))
    (hbase : KWfCtx E S d.recLevels k1 d.baseTele)
    {nearlier : Nat} {Θ idx : List Term} (hne : nearlier < c.args.length)
    (hfield : c.args.reverse[nearlier]'(by simpa using hne) = .recur Θ idx) :
    KWfCtx E S d.recLevels k1
      (liftTele (c.args.length - 1 - nearlier + 1) 0 (liftTele (d.ctors.length + 1) nearlier Θ)
        ++ d.patTele c) := by
  have hrl : c.args.length - 1 - nearlier < (d.argTypes c.args).length := by simp; omega
  have hent : (d.argTypes c.args)[c.args.length - 1 - nearlier]'hrl =
      pis Θ (mkApp d.self (varsFrom (Θ.length + nearlier) d.params.length ++ idx)) := by
    rw [argTypes_getElem_rev d c.args hne, hfield]
    rfl
  have hsplit : d.argTypes c.args ++ d.params =
      (d.argTypes c.args).take (c.args.length - 1 - nearlier) ++
        (d.argTypes c.args)[c.args.length - 1 - nearlier] ::
          ((d.argTypes c.args).drop (c.args.length - 1 - nearlier + 1) ++ d.params) := by
    rw [← List.cons_append, ← List.drop_eq_getElem_cons hrl, ← List.append_assoc,
      List.take_append_drop]
  have hK : KType E S d.recLevels k1
      ((d.argTypes c.args).drop (c.args.length - 1 - nearlier + 1) ++ d.params)
      ((d.argTypes c.args)[c.args.length - 1 - nearlier]'hrl) := by
    rw [hsplit] at hctorΓ
    exact KWfCtx.entry' hctorΓ
  have hdropΓ : KWfCtx E S d.recLevels k1
      ((d.argTypes c.args).drop (c.args.length - 1 - nearlier + 1) ++ d.params) := by
    have := KWfCtx.drop hctorΓ (c.args.length - 1 - nearlier + 1)
    rwa [List.drop_append_of_le_length (by simp; omega)] at this
  rw [hent] at hK
  obtain ⟨hΘΓ, -⟩ := KType.pis_inv hdropΓ hK
  have h₁ := KWfCtx.weakenMid hE (Δ := (d.argTypes c.args).take (c.args.length - 1 - nearlier + 1))
    (Γ := (d.argTypes c.args).drop (c.args.length - 1 - nearlier + 1) ++ d.params)
    (by rwa [← List.append_assoc, List.take_append_drop]) hΘΓ
  rw [List.append_assoc _ (List.take _ _), ← List.append_assoc (List.take _ _),
    List.take_append_drop, List.length_take_of_le (by simp; omega), ← List.append_assoc] at h₁
  have h₂ := KWfCtx.weakenMid hE (Δ := d.minorsFrom d.ctors 0 ++ [d.motiveType]) (Γ := d.params)
    (by simpa [baseTele, List.append_assoc] using hbase) h₁
  rw [liftTele_append, List.length_append, List.length_singleton, minorsFrom_length,
    argTypes_length] at h₂
  have hcomm : liftTele (d.ctors.length + 1) (0 + c.args.length)
        (liftTele (c.args.length - 1 - nearlier + 1) 0 Θ) =
      liftTele (c.args.length - 1 - nearlier + 1) 0 (liftTele (d.ctors.length + 1) nearlier Θ) := by
    rw [liftTele_comm _ _ _ _ (Nat.zero_le _) Θ, Nat.zero_add]
    congr 2
    omega
  rw [hcomm] at h₂
  simpa [patTele, baseTele, List.append_assoc] using h₂

end IndDecl

theorem take_append_add {α : Type _} : ∀ (l₁ l₂ : List α) (i : Nat),
    (l₁ ++ l₂).take (l₁.length + i) = l₁ ++ l₂.take i
  | [], l₂, i => by simp
  | a :: l₁, l₂, i => by
    rw [List.cons_append, List.length_cons, Nat.add_right_comm, List.take_succ_cons,
      take_append_add l₁ l₂ i, List.cons_append]

theorem Term.TeleClosed.of_append : ∀ {Θ₁ Θ₂ : List Term} {k : Nat},
    TeleClosed (Θ₁ ++ Θ₂) k → TeleClosed Θ₂ k
  | [], _, _, h => h
  | _ :: Θ₁, _, _, h => TeleClosed.of_append (Θ₁ := Θ₁) h.2

namespace IndDecl

variable (d : IndDecl)

/-! ### The indices and the field, in the pattern context -/

/-- The indices of a recursive field are typed against the index telescope, from the typing
of the field's result type `D p̄ s̄`. -/
theorem recur_indices_typed (hS : S.Stable) (hL : S.LevelCompat)
    (hnameT : E.type? d.name = some (d.nlevels, d.familyType))
    (hFlw : d.familyType.LevelWF d.nlevels) {Γ : Ctx} {idx : List Term} {j : Nat}
    (hidxlen : idx.length = d.indices.length)
    (hK : KType E S U k1 Γ (mkApp d.self (varsFrom j d.params.length ++ idx))) :
    KArgsDefEq E S U k1 Γ (d.indices ++ d.params) (varsFrom j d.params.length ++ idx) := by
  obtain ⟨D₀, ℓ₀, hD₀, _⟩ := hK
  have hfam : d.familyType.instL (Level.params d.nlevels) =
      pis (d.indices ++ d.params) (sort d.level) := by
    rw [instL_params hFlw, familyType, pis_append]
  exact (Inf.const_spine_inv hS hL hnameT hfam hD₀ (by simp [hidxlen]; omega)).1

/-- The `l`-th index of a recursive field, lifted into the pattern context extended by the
field's telescope, checks against the recursor's index entry instantiated by the parameters,
the motive, the minor premises, and the earlier indices. -/
theorem ihIndex_chk (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    (hnameT : E.type? d.name = some (d.nlevels, d.familyType))
    (hFlw : d.familyType.LevelWF d.nlevels) (hcl : d.Closed) {c : Ctor}
    (hctorΓ : KWfCtx E S d.recLevels k1 (d.argTypes c.args ++ d.params))
    {nearlier : Nat} {Θ idx : List Term} (hne : nearlier < c.args.length)
    (hfield : c.args.reverse[nearlier]'(by simpa using hne) = .recur Θ idx)
    (hidxlen : idx.length = d.indices.length) {l : Nat} (hl : l < idx.length) :
    ∃ B, Chk E S d.recLevels k1
      (liftTele (c.args.length - 1 - nearlier + 1) 0 (liftTele (d.ctors.length + 1) nearlier Θ)
        ++ d.patTele c)
      ((idx[l].liftN (d.ctors.length + 1) (Θ.length + nearlier)).liftN
        (c.args.length - 1 - nearlier + 1) Θ.length) B ∧
    S.DefEq B (((liftTele (d.ctors.length + 1) 0 d.indices)[d.indices.length - 1 - l]'(by
        simp; omega)).instRev
      (varsFrom (Θ.length + c.args.length + d.ctors.length + 1) d.params.length ++
        [bvar (Θ.length + c.args.length + d.ctors.length)] ++
        varsFrom (Θ.length + c.args.length) d.ctors.length ++
        (idx.map (fun s ↦ (s.liftN (d.ctors.length + 1) (Θ.length + nearlier)).liftN
          (c.args.length - 1 - nearlier + 1) Θ.length)).take l)) := by
  have hrl : c.args.length - 1 - nearlier < (d.argTypes c.args).length := by simp; omega
  have hent : (d.argTypes c.args)[c.args.length - 1 - nearlier]'hrl =
      pis Θ (mkApp d.self (varsFrom (Θ.length + nearlier) d.params.length ++ idx)) := by
    rw [argTypes_getElem_rev d c.args hne, hfield]
    rfl
  have hsplit : d.argTypes c.args ++ d.params =
      (d.argTypes c.args).take (c.args.length - 1 - nearlier) ++
        (d.argTypes c.args)[c.args.length - 1 - nearlier] ::
          ((d.argTypes c.args).drop (c.args.length - 1 - nearlier + 1) ++ d.params) := by
    rw [← List.cons_append, ← List.drop_eq_getElem_cons hrl, ← List.append_assoc,
      List.take_append_drop]
  have hK : KType E S d.recLevels k1
      ((d.argTypes c.args).drop (c.args.length - 1 - nearlier + 1) ++ d.params)
      ((d.argTypes c.args)[c.args.length - 1 - nearlier]'hrl) := by
    rw [hsplit] at hctorΓ
    exact KWfCtx.entry' hctorΓ
  have hdropΓ : KWfCtx E S d.recLevels k1
      ((d.argTypes c.args).drop (c.args.length - 1 - nearlier + 1) ++ d.params) := by
    have := KWfCtx.drop hctorΓ (c.args.length - 1 - nearlier + 1)
    rwa [List.drop_append_of_le_length (by simp; omega)] at this
  rw [hent] at hK
  obtain ⟨-, hbody⟩ := KType.pis_inv hdropΓ hK
  have hargs := d.recur_indices_typed hS hL hnameT hFlw hidxlen hbody
  obtain ⟨B, hB₀, hBe⟩ := hargs.typed (d.params.length + l) (by simp; omega)
  have hB : Chk E S d.recLevels k1
      (Θ ++ ((d.argTypes c.args).drop (c.args.length - 1 - nearlier + 1) ++ d.params))
      (idx[l]'hl) B := by
    convert hB₀ using 1
    rw [List.getElem_append_right (by simp)]
    simp
  have hlenIP : (d.indices ++ d.params).length = d.indices.length + d.params.length := by simp
  have hidx : (d.indices ++ d.params).length - 1 - (d.params.length + l) =
      d.indices.length - 1 - l := by omega
  have ht : (varsFrom (Θ.length + nearlier) d.params.length ++ idx).take (d.params.length + l) =
      varsFrom (Θ.length + nearlier) d.params.length ++ idx.take l := by
    have := take_append_add (varsFrom (Θ.length + nearlier) d.params.length) idx l
    rwa [varsFrom_length] at this
  rw [getElem_congr_idx hidx, List.getElem_append_left (by omega), ht] at hBe
  -- the index entry is closed below the earlier indices and the parameters
  have hIcl : ClosedN d.indices[d.indices.length - 1 - l] (l + d.params.length) := by
    have := hcl.2.1.getElem (d.indices.length - 1 - l) (by omega)
    have e : d.indices.length - 1 - (d.indices.length - 1 - l) = l := by omega
    rwa [e] at this
  -- weaken by the later fields and the field, then by the minor premises and the motive
  have h₁ := Chk.weakenMid hE hB ((d.argTypes c.args).take (c.args.length - 1 - nearlier + 1))
  rw [List.length_take_of_le (by simp; omega), List.append_assoc _ (List.take _ _),
    ← List.append_assoc (List.take _ _), List.take_append_drop, ← List.append_assoc] at h₁
  have h₂ := Chk.weakenMid hE h₁ (d.minorsFrom d.ctors 0 ++ [d.motiveType])
  rw [liftTele_append, List.length_append, List.length_singleton, minorsFrom_length,
    argTypes_length, List.length_append, liftTele_length, argTypes_length] at h₂
  have hcomm : liftTele (d.ctors.length + 1) (0 + c.args.length)
        (liftTele (c.args.length - 1 - nearlier + 1) 0 Θ) =
      liftTele (c.args.length - 1 - nearlier + 1) 0 (liftTele (d.ctors.length + 1) nearlier Θ) := by
    rw [liftTele_comm _ _ _ _ (Nat.zero_le _) Θ, Nat.zero_add]
    congr 2
    omega
  rw [hcomm] at h₂
  have hterm : (idx[l].liftN (d.ctors.length + 1) (Θ.length + nearlier)).liftN
      (c.args.length - 1 - nearlier + 1) Θ.length =
      liftN (d.ctors.length + 1) (liftN (c.args.length - 1 - nearlier + 1) idx[l] Θ.length)
        (Θ.length + c.args.length) := by
    rw [liftN'_comm idx[l] (d.ctors.length + 1) (c.args.length - 1 - nearlier + 1)
      (Θ.length + nearlier) Θ.length (by omega)]
    congr 1
    omega
  rw [← hterm] at h₂
  refine ⟨_, by simpa [patTele, baseTele, List.append_assoc] using h₂, ?_⟩
  -- the type, lifted twice
  have hBe' := (hBe.liftN (c.args.length - 1 - nearlier + 1) Θ.length).liftN (d.ctors.length + 1)
    (Θ.length + c.args.length)
  have hIcl' : ClosedN d.indices[d.indices.length - 1 - l]
      (varsFrom (Θ.length + nearlier) d.params.length ++ idx.take l).length := by
    simp only [List.length_append, varsFrom_length, List.length_take_of_le (Nat.le_of_lt hl)]
    rwa [Nat.add_comm] at hIcl
  rw [instRev_liftN_of_closed hIcl', instRev_liftN_of_closed (by simpa using hIcl'),
    List.map_append, List.map_append, map_liftN_varsFrom_of_le (by omega),
    map_liftN_varsFrom_of_le (by omega), List.map_map, List.map_take] at hBe'
  refine hBe'.trans hS hL (RuleSet.DefEq.of_erase_eq ?_)
  congr 1
  -- the target entry through the gap
  rw [liftTele_getElem _ _ _ _ (by omega)]
  have e : 0 + (d.indices.length - 1 - (d.indices.length - 1 - l)) = l := by omega
  rw [e, List.append_assoc (varsFrom _ _) [_] (varsFrom _ _)]
  have hgap := instRev_liftN_gap d.indices[d.indices.length - 1 - l]
    (varsFrom (Θ.length + c.args.length + d.ctors.length + 1) d.params.length)
    ([bvar (Θ.length + c.args.length + d.ctors.length)] ++
      varsFrom (Θ.length + c.args.length) d.ctors.length)
    ((idx.map (fun s ↦ (s.liftN (d.ctors.length + 1) (Θ.length + nearlier)).liftN
      (c.args.length - 1 - nearlier + 1) Θ.length)).take l)
  simp only [List.length_append, List.length_singleton, varsFrom_length,
    List.length_take_of_le (show l ≤ (idx.map _).length by simpa using Nat.le_of_lt hl),
    Nat.add_comm 1 d.ctors.length] at hgap
  rw [hgap]
  congr 2
  · congr 1
    omega
  · congr 1
    apply List.map_congr_left
    intro s _
    simp only [Function.comp]
    rw [liftN'_comm s (d.ctors.length + 1) (c.args.length - 1 - nearlier + 1)
      (Θ.length + nearlier) Θ.length (by omega)]
    congr 1
    omega

end IndDecl

/-- Arguments typed against a telescope up to definitional equality, extended by a list. -/
theorem KArgsDefEq.append_list {Γ : Ctx} {Θ as : List Term} (h : KArgsDefEq E S U k1 Γ Θ as)
    {bs : List Term} (hlen : as.length + bs.length ≤ Θ.length)
    (hbs : ∀ (l : Nat) (hl : l < bs.length), ∃ B, Chk E S U k1 Γ bs[l] B ∧
      S.DefEq B ((Θ[Θ.length - 1 - (as.length + l)]'(by omega)).instRev (as ++ bs.take l))) :
    KArgsDefEq E S U k1 Γ Θ (as ++ bs) := by
  refine ⟨by simp; omega, fun i hi ↦ ?_⟩
  rcases Nat.lt_or_ge i as.length with hi' | hi'
  · obtain ⟨B', hB', hB'e⟩ := h.typed i hi'
    refine ⟨B', by rwa [List.getElem_append_left hi'], ?_⟩
    rwa [List.take_append_of_le_length (Nat.le_of_lt hi')]
  · obtain ⟨l, rfl⟩ : ∃ l, i = as.length + l := ⟨i - as.length, by omega⟩
    have hl : l < bs.length := by simp at hi; omega
    obtain ⟨B, hB, hBe⟩ := hbs l hl
    refine ⟨B, ?_, ?_⟩
    · convert hB using 1
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    · rw [take_append_add]; exact hBe

namespace IndDecl

variable (d : IndDecl)

/-- The telescope of the recursor's type is closed. -/
theorem recTele_closed (hcl : d.Closed) : TeleClosed d.recTele 0 := by
  have := d.recType_closed hcl
  rw [recType_eq] at this
  exact (ClosedN.pis_inv this).1

theorem baseTele_closed (hcl : d.Closed) : TeleClosed d.baseTele 0 :=
  (d.recTele_closed hcl).of_append

/-- The recursive field applied to the variables of its telescope, in the pattern context
extended by the telescope: it infers a type erasing to the family at the parameters and the
field's indices. -/
theorem ihMajor_inf (hE : E.ClosedTypes) {c : Ctor} (hpat : KWfCtx E S d.recLevels k1 (d.patTele c))
    {nearlier : Nat} {Θ idx : List Term} (hne : nearlier < c.args.length)
    (hfield : c.args.reverse[nearlier]'(by simpa using hne) = .recur Θ idx) :
    ∃ T, Inf E S d.recLevels k1
      (liftTele (c.args.length - 1 - nearlier + 1) 0 (liftTele (d.ctors.length + 1) nearlier Θ)
        ++ d.patTele c)
      (mkApp (bvar (Θ.length + (c.args.length - 1 - nearlier))) (varsFrom 0 Θ.length)) T ∧
    KType E S d.recLevels k1
      (liftTele (c.args.length - 1 - nearlier + 1) 0 (liftTele (d.ctors.length + 1) nearlier Θ)
        ++ d.patTele c) T ∧
    T.erase = (mkApp d.self (varsFrom (Θ.length + c.args.length + d.ctors.length + 1)
      d.params.length ++ idx.map (fun s ↦ (s.liftN (d.ctors.length + 1) (Θ.length + nearlier)).liftN
        (c.args.length - 1 - nearlier + 1) Θ.length))).erase := by
  have hrl : c.args.length - 1 - nearlier < (d.patTele c).length := by
    rw [patTele_length, patternLength]; omega
  have hent : (d.patTele c)[c.args.length - 1 - nearlier]'hrl =
      (pis Θ (mkApp d.self (varsFrom (Θ.length + nearlier) d.params.length ++ idx))).liftN
        (d.ctors.length + 1) nearlier := by
    rw [List.getElem_of_eq (show d.patTele c = liftTele (d.ctors.length + 1) 0 (d.argTypes c.args)
      ++ d.baseTele from rfl) (by rw [patTele_length, patternLength]; omega),
      List.getElem_append_left (by simp; omega),
      liftTele_getElem _ _ _ _ (by simp; omega), argTypes_getElem_rev d c.args hne, hfield]
    simp only [argType, argTypes_length, Nat.zero_add]
    congr 1
    omega
  have hf : Inf E S d.recLevels k1 (d.patTele c) (bvar (c.args.length - 1 - nearlier))
      (((d.patTele c)[c.args.length - 1 - nearlier]'hrl).liftN
        (c.args.length - 1 - nearlier + 1)) :=
    .var (Ctx.Lookup.of_getElem _ _ hrl)
  have hP := KWfCtx.lookup hE hpat (Ctx.Lookup.of_getElem _ _ hrl)
  rw [hent, liftN_pis, liftN_pis, liftTele_length] at hf hP
  obtain ⟨T, hT, hTK, hTe⟩ := Inf.app_vars hE hf hP rfl
  rw [liftTele_length, liftTele_length] at hT
  refine ⟨T, ?_, hTK, ?_⟩
  · convert hT using 2
    simp [Term.liftN, liftVar_base']
    omega
  · rw [hTe, liftN_mkApp, liftN_mkApp, List.map_append, List.map_append,
      map_liftN_varsFrom_of_le (by omega), map_liftN_varsFrom_of_le (by omega), List.map_map]
    simp only [IndDecl.self, Term.liftN]
    congr 3
    · congr 1
      omega
    · apply List.map_congr_left
      intro s _
      simp only [Function.comp]
      congr 2 <;> omega

/-- The parameters, the motive, and the minor premises, as variables of the pattern context
extended by a telescope, are typed against the outer entries of the recursor's telescope. -/
theorem ihVars_typed (hE : E.ClosedTypes) (hcl : d.Closed) {c : Ctor} {Θ'' : List Term}
    (hΓ : KWfCtx E S d.recLevels k1 (Θ'' ++ d.patTele c)) :
    KArgsDefEq E S d.recLevels k1 (Θ'' ++ d.patTele c) d.recTele
      (varsFrom (Θ''.length + c.args.length) (d.ctors.length + 1 + d.params.length)) := by
  have hΓ' : KWfCtx E S d.recLevels k1
      ((Θ'' ++ liftTele (d.ctors.length + 1) 0 (d.argTypes c.args)) ++ liftTele 0 0 d.baseTele ++
        []) := by
    simpa [patTele, List.append_assoc, liftTele_zero] using hΓ
  have h := KArgsTyped.vars_liftTele hE hΓ'
  rw [liftTele_zero, List.append_nil, List.append_assoc] at h
  rw [liftTele_eq_of_closed (d.baseTele_closed hcl) _ (Nat.zero_le _)] at h
  simp only [List.length_append, liftTele_length, argTypes_length, baseTele_length] at h
  exact h.toDefEq.of_append_outer (Θ₁ := [d.majorType] ++ liftTele (d.ctors.length + 1) 0 d.indices)

/-! ### Instances of the recursor's body and major premise -/

/-- The body of the recursor's type instantiated by a redex's arguments: the motive applied
to the indices and the major premise. -/
theorem recBody_instRev (ps : List Term) (C : Term) (ms is : List Term) (x : Term)
    (hps : ps.length = d.params.length) (hms : ms.length = d.ctors.length)
    (his : is.length = d.indices.length) :
    d.recBody.instRev (ps ++ [C] ++ ms ++ is ++ [x]) = mkApp C (is ++ [x]) := by
  have hL : (ps ++ [C] ++ ms ++ is ++ [x]).length =
      d.params.length + 1 + d.ctors.length + d.indices.length + 1 := by simp; omega
  rw [recBody, instRev_mkApp, List.map_append, List.map_cons, List.map_nil, instRev_eq_instRevAt,
    instRevAt_bvar_mem _ (Nat.zero_le _) (by omega), liftN_zero,
    map_instRev_varsFrom_segment (by omega), instRev_eq_instRevAt,
    instRevAt_bvar_mem _ (Nat.zero_le _) (by omega), liftN_zero]
  have e₁ : 0 + (ps ++ [C] ++ ms ++ is ++ [x]).length - 1 -
      (1 + d.indices.length + d.ctors.length) =
      ps.length := by omega
  have e₂ : 0 + (ps ++ [C] ++ ms ++ is ++ [x]).length - 1 - 0 = (ps ++ [C] ++ ms ++ is).length := by
    simp; omega
  have e₃ : (ps ++ [C] ++ ms ++ is ++ [x]).length - 1 - d.indices.length =
      (ps ++ [C] ++ ms).length := by simp; omega
  have hhead : (ps ++ [C] ++ ms ++ is ++ [x])[ps.length]'(by simp) = C := by
    rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp),
      List.getElem_append_left (by simp), List.getElem_concat_length rfl]
  have hlast : (ps ++ [C] ++ ms ++ is ++ [x])[(ps ++ [C] ++ ms ++ is).length]'(by simp) = x :=
    List.getElem_concat_length rfl _
  have hmid : (List.drop (ps ++ [C] ++ ms).length (ps ++ [C] ++ ms ++ is ++ [x])).take
      d.indices.length = is := by
    rw [List.append_assoc (ps ++ [C] ++ ms) is [x], List.drop_left, List.take_left' his]
  rw [getElem_congr_idx e₁, getElem_congr_idx e₂, e₃, hhead, hlast, hmid]

/-- The major premise of the recursor's type instantiated by the parameters, the motive, the
minor premises, and the indices: the family at the parameters and the indices. -/
theorem majorType_instRev (ps : List Term) (C : Term) (ms is : List Term)
    (hps : ps.length = d.params.length) (hms : ms.length = d.ctors.length)
    (his : is.length = d.indices.length) :
    d.majorType.instRev (ps ++ [C] ++ ms ++ is) = mkApp d.self (ps ++ is) := by
  have hL : (ps ++ [C] ++ ms ++ is).length =
      d.params.length + 1 + d.ctors.length + d.indices.length := by simp; omega
  rw [majorType, instRev_mkApp, IndDecl.self, instRev_const, List.map_append,
    map_instRev_varsFrom_segment (by omega), map_instRev_varsFrom_segment (by omega)]
  have e₁ : (ps ++ [C] ++ ms ++ is).length - (d.indices.length + d.ctors.length + 1) -
      d.params.length = 0 := by omega
  have e₂ : (ps ++ [C] ++ ms ++ is).length - 0 - d.indices.length = (ps ++ [C] ++ ms).length := by
    simp; omega
  rw [e₁, e₂, List.drop_zero, List.drop_left, List.take_of_length_le (Nat.le_of_eq his),
    List.append_assoc ps [C] ms, List.append_assoc ps ([C] ++ ms) is, List.take_left' hps]

/-! ### The induction hypothesis terms -/

/-- The recursor's index entry for the `l`-th index, in the recursor's telescope. -/
theorem recTele_getElem_index {l : Nat} (hl : l < d.indices.length) :
    d.recTele[d.indices.length - l]'(by simp [recArity]; omega) =
      (liftTele (d.ctors.length + 1) 0 d.indices)[d.indices.length - 1 - l]'(by simp; omega) := by
  rw [List.getElem_of_eq (show d.recTele = d.majorType :: (liftTele (d.ctors.length + 1) 0 d.indices
    ++ d.baseTele) by simp [recTele]) (by simp [recArity]; omega)]
  have e : d.indices.length - l = d.indices.length - 1 - l + 1 := by omega
  rw [getElem_congr_idx e, List.getElem_cons_succ, List.getElem_append_left (by simp; omega)]

/-- The body of an induction hypothesis term, in the pattern context extended by the field's
telescope: the recursor applied to the parameters, the motive, the minor premises, the field's
indices, and the field infers a type erasing to the motive applied to the indices and the
field. -/
theorem ihBody_inf (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) (hcl : d.Closed)
    (hrecT : E.type? d.recName = some (d.recLevels, d.recType))
    (hnameT : E.type? d.name = some (d.nlevels, d.familyType))
    (hRlw : d.recType.LevelWF d.recLevels) (hFlw : d.familyType.LevelWF d.nlevels)
    (hrec : KType E S d.recLevels k1 [] d.recType) {c : Ctor}
    (hctorΓ : KWfCtx E S d.recLevels k1 (d.argTypes c.args ++ d.params))
    (hpat : KWfCtx E S d.recLevels k1 (d.patTele c))
    {nearlier : Nat} {Θ idx : List Term} (hne : nearlier < c.args.length)
    (hfield : c.args.reverse[nearlier]'(by simpa using hne) = .recur Θ idx)
    (hidxlen : idx.length = d.indices.length) :
    ∃ T, Inf E S d.recLevels k1
      (liftTele (c.args.length - 1 - nearlier + 1) 0 (liftTele (d.ctors.length + 1) nearlier Θ)
        ++ d.patTele c)
      (mkApp (const d.recName (Level.params d.recLevels))
        (varsFrom (Θ.length + c.args.length + d.ctors.length + 1) d.params.length ++
          [bvar (Θ.length + c.args.length + d.ctors.length)] ++
          varsFrom (Θ.length + c.args.length) d.ctors.length ++
          idx.map (fun s ↦ (s.liftN (d.ctors.length + 1) (Θ.length + nearlier)).liftN
            (c.args.length - 1 - nearlier + 1) Θ.length) ++
          [mkApp (bvar (Θ.length + (c.args.length - 1 - nearlier))) (varsFrom 0 Θ.length)])) T ∧
      KType E S d.recLevels k1
        (liftTele (c.args.length - 1 - nearlier + 1) 0 (liftTele (d.ctors.length + 1) nearlier Θ)
          ++ d.patTele c) T ∧
      T.erase = (mkApp (bvar (Θ.length + c.args.length + d.ctors.length))
        (idx.map (fun s ↦ (s.liftN (d.ctors.length + 1) (Θ.length + nearlier)).liftN
          (c.args.length - 1 - nearlier + 1) Θ.length) ++
          [mkApp (bvar (Θ.length + (c.args.length - 1 - nearlier))) (varsFrom 0 Θ.length)])).erase
    := by
  set Γ' := liftTele (c.args.length - 1 - nearlier + 1) 0 (liftTele (d.ctors.length + 1) nearlier Θ)
    ++ d.patTele c with hΓ'
  set idx'' := idx.map (fun s ↦ (s.liftN (d.ctors.length + 1) (Θ.length + nearlier)).liftN
    (c.args.length - 1 - nearlier + 1) Θ.length) with hidx''
  set vars := varsFrom (Θ.length + c.args.length + d.ctors.length + 1) d.params.length ++
    [bvar (Θ.length + c.args.length + d.ctors.length)] ++
    varsFrom (Θ.length + c.args.length) d.ctors.length with hvarsDef
  have hbase : KWfCtx E S d.recLevels k1 d.baseTele := by
    have := KWfCtx.drop hpat (liftTele (d.ctors.length + 1) 0 (d.argTypes c.args)).length
    rwa [patTele, List.drop_left] at this
  have hΓ'wf : KWfCtx E S d.recLevels k1 Γ' := d.ihTele_wf hE hctorΓ hbase hne hfield
  have hf : Inf E S d.recLevels k1 Γ' (const d.recName (Level.params d.recLevels)) d.recType := by
    have := Bidir.const (E := E) (S := S) (U := d.recLevels) (k1 := k1) (Γ := Γ') hrecT (by simp)
      (Level.params_wf _)
    rwa [instL_params hRlw] at this
  have hP : KType E S d.recLevels k1 Γ' d.recType := by
    have := KType.weakenMany hE Γ' hrec
    rwa [List.append_nil, (d.recType_closed hcl).liftN_eq (Nat.zero_le _)] at this
  have he : d.recType.erase = (pis d.recTele d.recBody).erase := by rw [recType_eq]
  have hvars := d.ihVars_typed hE hcl hΓ'wf
  rw [liftTele_length, liftTele_length] at hvars
  have hvarsEq : varsFrom (Θ.length + c.args.length) (d.ctors.length + 1 + d.params.length) =
      vars := by
    rw [hvarsDef, show d.ctors.length + 1 + d.params.length =
      (d.params.length + 1) + d.ctors.length by omega, varsFrom_add, varsFrom_succ']
  rw [hvarsEq] at hvars
  have hvarsLen : vars.length = d.params.length + 1 + d.ctors.length := by simp [hvarsDef]; omega
  have hidx''Len : idx''.length = d.indices.length := by simp [hidx'', hidxlen]
  have hidxs : KArgsDefEq E S d.recLevels k1 Γ' d.recTele (vars ++ idx'') := by
    refine KArgsDefEq.append_list hvars (bs := idx'')
      (by rw [hvarsLen, hidx''Len, recTele_length, recArity]; omega)
      (fun l hl ↦ ?_)
    have hl' : l < idx.length := by rwa [hidx''Len, ← hidxlen] at hl
    obtain ⟨B, hB, hBe⟩ := d.ihIndex_chk hE hS hL hnameT hFlw hcl hctorΓ hne hfield hidxlen hl'
    refine ⟨B, by simpa [hidx''] using hB, ?_⟩
    have e : d.recTele.length - 1 - (vars.length + l) = d.indices.length - l := by
      rw [hvarsLen, recTele_length, recArity]; omega
    rw [getElem_congr_idx e, recTele_getElem_index d (hidxlen ▸ hl')]
    exact hBe
  obtain ⟨Tm, hTm, hTmK, hTme⟩ := d.ihMajor_inf hE hpat hne hfield
  have hall : KArgsDefEq E S d.recLevels k1 Γ' d.recTele (vars ++ idx'' ++
      [mkApp (bvar (Θ.length + (c.args.length - 1 - nearlier))) (varsFrom 0 Θ.length)]) := by
    refine KArgsDefEq.append_singleton hidxs
      (by rw [List.length_append, hvarsLen, hidx''Len, recTele_length, recArity]; omega)
      (hTm.chk_self hTmK) ?_
    have e : d.recTele.length - 1 - (vars ++ idx'').length = 0 := by
      rw [List.length_append, hvarsLen, hidx''Len, recTele_length, recArity]; omega
    rw [getElem_congr_idx e]
    show S.DefEq Tm (d.majorType.instRev _)
    rw [hvarsDef, majorType_instRev d _ _ _ _ (by simp) (by simp) hidx''Len]
    exact RuleSet.DefEq.of_erase_eq hTme
  obtain ⟨T, hT, hTK, hTe⟩ := Inf.mkApp_of_defEq hE hS hL _
    (by rw [List.length_append, List.length_append, List.length_singleton, hvarsLen, hidx''Len,
      recTele_length, recArity]) hf hP he hall
  refine ⟨T, hT, hTK, ?_⟩
  rw [hTe, hvarsDef, recBody_instRev d _ _ _ _ _ (by simp) (by simp) hidx''Len]

/-- The induction hypothesis term of a recursive field checks, in the pattern context,
against a type erasing to the induction hypothesis of the minor premise, lifted over the
later minor premises. -/
theorem ihTerm_chk (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) (hcl : d.Closed)
    (hrecT : E.type? d.recName = some (d.recLevels, d.recType))
    (hnameT : E.type? d.name = some (d.nlevels, d.familyType))
    (hRlw : d.recType.LevelWF d.recLevels) (hFlw : d.familyType.LevelWF d.nlevels)
    (hrec : KType E S d.recLevels k1 [] d.recType) {k : Nat} (hk : k < d.ctors.length)
    (hctorΓ : KWfCtx E S d.recLevels k1 (d.argTypes (d.ctors[k]).args ++ d.params))
    (hpat : KWfCtx E S d.recLevels k1 (d.patTele (d.ctors[k])))
    {nearlier : Nat} {Θ idx : List Term} (hne : nearlier < (d.ctors[k]).args.length)
    (hfield : (d.ctors[k]).args.reverse[nearlier]'(by simpa using hne) = .recur Θ idx)
    (hidxlen : idx.length = d.indices.length) :
    ∃ B, Chk E S d.recLevels k1 (d.patTele (d.ctors[k]))
      (d.ihTerm (d.ctors[k]).args.length Θ idx nearlier ((d.ctors[k]).args.length - 1 - nearlier))
      B ∧
    B.erase = ((ihType (k + 1) Θ idx nearlier ((d.ctors[k]).args.length - 1 - nearlier) 0).liftN
      (d.ctors.length - k) (d.ctors[k]).args.length).erase := by
  obtain ⟨T, hT, hTK, hTe⟩ := d.ihBody_inf hE hS hL hcl hrecT hnameT hRlw hFlw hrec hctorΓ hpat
    hne hfield hidxlen
  have hbase : KWfCtx E S d.recLevels k1 d.baseTele := by
    have := KWfCtx.drop hpat (liftTele (d.ctors.length + 1) 0 (d.argTypes (d.ctors[k]).args)).length
    rwa [patTele, List.drop_left] at this
  have hΘ'' := d.ihTele_wf hE hctorΓ hbase hne hfield
  refine ⟨_, Chk.lams hΘ'' hTK (hT.chk_self hTK), ?_⟩
  rw [ihType, liftN_pis, erase_pis, erase_pis, liftTele_length, liftTele_length]
  simp only [Nat.zero_add, Nat.add_zero]
  congr 1
  · congr 1
    rw [liftTele_comm (k + 1) _ nearlier 0 (Nat.zero_le _),
      liftTele_comm (d.ctors.length + 1) _ nearlier 0 (Nat.zero_le _),
      show (d.ctors[k]).args.length - 1 - nearlier + 1 + nearlier = (d.ctors[k]).args.length by
        omega,
      liftTele_liftTele]
    congr 1
    omega
  · rw [hTe, liftN_mkApp, List.map_append, List.map_map, List.map_cons, List.map_nil, liftN_mkApp,
      map_liftN_varsFrom_of_ge (by omega)]
    congr 2
    · show bvar _ = bvar (liftVar _ _ _)
      rw [liftVar_le (by omega)]
      congr 1
      omega
    · congr 1
      · apply List.map_congr_left
        intro s _
        simp only [Function.comp]
        rw [liftN'_comm s (k + 1) _ (Θ.length + nearlier) Θ.length (by omega),
          liftN'_comm s (d.ctors.length + 1) _ (Θ.length + nearlier) Θ.length (by omega),
          show (d.ctors[k]).args.length - 1 - nearlier + 1 + (Θ.length + nearlier) =
            (d.ctors[k]).args.length + Θ.length by omega,
          liftN'_liftN' (Nat.le_refl _) (by omega)]
        congr 1
        omega
      · congr 2
        show bvar _ = bvar (liftVar _ _ _)
        rw [liftVar_lt (by omega)]

/-! ### The template -/

/-- The bookkeeping of the induction hypotheses: when the induction hypothesis term of each
recursive field checks against a type erasing to the field's hypothesis lifted by `n'` at the
fields, the terms, in application order, are typed against the telescope of hypotheses lifted
the same way, up to definitional equality, and the two lists have the same length. -/
theorem ihTerms_defEq_aux {Γ : Ctx} {nC n' : Nat} (hnC : 1 ≤ nC) (L : List CtorArg)
    (hfield : ∀ (j : Nat) (hj : j < L.length) {Θ idx : List Term}, L[j] = .recur Θ idx →
      ∃ B, Chk E S U k1 Γ (d.ihTerm L.length Θ idx j (L.length - 1 - j)) B ∧
        B.erase = ((ihType nC Θ idx j (L.length - 1 - j) 0).liftN n' L.length).erase) :
    (d.ihTermsFrom L.length L 0).length = (IndDecl.ihTypesFrom nC L 0 0).length ∧
    KArgsDefEq E S U k1 Γ (liftTele n' L.length (IndDecl.ihTypesFrom nC L 0 0))
      (d.ihTermsFrom L.length L 0) := by
  have key : ∀ j, j ≤ L.length → ∃ X Y : List Term, X.length = Y.length ∧
      IndDecl.ihTypesFrom nC L 0 0 = IndDecl.ihTypesFrom nC (L.drop j) j Y.length ++ X ∧
      d.ihTermsFrom L.length L 0 = Y ++ d.ihTermsFrom L.length (L.drop j) j ∧
      KArgsDefEq E S U k1 Γ (liftTele n' L.length (IndDecl.ihTypesFrom nC L 0 0)) Y := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨[], [], rfl, by simp, by simp, ⟨by simp, fun i hi ↦ absurd hi (by simp)⟩⟩
    | succ j ih =>
      intro hj
      obtain ⟨X, Y, hXY, hX, hY, hK⟩ := ih (by omega)
      have hjL : j < L.length := by omega
      rw [List.drop_eq_getElem_cons hjL] at hX hY
      have hrl : (L.drop (j + 1)).length = L.length - 1 - j := by simp; omega
      rcases hLj : L[j] with B | ⟨Θ, idx⟩
      · rw [hLj] at hX hY
        exact ⟨X, Y, hXY, hX, hY, hK⟩
      · rw [hLj, ihTypesFrom_recur, hrl] at hX
        rw [hLj, ihTermsFrom_recur, hrl, List.append_cons] at hY
        obtain ⟨B, hB, hBe⟩ := hfield j hjL hLj
        refine ⟨ihType nC Θ idx j (L.length - 1 - j) Y.length :: X,
          Y ++ [d.ihTerm L.length Θ idx j (L.length - 1 - j)], by simp [hXY], ?_, hY, ?_⟩
        · rw [hX, List.length_append, List.length_singleton, List.append_assoc,
            List.singleton_append]
        · have hlen : (IndDecl.ihTypesFrom nC L 0 0).length =
              (IndDecl.ihTypesFrom nC (L.drop (j + 1)) (j + 1) (Y.length + 1)).length + 1 +
                Y.length := by
            rw [hX, List.length_append, List.length_append, List.length_singleton, hXY]
          refine hK.append_singleton (by rw [liftTele_length, hlen]; omega) hB ?_
          have hidx : (liftTele n' L.length (IndDecl.ihTypesFrom nC L 0 0)).length - 1 -
              Y.length =
              (IndDecl.ihTypesFrom nC (L.drop (j + 1)) (j + 1) (Y.length + 1)).length := by
            rw [liftTele_length, hlen]; omega
          have hentry : (IndDecl.ihTypesFrom nC L 0 0)[
              (IndDecl.ihTypesFrom nC (L.drop (j + 1)) (j + 1) (Y.length + 1)).length]'(by
                rw [hlen]; omega) =
              ihType nC Θ idx j (L.length - 1 - j) Y.length := by
            rw [List.getElem_of_eq hX, List.getElem_append_left (by simp),
              List.getElem_concat_length rfl]
          rw [getElem_congr_idx hidx, liftTele_getElem n' L.length _ _ (by rw [hlen]; omega),
            hentry, ihType_lift nC Θ idx j (L.length - 1 - j) Y.length hnC,
            show L.length + ((IndDecl.ihTypesFrom nC L 0 0).length - 1 -
              (IndDecl.ihTypesFrom nC (L.drop (j + 1)) (j + 1) (Y.length + 1)).length) =
              Y.length + L.length by rw [hlen]; omega,
            ← liftN'_comm _ n' Y.length L.length 0 (Nat.zero_le _), instRev_eq_instRevAt,
            instRevAt_liftN_cancel']
          exact RuleSet.DefEq.of_erase_eq hBe
  obtain ⟨X, Y, hXY, hX, hY, hK⟩ := key L.length (Nat.le_refl _)
  rw [List.drop_length] at hX hY
  simp only [IndDecl.ihTypesFrom, List.nil_append] at hX
  simp only [IndDecl.ihTermsFrom, List.append_nil] at hY
  rw [hY]
  exact ⟨by rw [hX, hXY], hK⟩

/-- The induction hypothesis terms of the `k`-th constructor are typed, in the pattern
context, against the telescope of induction hypotheses lifted over the later minor premises,
up to definitional equality. -/
theorem ihTerms_defEq (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) (hcl : d.Closed)
    (hrecT : E.type? d.recName = some (d.recLevels, d.recType))
    (hnameT : E.type? d.name = some (d.nlevels, d.familyType))
    (hRlw : d.recType.LevelWF d.recLevels) (hFlw : d.familyType.LevelWF d.nlevels)
    (hrec : KType E S d.recLevels k1 [] d.recType) {k : Nat} (hk : k < d.ctors.length)
    (hctorΓ : KWfCtx E S d.recLevels k1 (d.argTypes (d.ctors[k]).args ++ d.params))
    (hpat : KWfCtx E S d.recLevels k1 (d.patTele (d.ctors[k])))
    (hidxlen : ∀ (i : Nat) (hi : i < (d.ctors[k]).args.length) {Θ idx : List Term},
      (d.ctors[k]).args[i] = .recur Θ idx → idx.length = d.indices.length) :
    (d.ihTermsFrom (d.ctors[k]).args.length (d.ctors[k]).args.reverse 0).length =
      (ihTele (d.ctors[k]) k).length ∧
    KArgsDefEq E S d.recLevels k1 (d.patTele (d.ctors[k]))
      (liftTele (d.ctors.length - k) (d.ctors[k]).args.length (ihTele (d.ctors[k]) k))
      (d.ihTermsFrom (d.ctors[k]).args.length (d.ctors[k]).args.reverse 0) := by
  have hlen : (d.ctors[k]).args.reverse.length = (d.ctors[k]).args.length :=
    List.length_reverse
  have hfield : ∀ (j : Nat) (hj : j < (d.ctors[k]).args.reverse.length) {Θ idx : List Term},
      (d.ctors[k]).args.reverse[j] = .recur Θ idx →
      ∃ B, Chk E S d.recLevels k1 (d.patTele (d.ctors[k]))
        (d.ihTerm (d.ctors[k]).args.reverse.length Θ idx j
          ((d.ctors[k]).args.reverse.length - 1 - j)) B ∧
        B.erase = ((ihType (k + 1) Θ idx j ((d.ctors[k]).args.reverse.length - 1 - j) 0).liftN
          (d.ctors.length - k) (d.ctors[k]).args.reverse.length).erase := by
    intro j hj Θ idx hLj
    rw [hlen] at hj ⊢
    have hLj' : (d.ctors[k]).args[(d.ctors[k]).args.length - 1 - j]'(by omega) =
        .recur Θ idx := by
      rw [List.getElem_reverse] at hLj
      exact hLj
    exact d.ihTerm_chk hE hS hL hcl hrecT hnameT hRlw hFlw hrec hk hctorΓ hpat hj hLj
      (hidxlen _ _ hLj')
  have := d.ihTerms_defEq_aux (by omega) (d.ctors[k]).args.reverse hfield
  rw [hlen] at this
  exact this

/-- The result of the `k`-th constructor's minor premise, lifted over the later minor
premises and instantiated by the induction hypothesis terms, in the pattern context: the
motive applied to the constructor's result indices and to the constructor applied to the
parameters and the fields. -/
theorem minorBody_lift_instRev (c : Ctor) {k : Nat} (hk : k < d.ctors.length) {ihs : List Term}
    (hQ : ihs.length = (ihTele c k).length) :
    ((d.minorBody c k).liftN (d.ctors.length - k) (c.args.length + (ihTele c k).length)).instRev
        ihs =
      mkApp (bvar (c.args.length + d.ctors.length))
        (c.indices.map (fun t ↦ t.liftN (d.ctors.length + 1) c.args.length) ++
          [mkApp (const c.name (Level.params d.nlevels))
            (varsFrom (c.args.length + d.ctors.length + 1) d.params.length ++
              varsFrom 0 c.args.length)]) := by
  unfold minorBody
  rw [← hQ]
  simp only [liftN_mkApp, instRev_mkApp, List.map_append, List.map_cons, List.map_nil]
  have hv1 : (varsFrom (ihs.length + c.args.length + (k + 1)) d.params.length).map
      (liftN (d.ctors.length - k) · (c.args.length + ihs.length)) =
      varsFrom (ihs.length + c.args.length + (k + 1) + (d.ctors.length - k)) d.params.length :=
    map_liftN_varsFrom_of_le (by omega)
  have hv2 : (varsFrom ihs.length c.args.length).map
      (liftN (d.ctors.length - k) · (c.args.length + ihs.length)) =
      varsFrom ihs.length c.args.length :=
    map_liftN_varsFrom_of_ge (by omega)
  have hv3 : (varsFrom (ihs.length + c.args.length + (k + 1) + (d.ctors.length - k))
      d.params.length).map (instRev · ihs) =
      varsFrom (c.args.length + d.ctors.length + 1) d.params.length := by
    have := map_instRev_varsFrom_hi (as := ihs) rfl (c.args.length + d.ctors.length + 1)
      d.params.length
    rwa [show ihs.length + c.args.length + (k + 1) + (d.ctors.length - k) =
      ihs.length + (c.args.length + d.ctors.length + 1) by omega]
  have hv4 : (varsFrom ihs.length c.args.length).map (instRev · ihs) =
      varsFrom 0 c.args.length := by
    have := map_instRev_varsFrom_hi (as := ihs) rfl 0 c.args.length
    rwa [Nat.add_zero] at this
  rw [hv1, hv3, hv2, hv4, List.map_map, List.map_map]
  congr 1
  · show instRev (bvar (liftVar _ _ _)) ihs = _
    rw [liftVar_le (by omega), instRev_eq_instRevAt, instRevAt_bvar_ge ihs (by omega)]
    congr 1
    omega
  · congr 1
    · apply List.map_congr_left
      intro t _
      simp only [Function.comp]
      rw [Nat.add_comm c.args.length ihs.length,
        ← liftN'_comm (liftN (k + 1) t c.args.length) (d.ctors.length - k) ihs.length
          c.args.length 0 (Nat.zero_le _),
        instRev_eq_instRevAt, instRevAt_liftN_cancel', liftN'_liftN' (Nat.le_refl _) (by omega)]
      congr 1
      omega
    · congr 2
      show instRev (const _ _) ihs = _
      exact instRev_const _ _ _

/-- The right-hand side of Rule `ι` for the `k`-th constructor infers, in the pattern
context, a type erasing to the motive applied to the constructor's result indices and to the
constructor applied to the parameters and the fields (`def:mltt-recursor`). -/
theorem template_inf (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) (hcl : d.Closed)
    (hrecT : E.type? d.recName = some (d.recLevels, d.recType))
    (hnameT : E.type? d.name = some (d.nlevels, d.familyType))
    (hRlw : d.recType.LevelWF d.recLevels) (hFlw : d.familyType.LevelWF d.nlevels)
    (hrec : KType E S d.recLevels k1 [] d.recType) {k : Nat} (hk : k < d.ctors.length)
    (hctorΓ : KWfCtx E S d.recLevels k1 (d.argTypes (d.ctors[k]).args ++ d.params))
    (hpat : KWfCtx E S d.recLevels k1 (d.patTele (d.ctors[k])))
    (hidxlen : ∀ (i : Nat) (hi : i < (d.ctors[k]).args.length) {Θ idx : List Term},
      (d.ctors[k]).args[i] = .recur Θ idx → idx.length = d.indices.length) :
    ∃ T, Inf E S d.recLevels k1 (d.patTele (d.ctors[k])) (d.template (d.ctors[k]) k) T ∧
      KType E S d.recLevels k1 (d.patTele (d.ctors[k])) T ∧
      T.erase = (mkApp (bvar ((d.ctors[k]).args.length + d.ctors.length))
        ((d.ctors[k]).indices.map (fun t ↦ t.liftN (d.ctors.length + 1) (d.ctors[k]).args.length)
          ++ [mkApp (const (d.ctors[k]).name (Level.params d.nlevels))
            (varsFrom ((d.ctors[k]).args.length + d.ctors.length + 1) d.params.length ++
              varsFrom 0 (d.ctors[k]).args.length)])).erase := by
  obtain ⟨T₁, hT₁, hT₁K, hT₁e⟩ := d.template_head_inf hE hk hpat
  obtain ⟨hlen, hargs⟩ := d.ihTerms_defEq hE hS hL hcl hrecT hnameT hRlw hFlw hrec hk hctorΓ
    hpat hidxlen
  rw [liftN_pis] at hT₁e
  obtain ⟨T, hT, hTK, hTe⟩ := Inf.mkApp_of_defEq hE hS hL _ (by rw [hlen, liftTele_length])
    hT₁ hT₁K hT₁e hargs
  refine ⟨T, ?_, hTK, ?_⟩
  · simp only [IndDecl.template, mkApp_append]
    exact hT
  · rw [hTe, d.minorBody_lift_instRev _ hk hlen]

end IndDecl

/-! ### Level instantiation, variables, and lists -/

namespace Term

theorem instL_pis (ls : List Level) : ∀ (Θ : List Term) (T : Term),
    (pis Θ T).instL ls = pis (Θ.map (instL ls)) (T.instL ls)
  | [], _ => rfl
  | B :: Θ, T => by rw [pis_cons, instL_pis ls Θ, List.map_cons, pis_cons]; rfl

theorem map_instL_liftTele (ls : List Level) (n k : Nat) : ∀ Θ : List Term,
    (liftTele n k Θ).map (instL ls) = liftTele n k (Θ.map (instL ls))
  | [] => rfl
  | B :: Θ => by
    simp only [liftTele_cons, List.map_cons, map_instL_liftTele ls n k Θ, instL_liftN,
      List.length_map]

theorem map_instL_varsFrom (ls : List Level) (j n : Nat) :
    (varsFrom j n).map (instL ls) = varsFrom j n := by
  simp [varsFrom, Term.instL, Function.comp_def]

/-- Instantiating the levels of a term whose levels are among the first `n` parameters
instantiates the parameters. -/
theorem instL_eq_instL_params {n : Nat} {t : Term} (h : t.LevelWF n) (ls : List Level) :
    t.instL ls = t.instL ((Level.params n).map (Level.inst ls)) := by
  conv_lhs => rw [← instL_params h]
  rw [instL_instL]

theorem sort_ne_mkApp_const (ℓ : Level) (c : Name) (ls : List Level) (as : List Term) :
    sort ℓ ≠ mkApp (const c ls) as := by
  induction as using List.reverseRecOn with
  | nil => exact nofun
  | append_singleton as a _ => rw [mkApp_concat]; exact nofun

/-- The variable at the position of a term in a list of substituted terms. -/
theorem instRev_bvar_mid {i : Nat} (L₁ : List Term) (a : Term) (L₂ L₃ : List Term)
    (h : i = L₂.length + L₃.length) : instRev (bvar i) (L₁ ++ a :: L₂ ++ L₃) = a := by
  rw [List.append_assoc, List.cons_append, instRev_eq_instRevAt,
    instRevAt_bvar_mem _ (Nat.zero_le _) (by simp; omega), liftN_zero]
  have e : 0 + (L₁ ++ a :: (L₂ ++ L₃)).length - 1 - i = L₁.length := by simp; omega
  rw [getElem_congr_idx e, List.getElem_append_right (Nat.le_refl _)]
  simp

/-- The variables of the outer terms of a list of substituted terms. -/
theorem map_instRev_varsFrom_prefix {j p : Nat} (L₁ L₂ : List Term) (hj : j = L₂.length)
    (hp : p = L₁.length) : (varsFrom j p).map (instRev · (L₁ ++ L₂)) = L₁ := by
  subst hj hp
  rw [map_instRev_varsFrom_segment (by simp only [List.length_append]; omega),
    show (L₁ ++ L₂).length - L₂.length - L₁.length = 0 by simp, List.drop_zero, List.take_left]

theorem map_instRev_varsFrom_prefix₃ {j p : Nat} (L₁ : List Term) (a : Term) (L₂ L₃ : List Term)
    (hj : j = L₂.length + L₃.length + 1) (hp : p = L₁.length) :
    (varsFrom j p).map (instRev · (L₁ ++ a :: L₂ ++ L₃)) = L₁ := by
  rw [List.append_assoc, List.cons_append]
  exact map_instRev_varsFrom_prefix L₁ (a :: (L₂ ++ L₃)) (by simp; omega) hp

/-- The variables of the inner terms of a list of substituted terms. -/
theorem map_instRev_varsFrom_suffix {p : Nat} (L₁ L₂ : List Term) (hp : p = L₂.length) :
    (varsFrom 0 p).map (instRev · (L₁ ++ L₂)) = L₂ := by
  subst hp
  rw [map_instRev_varsFrom_segment (by simp),
    show (L₁ ++ L₂).length - 0 - L₂.length = L₁.length by simp, List.drop_left, List.take_length]

theorem LevelWF.mkApp_iff {U : Nat} : ∀ {as : List Term} {f : Term},
    (mkApp f as).LevelWF U ↔ f.LevelWF U ∧ ∀ a ∈ as, a.LevelWF U
  | [], f => by simp [mkApp]
  | a :: as, f => by
    rw [mkApp, LevelWF.mkApp_iff]
    simp only [LevelWF, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨hf, ha⟩, has⟩
      exact ⟨hf, ha, has⟩
    · rintro ⟨hf, ha, has⟩
      exact ⟨⟨hf, ha⟩, has⟩

theorem TeleClosed.append : ∀ {Θ₁ Θ₂ : List Term} {k : Nat}, TeleClosed Θ₁ (Θ₂.length + k) →
    TeleClosed Θ₂ k → TeleClosed (Θ₁ ++ Θ₂) k
  | [], _, _, _, h₂ => h₂
  | B :: Θ₁, Θ₂, k, ⟨hB, h₁⟩, h₂ =>
    ⟨by simpa [Nat.add_assoc] using hB, TeleClosed.append h₁ h₂⟩

theorem TeleClosed.map_instL {Θ : List Term} {k : Nat} (h : TeleClosed Θ k) (ls : List Level) :
    TeleClosed (Θ.map (instL ls)) k := by
  induction Θ with
  | nil => trivial
  | cons B Θ ih => exact ⟨by simpa using h.1.instL, ih h.2⟩

end Term

theorem Level.params_map_inst {n : Nat} {ls : List Level} (h : ls.length = n) :
    (Level.params n).map (Level.inst ls) = ls := by
  apply List.ext_getElem (by simp [h])
  intro i hi hi'
  simp [Level.params, Level.inst, List.getElem?_eq_getElem hi']

namespace Pointwise

variable {α : Type} {R : α → α → Prop}

theorem append_inv {l₁ l₂ m₁ m₂ : List α} (h : Pointwise R (l₁ ++ l₂) (m₁ ++ m₂))
    (hlen : l₁.length = m₁.length) : Pointwise R l₁ m₁ ∧ Pointwise R l₂ m₂ := by
  obtain ⟨hl, hR⟩ := h
  simp only [List.length_append] at hl
  refine ⟨⟨hlen, fun i hi ↦ ?_⟩, ⟨by omega, fun i hi ↦ ?_⟩⟩
  · have := hR i (by simp; omega)
    rwa [List.getElem_append_left hi, List.getElem_append_left (by omega)] at this
  · have := hR (l₁.length + i) (by simp; omega)
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at this
    have e₁ : l₁.length + i - l₁.length = i := by omega
    have e₂ : l₁.length + i - m₁.length = i := by omega
    rw [getElem_congr_idx e₁, getElem_congr_idx e₂] at this
    exact this

theorem map_map {β : Type} {R' : β → β → Prop} (f g : α → β) {l : List α}
    (h : ∀ a ∈ l, R' (f a) (g a)) : Pointwise R' (l.map f) (l.map g) :=
  ⟨by simp, fun i hi ↦ by simp only [List.getElem_map]; exact h _ (List.getElem_mem _)⟩

theorem take {R : α → α → Prop} {l l' : List α} (h : Pointwise R l l') (n : Nat) :
    Pointwise R (l.take n) (l'.take n) := by
  obtain ⟨hlen, h⟩ := h
  refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
  simp only [List.getElem_take]
  exact h i (by simp at hi; omega)

end Pointwise

namespace RuleSet.DefEq

variable {S : RuleSet}

/-- An application of a constant without rules is not definitionally equal to a universe. -/
theorem mkApp_const_sort {c : Name} {ls : List Level} {as : List Term} {ℓ : Level}
    (hc : S.arity c = none) (h : S.DefEq (Term.mkApp (Term.const c ls) as) (Term.sort ℓ)) :
    False := by
  obtain ⟨t, t', h₁, h₂, ht⟩ := h
  obtain ⟨as₁, rfl, -⟩ :=
    RuleSet.RedStar.mkApp_const_inv (fun n hn ↦ by rw [hc] at hn; cases hn) h₁
  rw [RuleSet.RedStar.sort_inv h₂] at ht
  obtain ⟨ls₂, as₂, heq, -, -⟩ := LEquiv.mkApp_const_inv ht
  exact sort_ne_mkApp_const ℓ c ls₂ as₂ heq

/-- Congruence of simultaneous substitution, in the term and in the substituted terms. -/
theorem instRev_congr : ∀ {as as' : List Term} {t t' : Term}, S.DefEq t t' →
    Pointwise S.DefEq as as' → S.DefEq (instRev t as) (instRev t' as')
  | [], [], _, _, ht, _ => by simpa using ht
  | [], _ :: _, _, _, _, h => by have := h.length_eq; simp at this
  | _ :: _, [], _, _, _, h => by have := h.length_eq; simp at this
  | a :: as, a' :: as', t, t', ht, h => by
    obtain ⟨hlen, hR⟩ := h
    have hlen' : as.length = as'.length := by simpa using hlen
    have htail : Pointwise S.DefEq as as' := ⟨hlen', fun i hi ↦ by
      have := hR (i + 1) (by simp; omega)
      rw [List.getElem_cons_succ, List.getElem_cons_succ] at this
      exact this⟩
    have hhead : S.DefEq a a' := by
      have := hR 0 (by simp)
      rw [List.getElem_cons_zero, List.getElem_cons_zero] at this
      exact this
    rw [instRev_cons, instRev_cons, ← hlen']
    exact instRev_congr (RuleSet.DefEq.inst ht hhead _) htail

end RuleSet.DefEq

/-! ### Spines, arguments, and judgments under level instantiation -/

/-- Subsumption in K₀ is by joinability or by cumulativity. -/
theorem SubK.k0_inv {Γ : Ctx} {A B : Term} (h : SubK E S U false Γ A B) :
    S.DefEq A B ∨ ∃ l₁ l₂, S.DefEq A (Term.sort l₁) ∧ S.DefEq B (Term.sort l₂) ∧ l₁.CumLe l₂ ∧
      l₁.WF U ∧ l₂.WF U := by
  cases h with
  | subConv h => exact Or.inl h
  | subCum hA hB hle hw₁ hw₂ => exact Or.inr ⟨_, _, hA, hB, hle, hw₁, hw₂⟩
  | subPi hk => cases hk
  | subClassEnt hk => cases hk
  | subClassSub hk => cases hk
  | subJoinI hk => cases hk
  | subJoinL hk => cases hk
  | subSing hk => cases hk
  | subRec hk => cases hk
  | subClassSet hk => cases hk
  | subClassVar hk => cases hk
  | subRef hk => cases hk

/-- A type definitionally equal to a constant without rules applied to arguments, a constant not
of a class system, is not `Class`. -/
theorem RuleSet.DefEq.not_kgCls_of_mkApp (hS : S.Stable) (hL : S.LevelCompat) {B : Term}
    {c : Name} {ls : List Level} {as : List Term}
    (hB : S.DefEq B (Term.mkApp (Term.const c ls) as)) (hc : S.arity c = none)
    (hkg : ∀ k, E.find? c ≠ some (.kg k)) :
    ∀ {cls : Name}, E.KGCls S cls → ¬ S.DefEq B (Term.const cls []) := by
  intro cls hcls h
  obtain ⟨rfl, _⟩ :=
    RuleSet.DefEq.mkApp_const_inj (as' := []) hc hcls.arity (hB.symm.trans hS hL h)
  exact hkg _ hcls.choose_spec.1

/-- A type definitionally equal to a constant without rules applied to arguments, a constant not
of a class system, is not a join. -/
theorem RuleSet.DefEq.not_mkJoin_of_mkApp (hS : S.Stable) (hL : S.LevelCompat) {B : Term}
    {c : Name} {ls : List Level} {as : List Term}
    (hB : S.DefEq B (Term.mkApp (Term.const c ls) as)) (hc : S.arity c = none)
    (hkg : ∀ k, E.find? c ≠ some (.kg k)) :
    ∀ {j : Name} {l : Level} {T₁ T₂ : Term}, E.KGJoin S j → ¬ S.DefEq B (mkJoin j l T₁ T₂) := by
  intro j l T₁ T₂ hj h
  obtain ⟨rfl, -⟩ :=
    RuleSet.DefEq.mkApp_const_inj (as' := [T₁, T₂]) hc hj.arity (hB.symm.trans hS hL h)
  exact hkg _ hj.choose_spec.1

/-- A type definitionally equal to a constant without rules applied to arguments, a constant not
of a class system, is not a singleton. -/
theorem RuleSet.DefEq.not_mkSing_of_mkApp (hS : S.Stable) (hL : S.LevelCompat) {B : Term}
    {c : Name} {ls : List Level} {as : List Term}
    (hB : S.DefEq B (Term.mkApp (Term.const c ls) as)) (hc : S.arity c = none)
    (hkg : ∀ k, E.find? c ≠ some (.kg k)) :
    ∀ {s : Name} {l : Level} {T b : Term}, E.KGSing S s → ¬ S.DefEq B (mkSing s l T b) := by
  intro s l T b hs h
  obtain ⟨rfl, -⟩ :=
    RuleSet.DefEq.mkApp_const_inj (as' := [T, b]) hc hs.arity (hB.symm.trans hS hL h)
  exact hkg _ hs.choose_spec.1

/-- The statement of the inversion of `⊑_K` at a rigid type, by judgment shape: at a type whose
head is neither a universe, `Π`, nor a record type, nor a constant with rules or of a class
system, subsumption to the rigid type is joinability, in K₀ and in K₁. -/
def KJudgment.RigidInvMotive (E : Env) (S : RuleSet) : KJudgment → Prop
  | .sub _ A B => ∀ {X : Term} {hd : Head}, head? X = some hd → hd ≠ .sort → hd ≠ .pi →
      hd ≠ .recEmpty → (∀ l, hd ≠ .recCons l) →
      (∀ c, hd = .const c → S.arity c = none) →
      (∀ c, hd = .const c → ∀ k, E.find? c ≠ some (.kg k)) →
      S.DefEq B X → S.DefEq A B
  | _ => True

/-- A rigid type, whose head is not a constant of a class system, is not definitionally equal to
an applied constant of a class system. -/
theorem RuleSet.DefEq.rigid_ne_kg (hS : S.Stable) (hL : S.LevelCompat) {X A : Term} {hd : Head}
    {c : Name} {ls : List Level} {as : List Term} (hX : head? X = some hd)
    (hno : ∀ c, hd = .const c → S.arity c = none)
    (hkg : ∀ c, hd = .const c → ∀ k, E.find? c ≠ some (.kg k))
    (hA : S.DefEq A (Term.mkApp (Term.const c ls) as)) (hc : E.KGConst S c) :
    ¬ S.DefEq A X := by
  intro h
  have := RuleSet.DefEq.head_eq (h.symm.trans hS hL hA) hX (head?_mkApp_const _ _ _) hno
    (fun _ e ↦ by cases e; exact hc.arity)
  obtain ⟨k, hk, -⟩ := hc
  exact hkg _ this k hk

theorem RuleSet.DefEq.rigid_ne_mkJoin (hS : S.Stable) (hL : S.LevelCompat) {X A : Term}
    {hd : Head} {j : Name} {l : Level} {T₁ T₂ : Term} (hX : head? X = some hd)
    (hno : ∀ c, hd = .const c → S.arity c = none)
    (hkg : ∀ c, hd = .const c → ∀ k, E.find? c ≠ some (.kg k))
    (hA : S.DefEq A (mkJoin j l T₁ T₂)) (hj : E.KGConst S j) : ¬ S.DefEq A X :=
  RuleSet.DefEq.rigid_ne_kg (as := [T₁, T₂]) hS hL hX hno hkg hA hj

theorem RuleSet.DefEq.rigid_ne_mkSing (hS : S.Stable) (hL : S.LevelCompat) {X A : Term}
    {hd : Head} {s : Name} {l : Level} {T b : Term} (hX : head? X = some hd)
    (hno : ∀ c, hd = .const c → S.arity c = none)
    (hkg : ∀ c, hd = .const c → ∀ k, E.find? c ≠ some (.kg k))
    (hA : S.DefEq A (mkSing s l T b)) (hs : E.KGConst S s) : ¬ S.DefEq A X :=
  RuleSet.DefEq.rigid_ne_kg (as := [T, b]) hS hL hX hno hkg hA hs

theorem Bidir.rigidInvMotive (hS : S.Stable) (hL : S.LevelCompat) {j : KJudgment}
    (h : Bidir E S U k1 j) : j.RigidInvMotive E S := by
  induction h with
  | subConv hAB => exact fun _ _ _ _ _ _ _ _ ↦ hAB
  | subCum _ hB _ _ _ =>
    intro X hd hX hs _ _ _ hno _ hBX
    exact absurd (hBX.symm.trans hS hL hB) (RuleSet.DefEq.ne_of_head_ne hX rfl hs hno nofun)
  | subPi _ _ hB _ _ _ _ _ _ _ =>
    intro X hd hX _ hp _ _ hno _ hBX
    exact absurd (hBX.symm.trans hS hL hB) (RuleSet.DefEq.ne_of_head_ne hX rfl hp hno nofun)
  | subClassEnt _ _ hB hC =>
    intro X hd hX _ _ _ _ hno hkg hBX
    exact absurd hBX (RuleSet.DefEq.rigid_ne_kg (as := []) hS hL hX hno hkg hB hC.kgConst_entity)
  | subClassSub _ _ hB hC =>
    intro X hd hX _ _ _ _ hno hkg hBX
    exact absurd hBX (RuleSet.DefEq.rigid_ne_kg (as := []) hS hL hX hno hkg hB hC.kgConst_right)
  | subJoinI _ hB hj _ _ _ _ _ _ _ _ =>
    intro X hd hX _ _ _ _ hno hkg hBX
    exact absurd hBX (RuleSet.DefEq.rigid_ne_mkJoin hS hL hX hno hkg hB hj.kgConst)
  | subJoinL _ _ _ _ _ _ hB _ _ _ _ _ _ =>
    intro X hd hX _ _ hre hrc hno hkg hBX
    cases hB.isGraphType with
    | kgConst hBe hc =>
      exact absurd hBX (RuleSet.DefEq.rigid_ne_kg hS hL hX hno hkg hBe hc)
    | recTy hBe hR =>
      exact absurd (hBe.symm.trans hS hL hBX)
        (RuleSet.DefEq.isRecTy_ne_former hR hX hre hrc hno)
  | subSing _ _ _ _ _ _ hB _ _ _ _ =>
    intro X hd hX _ _ hre hrc hno hkg hBX
    cases hB with
    | kgConst hBe hc =>
      exact absurd hBX (RuleSet.DefEq.rigid_ne_kg hS hL hX hno hkg hBe hc)
    | recTy hBe hR =>
      exact absurd (hBe.symm.trans hS hL hBX)
        (RuleSet.DefEq.isRecTy_ne_former hR hX hre hrc hno)
  | subRec _ _ hB _ hR' _ _ _ _ _ _ =>
    intro X hd hX _ _ hre hrc hno _ hBX
    exact absurd (hB.symm.trans hS hL hBX)
      (RuleSet.DefEq.isRecTy_ne_former (Inf.mkRecTy_isRecTy hR') hX hre hrc hno)
  | subClassSet _ _ hB _ _ _ =>
    intro X hd hX hs _ _ _ hno _ hBX
    exact absurd (hBX.symm.trans hS hL hB) (RuleSet.DefEq.ne_of_head_ne hX rfl hs hno nofun)
  | subClassVar _ hc _ _ _ hB _ _ =>
    intro X hd hX _ _ _ _ hno hkg hBX
    exact absurd hBX (RuleSet.DefEq.rigid_ne_kg (as := []) hS hL hX hno hkg hB hc.kgConst_entity)
  | subRef _ hr _ _ _ hB _ _ _ hcs' _ _ _ _ _ _ _ _ _ =>
    intro X hd hX _ _ _ _ hno hkg hBX
    obtain ⟨C', cs'', hce⟩ := List.exists_cons_of_ne_nil hcs'
    rw [hce] at hB
    simp only [Term.mkRefs, Term.mkRef_eq_mkApp] at hB
    exact absurd hBX (RuleSet.DefEq.rigid_ne_kg hS hL hX hno hkg hB hr.kgConst)
  | _ => trivial

/-- Subsumption to a rigid type is joinability. -/
theorem SubK.rigid_right (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B X : Term}
    {hd : Head} (h : SubK E S U k1 Γ A B) (hX : head? X = some hd) (hs : hd ≠ .sort)
    (hp : hd ≠ .pi) (hre : hd ≠ .recEmpty) (hrc : ∀ l, hd ≠ .recCons l)
    (hno : ∀ c, hd = .const c → S.arity c = none)
    (hkg : ∀ c, hd = .const c → ∀ k, E.find? c ≠ some (.kg k)) (hB : S.DefEq B X) :
    S.DefEq A B :=
  Bidir.rigidInvMotive hS hL h hX hs hp hre hrc hno hkg hB

/-- The levels of the constant at the head of a typed spine are well formed. -/
theorem Inf.mkApp_const_levels {Γ : Ctx} {c : Name} {ls : List Level} {args : List Term}
    {T : Term} (h : Inf E S U k1 Γ (mkApp (Term.const c ls) args) T) :
    ∃ n A, E.type? c = some (n, A) ∧ ls.length = n ∧ ∀ l ∈ ls, l.WF U := by
  induction args using List.reverseRecOn generalizing T with
  | nil =>
    obtain ⟨n, A, hc, hlen, hls, -⟩ := Inf.const_inv h
    exact ⟨n, A, hc, hlen, hls⟩
  | append_singleton args a ih =>
    rw [mkApp_concat] at h
    obtain ⟨C, A', B', ℓ, hf, -, -, -, -⟩ := Inf.app_inv h
    exact ih hf

/-- A spine headed by a constant, checked against a type that is neither a singleton, a join, nor
`Class`, infers a type below the checked one. -/
theorem Chk.mkApp_const_inv {Γ : Ctx} {c : Name} {ls : List Level} {args : List Term}
    {B : Term} (h : Chk E S U k1 Γ (mkApp (Term.const c ls) args) B)
    (hBs : ∀ {s : Name} {l : Level} {T b : Term}, E.KGSing S s → ¬ S.DefEq B (mkSing s l T b))
    (hBj : ∀ {j : Name} {l : Level} {T₁ T₂ : Term}, E.KGJoin S j →
      ¬ S.DefEq B (mkJoin j l T₁ T₂))
    (hBc : ∀ {cls : Name}, E.KGCls S cls → ¬ S.DefEq B (Term.const cls [])) :
    ∃ T₀, Inf E S U k1 Γ (mkApp (Term.const c ls) args) T₀ ∧ SubK E S U k1 Γ T₀ B := by
  have hshape := mkApp_const_isConstOrApp c ls args
  generalize ht : mkApp (Term.const c ls) args = t at h hshape
  cases h with
  | chkSub _ _ hinf hsub => subst ht; exact ⟨_, hinf, hsub⟩
  | chkLam => simp [IsConstOrApp] at hshape
  | chkPair => simp [IsConstOrApp] at hshape
  | chkRefl => simp [IsConstOrApp] at hshape
  | chkSing _ _ _ hC hs _ _ _ => exact (hBs hs hC).elim
  | chkJoin _ _ _ hC hj _ _ _ _ _ => exact (hBj hj hC).elim
  | chkRvalEmpty => simp [IsConstOrApp] at hshape
  | chkRvalConsHit => simp [IsConstOrApp] at hshape
  | chkRvalConsExtra => simp [IsConstOrApp] at hshape
  | chkClassMem _ _ _ hC hc => exact (hBc hc.kgCls hC).elim

/-- Arguments typed against the inner part of a telescope. -/
theorem KArgsDefEq.of_append_inner {Γ : Ctx} {Θ₁ Θ₂ as₁ as₂ : List Term}
    (h : KArgsDefEq E S U k1 Γ (Θ₁ ++ Θ₂) (as₁ ++ as₂)) (hlen : as₁.length ≤ Θ₂.length) :
    KArgsDefEq E S U k1 Γ Θ₂ as₁ := by
  refine ⟨hlen, fun i hi ↦ ?_⟩
  obtain ⟨B, hB, hBe⟩ := h.typed i (by simp; omega)
  refine ⟨B, by rwa [List.getElem_append_left hi] at hB, ?_⟩
  rw [List.take_append_of_le_length (Nat.le_of_lt hi),
    List.getElem_append_right (by simp; omega)] at hBe
  have e : (Θ₁ ++ Θ₂).length - 1 - i - Θ₁.length = Θ₂.length - 1 - i := by simp; omega
  rw [getElem_congr_idx e] at hBe
  exact hBe

/-- The last of arguments filling a telescope, against its innermost entry. -/
theorem KArgsDefEq.last {Γ : Ctx} {Θ as : List Term} {a : Term}
    (h : KArgsDefEq E S U k1 Γ Θ (as ++ [a])) (hlen : (as ++ [a]).length = Θ.length) :
    ∃ B, Chk E S U k1 Γ a B ∧ S.DefEq B ((Θ[0]'(by simp at hlen; omega)).instRev as) := by
  obtain ⟨B, hB, hBe⟩ := h.typed as.length (by simp)
  refine ⟨B, by rwa [List.getElem_concat_length rfl] at hB, ?_⟩
  rw [List.take_left] at hBe
  have e : Θ.length - 1 - as.length = 0 := by simp at hlen; omega
  rw [getElem_congr_idx e] at hBe
  exact hBe

theorem KType.instL {U' : Nat} {ls : List Level} (hls : ∀ l ∈ ls, l.WF U') {Γ : Ctx} {A : Term}
    (h : KType E S U k1 Γ A) : KType E S U' k1 (Γ.instL ls) (A.instL ls) := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := h
  have h₁ := Bidir.instL hls hD
  dsimp only [KJudgment.instL] at h₁
  rcases hDℓ with ⟨hDs, _⟩ | ⟨hk, rfl, cls, hc, hDc⟩
  · exact ⟨_, _, h₁, .sort (RuleSet.DefEq.instL hDs ls) (Level.WF.inst hls)⟩
  · exact ⟨_, _, h₁, .cls hk hc (by simpa [Term.instL] using RuleSet.DefEq.instL hDc ls)⟩

theorem KWfCtx.instL {U' : Nat} {ls : List Level} (hls : ∀ l ∈ ls, l.WF U') {Γ : Ctx}
    (h : KWfCtx E S U k1 Γ) : KWfCtx E S U' k1 (Γ.instL ls) := by
  induction h with
  | nil => exact .nil
  | cons _ hA ih => exact .cons ih (hA.instL hls)

namespace IndDecl

variable (d : IndDecl)

/-! ### The redex and its reduct -/

theorem recBody_instL (ls : List Level) : d.recBody.instL ls = d.recBody := by
  simp [recBody, mkApp_instL, Term.instL, map_instL_varsFrom]

theorem majorType_instL (ls : List Level) :
    d.majorType.instL ls = mkApp (const d.name ((Level.params d.nlevels).map (Level.inst ls)))
      (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
        varsFrom 0 d.indices.length) := by
  simp [majorType, mkApp_instL, IndDecl.self, Term.instL, map_instL_varsFrom]

theorem majorType_instL_instRev (ls : List Level) (ps : List Term) (C : Term) (ms is : List Term)
    (hps : ps.length = d.params.length) (hms : ms.length = d.ctors.length)
    (his : is.length = d.indices.length) :
    (d.majorType.instL ls).instRev (ps ++ [C] ++ ms ++ is) =
      mkApp (const d.name ((Level.params d.nlevels).map (Level.inst ls))) (ps ++ is) := by
  have hL : (ps ++ [C] ++ ms ++ is).length =
      d.params.length + 1 + d.ctors.length + d.indices.length := by simp; omega
  rw [majorType_instL, instRev_mkApp, instRev_const, List.map_append,
    map_instRev_varsFrom_segment (by omega), map_instRev_varsFrom_segment (by omega)]
  have e₁ : (ps ++ [C] ++ ms ++ is).length - (d.indices.length + d.ctors.length + 1) -
      d.params.length = 0 := by omega
  have e₂ : (ps ++ [C] ++ ms ++ is).length - 0 - d.indices.length = (ps ++ [C] ++ ms).length := by
    simp; omega
  rw [e₁, e₂, List.drop_zero, List.drop_left, List.take_of_length_le (Nat.le_of_eq his),
    List.append_assoc ps [C] ms, List.append_assoc ps ([C] ++ ms) is, List.take_left' hps]

theorem ctorBody_instL (c : Ctor) (ls : List Level) :
    (d.ctorBody c).instL ls =
      mkApp (const d.name ((Level.params d.nlevels).map (Level.inst ls)))
        (varsFrom c.args.length d.params.length ++ c.indices.map (instL ls)) := by
  simp [ctorBody, mkApp_instL, IndDecl.self, Term.instL, map_instL_varsFrom]

theorem ctorBody_instL_instRev (c : Ctor) (ls : List Level) (ps as : List Term)
    (hps : ps.length = d.params.length) (has : as.length = c.args.length) :
    ((d.ctorBody c).instL ls).instRev (ps ++ as) =
      mkApp (const d.name ((Level.params d.nlevels).map (Level.inst ls)))
        (ps ++ (c.indices.map (instL ls)).map (instRev · (ps ++ as))) := by
  rw [ctorBody_instL, instRev_mkApp, instRev_const, List.map_append,
    map_instRev_varsFrom_segment (by simp; omega)]
  congr 2
  rw [show (ps ++ as).length - c.args.length - d.params.length = 0 by simp; omega, List.drop_zero,
    List.take_left' hps]

theorem patTele_closed (hcl : d.Closed) {c : Ctor} (hc : c ∈ d.ctors) :
    TeleClosed (d.patTele c) 0 := by
  have hargs : TeleClosed (d.argTypes c.args) d.params.length :=
    d.argTypes_closed (hcl.2.2 c hc).1
  refine TeleClosed.append ?_ (d.baseTele_closed hcl)
  have := hargs.liftTele (n := d.ctors.length + 1) (k := 0)
  rw [baseTele_length, Nat.add_zero]
  exact this.mono (by omega)

/-- `lem:mltt-k0-annotated` (3), the `ι`-case: the reduct of a redex of the recursor infers,
in K₀, a type definitionally equal to the type of the redex. The arguments of the redex are
typed against the recursor's telescope and the fields of the major premise against the
constructor's; the two agree at the parameters, the indices, and the levels by the
injectivity of the applied family, read off the type of the major premise. The pattern
context, at the levels of the redex, is instantiated by the annotated arguments, and the
template's type instantiates to the motive at the constructor's result indices and at the
major premise. -/
theorem iotaRA_inf_args (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    (hin : E.InForce d) (hdist : d.NamesDistinct) (hcl : d.Closed) (harN : S.arity d.name = none)
    (hrec : KType E S d.recLevels k1 [] d.recType) (hRlw : d.recType.LevelWF d.recLevels)
    (hFlw : d.familyType.LevelWF d.nlevels)
    (hctor : ∀ c ∈ d.ctors, KType E S d.nlevels k1 [] (d.ctorType c))
    (hclw : ∀ c ∈ d.ctors, (d.ctorType c).LevelWF d.nlevels)
    (hidx : ∀ c ∈ d.ctors, ∀ (i : Nat) (hi : i < c.args.length) {Θ idx : List Term},
      c.args[i] = .recur Θ idx → idx.length = d.indices.length)
    {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {ls : List Level} {k : Nat} (hk : k < d.ctors.length)
    {ps : List Term} {C : Term} {ms is : List Term} {ls' : List Level} {ps' as : List Term}
    (hps : ps.length = d.params.length) (hms : ms.length = d.ctors.length)
    (his : is.length = d.indices.length) (hps' : ps'.length = d.params.length)
    (has : as.length = (d.ctors[k]).args.length) {T : Term}
    (h : Inf E S U k1 Γ (mkApp (const d.recName ls)
      (redexArgs ps C ms is (mkApp (const (d.ctors[k]).name ls') (ps' ++ as)))) T) :
    (∃ T', Inf E S U k1 Γ (((d.template (d.ctors[k]) k).instL ls).instRev
      (annotateArgs (Ctx.instL ls (d.patTele (d.ctors[k])))
        (ps ++ C :: ms ++ d.forceFields (d.ctors[k]) is as))) T' ∧
      S.DefEq T' T) ∧
    KArgsInf E S U k1 Γ (Ctx.instL ls (d.patTele (d.ctors[k])))
      (annotateArgs (Ctx.instL ls (d.patTele (d.ctors[k])))
        (ps ++ C :: ms ++ d.forceFields (d.ctors[k]) is as)) := by
  have hcmem : d.ctors[k] ∈ d.ctors := List.getElem_mem hk
  have hrecT := Env.type?_rec_of_inForce hin hdist
  have hnameT := Env.type?_name_of_inForce hin
  have hctorT := Env.type?_ctor_of_inForce hin hdist hcmem
  -- the levels of the recursor
  obtain ⟨n₀, A₀, hc₀, hlsLen, hls⟩ := Inf.mkApp_const_levels h
  rw [hrecT] at hc₀
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc₀)
  -- the arguments of the redex, against the recursor's telescope
  have hA : d.recType.instL ls = pis (d.recTele.map (instL ls)) (d.recBody.instL ls) := by
    rw [recType_eq, instL_pis]
  have hargsLen : (redexArgs ps C ms is (mkApp (const (d.ctors[k]).name ls') (ps' ++ as))).length
      = (d.recTele.map (instL ls)).length := by
    simp only [redexArgs_length, List.length_map, recTele_length, recArity, hps, hms, his]
  obtain ⟨hargs, hT⟩ := Inf.const_spine_inv hS hL hrecT hA h (Nat.le_of_eq hargsLen)
  have hTx : S.DefEq T (mkApp C (is ++ [mkApp (const (d.ctors[k]).name ls') (ps' ++ as)])) := by
    rw [← hargsLen, Nat.sub_self, List.take_zero, pis_nil, recBody_instL, redexArgs,
      List.append_cons ps C ms, d.recBody_instRev ps C ms is _ hps hms his] at hT
    exact hT
  -- the major premise, against the family at the parameters and the indices
  have hargs' := hargs
  rw [redexArgs] at hargs'
  obtain ⟨Bx, hBx, hBxe⟩ := KArgsDefEq.last hargs' (by rw [← redexArgs, hargsLen])
  have hentry0 : (d.recTele.map (instL ls))[0]'(by simp [recArity]) = d.majorType.instL ls := by
    simp [recTele]
  rw [hentry0, List.append_cons ps C ms, d.majorType_instL_instRev ls ps C ms is hps hms his]
    at hBxe
  have hkgN : ∀ k, E.find? d.name ≠ some (.kg k) := fun k h ↦ by rw [hin.1] at h; cases h
  obtain ⟨T₀, hT₀, hsub⟩ := Chk.mkApp_const_inv hBx
    (RuleSet.DefEq.not_mkSing_of_mkApp hS hL hBxe harN hkgN)
    (RuleSet.DefEq.not_mkJoin_of_mkApp hS hL hBxe harN hkgN)
    (RuleSet.DefEq.not_kgCls_of_mkApp hS hL hBxe harN hkgN)
  obtain ⟨n₁, A₁, hc₁, hls'Len, -⟩ := Inf.mkApp_const_levels hT₀
  rw [hctorT] at hc₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc₁)
  have hA' : (d.ctorType (d.ctors[k])).instL ls' =
      pis ((d.ctorTele (d.ctors[k])).map (instL ls')) ((d.ctorBody (d.ctors[k])).instL ls') := by
    rw [ctorType_eq, instL_pis]
  have hargsLen' : (ps' ++ as).length = ((d.ctorTele (d.ctors[k])).map (instL ls')).length := by
    simp only [List.length_append, List.length_map, ctorTele, argTypes_length, hps', has]
    omega
  obtain ⟨hargsC, hT₀e⟩ := Inf.const_spine_inv hS hL hctorT hA' hT₀ (Nat.le_of_eq hargsLen')
  rw [← hargsLen', Nat.sub_self, List.take_zero, pis_nil,
    d.ctorBody_instL_instRev _ ls' ps' as hps' has] at hT₀e
  -- subsumption at the major premise is conversion
  have hT₀Bx : S.DefEq T₀ Bx :=
    hsub.rigid_right hS hL (head?_mkApp_const _ _ _) nofun nofun nofun (fun _ ↦ nofun)
      (fun c hc ↦ by cases hc; exact harN) (fun c hc _ h ↦ by cases hc; rw [hin.1] at h; cases h)
      hBxe
  -- the injectivity of the applied family
  have hfam : S.DefEq
      (mkApp (const d.name ((Level.params d.nlevels).map (Level.inst ls))) (ps ++ is))
      (mkApp (const d.name ((Level.params d.nlevels).map (Level.inst ls')))
        (ps' ++ ((d.ctors[k]).indices.map (instL ls')).map (instRev · (ps' ++ as)))) :=
    hBxe.symm.trans hS hL (hT₀Bx.symm.trans hS hL hT₀e)
  obtain ⟨-, hlev, hpw⟩ := RuleSet.DefEq.mkApp_const_inj harN harN hfam
  obtain ⟨hpsEq, hisEq⟩ := hpw.append_inv (by rw [hps, hps'])
  -- the levels of the constructor's telescope and result
  have hcT := hclw _ hcmem
  unfold IndDecl.ctorType at hcT
  obtain ⟨-, hcT⟩ := LevelWF.pis.mp hcT
  obtain ⟨hargLW, hbodyLW⟩ := LevelWF.pis.mp hcT
  -- the pattern context at the levels of the redex, over `Γ`
  have hpat : KWfCtx E S d.recLevels k1 (d.patTele (d.ctors[k])) :=
    d.patTele_wf hE hrec (hctor _ hcmem)
  have hpat' : KWfCtx E S U k1 (Ctx.instL ls (d.patTele (d.ctors[k]))) := hpat.instL hls
  have hpatCl : TeleClosed (Ctx.instL ls (d.patTele (d.ctors[k]))) 0 :=
    (d.patTele_closed hcl hcmem).map_instL ls
  have hpatLen : (Ctx.instL ls (d.patTele (d.ctors[k]))).length =
      d.params.length + 1 + d.ctors.length + (d.ctors[k]).args.length := by
    show (List.map _ _).length = _
    rw [List.length_map, patTele_length]
    rfl
  have hΘΓ : KWfCtx E S U k1 (Ctx.instL ls (d.patTele (d.ctors[k])) ++ Γ) := by
    have := KWfCtx.weakenMid hE (Δ := Γ) (Γ := []) (by simpa using hΓ) (by simpa using hpat')
    rwa [liftTele_eq_of_closed hpatCl _ (Nat.le_refl 0), List.append_nil] at this
  -- the arguments of the redex below the indices, against the base telescope
  have hbase : KArgsDefEq E S U k1 Γ (d.baseTele.map (instL ls)) (ps ++ C :: ms) := by
    have h₁ := hargs'
    rw [List.append_assoc (ps ++ C :: ms) is _, recTele, List.map_append] at h₁
    exact h₁.of_append_inner (by
      simp only [List.length_append, List.length_cons, List.length_map, baseTele_length, hps, hms]
      omega)
  have hpatEq : Ctx.instL ls (d.patTele (d.ctors[k])) =
      liftTele (d.ctors.length + 1) 0 ((d.argTypes (d.ctors[k]).args).map (instL ls)) ++
        d.baseTele.map (instL ls) := by
    simp only [Ctx.instL, patTele, List.map_append, map_instL_liftTele]
  -- the result indices of the constructor term at the levels of the redex
  have hbodyIdx : ∀ t ∈ (d.ctors[k]).indices, t.LevelWF d.nlevels := fun t ht ↦
    (LevelWF.mkApp_iff.mp hbodyLW).2 t (List.mem_append.mpr (Or.inr ht))
  -- the fields as Rule `ι` reads them agree with the fields
  have hisLen : is.length = (d.ctors[k]).indices.length := by
    have := hisEq.1; simpa using this
  have hfsLen : (d.forceFields (d.ctors[k]) is as).length = (d.ctors[k]).args.length := by
    rw [forceFields_length, has]
  have hfs : Pointwise S.DefEq (d.forceFields (d.ctors[k]) is as) as := by
    refine ⟨by rw [hfsLen, has], fun l hl ↦ ?_⟩
    have hl' : l < as.length := by rw [has]; rw [hfsLen] at hl; exact hl
    rw [d.forceFields_getElem _ is as l hl']
    unfold forceField
    split
    · rename_i i hi
      obtain ⟨hiLen, hvar, -⟩ := d.forcedIndex_spec hi
      rw [List.getD_eq_getElem is _ (hisLen ▸ hiLen)]
      refine (hisEq.2 i (hisLen ▸ hiLen)).trans hS hL (RuleSet.DefEq.of_erase_eq ?_)
      simp only [List.getElem_map]
      rw [erase_instRev, erase_instL, ← List.getD_eq_getElem _ (sort .zero) hiLen, hvar]
      simp only [Term.instL]
      rw [instRev_eq_instRevAt, instRevAt_bvar_mem _ (Nat.zero_le _) (by simp; omega), liftN_zero]
      have e : 0 + ((ps' ++ as).map erase).length - 1 - ((d.ctors[k]).args.length - 1 - l) =
          ps'.length + l := by simp; omega
      rw [getElem_congr_idx e, List.getElem_map, List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    · exact RuleSet.DefEq.refl _
  -- the result indices at the parameters and the forced fields of the redex agree with the index
  -- arguments
  have hcis : Pointwise S.DefEq is ((d.ctors[k]).indices.map
      (fun t ↦ (t.instL ls).instRev (ps ++ d.forceFields (d.ctors[k]) is as))) := by
    refine Pointwise.trans (fun h₁ h₂ ↦ h₁.trans hS hL h₂) hisEq ?_
    rw [List.map_map]
    refine Pointwise.map_map _ _ (fun t ht ↦ ?_)
    simp only [Function.comp]
    rw [instL_eq_instL_params (hbodyIdx t ht) ls, instL_eq_instL_params (hbodyIdx t ht) ls']
    exact (RuleSet.DefEq.instRev_congr (RuleSet.DefEq.of_lequiv (LEquiv.instL_congr_subst hlev _))
      (Pointwise.append hfs hpsEq)).symm
  -- the fields, against the constructor's telescope at the parameters of the redex
  have hpatArgs : KArgsDefEq E S U k1 Γ (Ctx.instL ls (d.patTele (d.ctors[k])))
      (ps ++ C :: ms ++ d.forceFields (d.ctors[k]) is as) := by
    rw [hpatEq]
    refine hbase.of_append_outer.append_list (by
      simp only [List.length_append, List.length_cons, List.length_map, liftTele_length,
        argTypes_length, baseTele_length, hps, hms, hfsLen]
      omega) (fun l hl ↦ ?_)
    have hl' : l < as.length := by rw [has]; rw [hfsLen] at hl; exact hl
    have hAl : (d.ctors[k]).args.length - 1 - l < (d.argTypes (d.ctors[k]).args).length := by
      simp; omega
    have hidxT : (liftTele (d.ctors.length + 1) 0 ((d.argTypes (d.ctors[k]).args).map (instL ls))
        ++ d.baseTele.map (instL ls)).length - 1 - ((ps ++ C :: ms).length + l) =
        (d.ctors[k]).args.length - 1 - l := by
      simp only [List.length_append, List.length_cons, List.length_map, liftTele_length,
        argTypes_length, baseTele_length, hps, hms]
      omega
    have hentry : (liftTele (d.ctors.length + 1) 0 ((d.argTypes (d.ctors[k]).args).map (instL ls))
        ++ d.baseTele.map (instL ls))[(d.ctors[k]).args.length - 1 - l]'(by simp; omega) =
        (((d.argTypes (d.ctors[k]).args)[(d.ctors[k]).args.length - 1 - l]'hAl).instL ls).liftN
          (d.ctors.length + 1) l := by
      rw [List.getElem_append_left (by simp; omega), liftTele_getElem _ _ _ _ (by simp; omega),
        List.getElem_map]
      congr 1
      simp only [List.length_map, argTypes_length]
      omega
    rw [getElem_congr_idx hidxT, hentry]
    have hgap := instRev_liftN_gap
      (((d.argTypes (d.ctors[k]).args)[(d.ctors[k]).args.length - 1 - l]'hAl).instL ls)
      ps (C :: ms) ((d.forceFields (d.ctors[k]) is as).take l)
    rw [List.length_cons, hms, List.length_take_of_le (Nat.le_of_lt hl)] at hgap
    rw [hgap, d.forceFields_getElem _ is as l hl']
    -- a field that is not forced, against its own type
    have hplain : ∃ B, Chk E S U k1 Γ as[l] B ∧ S.DefEq B
        ((((d.argTypes (d.ctors[k]).args)[(d.ctors[k]).args.length - 1 - l]'hAl).instL ls).instRev
          (ps ++ (d.forceFields (d.ctors[k]) is as).take l)) := by
      obtain ⟨B, hB, hBe⟩ := hargsC.typed (ps'.length + l) (by simp; omega)
      have hBl : Chk E S U k1 Γ as[l] B := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)] at hB
        have e : ps'.length + l - ps'.length = l := Nat.add_sub_cancel_left ..
        rw [getElem_congr_idx e] at hB
        exact hB
      have hBe' : S.DefEq B
          ((((d.argTypes (d.ctors[k]).args)[(d.ctors[k]).args.length - 1 - l]'hAl).instL
            ls').instRev (ps' ++ as.take l)) := by
        have e : ((d.ctorTele (d.ctors[k])).map (instL ls')).length - 1 - (ps'.length + l) =
            (d.ctors[k]).args.length - 1 - l := by
          simp only [List.length_map, ctorTele, List.length_append, argTypes_length, hps']
          omega
        rw [getElem_congr_idx e, List.getElem_map, take_append_add] at hBe
        simp only [ctorTele] at hBe
        rw [List.getElem_append_left hAl] at hBe
        exact hBe
      refine ⟨B, hBl, hBe'.trans hS hL ?_⟩
      have hAlw := hargLW _ (List.getElem_mem hAl)
      rw [instL_eq_instL_params hAlw ls', instL_eq_instL_params hAlw ls]
      exact (RuleSet.DefEq.instRev_congr
        (RuleSet.DefEq.of_lequiv (LEquiv.instL_congr_subst hlev _))
        (Pointwise.append (Pointwise.take hfs l) hpsEq)).symm
    unfold forceField
    split
    · rename_i i hi
      obtain ⟨hiLen, -, htype⟩ := d.forcedIndex_spec hi
      have hiI : i < d.indices.length := his ▸ hisLen ▸ hiLen
      rw [List.getD_eq_getElem is _ (hisLen ▸ hiLen)]
      -- the index argument, against the recursor's telescope
      have hpos : ps.length + (C :: ms).length + i < (ps ++ C :: ms ++ is ++
          [mkApp (const (d.ctors[k]).name ls') (ps' ++ as)]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      obtain ⟨Bi, hBi, hBie⟩ := hargs'.typed _ hpos
      have hget : (ps ++ C :: ms ++ is ++ [mkApp (const (d.ctors[k]).name ls') (ps' ++ as)])[
          ps.length + (C :: ms).length + i]'hpos = is[i]'(hisLen ▸ hiLen) := by
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons]; omega),
          List.getElem_append_right (by simp only [List.length_append, List.length_cons]; omega)]
        simp
      rw [hget] at hBi
      have htake : (ps ++ C :: ms ++ is ++ [mkApp (const (d.ctors[k]).name ls') (ps' ++ as)]).take
          (ps.length + (C :: ms).length + i) = ps ++ (C :: ms) ++ is.take i := by
        rw [List.append_assoc (ps ++ C :: ms) is, show ps.length + (C :: ms).length =
          (ps ++ C :: ms).length by simp, take_append_add,
          List.take_append_of_le_length (by omega)]
      have hidx' : ((d.recTele.map (instL ls)).length - 1 - (ps.length + (C :: ms).length + i)) =
          d.indices.length - i := by
        simp only [List.length_map, recTele_length, recArity, List.length_cons, hps, hms]; omega
      rw [htake, getElem_congr_idx hidx', List.getElem_map, recTele_getElem_index _ hiI,
        liftTele_getElem _ _ _ _ (by omega), instL_liftN,
        show 0 + (d.indices.length - 1 - (d.indices.length - 1 - i)) = (is.take i).length by
          rw [List.length_take_of_le (by omega)]; omega,
        show d.ctors.length + 1 = (C :: ms).length by simp [hms], instRev_liftN_gap] at hBie
      refine ⟨Bi, hBi, hBie.trans hS hL ?_⟩
      -- the type of the index, at the earlier result indices instantiated, is the field's type
      set Ii := d.indices[d.indices.length - 1 - i]'(by omega) with hIi
      set Bl := (d.argTypes (d.ctors[k]).args)[(d.ctors[k]).args.length - 1 - l]'hAl with hBl
      set fs := d.forceFields (d.ctors[k]) is as with hfsDef
      have hBlA : Bl = d.argType l ((d.ctors[k]).args.getD ((d.ctors[k]).args.length - 1 - l)
          (.plain (sort .zero))) := by
        rw [hBl, argTypes_getElem _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        congr 1
        omega
      have hIiG : Ii = d.indices.getD (d.indices.length - 1 - i) (sort .zero) := by
        rw [hIi, List.getD_eq_getElem _ _ (by omega)]
      have hTl : (Bl.instL ls).instRev (ps ++ fs.take l) =
          ((Bl.liftN ((d.ctors[k]).args.length - l) 0).instL ls).instRev (ps ++ fs) := by
        have := instRev_liftN_gap (Bl.instL ls) (ps ++ fs.take l) (fs.drop l) []
        rw [List.append_nil, List.append_nil, List.append_assoc, List.take_append_drop,
          List.length_drop, hfsLen, List.length_nil] at this
        rw [← this, instL_liftN]
      have hX : S.DefEq
          (((((Ii.liftN (d.ctors[k]).args.length i).instRev ((d.ctors[k]).indices.take i)).instL
            ls)).instRev (ps ++ fs)) ((Bl.instL ls).instRev (ps ++ fs.take l)) := by
        rw [hTl]
        apply RuleSet.DefEq.of_erase_eq
        rw [erase_instRev, erase_instRev, erase_instL, erase_instL, hBlA, htype, hIiG]
      refine RuleSet.DefEq.trans hS hL ?_ hX
      -- the earlier index arguments are the earlier result indices instantiated
      have hL1 : (Ii.instL ls).instRev (ps ++ is.take i) =
          instRev (instRevAt (Ii.instL ls) ps i) (is.take i) := by
        rw [instRev_eq_instRevAt, instRevAt_append, Nat.zero_add,
          List.length_take_of_le (by omega), ← instRev_eq_instRevAt]
      have hR1 : ((((Ii.liftN (d.ctors[k]).args.length i).instRev
          ((d.ctors[k]).indices.take i)).instL ls)).instRev (ps ++ fs) =
          instRev (instRevAt (Ii.instL ls) ps i)
            (((d.ctors[k]).indices.take i).map (fun t ↦ (t.instL ls).instRev (ps ++ fs))) := by
        rw [instRev_instL, instL_liftN, instRev_instRev, List.length_map,
          List.length_take_of_le (by omega), List.map_map]
        have hgap := instRevAt_liftN_gap (Ii.instL ls) ps fs [] i
        rw [List.append_nil, List.append_nil, List.length_nil, Nat.add_zero, hfsLen] at hgap
        rw [hgap]
        rfl
      rw [hL1, hR1]
      refine RuleSet.DefEq.instRev_congr (RuleSet.DefEq.refl _) ?_
      have := Pointwise.take hcis i
      rwa [← List.map_take] at this
    · exact hplain
  -- the annotated arguments infer the pattern context
  have hσ : KArgsInf E S U k1 Γ (Ctx.instL ls (d.patTele (d.ctors[k])))
      (annotateArgs (Ctx.instL ls (d.patTele (d.ctors[k])))
        (ps ++ C :: ms ++ d.forceFields (d.ctors[k]) is as)) :=
    KArgsDefEq.annotate_inf hE hS hL hΘΓ (by
      rw [hpatLen]
      simp only [List.length_append, List.length_cons, hps, hms, hfsLen]
      omega) hpatArgs
  -- the template, instantiated
  have hctorΓ : KWfCtx E S d.recLevels k1 (d.argTypes (d.ctors[k]).args ++ d.params) := by
    have hU : d.nlevels ≤ d.recLevels := Nat.le_add_right _ _
    have hcK := hctor _ hcmem
    rw [ctorType_eq] at hcK
    obtain ⟨hΓc, -⟩ := KType.pis_inv .nil hcK
    rw [List.append_nil, ctorTele] at hΓc
    exact hΓc.monoU hU
  obtain ⟨T₁, hT₁, -, hT₁e⟩ := d.template_inf hE hS hL hcl hrecT hnameT hRlw hFlw hrec hk
    hctorΓ hpat (hidx _ hcmem)
  have hT₂ := Bidir.instL hls hT₁
  dsimp only [KJudgment.instL] at hT₂
  have hT₃ := Inf.weakenMid hE (Θ := Ctx.instL ls (d.patTele (d.ctors[k]))) (Γ := [])
    (by simpa using hT₂) Γ
  rw [liftTele_eq_of_closed hpatCl _ (Nat.le_refl 0), List.append_nil,
    (d.template_instL_closed hcl hk ls).liftN_eq (by rw [hpatLen]; exact Nat.le_of_eq rfl)] at hT₃
  have hT₄ := Inf.instRevTele hE (Δ := []) hσ (by simpa using hT₃)
  simp only [instRevTele_nil, List.nil_append, List.length_nil, ← instRev_eq_instRevAt] at hT₄
  refine ⟨⟨_, hT₄, ?_⟩, hσ⟩
  -- the type of the instance: the motive at the constructor's indices and the major premise
  have hV : ClosedN (mkApp (bvar ((d.ctors[k]).args.length + d.ctors.length))
      ((d.ctors[k]).indices.map (fun t ↦ t.liftN (d.ctors.length + 1) (d.ctors[k]).args.length) ++
        [mkApp (const (d.ctors[k]).name (Level.params d.nlevels))
          (varsFrom ((d.ctors[k]).args.length + d.ctors.length + 1) d.params.length ++
            varsFrom 0 (d.ctors[k]).args.length)]))
      (Ctx.instL ls (d.patTele (d.ctors[k]))).length := by
    rw [hpatLen]
    refine ClosedN.mkApp ?_ ?_
    · simp only [ClosedN]
      omega
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      exact ((hcl.2.2 _ hcmem).2 t ht).liftN.mono (by omega)
    · rw [List.mem_singleton] at ha
      subst ha
      refine ClosedN.mkApp ?_ ?_
      · simp only [ClosedN]
      intro b hb
      rw [List.mem_append] at hb
      rcases hb with hb | hb
      · exact (varsFrom_closed _ _ b hb).mono (by omega)
      · exact (varsFrom_closed _ _ b hb).mono (by omega)
  have hW : S.DefEq
      (((T₁.instL ls).liftN Γ.length (Ctx.instL ls (d.patTele (d.ctors[k]))).length).instRev
        (annotateArgs (Ctx.instL ls (d.patTele (d.ctors[k])))
          (ps ++ C :: ms ++ d.forceFields (d.ctors[k]) is as)))
      (mkApp C ((d.ctors[k]).indices.map
        (fun t ↦ (t.instL ls).instRev (ps ++ d.forceFields (d.ctors[k]) is as)) ++
        [mkApp (const (d.ctors[k]).name ((Level.params d.nlevels).map (Level.inst ls)))
          (ps ++ d.forceFields (d.ctors[k]) is as)])) := by
    apply RuleSet.DefEq.of_erase_eq
    rw [erase_instRev, map_erase_annotateArgs, erase_liftN, erase_instL, hT₁e, ← erase_instL,
      ← erase_liftN, hV.instL.liftN_eq (Nat.le_refl _)]
    have hVe : ((mkApp (bvar ((d.ctors[k]).args.length + d.ctors.length))
        ((d.ctors[k]).indices.map
          (fun t ↦ t.liftN (d.ctors.length + 1) (d.ctors[k]).args.length) ++
          [mkApp (const (d.ctors[k]).name (Level.params d.nlevels))
            (varsFrom ((d.ctors[k]).args.length + d.ctors.length + 1) d.params.length ++
              varsFrom 0 (d.ctors[k]).args.length)])).instL ls).erase =
        mkApp (bvar ((d.ctors[k]).args.length + d.ctors.length))
          ((d.ctors[k]).indices.map (fun t ↦ ((t.instL ls).erase).liftN (d.ctors.length + 1)
            (d.ctors[k]).args.length) ++
          [mkApp (const (d.ctors[k]).name ((Level.params d.nlevels).map (Level.inst ls)))
            (varsFrom ((d.ctors[k]).args.length + d.ctors.length + 1) d.params.length ++
              varsFrom 0 (d.ctors[k]).args.length)]) := by
      simp [mkApp_instL, erase_mkApp, Term.instL, Term.erase, map_instL_varsFrom,
        map_erase_varsFrom, erase_liftN, Function.comp_def]
    have hsig : (ps ++ C :: ms ++ d.forceFields (d.ctors[k]) is as).map erase =
        ps.map erase ++ C.erase :: ms.map erase ++
          (d.forceFields (d.ctors[k]) is as).map erase := by simp
    rw [hVe, hsig, instRev_mkApp, List.map_append, List.map_cons, List.map_nil, List.map_map,
      instRev_mkApp, instRev_const, List.map_append,
      map_instRev_varsFrom_prefix₃ (ps.map erase) C.erase (ms.map erase)
        ((d.forceFields (d.ctors[k]) is as).map erase)
        (by simp only [List.length_map, hms, hfsLen]; omega)
        (by simp only [List.length_map, hps]),
      map_instRev_varsFrom_suffix (ps.map erase ++ C.erase :: ms.map erase)
        ((d.forceFields (d.ctors[k]) is as).map erase)
        (by simp only [List.length_map, hfsLen]),
      instRev_bvar_mid _ _ _ _ (by simp only [List.length_map, hms, hfsLen]; omega)]
    simp only [erase_mkApp, List.map_append, List.map_cons, List.map_nil, List.map_map,
      Term.erase, erase_instRev, Function.comp_def]
    congr 2
    apply List.map_congr_left
    intro t _
    have hgap := instRev_liftN_gap (t.instL ls).erase (ps.map erase) (C.erase :: ms.map erase)
      ((d.forceFields (d.ctors[k]) is as).map erase)
    simp only [List.length_cons, List.length_map, hms, hfsLen] at hgap
    exact hgap
  refine hW.trans hS hL ((RuleSet.DefEq.mkApp (RuleSet.DefEq.refl C)
    (Pointwise.append ?_ ?_)).trans hS hL hTx.symm)
  · refine Pointwise.append_singleton Pointwise.nil ?_
    refine RuleSet.DefEq.mkApp (RuleSet.DefEq.of_lequiv (LEquiv.const _ ?_))
      (Pointwise.append hfs hpsEq)
    rw [← Level.params_map_inst hls'Len]
    exact hlev
  · exact Pointwise.symm RuleSet.DefEq.symm hcis

/-- `lem:mltt-k0-annotated` (3), the `ι`-case (`iotaRA_inf_args`). -/
theorem iotaRA_inf (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    (hin : E.InForce d) (hdist : d.NamesDistinct) (hcl : d.Closed) (harN : S.arity d.name = none)
    (hrec : KType E S d.recLevels k1 [] d.recType) (hRlw : d.recType.LevelWF d.recLevels)
    (hFlw : d.familyType.LevelWF d.nlevels)
    (hctor : ∀ c ∈ d.ctors, KType E S d.nlevels k1 [] (d.ctorType c))
    (hclw : ∀ c ∈ d.ctors, (d.ctorType c).LevelWF d.nlevels)
    (hidx : ∀ c ∈ d.ctors, ∀ (i : Nat) (hi : i < c.args.length) {Θ idx : List Term},
      c.args[i] = .recur Θ idx → idx.length = d.indices.length)
    {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {ls : List Level} {k : Nat} (hk : k < d.ctors.length)
    {ps : List Term} {C : Term} {ms is : List Term} {ls' : List Level} {ps' as : List Term}
    (hps : ps.length = d.params.length) (hms : ms.length = d.ctors.length)
    (his : is.length = d.indices.length) (hps' : ps'.length = d.params.length)
    (has : as.length = (d.ctors[k]).args.length) {T : Term}
    (h : Inf E S U k1 Γ (mkApp (const d.recName ls)
      (redexArgs ps C ms is (mkApp (const (d.ctors[k]).name ls') (ps' ++ as)))) T) :
    ∃ T', Inf E S U k1 Γ (((d.template (d.ctors[k]) k).instL ls).instRev
      (annotateArgs (Ctx.instL ls (d.patTele (d.ctors[k])))
        (ps ++ C :: ms ++ d.forceFields (d.ctors[k]) is as))) T' ∧ S.DefEq T' T :=
  (d.iotaRA_inf_args hE hS hL hin hdist hcl harN hrec hRlw hFlw hctor hclw hidx hΓ hk hps hms his
    hps' has h).1

end IndDecl

end Eigenius
