module

public import EigeniusTheory.TypeTheory.Wellformed
public import EigeniusTheory.TypeTheory.Narrowing

/-!
# The type of the recursor is a type

Chapter 2, Section 2.6 (`def:mltt-recursor`).

For an admissible declaration, the type of the recursor is a type over the declaration: the
motive type is a type over the parameters, since the family applied to the parameters and the
indices is a type; each minor premise is a type over the earlier minor premises, the motive,
and the parameters, since the constructor applied to the parameters and its fields has the
family at its result indices, each induction hypothesis applies the motive to the indices of
a recursive argument and to the argument applied to its telescope, and the typing of the
indices is part of admissibility (`CtorTyped`); and the conclusion applies the motive to the
index variables and the major premise. The proof is the bookkeeping of de Bruijn indices under
the weakenings by the entries inserted between the telescopes.
-/

@[expose] public section

namespace Eigenius

open Term

/-! ### Terms -/

namespace Term

theorem liftTele_append (n k : Nat) : ∀ (Θ₁ Θ₂ : List Term),
    liftTele n k (Θ₁ ++ Θ₂) = liftTele n (k + Θ₂.length) Θ₁ ++ liftTele n k Θ₂
  | [], _ => rfl
  | B :: Θ₁, Θ₂ => by
    rw [List.cons_append, liftTele_cons, liftTele_cons, liftTele_append n k Θ₁ Θ₂,
      List.cons_append, List.length_append, ← Nat.add_assoc, Nat.add_right_comm k]

/-- Substituting the variables `K + i - 1, …, K` for the `i` variables at depth `k` of a term
lifted by `a + K + i` above them lifts by `a` above them and by `K` at the depth. -/
theorem instRevAt_liftN_varsFrom (x : Term) (a : Nat) : ∀ (i K k : Nat),
    instRevAt (x.liftN (a + K + i) (k + i)) (varsFrom K i) k = (x.liftN a (k + i)).liftN K k
  | 0, K, k => by
    simp only [varsFrom, List.range_zero, List.reverse_nil, List.map_nil, instRevAt_nil,
      Nat.add_zero]
    exact (liftN'_liftN' (Nat.le_refl _) (Nat.le_add_left _ _)).symm
  | i + 1, K, k => by
    rw [varsFrom_succ', instRevAt_append_singleton,
      show a + K + (i + 1) = a + (K + 1) + i by omega, show k + (i + 1) = k + 1 + i by omega,
      instRevAt_liftN_varsFrom x a i (K + 1) (k + 1), inst_liftN_succ_bvar]

theorem varsFrom_take (k : Nat) {n i : Nat} (h : i ≤ n) :
    (varsFrom k n).take i = varsFrom (k + (n - i)) i := by
  have := varsFrom_add k i (n - i)
  rw [Nat.add_sub_cancel' h] at this
  rw [this, List.take_left' (by simp)]

/-- The variables of a telescope, substituted into the terms substituted for them. -/
theorem map_instRev_varsFrom_lo {as : List Term} {n : Nat} (h : as.length = n) :
    (varsFrom 0 n).map (instRev · as) = as := by
  apply List.ext_getElem (by simp [h])
  intro i hi hi'
  rw [List.getElem_map, varsFrom_getElem _ _ _ (by simpa using hi), instRev_eq_instRevAt,
    instRevAt_bvar_mem as (Nat.zero_le _) (by omega), liftN_zero]
  congr 1
  omega

/-- Variables above the substituted ones are lowered by their number. -/
theorem map_instRev_varsFrom_hi {as : List Term} {n : Nat} (h : as.length = n) (j p : Nat) :
    (varsFrom (n + j) p).map (instRev · as) = varsFrom j p := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [List.getElem_map, varsFrom_getElem _ _ _ (by simpa using hi), instRev_eq_instRevAt,
    instRevAt_bvar_ge as (by omega), varsFrom_getElem _ _ _ (by simpa using hi')]
  congr 1
  omega

theorem LevelWF.pis {U : Nat} : ∀ {Θ : List Term} {T : Term},
    (pis Θ T).LevelWF U ↔ (∀ A ∈ Θ, A.LevelWF U) ∧ T.LevelWF U
  | [], T => by simp
  | A :: Θ, T => by
    rw [pis_cons, LevelWF.pis]
    simp only [LevelWF, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨hΘ, hA, hT⟩; exact ⟨⟨hA, hΘ⟩, hT⟩
    · rintro ⟨⟨hA, hΘ⟩, hT⟩; exact ⟨hΘ, hA, hT⟩

end Term

/-! ### Declarations -/

namespace IndDecl

variable (d : IndDecl)

theorem elimLevel_wf : d.elimLevel.WF d.recLevels := by
  unfold elimLevel recLevels
  split
  · simp [Level.WF]
  · trivial

theorem minorsFrom_append : ∀ (cs₁ cs₂ : List Ctor) (k₀ : Nat),
    d.minorsFrom (cs₁ ++ cs₂) k₀ = d.minorsFrom cs₂ (k₀ + cs₁.length) ++ d.minorsFrom cs₁ k₀
  | [], _, _ => by simp [minorsFrom]
  | c :: cs₁, cs₂, k₀ => by
    rw [List.cons_append, minorsFrom, minorsFrom_append cs₁ cs₂, minorsFrom, List.append_assoc,
      List.length_cons]
    congr 2
    omega

theorem argTypes_getElem : ∀ (as : List CtorArg) (i : Nat) (hi : i < as.length),
    (d.argTypes as)[i]'(by simp [hi]) = d.argType (as.length - 1 - i) as[i]
  | a :: as, 0, _ => by simp [argTypes]
  | a :: as, i + 1, hi => by
    have hi' : i < as.length := by simpa using hi
    have e : (a :: as).length - 1 - (i + 1) = as.length - 1 - i := by simp; omega
    simp only [argTypes, List.getElem_cons_succ, e]
    exact argTypes_getElem as i hi'

theorem argTypes_drop : ∀ (as : List CtorArg) (i : Nat),
    (d.argTypes as).drop i = d.argTypes (as.drop i)
  | _, 0 => rfl
  | [], _ + 1 => rfl
  | _ :: as, i + 1 => by simp [argTypes, argTypes_drop as i]

/-- The typing of the indices of a recursive argument, read off `ArgsRecurTyped`. -/
theorem ArgsRecurTyped.get {E : Env} : ∀ {as : List CtorArg}, d.ArgsRecurTyped E as →
    ∀ (i : Nat) (hi : i < as.length) {Θ idx : List Term}, as[i] = .recur Θ idx →
    ArgsTyped E E.rules d.nlevels (Θ ++ d.argTypes (as.drop (i + 1)) ++ d.params)
      (liftTele (Θ.length + (as.length - 1 - i)) 0 d.indices) idx ∧
      idx.length = d.indices.length
  | .plain _ :: as, h, 0, _, _, _, heq => by cases heq
  | .recur _ _ :: as, h, 0, _, _, _, heq => by
    cases heq
    simpa [ArgsRecurTyped] using h.1
  | .plain B :: as, h, i + 1, hi, Θ, idx, heq => by
    rw [List.drop_succ_cons, show (CtorArg.plain B :: as).length - 1 - (i + 1) =
      as.length - 1 - i by simp; omega]
    exact ArgsRecurTyped.get (as := as) h i (by simpa using hi) heq
  | .recur Θ' idx' :: as, h, i + 1, hi, Θ, idx, heq => by
    rw [List.drop_succ_cons, show (CtorArg.recur Θ' idx' :: as).length - 1 - (i + 1) =
      as.length - 1 - i by simp; omega]
    exact ArgsRecurTyped.get (as := as) h.2 i (by simpa using hi) heq

theorem ArgsRecurTyped.mono {E E' : Env}
    (hE : ∀ c x, E.type? c = some x → E'.type? c = some x)
    (hS : ∀ {t u}, E.rules.R t u → E'.rules.R t u) {as : List CtorArg}
    (hK : E.KGLe E' E'.rules) (h : d.ArgsRecurTyped E as) : d.ArgsRecurTyped E' as := by
  induction as with
  | nil => trivial
  | cons a as ih =>
    cases a with
    | plain B => exact ih h
    | recur Θ idx => exact ⟨⟨h.1.1.mono hE hS hK, h.1.2⟩, ih h.2⟩

theorem CtorTyped.mono {E E' : Env} {c : Ctor}
    (hE : ∀ c x, E.type? c = some x → E'.type? c = some x)
    (hS : ∀ {t u}, E.rules.R t u → E'.rules.R t u) (hK : E.KGLe E' E'.rules)
    (h : d.CtorTyped E c) :
    d.CtorTyped E' c :=
  ⟨h.args.mono hE hS hK, h.indices.mono hE hS hK, h.indices_length,
    IndDecl.ArgsRecurTyped.mono d hE hS hK h.recur⟩

end IndDecl

/-! ### The environment extended by the declaration -/

namespace Env

variable {E : Env} {d : IndDecl}

/-- The lookups of the environment extended by the family alone hold in the environment
extended by the declaration. -/
theorem withFamily_type?_le :
    ∀ c x, (d.withFamily E).type? c = some x → (E ++ [Decl.ind d]).type? c = some x := by
  intro c x hcx
  rcases Env.type?_append_singleton hcx with hcx | ⟨hf, -, hx⟩
  · exact Env.type?_append hcx
  · simp only [Decl.typeOf?] at hx
    split_ifs at hx with hD
    cases hx
    subst hD
    unfold Env.type?
    rw [Env.find?_append_singleton_new hf (by simp [Decl.names, IndDecl.names])]
    simp [Decl.typeOf?]

theorem withFamily_rules_le {t u : Term} (h : (d.withFamily E).rules.R t u) :
    (E ++ [Decl.ind d]).rules.R t u := by
  rcases h with ⟨c, ls, body, hb, hcl, ht, hu⟩ | ⟨d', hin, hcl, hdist', hι⟩
  · rcases Env.body?_append_singleton hb with hb | ⟨-, -, hb⟩
    · exact Or.inl ⟨c, ls, body, Env.body?_append hb, hcl, ht, hu⟩
    · simp [Decl.bodyOf?] at hb
  · exact Or.inr ⟨d', ⟨Env.find?_ind_of_withFamily hin.1, Env.find?_ind_of_withFamily hin.2.1,
      fun c hc ↦ Env.find?_ind_of_withFamily (hin.2.2 c hc)⟩, hcl, hdist', hι⟩

/-- A class system in force after an extension by a declaration of another kind is in force
before it. -/
theorem find?_kg_of_append {x : Decl} (hx : ∀ k, x ≠ .kg k) {c : Name} {k : KGDecl}
    (h : (E ++ [x]).find? c = some (.kg k)) : E.find? c = some (.kg k) := by
  rw [Env.find?_append_singleton] at h
  cases hf : E.find? c with
  | some y =>
    rw [hf, Option.some_or] at h
    exact h
  | none =>
    rw [hf, Option.none_or] at h
    split_ifs at h
    cases h
    exact absurd rfl (hx k)

/-- The class systems of an environment extended by a declaration of another kind are those of
the environment before it. -/
theorem kgLe_init {x : Decl} (hx : ∀ k, x ≠ .kg k) : (E ++ [x]).KGLe E E.rules :=
  fun _ _ h ↦ let h' := find?_kg_of_append hx h
    ⟨h', Env.arity_kg h'⟩

/-- The class systems of the environment extended by the family alone are those of the
environment extended by the declaration. -/
theorem withFamily_kgLe : (d.withFamily E).KGLe (E ++ [Decl.ind d]) (E ++ [Decl.ind d]).rules :=
  fun _ _ h ↦ let h' := Env.find?_append (find?_kg_of_append (fun _ h ↦ by cases h) h)
    ⟨h', Env.arity_kg h'⟩

/-- The family's lookup in the environment extended by the declaration. -/
theorem type?_ind_name (hfresh : ∀ c ∈ d.names, E.find? c = none) :
    (E ++ [Decl.ind d]).type? d.name = some (d.nlevels, d.familyType) := by
  unfold Env.type?
  rw [Env.find?_append_singleton_new (hfresh _ (by simp [IndDecl.names]))
    (by simp [Decl.names, IndDecl.names])]
  simp [Decl.typeOf?]

/-- A constructor is found by its name among constructors with distinct names. -/
theorem _root_.Eigenius.Ctor.find?_name : ∀ {cs : List Ctor}, (cs.map Ctor.name).Nodup →
    ∀ {c : Ctor}, c ∈ cs → cs.find? (fun k ↦ k.name = c.name) = some c
  | c₀ :: cs, hn, c, hc => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.find?_cons_of_pos (by simp)
    · have hne : c₀.name ≠ c.name := fun h ↦ hn.1 (h ▸ List.mem_map_of_mem hc)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact Ctor.find?_name hn.2 hc

/-- A constructor's lookup in the environment extended by the declaration. -/
theorem type?_ind_ctor (hfresh : ∀ c ∈ d.names, E.find? c = none) (hdist : d.NamesDistinct)
    {c : Ctor} (hc : c ∈ d.ctors) :
    (E ++ [Decl.ind d]).type? c.name = some (d.nlevels, d.ctorType c) := by
  unfold Env.type?
  rw [Env.find?_append_singleton_new (hfresh _ (by simp [IndDecl.names, List.mem_map_of_mem hc]))
    (by simp [Decl.names, IndDecl.names, List.mem_map_of_mem hc])]
  simp only [IndDecl.NamesDistinct, IndDecl.names, List.nodup_cons, List.mem_cons, List.mem_map,
    not_or, not_exists, not_and] at hdist
  have h₁ : d.name ≠ c.name := fun h ↦ hdist.1.2 c hc h.symm
  have h₂ : d.recName ≠ c.name := fun h ↦ hdist.2.1 c hc h.symm
  simp [Decl.typeOf?, h₁, h₂, Ctor.find?_name hdist.2.2 hc]

end Env

/-! ### The motive applied to indices -/

variable {E : Env} {S : RuleSet} {U : Nat}

/-- The variables of a telescope `Θ`, lifted over `a` entries below it and seen from under `Δ`,
are typed against `Θ` lifted over everything above the base: the form in which a motive's
telescope meets the index variables. -/
theorem ArgsTyped.vars_liftTele {Δ Θ Γ' : Ctx} {a : Nat}
    (hΓ : WfCtx E S U (Δ ++ liftTele a 0 Θ ++ Γ')) :
    ArgsTyped E S U (Δ ++ liftTele a 0 Θ ++ Γ') (liftTele (Δ.length + Θ.length + a) 0 Θ)
      (varsFrom Δ.length Θ.length) := by
  refine ⟨by simp, fun i hi ↦ ?_⟩
  have hi' : i < Θ.length := by simpa using hi
  have hpos : Θ.length - 1 - i + Δ.length < (Δ ++ liftTele a 0 Θ ++ Γ').length := by
    simp; omega
  have hent : (Δ ++ liftTele a 0 Θ ++ Γ')[Θ.length - 1 - i + Δ.length]'hpos =
      Θ[Θ.length - 1 - i].liftN a i := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
      getElem_congr_idx (Nat.add_sub_cancel _ _), liftTele_getElem _ _ _ _ (by omega)]
    congr 2
    omega
  have hvar := Derivable.var hΓ (hent ▸ Ctx.Lookup.of_getElem _ _ hpos)
  rw [varsFrom_getElem _ _ _ hi', varsFrom_take _ (by omega),
    getElem_congr_idx (show (liftTele (Δ.length + Θ.length + a) 0 Θ).length - 1 - i =
      Θ.length - 1 - i by simp),
    liftTele_getElem _ _ _ _ (by omega), instRev_eq_instRevAt,
    show 0 + (Θ.length - 1 - (Θ.length - 1 - i)) = 0 + i by omega,
    show Δ.length + Θ.length + a = a + (Δ.length + (Θ.length - i)) + i by omega,
    instRevAt_liftN_varsFrom, Nat.zero_add,
    show Δ.length + (Θ.length - i) = Θ.length - 1 - i + Δ.length + 1 by omega]
  exact hvar

/-- The motive, at position `pos` of the context, applied to index terms typed against its
telescope: a function from the family at those indices to the universe of elimination. -/
theorem IndDecl.motive_app (hE : E.ClosedTypes) {d : IndDecl} {Γ : Ctx} {pos : Nat}
    (hpos : pos < Γ.length) (hC : Γ[pos] = d.motiveType) (hΓ : WfCtx E S U Γ) {s : List Term}
    (hlen : s.length = d.indices.length)
    (hs : ArgsTyped E S U Γ (liftTele (pos + 1) 0 d.indices) s) :
    HasType E S U Γ (mkApp (bvar pos) s)
      (pi (mkApp d.self (varsFrom (pos + 1) d.params.length ++ s)) (sort d.elimLevel)) := by
  have hvar := Derivable.var hΓ (hC ▸ Ctx.Lookup.of_getElem Γ pos hpos)
  rw [IndDecl.motiveType, liftN_pis, Nat.zero_add] at hvar
  have h := HasType.mkApp_of_argsTyped hE s (by simp [hlen]) hvar hs
  simp only [Term.liftN, liftN_mkApp, List.map_append,
    map_liftN_varsFrom_of_le (Nat.le_refl d.indices.length),
    map_liftN_varsFrom_of_ge (Nat.le_of_eq (Nat.zero_add _)), instRev_pi, instRevAt_sort,
    instRev_mkApp, instRev_const, map_instRev_varsFrom_hi hlen, map_instRev_varsFrom_lo hlen,
    IndDecl.self] at h
  simpa [IndDecl.self, Nat.add_comm] using h

/-! ### Induction hypotheses -/

/-- The induction hypothesis of a recursive argument is a type over the hypotheses before it,
all arguments, the `k₀ + 1` entries below the arguments, the last of which is the motive, and
the parameters. The argument is `args[i]`, with `args.length - 1 - i` arguments before it. -/
theorem IndDecl.ih_sort (hE : E.ClosedTypes) {d : IndDecl} {args : List CtorArg}
    (hargs : WfCtx E E.rules U (d.argTypes args ++ d.params))
    {i : Nat} (hi : i < args.length) {Θ idx : List Term} (hai : args[i] = .recur Θ idx)
    (hrecT : ArgsTyped E E.rules U (Θ ++ d.argTypes (args.drop (i + 1)) ++ d.params)
      (liftTele (Θ.length + (args.length - 1 - i)) 0 d.indices) idx)
    (hidx : idx.length = d.indices.length)
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1) (hmot : Δ₁[k₀]'(by omega) = d.motiveType)
    {ihs : Ctx}
    (hΓ : WfCtx E E.rules U (ihs ++ liftTele (k₀ + 1) 0 (d.argTypes args) ++ Δ₁ ++ d.params)) :
    ∃ ℓ, HasType E E.rules U (ihs ++ liftTele (k₀ + 1) 0 (d.argTypes args) ++ Δ₁ ++ d.params)
      (pis (liftTele (ihs.length + i + 1) 0 (liftTele (k₀ + 1) (args.length - 1 - i) Θ))
        (mkApp (bvar (Θ.length + ihs.length + i + 1 + (args.length - 1 - i) + (k₀ + 1) - 1))
          (idx.map (fun s ↦ (s.liftN (k₀ + 1) (Θ.length + (args.length - 1 - i))).liftN
              (ihs.length + i + 1) Θ.length) ++
            [mkApp (bvar (Θ.length + ihs.length + i)) (varsFrom 0 Θ.length)])))
      (sort ℓ) := by
  set nC := k₀ + 1 with hnC
  set Pre := d.argTypes (args.drop (i + 1)) with hPre
  set X := mkApp d.self (varsFrom (Θ.length + (args.length - 1 - i)) d.params.length ++ idx)
    with hX
  -- the argument's type, over the earlier arguments and the parameters
  have hent : (d.argTypes args)[i]'(by rw [IndDecl.argTypes_length]; exact hi) = pis Θ X := by
    rw [IndDecl.argTypes_getElem _ _ _ hi, hai]; rfl
  have hPreLen : Pre.length = args.length - 1 - i := by simp [hPre]; omega
  have hsplit : d.argTypes args = (d.argTypes args).take i ++ pis Θ X :: Pre := by
    rw [hPre, ← IndDecl.argTypes_drop, ← hent, ← List.drop_eq_getElem_cons,
      List.take_append_drop]
  have hsplit' : d.argTypes args = (d.argTypes args).take (i + 1) ++ Pre := by
    rw [hPre, ← IndDecl.argTypes_drop, List.take_append_drop]
  obtain ⟨ℓX, hpiX⟩ : ∃ ℓ, HasType E E.rules U (Pre ++ d.params) (pis Θ X) (sort ℓ) := by
    rw [hsplit, List.append_assoc, List.cons_append] at hargs
    exact WfCtx.entry hargs
  obtain ⟨-, ℓX', hXty⟩ := HasType.pis_inv hpiX
  rw [← List.append_assoc] at hXty
  -- the entries below the arguments are well formed over the parameters
  have hΔP : WfCtx E E.rules U (Δ₁ ++ d.params) := by
    have := hΓ.wfCtx_drop (ihs.length + args.length)
    rwa [Judgment.ctxOf, List.append_assoc (ihs ++ _) Δ₁, List.drop_left' (by simp)] at this
  -- insert them below the earlier arguments
  have h₃ := HasType.weakenMid hE (Θ := Θ ++ Pre) (Γ := d.params) hXty hΔP
  rw [hΔ, liftTele_append, Nat.zero_add, hPreLen, List.length_append, hPreLen] at h₃
  simp only [List.append_assoc] at h₃
  -- insert the hypotheses and the arguments from the current one on, below the telescope
  have hA_split : liftTele nC 0 (d.argTypes args) =
      liftTele nC (args.length - 1 - i) ((d.argTypes args).take (i + 1)) ++ liftTele nC 0 Pre := by
    conv_lhs => rw [hsplit']
    rw [liftTele_append, Nat.zero_add, hPreLen]
  have hΓ' : WfCtx E E.rules U ((ihs ++ liftTele nC (args.length - 1 - i)
      ((d.argTypes args).take (i + 1))) ++ (liftTele nC 0 Pre ++ (Δ₁ ++ d.params))) := by
    rw [hA_split] at hΓ
    simpa only [List.append_assoc] using hΓ
  have hlen₂ : (ihs ++ liftTele nC (args.length - 1 - i)
      ((d.argTypes args).take (i + 1))).length = ihs.length + i + 1 := by
    rw [List.length_append, liftTele_length,
      List.length_take_of_le (show i + 1 ≤ (d.argTypes args).length by simp; omega)]
    omega
  have h₄ := HasType.weakenMid hE (Θ := liftTele nC (args.length - 1 - i) Θ)
    (Γ := liftTele nC 0 Pre ++ (Δ₁ ++ d.params)) h₃ hΓ'
  rw [hlen₂, liftTele_length] at h₄
  have hctx : liftTele (ihs.length + i + 1) 0 (liftTele nC (args.length - 1 - i) Θ) ++
      (ihs ++ liftTele nC (args.length - 1 - i) ((d.argTypes args).take (i + 1))) ++
      (liftTele nC 0 Pre ++ (Δ₁ ++ d.params)) =
      liftTele (ihs.length + i + 1) 0 (liftTele nC (args.length - 1 - i) Θ) ++
      (ihs ++ liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params) := by
    simp only [hA_split, List.append_assoc]
  rw [hctx] at h₄
  -- the family application after the two liftings
  set idx'' := idx.map (fun s ↦ (s.liftN nC (Θ.length + (args.length - 1 - i))).liftN
    (ihs.length + i + 1) Θ.length) with hidx''
  have hXlift : (X.liftN nC (Θ.length + (args.length - 1 - i))).liftN (ihs.length + i + 1)
      Θ.length = mkApp d.self (varsFrom (Θ.length + (args.length - 1 - i) + nC +
        (ihs.length + i + 1)) d.params.length ++ idx'') := by
    rw [hX, liftN_mkApp, liftN_mkApp, List.map_append, List.map_append,
      map_liftN_varsFrom_of_le (Nat.le_refl _), map_liftN_varsFrom_of_le (by omega),
      List.map_map, hidx'']
    rfl
  rw [hXlift] at h₄
  have hWf'' : WfCtx E E.rules U (liftTele (ihs.length + i + 1) 0
      (liftTele nC (args.length - 1 - i) Θ) ++
      (ihs ++ liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params)) := HasType.wfCtx h₄
  -- the recursive argument applied to its telescope
  have hposy : ihs.length + i <
      (ihs ++ liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params).length := by
    simp; omega
  have henty : (ihs ++ liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params)[ihs.length + i]'hposy =
      (pis Θ X).liftN nC (args.length - 1 - i) := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by omega),
      getElem_congr_idx (show ihs.length + i - ihs.length = i by omega),
      liftTele_getElem _ _ _ _ (by simp; omega), hent]
    congr 2
    simp
  have hvary := Derivable.var hΓ (henty ▸ Ctx.Lookup.of_getElem _ (ihs.length + i) hposy)
  rw [liftN_pis, liftN_pis, Nat.zero_add, liftTele_length, Nat.add_comm (args.length - 1 - i),
    hXlift] at hvary
  have hyθ := HasType.app_vars hE hWf'' hvary
  rw [liftTele_length, liftTele_length] at hyθ
  simp only [Term.liftN, liftVar_base'] at hyθ
  rw [show ihs.length + i + Θ.length = Θ.length + ihs.length + i by omega] at hyθ
  -- the motive applied to the lifted indices
  have hposC : Θ.length + ihs.length + i + 1 + (args.length - 1 - i) + nC - 1 <
      (liftTele (ihs.length + i + 1) 0 (liftTele nC (args.length - 1 - i) Θ) ++
        (ihs ++ liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params)).length := by
    simp [hΔ]; omega
  have hentC : (liftTele (ihs.length + i + 1) 0 (liftTele nC (args.length - 1 - i) Θ) ++
      (ihs ++ liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params))[Θ.length + ihs.length + i +
        1 + (args.length - 1 - i) + nC - 1]'hposC = d.motiveType := by
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp [hΔ]; omega),
      List.getElem_append_right (by simp; omega),
      getElem_congr_idx (show Θ.length + ihs.length + i + 1 + (args.length - 1 - i) + nC - 1 -
        (liftTele (ihs.length + i + 1) 0 (liftTele nC (args.length - 1 - i) Θ)).length -
        (ihs ++ liftTele nC 0 (d.argTypes args)).length = k₀ by simp; omega), hmot]
  have hrec₁ := hrecT.weakenMid hE (Θ₀ := Θ ++ Pre) (Γ := d.params) hΔP
  rw [hΔ, List.length_append, hPreLen, liftTele_liftTele' (Nat.zero_le _) (by omega),
    liftTele_append, Nat.zero_add, hPreLen] at hrec₁
  simp only [List.append_assoc] at hrec₁
  have hrec₂ := hrec₁.weakenMid hE (Θ₀ := liftTele nC (args.length - 1 - i) Θ)
    (Γ := liftTele nC 0 Pre ++ (Δ₁ ++ d.params)) hΓ'
  rw [hlen₂, liftTele_length, liftTele_liftTele' (Nat.zero_le _) (by omega), List.map_map,
    hctx] at hrec₂
  have hmotive := IndDecl.motive_app hE hposC hentC hWf'' (s := idx'') (by simp [hidx'', hidx])
    (by rw [show Θ.length + ihs.length + i + 1 + (args.length - 1 - i) + nC - 1 + 1 =
          Θ.length + (args.length - 1 - i) + nC + (ihs.length + i + 1) by omega]
        exact hrec₂)
  rw [show Θ.length + ihs.length + i + 1 + (args.length - 1 - i) + nC - 1 + 1 =
    Θ.length + (args.length - 1 - i) + nC + (ihs.length + i + 1) by omega] at hmotive
  have hbody := Derivable.piE hmotive hyθ
  have hbody' : HasType E E.rules U (liftTele (ihs.length + i + 1) 0
      (liftTele nC (args.length - 1 - i) Θ) ++
      (ihs ++ liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params))
      (mkApp (bvar (Θ.length + ihs.length + i + 1 + (args.length - 1 - i) + nC - 1))
        (idx'' ++ [mkApp (bvar (Θ.length + ihs.length + i)) (varsFrom 0 Θ.length)]))
      (sort d.elimLevel) := by
    simpa [mkApp_append, mkApp, Term.inst] using hbody
  exact HasType.pis_sort hWf'' hbody'

/-- The typing of the indices of the recursive arguments, in the form the lemmas consume. -/
def IndDecl.RecurTyped (d : IndDecl) (E : Env) (U : Nat) (args : List CtorArg) : Prop :=
  ∀ (i : Nat) (hi : i < args.length) {Θ idx : List Term}, args[i] = .recur Θ idx →
    ArgsTyped E E.rules U (Θ ++ d.argTypes (args.drop (i + 1)) ++ d.params)
      (liftTele (Θ.length + (args.length - 1 - i)) 0 d.indices) idx ∧
      idx.length = d.indices.length

/-- The telescope of induction hypotheses of the arguments `as`, a suffix of the arguments in
application order, is well formed over the hypotheses before them. -/
theorem IndDecl.ihs_wf (hE : E.ClosedTypes) {d : IndDecl} {args : List CtorArg}
    (hargs : WfCtx E E.rules U (d.argTypes args ++ d.params)) (hrec : d.RecurTyped E U args)
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1) (hmot : Δ₁[k₀]'(by omega) = d.motiveType) :
    ∀ (as : List CtorArg) (nearlier : Nat) (ihs : Ctx), as = args.reverse.drop nearlier →
    WfCtx E E.rules U (ihs ++ liftTele (k₀ + 1) 0 (d.argTypes args) ++ Δ₁ ++ d.params) →
    WfCtx E E.rules U (IndDecl.ihTypesFrom (k₀ + 1) as nearlier ihs.length ++ ihs ++
      liftTele (k₀ + 1) 0 (d.argTypes args) ++ Δ₁ ++ d.params)
  | [], _, ihs, _, hΓ => by simpa [IndDecl.ihTypesFrom] using hΓ
  | .plain B :: rest, nearlier, ihs, has, hΓ => by
    have has' : rest = args.reverse.drop (nearlier + 1) := by
      rw [← List.drop_drop, ← has]; rfl
    exact IndDecl.ihs_wf hE hargs hrec hΔ hmot rest (nearlier + 1) ihs has' hΓ
  | .recur Θ idx :: rest, nearlier, ihs, has, hΓ => by
    have has' : rest = args.reverse.drop (nearlier + 1) := by
      rw [← List.drop_drop, ← has]; rfl
    have hlen := congrArg List.length has
    simp only [List.length_cons, List.length_drop, List.length_reverse] at hlen
    have hnear : nearlier < args.length := by omega
    have hai : args[args.length - 1 - nearlier]'(by omega) = .recur Θ idx := by
      have h := List.getElem_drop (xs := args.reverse) (i := nearlier) (j := 0)
        (h := by rw [← has]; simp)
      simp only [← has, List.getElem_cons_zero, Nat.add_zero, List.getElem_reverse] at h
      exact h.symm
    obtain ⟨hrecT, hidxlen⟩ := hrec _ (by omega) hai
    obtain ⟨ℓ, hih⟩ := IndDecl.ih_sort hE hargs (i := args.length - 1 - nearlier) (by omega) hai
      hrecT hidxlen hΔ hmot hΓ
    rw [show args.length - 1 - (args.length - 1 - nearlier) = nearlier by omega,
      show args.length - 1 - nearlier = rest.length by omega] at hih
    have := IndDecl.ihs_wf hE hargs hrec hΔ hmot rest (nearlier + 1) (_ :: ihs) has' (.ext hih)
    simpa [IndDecl.ihTypesFrom, List.append_assoc] using this

/-- A minor premise is a type over the earlier minor premises, the motive, and the
parameters. -/
theorem IndDecl.minorType_sort_of (hE : E.ClosedTypes) {d : IndDecl} {c : Ctor}
    (hcT : HasType E E.rules U [] (const c.name (Level.params d.nlevels))
      (pis (d.argTypes c.args ++ d.params)
        (mkApp d.self (varsFrom c.args.length d.params.length ++ c.indices))))
    (hargs : WfCtx E E.rules U (d.argTypes c.args ++ d.params))
    (hidx : ArgsTyped E E.rules U (d.argTypes c.args ++ d.params)
      (liftTele c.args.length 0 d.indices) c.indices)
    (hidxlen : c.indices.length = d.indices.length) (hrec : d.RecurTyped E U c.args)
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1) (hmot : Δ₁[k₀]'(by omega) = d.motiveType)
    (hΓ : WfCtx E E.rules U (Δ₁ ++ d.params)) :
    ∃ ℓ, HasType E E.rules U (Δ₁ ++ d.params) (d.minorType c k₀) (sort ℓ) := by
  set nC := k₀ + 1 with hnC
  set A := d.argTypes c.args with hA
  set m := c.args.length with hm
  -- the arguments, lifted over the entries below them
  have hA' : WfCtx E E.rules U (liftTele nC 0 A ++ Δ₁ ++ d.params) := by
    have := WfCtx.weakenMid hE hargs hΓ
    rwa [hΔ] at this
  -- the induction hypotheses
  have hihs := IndDecl.ihs_wf hE hargs hrec hΔ hmot c.args.reverse 0 [] (by simp)
    (by simpa using hA')
  simp only [List.length_nil, List.append_nil] at hihs
  set ihs := IndDecl.ihTypesFrom nC c.args.reverse 0 0 with hihs_def
  -- the constructor applied to the parameters and the arguments
  have hctor := HasType.app_vars_mid hE (Θ₂ := A) (Θ₁ := d.params) (Γ := []) (Δ := Δ₁)
    (by simpa using hargs) (by simpa using hΓ) hcT
  simp only [List.append_nil, Term.liftN, hΔ] at hctor
  have hAlen : A.length = m := by simp [hA, hm]
  rw [hAlen] at hctor
  have hctor' := hctor.weakenMany hE ihs (by simpa only [List.append_assoc] using hihs)
  rw [liftN_mkApp, List.map_append, map_liftN_varsFrom_of_le (Nat.zero_le _),
    map_liftN_varsFrom_of_le (Nat.zero_le _), liftN_mkApp, liftN_mkApp, List.map_append,
    List.map_append, map_liftN_varsFrom_of_le (Nat.le_refl _),
    map_liftN_varsFrom_of_le (Nat.zero_le _), List.map_map] at hctor'
  simp only [Term.liftN, IndDecl.self, Nat.zero_add] at hctor'
  -- the motive applied to the lifted result indices
  have hposC : ihs.length + m + k₀ < (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params).length := by
    simp [hΔ, hA]; omega
  have hentC : (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params)[ihs.length + m + k₀]'hposC =
      d.motiveType := by
    rw [List.getElem_append_left (by simp [hΔ, hA]; omega),
      List.getElem_append_right (by simp [hA]; omega),
      getElem_congr_idx (show ihs.length + m + k₀ - (ihs ++ liftTele nC 0 A).length = k₀ by
        simp [hA]; omega), hmot]
  have hidx₁ := hidx.weakenMid hE (Θ₀ := A) (Γ := d.params) hΓ
  rw [hΔ, liftTele_liftTele' (Nat.zero_le _) (by omega), hAlen] at hidx₁
  have hidx₂ := hidx₁.weakenMany hE ihs (by simpa only [List.append_assoc] using hihs)
  rw [liftTele_liftTele' (Nat.zero_le _) (Nat.zero_le _), List.map_map] at hidx₂
  have hmotive := IndDecl.motive_app hE hposC hentC hihs
    (s := c.indices.map (fun t ↦ (t.liftN nC m).liftN ihs.length 0)) (by simp [hidxlen])
    (by rw [show ihs.length + m + k₀ + 1 = m + nC + ihs.length by omega]
        simpa only [List.append_assoc, Function.comp_def] using hidx₂)
  rw [show ihs.length + m + k₀ + 1 = m + nC + ihs.length by omega] at hmotive
  have hctor'' : HasType E E.rules U (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params)
      (mkApp (const c.name (Level.params d.nlevels))
        (varsFrom (m + nC + ihs.length) d.params.length ++ varsFrom ihs.length m))
      (mkApp d.self (varsFrom (m + nC + ihs.length) d.params.length ++
        c.indices.map (fun t ↦ (t.liftN nC m).liftN ihs.length 0))) := by
    simpa only [List.append_assoc, Function.comp_def, IndDecl.self] using hctor'
  have hbody := Derivable.piE hmotive hctor''
  have hbody' : HasType E E.rules U (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params)
      (mkApp (bvar (ihs.length + m + k₀))
        (c.indices.map (fun t ↦ (t.liftN nC m).liftN ihs.length 0) ++
          [mkApp (const c.name (Level.params d.nlevels))
            (varsFrom (ihs.length + m + nC) d.params.length ++ varsFrom ihs.length m)]))
      (sort d.elimLevel) := by
    rw [show ihs.length + m + nC = m + nC + ihs.length by omega]
    simpa [mkApp_append, mkApp, Term.inst] using hbody
  obtain ⟨ℓ₁, h₁⟩ := HasType.pis_sort (Θ := ihs) (by simpa [List.append_assoc] using hihs)
    (by simpa [List.append_assoc] using hbody')
  obtain ⟨ℓ₂, h₂⟩ := HasType.pis_sort (Θ := liftTele nC 0 A)
    (by simpa [List.append_assoc] using hA') (by simpa [List.append_assoc] using h₁)
  exact ⟨ℓ₂, by simpa [IndDecl.minorType] using h₂⟩

/-- A minor premise is a type over the earlier minor premises, the motive, and the
parameters, for a constructor declared with its type. -/
theorem IndDecl.minorType_sort (hE : E.ClosedTypes) {d : IndDecl} {c : Ctor}
    (hc : E.type? c.name = some (d.nlevels, d.ctorType c))
    (hclw : (d.ctorType c).LevelWF d.nlevels)
    (hargs : WfCtx E E.rules U (d.argTypes c.args ++ d.params))
    (hidx : ArgsTyped E E.rules U (d.argTypes c.args ++ d.params)
      (liftTele c.args.length 0 d.indices) c.indices)
    (hidxlen : c.indices.length = d.indices.length) (hrec : d.RecurTyped E U c.args)
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1) (hmot : Δ₁[k₀]'(by omega) = d.motiveType)
    (hΓ : WfCtx E E.rules U (Δ₁ ++ d.params)) (hls : ∀ l ∈ Level.params d.nlevels, l.WF U) :
    ∃ ℓ, HasType E E.rules U (Δ₁ ++ d.params) (d.minorType c k₀) (sort ℓ) := by
  have hcT : HasType E E.rules U [] (const c.name (Level.params d.nlevels))
      (pis (d.argTypes c.args ++ d.params)
        (mkApp d.self (varsFrom c.args.length d.params.length ++ c.indices))) := by
    have := Derivable.const (E := E) (S := E.rules) (U := U) (Γ := []) .empty hc
      (Level.params_length _) hls
    rwa [Term.instL_params hclw, IndDecl.ctorType, ← pis_append] at this
  exact IndDecl.minorType_sort_of hE hcT hargs hidx hidxlen hrec hΔ hmot hΓ

/-! ### The type of the recursor -/

/-- The declared types of an environment extended by a closed declaration are closed. -/
theorem Env.closedTypes_ind {E : Env} {d : IndDecl} (hE : E.ClosedTypes) (hd : d.Closed) :
    (E ++ [Decl.ind d]).ClosedTypes := by
  intro c' n' A' hc
  rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
  · exact hE _ _ _ hc
  · simp only [Decl.typeOf?] at hx
    split_ifs at hx with h₁ h₂
    · cases hx; exact d.familyType_closed hd
    · cases hx; exact d.recType_closed hd
    · obtain ⟨k, hk, hkx⟩ := Option.map_eq_some_iff.mp hx
      cases hkx
      exact d.ctorType_closed hd (List.mem_of_find?_eq_some hk)

/-- The type of the recursor is a type over an environment typing the family and the
constructors at their declared types, from the typing of the constructors
(`def:mltt-admissible`). -/
theorem IndDecl.recType_sort_of {E₁ : Env} {d : IndDecl} (hE₁ : E₁.ClosedTypes)
    (hDty : HasType E₁ E₁.rules d.nlevels [] d.self d.familyType)
    (hcty : ∀ c ∈ d.ctors, HasType E₁ E₁.rules d.nlevels []
      (const c.name (Level.params d.nlevels)) (d.ctorType c))
    (hfam : ∃ ℓ, HasType E₁ E₁.rules d.nlevels [] d.familyType (sort ℓ))
    (hctors : ∀ c ∈ d.ctors, d.CtorTyped E₁ c) :
    ∃ ℓ, HasType E₁ E₁.rules d.recLevels [] d.recType (sort ℓ) := by
  have hU : d.nlevels ≤ d.recLevels := Nat.le_add_right _ _
  have hls : ∀ l ∈ Level.params d.nlevels, l.WF d.recLevels :=
    fun l hl ↦ (Level.params_wf _ l hl).mono hU
  obtain ⟨ℓF, hF⟩ := hfam
  have hFlw : d.familyType.LevelWF d.nlevels := hF.levelWF.1
  have hF₁ : HasType E₁ E₁.rules d.recLevels [] d.familyType (sort ℓF) := hF.monoU hU
  -- the telescopes of the family
  have hFpis : HasType E₁ E₁.rules d.recLevels []
      (pis (d.indices ++ d.params) (sort d.level)) (sort ℓF) := by
    rw [pis_append]; exact hF₁
  obtain ⟨hPI, -, -⟩ := HasType.pis_inv hFpis
  rw [List.append_nil] at hPI
  have hP : WfCtx E₁ E₁.rules d.recLevels d.params := by
    have := hPI.wfCtx_drop d.indices.length
    rwa [Judgment.ctxOf, List.drop_left] at this
  have hv := d.elimLevel_wf
  -- the family at its level parameters
  have hDty : HasType E₁ E₁.rules d.recLevels []
      d.self (pis (d.indices ++ d.params) (sort d.level)) := by
    have := hDty.monoU hU
    rwa [IndDecl.familyType, ← pis_append] at this
  -- the motive type
  have hDpi : HasType E₁ E₁.rules d.recLevels
      (d.indices ++ d.params)
      (mkApp d.self (varsFrom d.indices.length d.params.length ++ varsFrom 0 d.indices.length))
      (sort d.level) := by
    have := HasType.app_vars hE₁ (Θ := d.indices ++ d.params) (Γ := []) (by simpa using hPI) hDty
    rw [List.append_nil, List.length_append, Nat.add_comm, varsFrom_add, Nat.zero_add] at this
    simpa [IndDecl.self, Term.liftN] using this
  obtain ⟨ℓM, hMsort⟩ : ∃ ℓ, HasType E₁ E₁.rules d.recLevels
      d.params d.motiveType (sort ℓ) :=
    HasType.pis_sort hPI (.piF hDpi (.sort (.ext hDpi) hv))
  have hΓ₀ : WfCtx E₁ E₁.rules d.recLevels
      (d.motiveType :: d.params) := .ext hMsort
  -- the constructors at their declared types
  have hC₁ : ∀ c ∈ d.ctors, d.CtorTyped E₁ c := hctors
  have hcT : ∀ c ∈ d.ctors, HasType E₁ E₁.rules d.recLevels []
      (const c.name (Level.params d.nlevels)) (pis (d.argTypes c.args ++ d.params)
        (mkApp d.self (varsFrom c.args.length d.params.length ++ c.indices))) := by
    intro c hc
    have := (hcty c hc).monoU hU
    rwa [IndDecl.ctorType, ← pis_append] at this
  -- the minor premises, by induction over the constructors
  have hminors : ∀ (cs pre : List Ctor), d.ctors = pre ++ cs →
      WfCtx E₁ E₁.rules d.recLevels
        (d.minorsFrom pre 0 ++ d.motiveType :: d.params) →
      WfCtx E₁ E₁.rules d.recLevels
        (d.minorsFrom cs pre.length ++ d.minorsFrom pre 0 ++ d.motiveType :: d.params) := by
    intro cs
    induction cs with
    | nil => intro pre _ h; simpa [IndDecl.minorsFrom] using h
    | cons c cs ih =>
      intro pre hpre h
      have hc : c ∈ d.ctors := by rw [hpre]; simp
      have hC := hC₁ c hc
      have hk : (d.minorsFrom pre 0).length = pre.length := d.minorsFrom_length _ _
      obtain ⟨ℓ, hmin⟩ : ∃ ℓ, HasType E₁ E₁.rules d.recLevels
          (d.minorsFrom pre 0 ++ d.motiveType :: d.params) (d.minorType c pre.length) (sort ℓ) := by
        have := IndDecl.minorType_sort_of hE₁ (hcT c hc)
          (hC.args.monoU hU) (hC.indices.monoU hU) hC.indices_length
          (fun i hi Θ idx hai ↦
            let ⟨h₁, h₂⟩ := IndDecl.ArgsRecurTyped.get d hC.recur i hi hai
            ⟨h₁.monoU hU, h₂⟩)
          (k₀ := pre.length) (Δ₁ := d.minorsFrom pre 0 ++ [d.motiveType]) (by simp [hk])
          (by rw [List.getElem_append_right (by omega)]; simp [hk])
          (by simpa [List.append_assoc] using h)
        simpa [List.append_assoc] using this
      have := ih (pre ++ [c]) (by rw [hpre, List.append_assoc]; rfl)
        (by rw [IndDecl.minorsFrom_append]
            simpa [IndDecl.minorsFrom, List.append_assoc] using Derivable.ext hmin)
      rw [IndDecl.minorsFrom_append] at this
      simpa [IndDecl.minorsFrom, List.append_assoc] using this
  have hΓn : WfCtx E₁ E₁.rules d.recLevels
      (d.minorsFrom d.ctors 0 ++ d.motiveType :: d.params) := by
    have := hminors d.ctors [] rfl (by simpa [IndDecl.minorsFrom] using hΓ₀)
    simpa [IndDecl.minorsFrom] using this
  -- the conclusion: the indices, the major premise, and the motive applied to them
  have hΔlen : (d.minorsFrom d.ctors 0 ++ [d.motiveType]).length = d.ctors.length + 1 := by
    simp [d.minorsFrom_length]
  have hΓn' : WfCtx E₁ E₁.rules d.recLevels
      ((d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params) := by
    simpa [List.append_assoc] using hΓn
  have hind : WfCtx E₁ E₁.rules d.recLevels
      (liftTele (d.ctors.length + 1) 0 d.indices ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++
        d.params) := by
    have := WfCtx.weakenMid hE₁ hPI hΓn'
    rwa [hΔlen] at this
  have hDpi' : HasType E₁ E₁.rules d.recLevels
      (liftTele (d.ctors.length + 1) 0 d.indices ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++
        d.params)
      (mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
        varsFrom 0 d.indices.length)) (sort d.level) := by
    have := HasType.app_vars_mid hE₁ (Θ₂ := d.indices) (Θ₁ := d.params) (Γ := [])
      (Δ := d.minorsFrom d.ctors 0 ++ [d.motiveType]) (by simpa using hPI)
      (by simpa using hΓn') hDty
    rw [hΔlen] at this
    simpa [IndDecl.self, Term.liftN, Nat.add_assoc] using this
  have hΓx := Derivable.ext hDpi'
  have hvars := ArgsTyped.vars_liftTele (E := E₁) (S := E₁.rules)
    (U := d.recLevels)
    (Δ := [mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
      varsFrom 0 d.indices.length)])
    (Θ := d.indices) (Γ' := (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params)
    (a := d.ctors.length + 1) (by simpa [List.append_assoc] using hΓx)
  simp only [List.length_singleton] at hvars
  have hposC : 1 + d.indices.length + d.ctors.length <
      (mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
        varsFrom 0 d.indices.length) :: (liftTele (d.ctors.length + 1) 0 d.indices ++
        (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params)).length := by
    simp [d.minorsFrom_length]; omega
  have hentC : (mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
        varsFrom 0 d.indices.length) :: (liftTele (d.ctors.length + 1) 0 d.indices ++
        (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params))[1 + d.indices.length +
        d.ctors.length]'hposC = d.motiveType := by
    rw [getElem_congr_idx (show 1 + d.indices.length + d.ctors.length =
      d.indices.length + d.ctors.length + 1 by omega), List.getElem_cons_succ,
      List.getElem_append_left (by simp [d.minorsFrom_length]),
      List.getElem_append_right (by simp),
      List.getElem_append_right (by simp [d.minorsFrom_length])]
    simp [d.minorsFrom_length]
  have hmot := IndDecl.motive_app hE₁ hposC hentC hΓx (s := varsFrom 1 d.indices.length) (by simp)
    (by rw [show 1 + d.indices.length + d.ctors.length + 1 =
          1 + d.indices.length + (d.ctors.length + 1) by omega]
        simpa [List.append_assoc] using hvars)
  have hx : HasType E₁ E₁.rules d.recLevels
      (mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
        varsFrom 0 d.indices.length) :: (liftTele (d.ctors.length + 1) 0 d.indices ++
        (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params))
      (bvar 0) (mkApp d.self (varsFrom (1 + d.indices.length + d.ctors.length + 1)
        d.params.length ++ varsFrom 1 d.indices.length)) := by
    have := Derivable.var hΓx .zero
    rw [Term.lift, liftN_mkApp, List.map_append, map_liftN_varsFrom_of_le (Nat.zero_le _),
      map_liftN_varsFrom_of_le (Nat.zero_le _), Nat.zero_add,
      show d.indices.length + d.ctors.length + 1 + 1 =
        1 + d.indices.length + d.ctors.length + 1 by omega] at this
    simpa [IndDecl.self, Term.liftN] using this
  have hCx := Derivable.piE hmot hx
  have hCx' : HasType E₁ E₁.rules d.recLevels
      (mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
        varsFrom 0 d.indices.length) :: (liftTele (d.ctors.length + 1) 0 d.indices ++
        (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params))
      (mkApp (bvar (1 + d.indices.length + d.ctors.length))
        (varsFrom 1 d.indices.length ++ [bvar 0])) (sort d.elimLevel) := by
    simpa [mkApp_append, mkApp, Term.inst] using hCx
  have htail := Derivable.piF hDpi' hCx'
  obtain ⟨ℓ₁, h₁⟩ := HasType.pis_sort (Θ := liftTele (d.ctors.length + 1) 0 d.indices)
    (Γ := (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params)
    (by simpa [List.append_assoc] using hind) (by simpa [List.append_assoc] using htail)
  obtain ⟨ℓ₂, h₂⟩ := HasType.pis_sort (Θ := d.minorsFrom d.ctors 0)
    (Γ := d.motiveType :: d.params) hΓn (by simpa [List.append_assoc] using h₁)
  have h₃ := Derivable.piF hMsort h₂
  obtain ⟨ℓ₄, h₄⟩ := HasType.pis_sort (Θ := d.params) (Γ := []) (by simpa using hP)
    (by simpa using h₃)
  exact ⟨ℓ₄, by simpa [IndDecl.recType] using h₄⟩

/-- The type of the recursor is a type over the declaration (`def:mltt-recursor`), from the
typing of the family and of the constructors (`def:mltt-admissible`), for a declaration whose
names are fresh and distinct. -/
theorem IndDecl.recType_sort {E : Env} {d : IndDecl} (hE : E.ClosedTypes)
    (hfresh : ∀ c ∈ d.names, E.find? c = none) (hdist : d.NamesDistinct)
    (hfam : ∃ ℓ, HasType E E.rules d.nlevels [] d.familyType (sort ℓ))
    (hctors : ∀ c ∈ d.ctors, d.CtorTyped (d.withFamily E) c) :
    ∃ ℓ, HasType (E ++ [Decl.ind d]) (E ++ [Decl.ind d]).rules d.recLevels [] d.recType
      (sort ℓ) := by
  have hdcl : d.Closed := IndDecl.closed_of_typed hE hfam hctors
  have hE₁ : (E ++ [Decl.ind d]).ClosedTypes := Env.closedTypes_ind hE hdcl
  obtain ⟨ℓF, hF⟩ := hfam
  have hFlw : d.familyType.LevelWF d.nlevels := hF.levelWF.1
  have hD₁ := Env.type?_ind_name (E := E) hfresh
  have hD' : (d.withFamily E).type? d.name = some (d.nlevels, d.familyType) := by
    unfold Env.type? IndDecl.withFamily
    rw [Env.find?_append_singleton_new (hfresh _ (by simp [IndDecl.names]))
      (by simp [Decl.names])]
    simp [Decl.typeOf?]
  have hclw : ∀ c ∈ d.ctors, (d.ctorType c).LevelWF d.nlevels := by
    intro c hc
    obtain ⟨ℓ, h⟩ := (hctors c hc).ctorType_sort
      (IndDecl.withFamily_closedTypes hE (hF.closed hE).1) hD' hFlw
    rw [IndDecl.ctorType]
    exact LevelWF.pis.mpr ⟨(LevelWF.pis.mp hFlw).1, h.levelWF.1⟩
  have hcty : ∀ c ∈ d.ctors, HasType (E ++ [Decl.ind d]) (E ++ [Decl.ind d]).rules d.nlevels []
      (const c.name (Level.params d.nlevels)) (d.ctorType c) := by
    intro c hc
    have := Derivable.const (E := E ++ [Decl.ind d]) (S := (E ++ [Decl.ind d]).rules)
      (U := d.nlevels) (Γ := []) .empty (Env.type?_ind_ctor hfresh hdist hc)
      (Level.params_length _) (Level.params_wf d.nlevels)
    rwa [Term.instL_params (hclw c hc)] at this
  exact IndDecl.recType_sort_of hE₁ (IndDecl.self_hasType hD₁ hFlw) hcty
    ⟨ℓF, hF.env_weakening⟩
    (fun c hc ↦ IndDecl.CtorTyped.mono d Env.withFamily_type?_le Env.withFamily_rules_le
      Env.withFamily_kgLe (hctors c hc))

end Eigenius
