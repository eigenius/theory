module

public import EigeniusTheory.TypeTheory.KRecursor

/-!
# The annotation of an inductive declaration

Chapter 2, Section 2.9.3 (`lem:mltt-env-annotation` (1), the case of Rule `E-Ind`).

An admissible inductive declaration over a well-formed environment is annotated over an
annotation of the environment: the telescopes and the index terms are translated by
`prop:mltt-k1-complete`, each in the annotated context built from the translations before
it, and the head of every recursive argument type and of every result is the family itself,
which Rule `Const` infers. The annotated declaration has the same erasures, so it is strictly
positive; the other conditions of `def:mltt-admissible` are typing judgments, which hold for
the annotated terms by soundness of K₁ and conversion, and occurrences in the result indices,
which are read on the erasure. For the universe constraint, the entries of a recursive
argument's telescope are translated at the levels that generation reads off the original
constraint, so that the annotated argument type is formed below the bound. The type of the
recursor is a type of K₁ by `IndDecl.krecType_sort`, and the original declared types are
types over the annotated environment by the typing of the recursor over any environment
typing the family and the constructors (`IndDecl.recType_sort_of`).
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat}

/-! ### Lists -/

/-- A list of witnesses, position by position. -/
theorem exists_list_of_forall {α : Type} {P : Nat → α → Prop} :
    ∀ (n : Nat), (∀ k < n, ∃ y, P k y) →
    ∃ l : List α, l.length = n ∧ ∀ (k : Nat) (hk : k < l.length), P k l[k]
  | 0, _ => ⟨[], rfl, fun k hk ↦ by simp at hk⟩
  | n + 1, h => by
    obtain ⟨l, hl, hP⟩ := exists_list_of_forall n (fun k hk ↦ h k (by omega))
    obtain ⟨y, hy⟩ := h n (by omega)
    refine ⟨l ++ [y], by simp [hl], fun k hk ↦ ?_⟩
    rw [List.length_append, List.length_singleton, hl] at hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
    · rw [List.getElem_append_left (by omega)]
      exact hP k (by omega)
    · rw [List.getElem_append_right (by omega)]
      simpa [hl] using hy

theorem Ctx.Annotates.append {Γ₁' Γ₁ Γ₂' Γ₂ : Ctx} (h₁ : Ctx.Annotates Γ₁' Γ₁)
    (h₂ : Ctx.Annotates Γ₂' Γ₂) : Ctx.Annotates (Γ₁' ++ Γ₂') (Γ₁ ++ Γ₂) := by
  simp only [Ctx.Annotates, List.map_append, h₁, h₂]

theorem Ctx.Annotates.length_eq {Γ' Γ : Ctx} (h : Ctx.Annotates Γ' Γ) : Γ'.length = Γ.length := by
  have := congrArg List.length h
  simpa using this

/-- The erasure of an entry of a lifted telescope instantiated by the earlier arguments depends
on the erasures of the telescope and of the arguments only. -/
theorem erase_instRev_entry {Θ' Θ as' as : List Term} (hΘ : Θ'.map erase = Θ.map erase)
    (has : as'.map erase = as.map erase) (n k j : Nat) (hj : j < Θ'.length)
    (hj' : j < Θ.length) :
    (((liftTele n 0 Θ')[j]'(by simpa using hj)).instRev (as'.take k)).erase =
      (((liftTele n 0 Θ)[j]'(by simpa using hj')).instRev (as.take k)).erase := by
  have hmap : (liftTele n 0 Θ').map erase = (liftTele n 0 Θ).map erase := by
    rw [map_erase_liftTele, map_erase_liftTele, hΘ]
  have e₁ : ((liftTele n 0 Θ').map erase)[j]'(by simpa using hj) =
      erase ((liftTele n 0 Θ')[j]'(by simpa using hj)) := List.getElem_map erase
  have e₂ : ((liftTele n 0 Θ).map erase)[j]'(by simpa using hj') =
      erase ((liftTele n 0 Θ)[j]'(by simpa using hj')) := List.getElem_map erase
  have hent : erase ((liftTele n 0 Θ')[j]'(by simpa using hj)) =
      erase ((liftTele n 0 Θ)[j]'(by simpa using hj')) :=
    e₁.symm.trans ((List.getElem_of_eq hmap (by simpa using hj)).trans e₂)
  rw [erase_instRev, erase_instRev, hent, List.map_take, List.map_take, has]

/-! ### Transport along an annotation of the environment -/

theorem ArgsTyped.transport {E' E : Env} (hW : E.WF) (h : E'.AnnotatedBy E) {Γ : Ctx}
    {Θ as : List Term} (ha : ArgsTyped E E.rules U Γ Θ as) : ArgsTyped E' E'.rules U Γ Θ as :=
  ⟨ha.len, fun i hi ↦ h.transport hW (ha.typed i hi)⟩

theorem IndDecl.ArgsRecurTyped.transport {E' E : Env} (hW : E.WF) (h : E'.AnnotatedBy E)
    {d : IndDecl} : ∀ {as : List CtorArg}, d.ArgsRecurTyped E as → d.ArgsRecurTyped E' as
  | [], _ => trivial
  | .plain _ :: rest, ha => IndDecl.ArgsRecurTyped.transport hW h (as := rest) ha
  | .recur _ _ :: rest, ha =>
    ⟨⟨ha.1.1.transport hW h, ha.1.2⟩, IndDecl.ArgsRecurTyped.transport hW h (as := rest) ha.2⟩

theorem IndDecl.CtorTyped.transport {E' E : Env} (hW : E.WF) (h : E'.AnnotatedBy E)
    {d : IndDecl} {c : Ctor} (hc : d.CtorTyped E c) : d.CtorTyped E' c :=
  ⟨h.transport hW hc.args, hc.indices.transport hW h, hc.indices_length,
    hc.recur.transport hW h⟩

theorem IndDecl.ArgsUniverseOk.transport {E' E : Env} (hW : E.WF) (h : E'.AnnotatedBy E)
    {d : IndDecl} : ∀ {as : List CtorArg}, d.ArgsUniverseOk E as → d.ArgsUniverseOk E' as
  | [], _ => trivial
  | _ :: rest, ha => by
    obtain ⟨⟨ℓ, hℓ, hle⟩, hrest⟩ := ha
    exact ⟨⟨ℓ, h.transport hW hℓ, hle⟩, IndDecl.ArgsUniverseOk.transport hW h (as := rest) hrest⟩

theorem IndDecl.ArgsProofOrIndex.transport {E' E : Env} (hW : E.WF) (h : E'.AnnotatedBy E)
    {d : IndDecl} {idx : List Term} {m : Nat} :
    ∀ {as : List CtorArg}, d.ArgsProofOrIndex E idx m as → d.ArgsProofOrIndex E' idx m as
  | [], _ => trivial
  | _ :: rest, ha => by
    obtain ⟨hp, hrest⟩ := ha
    exact ⟨hp.imp (h.transport hW) id,
      IndDecl.ArgsProofOrIndex.transport hW h (as := rest) hrest⟩

/-- An annotation of an environment extended by an axiom (the case `E-Ax` of
`lem:mltt-env-annotation` (1)), with the annotation of the axiom's type given. -/
theorem Env.AnnotatedBy.snoc_ax {E' E : Env} (hW₀ : E.WF) (h₀ : E'.AnnotatedBy E) {c : Name}
    {n : Nat} {A A' : Term} {ℓ : Level} (hc : E.find? c = none)
    (hA : HasType E E.rules n [] A (Term.sort ℓ)) (hA'e : A'.erase = A.erase)
    (hA'K : KType E' E'.rules n true [] A') :
    (E' ++ [Decl.ax c n A']).AnnotatedBy (E ++ [Decl.ax c n A]) := by
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  obtain ⟨m, hA'typ⟩ := KType.sound_sort h₀.wf.closedTypes hS hL .empty hA'K
  have hwf : (E' ++ [Decl.ax c n A']).WF := .ax h₀.wf (h₀.ann.find?_none hc) hA'typ
  refine ⟨.snoc h₀.ann (.ax hA'e), hwf, ?_, ?_⟩
  · intro c' n' A'' hc'
    rcases Env.type?_append_singleton hc' with hc' | ⟨-, -, hx⟩
    · exact (h₀.ktyped _ _ _ hc').env_weakening
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx
      cases hx
      exact hA'K.env_weakening
  · intro c' n' A'' hc'
    rcases Env.type?_append_singleton hc' with hc' | ⟨-, -, hx⟩
    · obtain ⟨ℓ', h'⟩ := h₀.typed _ _ _ hc'
      exact ⟨ℓ', h'.env_weakening⟩
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx
      cases hx
      exact ⟨ℓ, (h₀.transport hW₀ hA).env_weakening⟩

/-- An annotation extends by a class system, which annotates itself. -/
theorem Env.AnnotatedBy.snoc_kg {E' E : Env} (h₀ : E'.AnnotatedBy E) {k : KGDecl}
    (hfresh : ∀ c ∈ k.names, E.find? c = none) (hk : k.WF) :
    (E' ++ [Decl.kg k]).AnnotatedBy (E ++ [Decl.kg k]) := by
  have hfresh' : ∀ c ∈ k.names, E'.find? c = none := fun c hc ↦ h₀.ann.find?_none (hfresh c hc)
  refine ⟨.snoc h₀.ann .kg, .kg h₀.wf hfresh' hk, ?_, ?_⟩
  · intro c' n' A'' hc'
    rcases Env.type?_append_singleton hc' with hc' | ⟨-, -, hx⟩
    · exact (h₀.ktyped _ _ _ hc').env_weakening
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx with h₁ h₂ h₃
      · cases hx
        exact KType.sort trivial
      · cases hx
        exact KType.sort trivial
      · cases hx
        exact KType.const_set (Env.type?_kg_class hfresh' (hk.resType c' h₃))
      · cases hx
        exact KGDecl.joinType_ktype
      · cases hx
        exact KGDecl.singType_ktype
      · cases hx
        exact KGDecl.refType_ktype
      · cases hx
        exact KGDecl.jcaseType_ktype rfl (Env.kgJoin_append hfresh' hk)
      · cases hx
        exact KGDecl.singEType_ktype (Env.rules_stable _) (Env.rules_levelCompat _) rfl
          (Env.kgSing_append hfresh' hk)
  · intro c' n' A'' hc'
    rcases Env.type?_append_singleton hc' with hc' | ⟨-, -, hx⟩
    · obtain ⟨ℓ', h'⟩ := h₀.typed _ _ _ hc'
      exact ⟨ℓ', h'.env_weakening⟩
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx with h₁ h₂ h₃
      · cases hx
        exact ⟨_, .sort .empty trivial⟩
      · cases hx
        exact ⟨_, .sort .empty trivial⟩
      · cases hx
        exact ⟨_, HasType.const_set .empty (Env.type?_kg_class hfresh' (hk.resType c' h₃))⟩
      · cases hx
        exact KGDecl.joinType_typed
      · cases hx
        exact KGDecl.singType_typed
      · cases hx
        exact KGDecl.refType_typed
      · cases hx
        exact KGDecl.jcaseType_typed (Env.kgJoin_append hfresh' hk)
      · cases hx
        exact KGDecl.singEType_typed (Env.kgSing_append hfresh' hk)

/-! ### Telescopes of K₁ with their levels -/

/-- A telescope whose entries are types of K₁ at the levels `ns`, each under the entries
before it. -/
def KTeleLevels (E : Env) (S : RuleSet) (U : Nat) (Γ : Ctx) (Θ : List Term)
    (ns : Nat → Level) : Prop :=
  ∀ (i : Nat) (hi : i < Θ.length), ∃ D, Inf E S U true (Θ.drop (i + 1) ++ Γ) Θ[i] D ∧
    S.DefEq D (Term.sort (ns i)) ∧ (ns i).WF U

theorem KTeleLevels.kwfCtx {Γ : Ctx} (hΓ : KWfCtx E S U true Γ) :
    ∀ {Θ : List Term} {ns : Nat → Level}, KTeleLevels E S U Γ Θ ns →
    KWfCtx E S U true (Θ ++ Γ)
  | [], _, _ => hΓ
  | A :: Θ, ns, h => by
    have ih := KTeleLevels.kwfCtx hΓ (Θ := Θ) (ns := fun i ↦ ns (i + 1))
      (fun i hi ↦ h (i + 1) (by simpa using hi))
    obtain ⟨D, hD, hDℓ, hℓ⟩ := h 0 (by simp)
    exact .cons ih ⟨D, _, hD, hDℓ, hℓ⟩

/-- The entries of a telescope of K₁ are declarative types at their levels. -/
theorem KTeleLevels.sound (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    (hΓ : KWfCtx E S U true Γ) {Θ : List Term} {ns : Nat → Level}
    (h : KTeleLevels E S U Γ Θ ns) :
    ∀ (i : Nat) (hi : i < Θ.length),
      HasType E S U (Θ.drop (i + 1) ++ Γ) Θ[i] (Term.sort (ns i)) := by
  intro i hi
  obtain ⟨D, hD, hDℓ, hℓ⟩ := h i hi
  have hctx : KWfCtx E S U true (Θ.drop (i + 1) ++ Γ) := by
    have := (h.kwfCtx hΓ).drop (i + 1)
    rwa [List.drop_append_of_le_length (by omega)] at this
  have hW := hctx.sound hE hS hL
  exact (Inf.sound hE hS hL hW hD).conv hDℓ (.sort hW hℓ)

/-- A telescope typed at the levels `ns` translates, over an annotated context, into a
telescope of K₁ at levels below `ns`. -/
theorem translate_tele (hE : E.ClosedTypes) (hT : E.TypedDecls S) (hK : E.KTyped S true)
    (hS : S.Stable) (hL : S.LevelCompat) :
    ∀ (Θ : List Term) {Γ Γ' : Ctx} {ns : Nat → Level},
    (∀ (i : Nat) (hi : i < Θ.length),
      HasType E S U (Θ.drop (i + 1) ++ Γ) Θ[i] (Term.sort (ns i))) →
    Ctx.Annotates Γ' Γ → KWfCtx E S U true Γ' →
    ∃ (Θ' : List Term) (ms : Nat → Level), Ctx.Annotates Θ' Θ ∧ KTeleLevels E S U Γ' Θ' ms ∧
      ∀ i < Θ.length, ms i ≤ ns i := by
  intro Θ
  induction Θ using List.reverseRecOn with
  | nil =>
    intro Γ Γ' ns _ _ _
    exact ⟨[], fun _ ↦ .zero, rfl, fun i hi ↦ by simp at hi, fun i hi ↦ by simp at hi⟩
  | append_singleton Θ A ih =>
    intro Γ Γ' ns hent hΓ' hK'
    have hA : HasType E S U Γ A (Term.sort (ns Θ.length)) := by
      have := hent Θ.length (by simp)
      simpa using this
    have hwf : (ns Θ.length).WF U := hA.sort_wf hE hT
    obtain ⟨A', T', hAe, hTe, hChk⟩ := hA.translate_at hE hT hK hS hL hΓ' hK'
    obtain ⟨D, m, hD, hDm, hmℓ, hm⟩ :=
      hChk.inf_sort_le hS hL (RuleSet.DefEq.of_erase_eq hTe) hwf
    have hA'K : KType E S U true Γ' A' := ⟨D, m, hD, hDm, hm⟩
    have hent' : ∀ (i : Nat) (hi : i < Θ.length),
        HasType E S U (Θ.drop (i + 1) ++ (A :: Γ)) Θ[i] (Term.sort (ns i)) := by
      intro i hi
      have := hent i (by simp; omega)
      rwa [List.drop_append_of_le_length (by omega), List.getElem_append_left hi,
        List.append_assoc, List.singleton_append] at this
    obtain ⟨Θ', ms₀, hΘ'Θ, hTL, hms⟩ := ih hent' (hΓ'.cons hAe) (.cons hK' hA'K)
    have hlenΘ : Θ'.length = Θ.length := hΘ'Θ.length_eq
    refine ⟨Θ' ++ [A'], fun i ↦ if i < Θ.length then ms₀ i else m, ?_, ?_, ?_⟩
    · simp only [Ctx.Annotates, List.map_append, List.map_cons, List.map_nil, hΘ'Θ, hAe]
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < Θ.length
      · obtain ⟨D₀, hD₀, hD₀m, hm₀⟩ := hTL i (by omega)
        refine ⟨D₀, ?_, ?_, ?_⟩
        · rw [List.drop_append_of_le_length (by omega), List.getElem_append_left (by omega),
            List.append_assoc, List.singleton_append]
          exact hD₀
        · simp only [ite_eq_left hlt]; exact hD₀m
        · simp only [ite_eq_left hlt]; exact hm₀
      · have hi' : i = Θ.length := by omega
        subst hi'
        have hctx : (Θ' ++ [A']).drop (Θ.length + 1) = [] :=
          List.drop_eq_nil_of_le (by simp [hlenΘ])
        have hget : (Θ' ++ [A'])[Θ.length]'(by simp [hlenΘ]) = A' := by
          rw [List.getElem_append_right (by omega)]
          simp [hlenΘ]
        refine ⟨D, ?_, ?_, ?_⟩
        · rw [hctx, List.nil_append, hget]; exact hD
        · simp only [ite_eq_right (Nat.lt_irrefl _)]; exact hDm
        · simp only [ite_eq_right (Nat.lt_irrefl _)]; exact hm
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < Θ.length
      · simp only [ite_eq_left hlt]; exact hms i hlt
      · have hi' : i = Θ.length := by omega
        subst hi'
        simp only [ite_eq_right (Nat.lt_irrefl _)]; exact hmℓ.le

/-! ### Index terms and the family application -/

/-- Index terms typed against the index telescope translate, over an annotated context, into
terms checked against the annotated index telescope up to erasure. -/
theorem translate_index_args (hE : E.ClosedTypes) (hT : E.TypedDecls S) (hK : E.KTyped S true)
    (hS : S.Stable) (hL : S.LevelCompat) {d d' : IndDecl}
    (hi : d'.indices.map erase = d.indices.map erase) {Δ Δ' : Ctx}
    (hΔ : Ctx.Annotates (Δ' ++ d'.params) (Δ ++ d.params)) (hlen : Δ'.length = Δ.length)
    (hK' : KWfCtx E S U true (Δ' ++ d'.params)) {s : List Term}
    (hs : ArgsTyped E S U (Δ ++ d.params) (liftTele Δ.length 0 d.indices) s) :
    ∃ s' : List Term, s'.map erase = s.map erase ∧
      KArgsTyped E S U true (Δ' ++ d'.params) (liftTele Δ'.length 0 d'.indices) s' := by
  have hidx : d'.indices.length = d.indices.length := by
    have := congrArg List.length hi; simpa using this
  have hslen : s.length ≤ d.indices.length := by
    have := hs.len; rwa [liftTele_length] at this
  obtain ⟨s', hs'len, hs'⟩ := exists_list_of_forall (P := fun k t' ↦ ∀ (hk : k < s.length),
      ∃ A, t'.erase = s[k].erase ∧
        A.erase = (((liftTele Δ.length 0 d.indices)[(liftTele Δ.length 0 d.indices).length -
          1 - k]'(by have := hs.len; omega)).instRev (s.take k)).erase ∧
        Chk E S U true (Δ' ++ d'.params) t' A) s.length (fun k hk ↦ by
    obtain ⟨t', A, hte, hAe, hChk⟩ := (hs.typed k hk).translate_at hE hT hK hS hL hΔ hK'
    exact ⟨t', fun _ ↦ ⟨A, hte, hAe, hChk⟩⟩)
  have hse : s'.map erase = s.map erase := by
    apply List.ext_getElem (by simp [hs'len])
    intro k hk hk'
    simp only [List.getElem_map]
    obtain ⟨A, hte, -, -⟩ := hs' k (by simpa using hk) (by simpa using hk')
    exact hte
  refine ⟨s', hse, ⟨by rw [hs'len, liftTele_length, hidx]; exact hslen, fun k hk ↦ ?_⟩⟩
  obtain ⟨A, -, hAe, hChk⟩ := hs' k hk (by omega)
  refine ⟨A, ?_, hChk⟩
  rw [hAe, getElem_congr_idx (show (liftTele Δ'.length 0 d'.indices).length - 1 - k =
    d'.indices.length - 1 - k by rw [liftTele_length]),
    erase_instRev_entry hi hse Δ'.length k (d'.indices.length - 1 - k) (by omega) (by omega),
    hlen, getElem_congr_idx (show d'.indices.length - 1 - k = d.indices.length - 1 - k by
      rw [hidx]),
    getElem_congr_idx (show (liftTele Δ.length 0 d.indices).length - 1 - k =
      d.indices.length - 1 - k by rw [liftTele_length])]

/-- The family applied to the parameters seen from under `Δ` and to index terms checked
against the index telescope is a type of K₁. -/
theorem IndDecl.kfamily_app {d : IndDecl} {E : Env} (hE : E.ClosedTypes)
    (hself : Inf E E.rules d.nlevels true [] d.self d.familyType)
    (hfamK : KType E E.rules d.nlevels true [] d.familyType) (hlv : d.level.WF d.nlevels)
    {Δ : Ctx} {s : List Term} (hlen : s.length = d.indices.length)
    (hs : KArgsTyped E E.rules d.nlevels true (Δ ++ d.params) (liftTele Δ.length 0 d.indices) s) :
    KType E E.rules d.nlevels true (Δ ++ d.params)
      (mkApp d.self (varsFrom Δ.length d.params.length ++ s)) := by
  obtain ⟨T₁, h₁, h₁K, h₁e⟩ := Inf.app_vars hE (Θ := d.params) (Γ := []) (f := d.self)
    (T := pis d.indices (sort d.level)) hself hfamK rfl
  rw [List.append_nil] at h₁ h₁K
  have h₂ := Inf.weakenMany hE Δ h₁
  have h₂K := KType.weakenMany hE Δ h₁K
  rw [liftN_mkApp, map_liftN_varsFrom_of_le (Nat.zero_le _), Nat.zero_add] at h₂
  simp only [IndDecl.self, Term.liftN] at h₂
  obtain ⟨T₂, h₃, -, h₃e⟩ := Inf.mkApp_of_kargsTyped hE (Env.rules_stable _)
    (Env.rules_levelCompat _) s (R := sort d.level) (by rw [liftTele_length, hlen]) h₂ h₂K
    (by rw [erase_liftN, h₁e, ← erase_liftN, liftN_pis]; simp [Term.liftN]) hs
  rw [← mkApp_append] at h₃
  exact ⟨T₂, d.level, h₃, RuleSet.DefEq.of_erase_eq (by rw [h₃e, instRev_sort]), hlv⟩

/-- Index terms checked against the index telescope are typed against it, when the family is
typed at its declared type. -/
theorem IndDecl.kargs_sound_family {d : IndDecl} {E : Env} (hE : E.ClosedTypes)
    (hT : E.TypedDecls E.rules) (hDty : HasType E E.rules d.nlevels [] d.self d.familyType)
    {Δ : Ctx} (hΔ : WfCtx E E.rules d.nlevels (Δ ++ d.params)) {s : List Term}
    (hlen : s.length = d.indices.length)
    (hs : KArgsTyped E E.rules d.nlevels true (Δ ++ d.params) (liftTele Δ.length 0 d.indices) s) :
    ArgsTyped E E.rules d.nlevels (Δ ++ d.params) (liftTele Δ.length 0 d.indices) s := by
  have hS : E.rules.Stable := Env.rules_stable _
  have hL : E.rules.LevelCompat := Env.rules_levelCompat _
  refine ArgsTyped.of_defEq hE hT (IndDecl.family_app_params_of hE hDty hΔ)
    (Nat.le_of_eq (by rw [liftTele_length, hlen])) fun i hi ↦ ?_
  obtain ⟨A, hAe, hA⟩ := hs.typed i hi
  exact ⟨A, RuleSet.DefEq.of_erase_eq hAe, hA.sound hE hS hL hΔ⟩

/-! ### The arguments of a constructor -/

/-- The declaration with its telescopes replaced. -/
def IndDecl.withTeles (d : IndDecl) (params' indices' : List Term) : IndDecl :=
  { d with params := params', indices := indices' }

namespace IndDecl

variable (d : IndDecl) (params' indices' : List Term)

@[simp] theorem withTeles_name : (d.withTeles params' indices').name = d.name := rfl
@[simp] theorem withTeles_recName : (d.withTeles params' indices').recName = d.recName := rfl
@[simp] theorem withTeles_nlevels : (d.withTeles params' indices').nlevels = d.nlevels := rfl
@[simp] theorem withTeles_params : (d.withTeles params' indices').params = params' := rfl
@[simp] theorem withTeles_indices : (d.withTeles params' indices').indices = indices' := rfl
@[simp] theorem withTeles_level : (d.withTeles params' indices').level = d.level := rfl
@[simp] theorem withTeles_largeElim :
    (d.withTeles params' indices').largeElim = d.largeElim := rfl
@[simp] theorem withTeles_ctors : (d.withTeles params' indices').ctors = d.ctors := rfl
@[simp] theorem withTeles_self : (d.withTeles params' indices').self = d.self := rfl

end IndDecl

/-- Being one of the result indices at the type of that index transfers along annotations of the
declaration, of the argument, and of the indices: the condition reads erasures. -/
theorem IndDecl.Annotates.indexAtType {d' d : IndDecl} (hd : d'.Annotates d)
    {idx idx' : List Term} (hidx : idx'.map erase = idx.map erase) {a' a : CtorArg}
    (ha : a'.Annotates a) {m n : Nat} (h : d.IndexAtType idx m n a) :
    d'.IndexAtType idx' m n a' := by
  obtain ⟨i, hi, hvar, htype⟩ := h
  have hlen : idx'.length = idx.length := by
    have := congrArg List.length hidx; simpa using this
  have hget : ∀ j, (idx'.getD j (sort .zero)).erase = (idx.getD j (sort .zero)).erase :=
    fun j ↦ by
      rw [← List.getD_map idx' (sort .zero) erase, ← List.getD_map idx (sort .zero) erase]
      exact congrArg (fun L ↦ L.getD j (erase (sort .zero))) hidx
  have hI : ∀ j, (d'.indices.getD j (sort .zero)).erase =
      (d.indices.getD j (sort .zero)).erase := fun j ↦ by
    rw [← List.getD_map d'.indices (sort .zero) erase,
      ← List.getD_map d.indices (sort .zero) erase]
    exact congrArg (fun L ↦ L.getD j (erase (sort .zero))) hd.indices
  have htake : (idx'.take i).map erase = (idx.take i).map erase := by
    rw [List.map_take, List.map_take, hidx]
  refine ⟨i, hlen ▸ hi, by rw [hget, hvar], ?_⟩
  simp only [erase_liftN, erase_instRev] at htype ⊢
  rw [hd.argType_erase ha, hd.indices_length, hI, htake]
  exact htype

/-- The annotation of the arguments `as` of a constructor: arguments `as'` annotating them,
with the kernel's conditions in K₁ over the annotated family, the universe constraint, and
the transfer of the subsingleton test. -/
structure IndDecl.AnnArgs (d d' : IndDecl) (E' : Env) (as' as : List CtorArg) : Prop where
  ann : Pointwise CtorArg.Annotates as' as
  args : KWfCtx E' E'.rules d.nlevels true (d'.argTypes as' ++ d'.params)
  recur : d'.KArgsRecurTyped E' as'
  universes : d'.ArgsUniverseOk E' as'
  proofOrIndex : ∀ (idx idx' : List Term) (m : Nat), idx'.map erase = idx.map erase →
    d.ArgsProofOrIndex E' idx m as → d'.ArgsProofOrIndex E' idx' m as'

/-- The arguments of a constructor, typed and under the universe constraint over an annotated
environment, are annotated over the annotated family: a non-recursive argument by the
translation of its universe judgment, or of its typing as a proposition when it is one; a
recursive argument by the translation of its telescope at the levels read off its universe
judgment and of its index terms. -/
theorem IndDecl.translate_args {E₁ E₁' : Env} (h₁ : E₁'.AnnotatedBy E₁)
    {d : IndDecl} {params' indices' : List Term}
    (hAnn : (d.withTeles params' indices').Annotates d)
    (hP' : KWfCtx E₁' E₁'.rules d.nlevels true params')
    (hD' : E₁'.type? d.name = some (d.nlevels, (d.withTeles params' indices').familyType))
    (hfamK' : KType E₁' E₁'.rules d.nlevels true [] (d.withTeles params' indices').familyType)
    (hFlw' : (d.withTeles params' indices').familyType.LevelWF d.nlevels)
    (hDty' : HasType E₁' E₁'.rules d.nlevels [] d.self (d.withTeles params' indices').familyType)
    (hlv : d.level.WF d.nlevels) :
    ∀ (as : List CtorArg), d.ArgsUniverseOk E₁' as → d.ArgsRecurTyped E₁' as →
    ∃ as', d.AnnArgs (d.withTeles params' indices') E₁' as' as := by
  have hE : E₁'.ClosedTypes := h₁.wf.closedTypes
  have hT : E₁'.TypedDecls E₁'.rules := h₁.wf.typedDecls
  have hK : E₁'.KTyped E₁'.rules true := h₁.ktyped
  have hS : E₁'.rules.Stable := Env.rules_stable _
  have hL : E₁'.rules.LevelCompat := Env.rules_levelCompat _
  have hself : Inf E₁' E₁'.rules d.nlevels true [] d.self
      (d.withTeles params' indices').familyType := by
    have := Bidir.const (E := E₁') (S := E₁'.rules) (U := d.nlevels) (k1 := true) (Γ := [])
      hD' (Level.params_length _) (Level.params_wf _)
    rwa [Term.instL_params hFlw'] at this
  have hcod : ((d.withTeles params' indices').familyType.instL
      (Level.params d.nlevels)).codomainSort = some d.level := by
    rw [Term.instL_params hFlw', IndDecl.familyType, Term.codomainSort_pis, Term.codomainSort_pis]
    rfl
  intro as
  induction as with
  | nil =>
    intro _ _
    exact ⟨[], ⟨Pointwise.nil, hP', trivial, trivial, fun _ _ _ _ _ ↦ trivial⟩⟩
  | cons a rest ih =>
    intro hU hRec
    obtain ⟨⟨ℓj, hUa, hle⟩, hUrest⟩ := hU
    cases a with
    | plain B =>
      obtain ⟨rest', hR⟩ := ih hUrest hRec
      have hΓ'Γ : Ctx.Annotates ((d.withTeles params' indices').argTypes rest' ++ params')
          (d.argTypes rest ++ d.params) :=
        Ctx.Annotates.append (hAnn.argTypes_erase hR.ann) hAnn.params
      have hK' := hR.args
      have hW' := hK'.sound hE hS hL
      have hlenR : rest'.length = rest.length := hR.ann.length_eq
      simp only [IndDecl.argType] at hUa
      by_cases hP : HasType E₁' E₁'.rules d.nlevels (d.argTypes rest ++ d.params) B
          (Term.sort .zero)
      · obtain ⟨B', T', hBe, hTe, hChk⟩ := hP.translate_at hE hT hK hS hL hΓ'Γ hK'
        obtain ⟨D, m, hD, hDm, hm0, hm⟩ :=
          hChk.inf_sort_le hS hL (RuleSet.DefEq.of_erase_eq hTe) trivial
        have hB'K : KType E₁' E₁'.rules d.nlevels true
            ((d.withTeles params' indices').argTypes rest' ++ params') B' := ⟨D, m, hD, hDm, hm⟩
        have hB'0 : HasType E₁' E₁'.rules d.nlevels
            ((d.withTeles params' indices').argTypes rest' ++ params') B' (Term.sort .zero) :=
          ((Inf.sound hE hS hL hW' hD).conv hDm (.sort hW' hm)).conv
            (RuleSet.DefEq.sort (Level.equiv_zero_of_le_zero hm0.le)) (.sort hW' trivial)
        refine ⟨.plain B' :: rest', ⟨Pointwise.cons (.plain hBe) hR.ann, .cons hR.args hB'K,
          hR.recur, ⟨⟨.zero, hB'0, Or.inl (Level.zero_le _)⟩, hR.universes⟩, ?_⟩⟩
        intro idx idx' m hidx hPI
        obtain ⟨-, hPIrest⟩ := hPI
        exact ⟨Or.inl hB'0, hR.proofOrIndex idx idx' m hidx hPIrest⟩
      · obtain ⟨B', T', hBe, hTe, hChk⟩ := hUa.translate_at hE hT hK hS hL hΓ'Γ hK'
        obtain ⟨D, m, hD, hDm, hmℓ, hm⟩ :=
          hChk.inf_sort_le hS hL (RuleSet.DefEq.of_erase_eq hTe) (hUa.sort_wf hE hT)
        have hB'K : KType E₁' E₁'.rules d.nlevels true
            ((d.withTeles params' indices').argTypes rest' ++ params') B' := ⟨D, m, hD, hDm, hm⟩
        have hB'm : HasType E₁' E₁'.rules d.nlevels
            ((d.withTeles params' indices').argTypes rest' ++ params') B' (Term.sort m) :=
          (Inf.sound hE hS hL hW' hD).conv hDm (.sort hW' hm)
        refine ⟨.plain B' :: rest', ⟨Pointwise.cons (.plain hBe) hR.ann, .cons hR.args hB'K,
          hR.recur, ⟨⟨m, hB'm, hle.imp (le_trans hmℓ.le) id⟩, hR.universes⟩, ?_⟩⟩
        intro idx idx' m' hidx hPI
        obtain ⟨hPa, hPIrest⟩ := hPI
        refine ⟨Or.inr ?_, hR.proofOrIndex idx idx' m' hidx hPIrest⟩
        rcases hPa with hPa | hocc
        · exact absurd hPa hP
        · rw [hlenR]
          exact hAnn.indexAtType hidx (.plain hBe) hocc
    | recur Θ idx =>
      obtain ⟨⟨hidxT, hidxlen⟩, hRecRest⟩ := hRec
      obtain ⟨rest', hR⟩ := ih hUrest hRecRest
      have hΓ'Γ : Ctx.Annotates ((d.withTeles params' indices').argTypes rest' ++ params')
          (d.argTypes rest ++ d.params) :=
        Ctx.Annotates.append (hAnn.argTypes_erase hR.ann) hAnn.params
      have hK' := hR.args
      have hW' := hK'.sound hE hS hL
      have hlenR : rest'.length = rest.length := hR.ann.length_eq
      simp only [IndDecl.argType] at hUa
      -- generation on the universe judgment
      obtain ⟨ns, ℓX, hent, hX, hfold⟩ := HasType.pis_inv_levels hS hL hUa
      simp only [IndDecl.self] at hX
      have hw : d.level ≤ ℓX := HasType.const_spine_sort_le hS hL hD' hcod hX
      -- the telescope
      obtain ⟨Θ', ms, hΘ'Θ, hTL, hms⟩ := translate_tele hE hT hK hS hL Θ hent hΓ'Γ hK'
      have hlenΘ : Θ'.length = Θ.length := hΘ'Θ.length_eq
      have hΘ'K : KWfCtx E₁' E₁'.rules d.nlevels true
          (Θ' ++ ((d.withTeles params' indices').argTypes rest' ++ params')) := hTL.kwfCtx hK'
      have hΘ'W := hΘ'K.sound hE hS hL
      -- the indices
      have hidxT' : ArgsTyped E₁' E₁'.rules d.nlevels ((Θ ++ d.argTypes rest) ++ d.params)
          (liftTele (Θ ++ d.argTypes rest).length 0 d.indices) idx := by
        rw [List.length_append, IndDecl.argTypes_length]; exact hidxT
      obtain ⟨idx', hidx'e, hidx'K⟩ := translate_index_args hE hT hK hS hL hAnn.indices
        (Δ := Θ ++ d.argTypes rest) (Δ' := Θ' ++ (d.withTeles params' indices').argTypes rest')
        (by simpa [List.append_assoc] using Ctx.Annotates.append hΘ'Θ hΓ'Γ)
        (by simp [hlenΘ, hlenR]) (by simpa [List.append_assoc] using hΘ'K) hidxT'
      have hidx'len : idx'.length = (d.withTeles params' indices').indices.length := by
        have := congrArg List.length hidx'e
        simp only [List.length_map] at this
        rw [this, hidxlen]
        exact hAnn.indices_length.symm
      have hidx'K' := hidx'K
      rw [List.length_append, IndDecl.argTypes_length] at hidx'K'
      -- the family application and the recursive argument type in K₁
      have hX'K := IndDecl.kfamily_app (d := d.withTeles params' indices') hE hself hfamK' hlv
        (Δ := Θ' ++ (d.withTeles params' indices').argTypes rest') hidx'len hidx'K
      rw [List.length_append, IndDecl.argTypes_length] at hX'K
      have hX'K' : KType E₁' E₁'.rules d.nlevels true
          (Θ' ++ ((d.withTeles params' indices').argTypes rest' ++ params'))
          (mkApp d.self (varsFrom (Θ'.length + rest'.length) params'.length ++ idx')) := by
        simpa [List.append_assoc] using hX'K
      have hpisK := KType.pis_sort hΘ'K hX'K'
      -- the universe judgment of the recursive argument type
      have hidx'T := IndDecl.kargs_sound_family hE hT hDty'
        (Δ := Θ' ++ (d.withTeles params' indices').argTypes rest')
        (by simpa [List.append_assoc] using hΘ'W) hidx'len hidx'K
      have hX'T : HasType E₁' E₁'.rules d.nlevels
          (Θ' ++ ((d.withTeles params' indices').argTypes rest' ++ params'))
          (mkApp d.self (varsFrom (Θ'.length + rest'.length) params'.length ++ idx'))
          (Term.sort d.level) := by
        have := HasType.mkApp_of_argsTyped hE idx' (by rw [liftTele_length, hidx'len])
          (IndDecl.family_app_params_of hE hDty'
            (Δ := Θ' ++ (d.withTeles params' indices').argTypes rest')
            (by simpa [List.append_assoc] using hΘ'W)) hidx'T
        rw [instRev_sort, ← mkApp_append, List.length_append, IndDecl.argTypes_length] at this
        simpa [List.append_assoc] using this
      have hpisT := HasType.pis_sort_at (ns := ms) (hTL.sound hE hS hL hK') hX'T
      have hbound : Level.imaxFold ms Θ'.length d.level ≤ d.level ∨ d.level ≈ Level.zero := by
        rcases hle with hle | h0
        · exact Or.inl (by rw [hlenΘ]; exact Level.imaxFold_le_of_le hms hfold hle hw)
        · exact Or.inr h0
      refine ⟨.recur Θ' idx' :: rest', ⟨Pointwise.cons (.recur hΘ'Θ hidx'e) hR.ann,
        .cons hR.args hpisK, ⟨⟨hidx'K', hidx'len⟩, hR.recur⟩, ⟨⟨_, hpisT, hbound⟩, hR.universes⟩,
        ?_⟩⟩
      intro idx₀ idx₀' m hidx₀ hPI
      obtain ⟨hPa, hPIrest⟩ := hPI
      refine ⟨?_, hR.proofOrIndex idx₀ idx₀' m hidx₀ hPIrest⟩
      rcases hPa with hPa | hocc
      · left
        simp only [IndDecl.argType] at hPa
        obtain ⟨ns₀, ℓX₀, -, hX₀, hfold₀⟩ := HasType.pis_inv_levels hS hL hPa
        simp only [IndDecl.self] at hX₀
        have hw₀ : d.level ≤ ℓX₀ := HasType.const_spine_sort_le hS hL hD' hcod hX₀
        have h0 : d.level ≈ Level.zero := Level.equiv_def.mpr fun ρ ↦ by
          have h1 : (Level.imaxFold ns₀ Θ.length ℓX₀).eval ρ = 0 := Nat.le_zero.mp (hfold₀ ρ)
          have h2 : ℓX₀.eval ρ = 0 := (Level.eval_imaxFold_eq_zero ρ _ _ _).mp h1
          have h3 := hw₀ ρ
          rw [h2] at h3
          exact Nat.le_zero.mp h3
        exact hpisT.conv (RuleSet.DefEq.sort (Level.imaxFold_equiv_zero h0)) (.sort hW' trivial)
      · right
        rw [hlenR]
        exact hAnn.indexAtType hidx₀ (.recur hΘ'Θ hidx'e) hocc

/-! ### The constructor list is irrelevant to the conditions on arguments -/

/-- The declaration with its constructors replaced. -/
def IndDecl.withCtors (d : IndDecl) (cs : List Ctor) : IndDecl :=
  { d with ctors := cs }

namespace IndDecl

variable (d : IndDecl) (cs : List Ctor)

@[simp] theorem withCtors_name : (d.withCtors cs).name = d.name := rfl
@[simp] theorem withCtors_recName : (d.withCtors cs).recName = d.recName := rfl
@[simp] theorem withCtors_nlevels : (d.withCtors cs).nlevels = d.nlevels := rfl
@[simp] theorem withCtors_params : (d.withCtors cs).params = d.params := rfl
@[simp] theorem withCtors_indices : (d.withCtors cs).indices = d.indices := rfl
@[simp] theorem withCtors_level : (d.withCtors cs).level = d.level := rfl
@[simp] theorem withCtors_largeElim : (d.withCtors cs).largeElim = d.largeElim := rfl
@[simp] theorem withCtors_ctors : (d.withCtors cs).ctors = cs := rfl
@[simp] theorem withCtors_self : (d.withCtors cs).self = d.self := rfl
theorem withCtors_familyType : (d.withCtors cs).familyType = d.familyType := rfl
theorem withCtors_withFamily (E : Env) : (d.withCtors cs).withFamily E = d.withFamily E := rfl

@[simp] theorem withCtors_argType (n : Nat) (a : CtorArg) :
    (d.withCtors cs).argType n a = d.argType n a := by
  cases a <;> rfl

@[simp] theorem withCtors_argTypes : ∀ as : List CtorArg,
    (d.withCtors cs).argTypes as = d.argTypes as
  | [] => rfl
  | _ :: rest => by simp only [IndDecl.argTypes, withCtors_argTypes rest, withCtors_argType]

theorem withCtors_kargsRecurTyped (E : Env) : ∀ as : List CtorArg,
    (d.withCtors cs).KArgsRecurTyped E as ↔ d.KArgsRecurTyped E as
  | [] => Iff.rfl
  | .plain _ :: rest => withCtors_kargsRecurTyped E rest
  | .recur _ _ :: rest => by
    simp only [IndDecl.KArgsRecurTyped, withCtors_argTypes, withCtors_params, withCtors_indices,
      withCtors_nlevels, withCtors_kargsRecurTyped E rest]

theorem withCtors_argsUniverseOk (E : Env) : ∀ as : List CtorArg,
    (d.withCtors cs).ArgsUniverseOk E as ↔ d.ArgsUniverseOk E as
  | [] => Iff.rfl
  | _ :: rest => by
    simp only [IndDecl.ArgsUniverseOk, withCtors_argTypes, withCtors_argType, withCtors_params,
      withCtors_nlevels, withCtors_level, withCtors_argsUniverseOk E rest]

theorem withCtors_argsProofOrIndex (E : Env) (idx : List Term) (m : Nat) : ∀ as : List CtorArg,
    (d.withCtors cs).ArgsProofOrIndex E idx m as ↔ d.ArgsProofOrIndex E idx m as
  | [] => Iff.rfl
  | _ :: rest => by
    simp only [IndDecl.ArgsProofOrIndex, IndDecl.IndexAtType, withCtors_argTypes,
      withCtors_argType, withCtors_params, withCtors_nlevels, withCtors_indices,
      withCtors_argsProofOrIndex E idx m rest]

theorem withCtors_kctorTyped (E : Env) (c : Ctor) :
    (d.withCtors cs).KCtorTyped E c ↔ d.KCtorTyped E c := by
  constructor
  · intro h
    exact ⟨by simpa using h.args, by simpa using h.indices, h.indices_length,
      (withCtors_kargsRecurTyped d cs E _).mp h.recur⟩
  · intro h
    exact ⟨by simpa using h.args, by simpa using h.indices, h.indices_length,
      (withCtors_kargsRecurTyped d cs E _).mpr h.recur⟩

end IndDecl

/-! ### A constructor -/

/-- A constructor typed over the environment extended by the family, under the universe
constraint, is annotated over the annotated family: its arguments by `translate_args` and its
result indices by `translate_index_args`. -/
theorem IndDecl.translate_ctor {E₁ E₁' : Env} (hW₁ : E₁.WF) (h₁ : E₁'.AnnotatedBy E₁)
    {d : IndDecl} {params' indices' : List Term}
    (hAnn : (d.withTeles params' indices').Annotates d)
    (hP' : KWfCtx E₁' E₁'.rules d.nlevels true params')
    (hD' : E₁'.type? d.name = some (d.nlevels, (d.withTeles params' indices').familyType))
    (hfamK' : KType E₁' E₁'.rules d.nlevels true [] (d.withTeles params' indices').familyType)
    (hFlw' : (d.withTeles params' indices').familyType.LevelWF d.nlevels)
    (hDty' : HasType E₁' E₁'.rules d.nlevels [] d.self (d.withTeles params' indices').familyType)
    (hlv : d.level.WF d.nlevels) {c : Ctor} (hC : d.CtorTyped E₁ c)
    (hU : d.ArgsUniverseOk E₁ c.args) :
    ∃ c' : Ctor, Ctor.Annotates c' c ∧ (d.withTeles params' indices').KCtorTyped E₁' c' ∧
      (d.withTeles params' indices').ArgsUniverseOk E₁' c'.args ∧
      ∀ m, d.ArgsProofOrIndex E₁ c.indices m c.args →
        (d.withTeles params' indices').ArgsProofOrIndex E₁' c'.indices m c'.args := by
  have hE : E₁'.ClosedTypes := h₁.wf.closedTypes
  have hT : E₁'.TypedDecls E₁'.rules := h₁.wf.typedDecls
  have hK : E₁'.KTyped E₁'.rules true := h₁.ktyped
  have hS : E₁'.rules.Stable := Env.rules_stable _
  have hL : E₁'.rules.LevelCompat := Env.rules_levelCompat _
  have hC' := hC.transport hW₁ h₁
  obtain ⟨args', hA⟩ := IndDecl.translate_args h₁ hAnn hP' hD' hfamK' hFlw' hDty' hlv c.args
    (hU.transport hW₁ h₁) hC'.recur
  have hΓ'Γ : Ctx.Annotates ((d.withTeles params' indices').argTypes args' ++ params')
      (d.argTypes c.args ++ d.params) :=
    Ctx.Annotates.append (hAnn.argTypes_erase hA.ann) hAnn.params
  have hlenA : args'.length = c.args.length := hA.ann.length_eq
  have hidxT : ArgsTyped E₁' E₁'.rules d.nlevels (d.argTypes c.args ++ d.params)
      (liftTele (d.argTypes c.args).length 0 d.indices) c.indices := by
    rw [IndDecl.argTypes_length]; exact hC'.indices
  obtain ⟨idx', hidx'e, hidx'K⟩ := translate_index_args hE hT hK hS hL hAnn.indices
    (Δ := d.argTypes c.args) (Δ' := (d.withTeles params' indices').argTypes args') hΓ'Γ
    (by simp [hlenA]) hA.args hidxT
  rw [IndDecl.argTypes_length] at hidx'K
  have hidx'len : idx'.length = (d.withTeles params' indices').indices.length := by
    have := congrArg List.length hidx'e
    simp only [List.length_map] at this
    rw [this, hC'.indices_length]
    exact hAnn.indices_length.symm
  exact ⟨⟨c.name, args', idx'⟩, ⟨rfl, hA.ann, hidx'e⟩, ⟨hA.args, hidx'K, hidx'len, hA.recur⟩,
    hA.universes, fun m hPI ↦ hA.proofOrIndex c.indices idx' m hidx'e (hPI.transport hW₁ h₁)⟩

/-! ### The declaration -/

theorem Ctx.Annotates.append_inv {Γ' Θ Γ : Ctx} (h : Ctx.Annotates Γ' (Θ ++ Γ)) :
    ∃ Θ' Γ'₀, Γ' = Θ' ++ Γ'₀ ∧ Ctx.Annotates Θ' Θ ∧ Ctx.Annotates Γ'₀ Γ := by
  refine ⟨Γ'.take Θ.length, Γ'.drop Θ.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · have := congrArg (List.take Θ.length) h
    rwa [← List.map_take, List.map_append, List.take_left' (by simp)] at this
  · have := congrArg (List.drop Θ.length) h
    rwa [← List.map_drop, List.map_append, List.drop_left' (by simp)] at this

/-- `lem:mltt-env-annotation` (1), the case `E-Ind`: an admissible inductive declaration over
a well-formed environment is annotated over an annotation of the environment, and the
extended environments are in the relation of the lemma. -/
theorem IndDecl.annotate_ind {E E' : Env} (hW₀ : E.WF) (h₀ : E'.AnnotatedBy E) {d : IndDecl}
    (hfresh : ∀ c ∈ d.names, E.find? c = none) (hdist : d.NamesDistinct)
    (hadm : d.Admissible E) :
    ∃ d' : IndDecl, (E' ++ [Decl.ind d']).AnnotatedBy (E ++ [Decl.ind d]) := by
  have hS : E'.rules.Stable := Env.rules_stable _
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat _
  have hE' : E'.ClosedTypes := h₀.wf.closedTypes
  have hfreshD : E.find? d.name = none := hfresh _ (by simp [IndDecl.names])
  have hfreshD' : E'.find? d.name = none := h₀.ann.find?_none hfreshD
  -- the family
  obtain ⟨ℓF, hF⟩ := hadm.family
  have hFlw : d.familyType.LevelWF d.nlevels := hF.levelWF.1
  have hF' : HasType E' E'.rules d.nlevels [] d.familyType (Term.sort ℓF) := h₀.transport hW₀ hF
  have hFpis : HasType E' E'.rules d.nlevels []
      (pis (d.indices ++ d.params) (Term.sort d.level)) (Term.sort ℓF) := by
    rw [pis_append]; exact hF'
  obtain ⟨hIP, ℓ', hsortT⟩ := HasType.pis_inv hFpis
  rw [List.append_nil] at hIP hsortT
  have hlv : d.level.WF d.nlevels := hsortT.sort_inv
  obtain ⟨ΓF', hΓF', hΓF'K⟩ := hIP.translate hE' h₀.wf.typedDecls h₀.ktyped hS hL
  obtain ⟨indices', params', rfl, hI'I, hP'P⟩ := hΓF'.append_inv
  have hI'I' : indices'.map erase = d.indices.map erase := hI'I
  have hP'P' : params'.map erase = d.params.map erase := hP'P
  have hP' : KWfCtx E' E'.rules d.nlevels true params' := by
    have := hΓF'K.drop indices'.length
    rwa [List.drop_left] at this
  have hAnn₀ : (d.withTeles params' indices').Annotates d :=
    ⟨rfl, rfl, rfl, hP'P', hI'I', rfl, rfl, Pointwise.refl Ctor.Annotates.refl _⟩
  have hfamK' : KType E' E'.rules d.nlevels true [] (d.withTeles params' indices').familyType := by
    have := KType.pis_sort (Θ := indices' ++ params') (Γ := []) (by simpa using hΓF'K)
      (KType.sort (E := E') (S := E'.rules) (k1 := true) (Γ := indices' ++ params' ++ []) hlv)
    rw [pis_append] at this
    exact this
  have hF'e : (d.withTeles params' indices').familyType.erase = d.familyType.erase := by
    simp only [IndDecl.familyType, erase_pis, IndDecl.withTeles_params, IndDecl.withTeles_indices,
      IndDecl.withTeles_level, hP'P', hI'I']
  obtain ⟨mF, hF'typ⟩ := KType.sound_sort hE' hS hL .empty hfamK'
  have hFlw' : (d.withTeles params' indices').familyType.LevelWF d.nlevels := hF'typ.levelWF.1
  -- the environments extended by the family
  have hW₁ : (d.withFamily E).WF := .ax hW₀ hfreshD hF
  have h₁ : (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType]).AnnotatedBy
      (d.withFamily E) :=
    h₀.snoc_ax hW₀ hfreshD hF hF'e hfamK'
  have hE₁' : (E' ++ [Decl.ax d.name d.nlevels
      (d.withTeles params' indices').familyType]).ClosedTypes := h₁.wf.closedTypes
  have hT₁' := h₁.wf.typedDecls
  have hS₁ : (E' ++ [Decl.ax d.name d.nlevels
      (d.withTeles params' indices').familyType]).rules.Stable := Env.rules_stable _
  have hL₁ : (E' ++ [Decl.ax d.name d.nlevels
      (d.withTeles params' indices').familyType]).rules.LevelCompat := Env.rules_levelCompat _
  have hD₁ : (d.withFamily E).type? d.name = some (d.nlevels, d.familyType) := by
    unfold Env.type? IndDecl.withFamily
    rw [Env.find?_append_singleton_new hfreshD (by simp [Decl.names])]
    simp [Decl.typeOf?]
  have hD' : (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType]).type?
      d.name = some (d.nlevels, (d.withTeles params' indices').familyType) := by
    unfold Env.type?
    rw [Env.find?_append_singleton_new hfreshD' (by simp [Decl.names])]
    simp [Decl.typeOf?]
  have hDty' : HasType (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType])
      (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType]).rules
      d.nlevels [] d.self (d.withTeles params' indices').familyType :=
    IndDecl.self_hasType (d := d.withTeles params' indices') hD' hFlw'
  have hDtyE₁' : HasType (E' ++ [Decl.ax d.name d.nlevels
      (d.withTeles params' indices').familyType])
      (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType]).rules
      d.nlevels [] d.self d.familyType :=
    h₁.transport hW₁ (IndDecl.self_hasType hD₁ hFlw)
  have hP'' : KWfCtx (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType])
      (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType]).rules
      d.nlevels true params' :=
    hP'.mono' (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append
  have hfamK₁' := hfamK'.env_weakening (E' := [Decl.ax d.name d.nlevels
    (d.withTeles params' indices').familyType])
  -- the constructors
  have hctor : ∀ i < d.ctors.length, ∃ c' : Ctor, ∀ (hi : i < d.ctors.length),
      Ctor.Annotates c' d.ctors[i] ∧
      (d.withTeles params' indices').KCtorTyped
        (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType]) c' ∧
      (d.withTeles params' indices').ArgsUniverseOk
        (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType]) c'.args ∧
      ∀ m, d.ArgsProofOrIndex (d.withFamily E) d.ctors[i].indices m d.ctors[i].args →
        (d.withTeles params' indices').ArgsProofOrIndex
          (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType])
          c'.indices m c'.args := by
    intro i hi
    obtain ⟨c', h₁c, h₂c, h₃c, h₄c⟩ := IndDecl.translate_ctor hW₁ h₁ hAnn₀ hP'' hD' hfamK₁' hFlw'
      hDty' hlv (hadm.ctors _ (List.getElem_mem hi)) (hadm.universes _ (List.getElem_mem hi))
    exact ⟨c', fun _ ↦ ⟨h₁c, h₂c, h₃c, h₄c⟩⟩
  obtain ⟨ctors', hclen, hctors'⟩ := exists_list_of_forall _ hctor
  -- the declaration
  refine ⟨(d.withTeles params' indices').withCtors ctors', ?_⟩
  have hd'Ann : ((d.withTeles params' indices').withCtors ctors').Annotates d :=
    ⟨rfl, rfl, rfl, hP'P', hI'I', rfl, rfl, ⟨hclen, fun i hi ↦ (hctors' i hi _).1⟩⟩
  have hfresh' : ∀ c ∈ ((d.withTeles params' indices').withCtors ctors').names, E'.find? c = none :=
    fun c hc ↦ h₀.ann.find?_none (hfresh c (hd'Ann.names_eq ▸ hc))
  have hdist' : ((d.withTeles params' indices').withCtors ctors').NamesDistinct := by
    unfold IndDecl.NamesDistinct
    rw [hd'Ann.names_eq]
    exact hdist
  have hctorsK : ∀ c' ∈ ((d.withTeles params' indices').withCtors ctors').ctors,
      ((d.withTeles params' indices').withCtors ctors').KCtorTyped
        (((d.withTeles params' indices').withCtors ctors').withFamily E') c' := by
    intro c' hc'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc'
    have hi' : i < d.ctors.length := by simpa [hclen] using hi
    exact (IndDecl.withCtors_kctorTyped _ _ _ _).mpr (hctors' i hi hi').2.1
  have hctorsU : ∀ c' ∈ ((d.withTeles params' indices').withCtors ctors').ctors,
      ((d.withTeles params' indices').withCtors ctors').ArgsUniverseOk
        (((d.withTeles params' indices').withCtors ctors').withFamily E') c'.args := by
    intro c' hc'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc'
    have hi' : i < d.ctors.length := by simpa [hclen] using hi
    exact (IndDecl.withCtors_argsUniverseOk _ _ _ _).mpr (hctors' i hi hi').2.2.1
  have hctorsT : ∀ c' ∈ ((d.withTeles params' indices').withCtors ctors').ctors,
      ((d.withTeles params' indices').withCtors ctors').CtorTyped
        (((d.withTeles params' indices').withCtors ctors').withFamily E') c' :=
    fun c' hc' ↦ IndDecl.KCtorTyped.sound hE₁' hT₁' hDty' (hctorsK c' hc')
  have hadm' : ((d.withTeles params' indices').withCtors ctors').Admissible E' := by
    refine ⟨hd'Ann.positive_iff.mpr hadm.positive, hd'Ann.nondep_iff.mpr hadm.nondep,
      ⟨mF, hF'typ⟩, hctorsT, hctorsU, ?_⟩
    intro hle
    rcases hadm.elim hle with hlev | hsub
    · exact Or.inl hlev
    · refine Or.inr ⟨hsub.1, by rw [IndDecl.withCtors_ctors, hclen]; exact hsub.2.1, ?_⟩
      intro c' hc'
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc'
      have hi' : i < d.ctors.length := by simpa [hclen] using hi
      have hlenA : ((d.withTeles params' indices').withCtors ctors').ctors[i].args.length =
          d.ctors[i].args.length :=
        (hctors' i hi hi').1.args_length
      rw [hlenA]
      exact (IndDecl.withCtors_argsProofOrIndex _ _ _ _ _ _).mpr
        ((hctors' i hi hi').2.2.2 _ (hsub.2.2 _ (List.getElem_mem _)))
  have hwf' : (E' ++ [Decl.ind ((d.withTeles params' indices').withCtors ctors')]).WF :=
    .ind h₀.wf hfresh' hdist' hadm'
  have hd'cl : ((d.withTeles params' indices').withCtors ctors').Closed :=
    IndDecl.closed_of_ktyped hE' ⟨mF, hF'typ⟩ hctorsK
  have hE₂ : (E' ++ [Decl.ind ((d.withTeles params' indices').withCtors ctors')]).ClosedTypes :=
    Env.closedTypes_ind hE' hd'cl
  -- the types of the constructors in K₁ and declaratively
  have hcK₀ : ∀ c' ∈ ((d.withTeles params' indices').withCtors ctors').ctors,
      KType (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType])
        (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType]).rules
        d.nlevels true [] (((d.withTeles params' indices').withCtors ctors').ctorType c') := by
    intro c' hc'
    exact KType.pis_sort (Θ := params') (Γ := []) (by simpa using hP'')
      (by simpa using (hctorsK c' hc').ctorType_ktype hE₁' hD' hFlw' hfamK₁')
  have hctorT₁' : ∀ k ∈ d.ctors, ∃ ℓ, HasType
      (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType])
      (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType]).rules
      d.nlevels [] (d.ctorType k) (Term.sort ℓ) := by
    intro k hk
    have hC' := (hadm.ctors k hk).transport hW₁ h₁
    obtain ⟨ℓ, h⟩ := hC'.ctorType_sort_of hE₁' hDtyE₁'
    have hPW : WfCtx (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType])
        (E' ++ [Decl.ax d.name d.nlevels (d.withTeles params' indices').familyType]).rules
        d.nlevels d.params := by
      have := hC'.args.wfCtx_drop (d.argTypes k.args).length
      rwa [Judgment.ctxOf, List.drop_left] at this
    exact HasType.pis_sort (Θ := d.params) (Γ := []) (by simpa using hPW) (by simpa using h)
  have hctorT₂ : ∀ k ∈ d.ctors, ∃ ℓ, HasType
      (E' ++ [Decl.ind ((d.withTeles params' indices').withCtors ctors')])
      (E' ++ [Decl.ind ((d.withTeles params' indices').withCtors ctors')]).rules
      d.nlevels [] (d.ctorType k) (Term.sort ℓ) := fun k hk ↦
    let ⟨ℓ, h⟩ := hctorT₁' k hk
    ⟨ℓ, h.mono (Env.withFamily_type?_le (d := (d.withTeles params' indices').withCtors ctors')
      (E := E')) (Env.withFamily_rules_le (d := (d.withTeles params' indices').withCtors ctors')
      (E := E')) Env.withFamily_kgLe⟩
  -- the original declared types over the annotated environment
  have hfam₂ : ∃ ℓ, HasType (E' ++ [Decl.ind ((d.withTeles params' indices').withCtors ctors')])
      (E' ++ [Decl.ind ((d.withTeles params' indices').withCtors ctors')]).rules d.nlevels []
      d.familyType (Term.sort ℓ) :=
    ⟨ℓF, hF'.env_weakening⟩
  have hDty₂ : HasType (E' ++ [Decl.ind ((d.withTeles params' indices').withCtors ctors')])
      (E' ++ [Decl.ind ((d.withTeles params' indices').withCtors ctors')]).rules d.nlevels []
      d.self d.familyType := by
    have h := IndDecl.self_hasType (d := (d.withTeles params' indices').withCtors ctors')
      (Env.type?_ind_name (E := E') hfresh') hFlw'
    exact h.conv (RuleSet.DefEq.of_erase_eq hF'e) hF'.env_weakening
  have hctors₂ : ∀ k ∈ d.ctors, d.CtorTyped
      (E' ++ [Decl.ind ((d.withTeles params' indices').withCtors ctors')]) k := fun k hk ↦
    IndDecl.CtorTyped.mono d
      (Env.withFamily_type?_le (d := (d.withTeles params' indices').withCtors ctors') (E := E'))
      (Env.withFamily_rules_le (d := (d.withTeles params' indices').withCtors ctors') (E := E'))
      Env.withFamily_kgLe ((hadm.ctors k hk).transport hW₁ h₁)
  have hcty₂ : ∀ k ∈ d.ctors, HasType
      (E' ++ [Decl.ind ((d.withTeles params' indices').withCtors ctors')])
      (E' ++ [Decl.ind ((d.withTeles params' indices').withCtors ctors')]).rules d.nlevels []
      (Term.const k.name (Level.params d.nlevels)) (d.ctorType k) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
    have hk' : ctors'[i]'(by omega) ∈ ((d.withTeles params' indices').withCtors ctors').ctors :=
      List.getElem_mem _
    have hkAnn := (hctors' i (by omega) hi).1
    obtain ⟨m, hm⟩ := KType.sound_sort hE₁' hS₁ hL₁ .empty (hcK₀ _ hk')
    have hclw := hm.levelWF.1
    have h := Derivable.const (E := E' ++ [Decl.ind ((d.withTeles params' indices').withCtors
        ctors')]) (S := (E' ++ [Decl.ind ((d.withTeles params' indices').withCtors ctors')]).rules)
      (U := d.nlevels) (Γ := []) .empty
      (Env.type?_ind_ctor hfresh' hdist' hk') (Level.params_length _) (Level.params_wf _)
    simp only [IndDecl.withCtors_nlevels, IndDecl.withTeles_nlevels] at h
    rw [Term.instL_params hclw, hkAnn.name] at h
    obtain ⟨ℓ, hℓ⟩ := hctorT₂ _ (List.getElem_mem hi)
    exact h.conv (RuleSet.DefEq.of_erase_eq (hd'Ann.ctorType_erase hkAnn)) hℓ
  obtain ⟨ℓR, hrec₂⟩ := IndDecl.recType_sort_of hE₂ hDty₂ hcty₂ hfam₂ hctors₂
  -- the relation of the lemma
  refine ⟨.snoc h₀.ann (.ind hd'Ann), hwf', ?_, ?_⟩
  · intro c n A hc
    rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · exact (h₀.ktyped _ _ _ hc).env_weakening
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx with h₁n h₂n
      · cases hx
        exact hfamK'.env_weakening
      · cases hx
        exact IndDecl.krecType_sort hE' hfresh' hdist' hfamK' hctorsK
      · obtain ⟨k, hk, hkx⟩ := Option.map_eq_some_iff.mp hx
        cases hkx
        exact ((hcK₀ k (List.mem_of_find?_eq_some hk)).mono'
          (Env.withFamily_type?_le (d := (d.withTeles params' indices').withCtors ctors')
            (E := E'))
          (Env.withFamily_rules_le (d := (d.withTeles params' indices').withCtors ctors')
            (E := E')) Env.withFamily_kgLe)
  · intro c n A hc
    rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · obtain ⟨ℓ', h'⟩ := h₀.typed _ _ _ hc
      exact ⟨ℓ', h'.env_weakening⟩
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx with h₁n h₂n
      · cases hx
        exact hfam₂
      · cases hx
        exact ⟨ℓR, hrec₂⟩
      · obtain ⟨k, hk, hkx⟩ := Option.map_eq_some_iff.mp hx
        cases hkx
        exact hctorT₂ k (List.mem_of_find?_eq_some hk)

/-! ### The annotation of an environment -/

/-- An annotation of an environment extended by a definition (the case `E-Def` of
`lem:mltt-env-annotation` (1)). -/
theorem Env.AnnotatedBy.snoc_defn {E' E : Env} (hW₀ : E.WF) (h₀ : E'.AnnotatedBy E) {c : Name}
    {n : Nat} {A t : Term} {ℓ : Level} {tr : Bool} (hc : E.find? c = none)
    (hA : HasType E E.rules n [] A (Term.sort ℓ)) (ht : HasType E E.rules n [] t A) :
    ∃ A' t', (E' ++ [Decl.defn c n A' t' tr]).AnnotatedBy (E ++ [Decl.defn c n A t tr]) := by
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hE' := h₀.wf.closedTypes
  obtain ⟨A', hAe, hA'K⟩ := h₀.translate_type hW₀ hA
  obtain ⟨m, hA'typ⟩ := KType.sound_sort hE' hS hL .empty hA'K
  have ht' := h₀.transport hW₀ ht
  obtain ⟨t', A'', hte, hA''e, -, -, htChk⟩ :=
    HasType.translate_closed hE' h₀.wf.typedDecls h₀.ktyped hS hL ht'
  have htChk' : Chk E' E'.rules n true [] t' A' :=
    Chk.conv' hS hL htChk (RuleSet.DefEq.of_erase_eq (hA''e.trans hAe.symm)) hA'K
  have ht'typ : HasType E' E'.rules n [] t' A' := Chk.sound hE' hS hL .empty htChk'
  have hwf : (E' ++ [Decl.defn c n A' t' tr]).WF :=
    .defn h₀.wf (h₀.ann.find?_none hc) hA'typ ht'typ
  refine ⟨A', t', ⟨.snoc h₀.ann (.defn hAe hte), hwf, ?_, ?_⟩⟩
  · intro c' n' B hc'
    rcases Env.type?_append_singleton hc' with hc' | ⟨-, -, hx⟩
    · exact (h₀.ktyped _ _ _ hc').env_weakening
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx
      cases hx
      exact hA'K.env_weakening
  · intro c' n' B hc'
    rcases Env.type?_append_singleton hc' with hc' | ⟨-, -, hx⟩
    · obtain ⟨ℓ', h'⟩ := h₀.typed _ _ _ hc'
      exact ⟨ℓ', h'.env_weakening⟩
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx
      cases hx
      exact ⟨ℓ, (h₀.transport hW₀ hA).env_weakening⟩

/-- `lem:mltt-env-annotation` (1), (3), and the well-formedness of the annotation: every
well-formed environment has an annotation. -/
theorem Env.WF.annotate {E : Env} (hW : E.WF) : ∃ E' : Env, Env.AnnotatedBy E' E := by
  induction hW with
  | empty =>
    refine ⟨[], .nil, .empty, ?_, ?_⟩
    · intro c n A hc; simp [Env.type?, Env.find?] at hc
    · intro c n A hc; simp [Env.type?, Env.find?] at hc
  | ax hW₀ hc hA ih =>
    obtain ⟨E₀', h₀⟩ := ih
    obtain ⟨A', hAe, hA'K⟩ := h₀.translate_type hW₀ hA
    exact ⟨_, h₀.snoc_ax hW₀ hc hA hAe hA'K⟩
  | defn hW₀ hc hA ht ih =>
    obtain ⟨E₀', h₀⟩ := ih
    obtain ⟨A', t', h⟩ := h₀.snoc_defn hW₀ hc hA ht
    exact ⟨_, h⟩
  | ind hW₀ hfresh hdist hadm ih =>
    obtain ⟨E₀', h₀⟩ := ih
    obtain ⟨d', h⟩ := IndDecl.annotate_ind hW₀ h₀ hfresh hdist hadm
    exact ⟨_, h⟩
  | kg _ hfresh hk ih =>
    obtain ⟨E₀', h₀⟩ := ih
    exact ⟨_, h₀.snoc_kg hfresh hk⟩

/-- `prop:mltt-k1-complete` over a well-formed environment: the environment is annotated with
the judgment. This is the syntactic part of `thm:mltt-declarative-consistency`. -/
theorem HasType.translate_env {E : Env} (hW : E.WF) {U : Nat} {a A : Term}
    (h : HasType E E.rules U [] a A) :
    ∃ E' a' A', E'.AnnotatedBy E ∧ a'.erase = a.erase ∧ A'.erase = A.erase ∧
      Chk E' E'.rules U true [] a' A' := by
  obtain ⟨E', hE'⟩ := hW.annotate
  obtain ⟨a', A', hae, hAe, -, -, ha'⟩ := HasType.translate_closed hE'.wf.closedTypes
    hE'.wf.typedDecls hE'.ktyped (Env.rules_stable E') (Env.rules_levelCompat E')
    (hE'.transport hW h)
  exact ⟨E', a', A', hE', hae, hAe, ha'⟩

end Eigenius
