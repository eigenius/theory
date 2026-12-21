module

public import EigeniusTheory.TypeTheory.KTelescopes
public import EigeniusTheory.TypeTheory.Recursor
public import EigeniusTheory.TypeTheory.EnvAnnotation
public import EigeniusTheory.TypeTheory.Generation

/-!
# The type of the recursor is a type of K₁

Chapter 2, Section 2.9.3 (the kernel's check of `def:mltt-recursor`, and the inductive case of
`lem:mltt-env-annotation`).

The counterpart in K₁ of `recType_sort`: for a declaration whose family type is a type of K₁
and whose constructors are checked in K₁ (`KCtorTyped`, the kernel's form of the constructor
condition of `def:mltt-admissible`), the type of the recursor is a type of K₁ over the
declaration. The proof follows the declarative one with the inferred types tracked up to
erasure, as Rule `Inf-App` substitutes annotated arguments; at each application the inferred
type of the function is a type, so its reduct under the outermost annotations is a `Π`-type
and the argument is checked against its domain by conversion.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-- The term identity behind the motive applied to index terms. -/
theorem IndDecl.motive_body_instRev (d : IndDecl) (L : Nat) {s : List Term}
    (hlen : s.length = d.indices.length) :
    ((Term.pi (mkApp d.self (varsFrom d.indices.length d.params.length ++
      varsFrom 0 d.indices.length)) (sort d.elimLevel)).liftN L d.indices.length).instRev s =
      Term.pi (mkApp d.self (varsFrom L d.params.length ++ s)) (sort d.elimLevel) := by
  simp only [Term.liftN, liftN_mkApp, List.map_append,
    map_liftN_varsFrom_of_le (Nat.le_refl d.indices.length),
    map_liftN_varsFrom_of_ge (Nat.le_of_eq (Nat.zero_add _)), instRev_pi, instRevAt_sort,
    instRev_mkApp, instRev_const, map_instRev_varsFrom_hi hlen, map_instRev_varsFrom_lo hlen,
    IndDecl.self]

/-- The motive, at position `pos` of the context, applied to index terms checked against its
telescope, infers a type that erases to a function from the family at those indices to the
universe of elimination. -/
theorem IndDecl.kmotive_app (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {d : IndDecl} {Γ : Ctx} {pos : Nat} (hpos : pos < Γ.length) (hC : Γ[pos] = d.motiveType)
    (hΓ : KWfCtx E S U k1 Γ) {s : List Term} (hlen : s.length = d.indices.length)
    (hs : KArgsTyped E S U k1 Γ (liftTele (pos + 1) 0 d.indices) s) :
    ∃ T', Inf E S U k1 Γ (mkApp (bvar pos) s) T' ∧ KType E S U k1 Γ T' ∧
      T'.erase = (Term.pi (mkApp d.self (varsFrom (pos + 1) d.params.length ++ s))
        (sort d.elimLevel)).erase := by
  have hlook := hC ▸ Ctx.Lookup.of_getElem Γ pos hpos
  have hvar : Inf E S U k1 Γ (bvar pos) (d.motiveType.liftN (pos + 1)) := .var hlook
  have hPK : KType E S U k1 Γ (d.motiveType.liftN (pos + 1)) := hΓ.lookup hE hlook
  rw [IndDecl.motiveType, liftN_pis, Nat.zero_add] at hvar hPK
  obtain ⟨T', h₁, h₂, h₃⟩ := Inf.mkApp_of_kargsTyped hE hS hL s (by simp [hlen]) hvar hPK rfl hs
  refine ⟨T', h₁, h₂, ?_⟩
  rw [h₃, d.motive_body_instRev _ hlen]

/-! ### The kernel's constructor condition -/

/-- The indices of each recursive argument among `as` are checked against the index telescope
at the parameters (the kernel's form of `ArgsRecurTyped`). -/
def IndDecl.KArgsRecurTyped (d : IndDecl) (E : Env) : List CtorArg → Prop
  | [] => True
  | .plain _ :: rest => d.KArgsRecurTyped E rest
  | .recur Θ idx :: rest =>
      (KArgsTyped E E.rules d.nlevels true (Θ ++ d.argTypes rest ++ d.params)
        (liftTele (Θ.length + rest.length) 0 d.indices) idx ∧
        idx.length = d.indices.length) ∧
      d.KArgsRecurTyped E rest

/-- The typing of a constructor as the kernel checks it, in K₁ (`CtorTyped` in K₁). -/
structure IndDecl.KCtorTyped (d : IndDecl) (E : Env) (c : Ctor) : Prop where
  args : KWfCtx E E.rules d.nlevels true (d.argTypes c.args ++ d.params)
  indices : KArgsTyped E E.rules d.nlevels true (d.argTypes c.args ++ d.params)
    (liftTele c.args.length 0 d.indices) c.indices
  indices_length : c.indices.length = d.indices.length
  recur : d.KArgsRecurTyped E c.args

/-- The checked typing of the indices of the recursive arguments, in the form the lemmas
consume. -/
def IndDecl.KRecurTyped (d : IndDecl) (E : Env) (U : Nat) (args : List CtorArg) : Prop :=
  ∀ (i : Nat) (hi : i < args.length) {Θ idx : List Term}, args[i] = .recur Θ idx →
    KArgsTyped E E.rules U true (Θ ++ d.argTypes (args.drop (i + 1)) ++ d.params)
      (liftTele (Θ.length + (args.length - 1 - i)) 0 d.indices) idx ∧
      idx.length = d.indices.length

theorem KType.mono' {E' : Env} {S' : RuleSet}
    (hT : ∀ c x, E.type? c = some x → E'.type? c = some x) (hS : ∀ {t u}, S.R t u → S'.R t u)
    (hK : E.KGLe E' S') {Γ : Ctx} {A : Term} (h : KType E S U k1 Γ A) : KType E' S' U k1 Γ A := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := h
  exact ⟨D, ℓ, Bidir.mono hT hS hK hD, Env.TypeSort.mono hS hK hDℓ⟩

theorem KWfCtx.mono' {E' : Env} {S' : RuleSet}
    (hT : ∀ c x, E.type? c = some x → E'.type? c = some x) (hS : ∀ {t u}, S.R t u → S'.R t u)
    (hK : E.KGLe E' S') {Γ : Ctx} (h : KWfCtx E S U k1 Γ) : KWfCtx E' S' U k1 Γ := by
  induction h with
  | nil => exact .nil
  | cons _ hA ih => exact .cons ih (hA.mono' hT hS hK)

namespace IndDecl

variable (d : IndDecl)

theorem KArgsRecurTyped.get {E : Env} : ∀ {as : List CtorArg}, d.KArgsRecurTyped E as →
    ∀ (i : Nat) (hi : i < as.length) {Θ idx : List Term}, as[i] = .recur Θ idx →
    KArgsTyped E E.rules d.nlevels true (Θ ++ d.argTypes (as.drop (i + 1)) ++ d.params)
      (liftTele (Θ.length + (as.length - 1 - i)) 0 d.indices) idx ∧
      idx.length = d.indices.length
  | .plain _ :: as, h, 0, _, _, _, heq => by cases heq
  | .recur _ _ :: as, h, 0, _, _, _, heq => by
    cases heq
    simpa [KArgsRecurTyped] using h.1
  | .plain B :: as, h, i + 1, hi, Θ, idx, heq => by
    rw [List.drop_succ_cons, show (CtorArg.plain B :: as).length - 1 - (i + 1) =
      as.length - 1 - i by simp; omega]
    exact KArgsRecurTyped.get (as := as) h i (by simpa using hi) heq
  | .recur Θ' idx' :: as, h, i + 1, hi, Θ, idx, heq => by
    rw [List.drop_succ_cons, show (CtorArg.recur Θ' idx' :: as).length - 1 - (i + 1) =
      as.length - 1 - i by simp; omega]
    exact KArgsRecurTyped.get (as := as) h.2 i (by simpa using hi) heq

theorem KArgsRecurTyped.mono {E E' : Env}
    (hT : ∀ c x, E.type? c = some x → E'.type? c = some x)
    (hS : ∀ {t u}, E.rules.R t u → E'.rules.R t u) (hK : E.KGLe E' E'.rules)
    {as : List CtorArg} (h : d.KArgsRecurTyped E as) : d.KArgsRecurTyped E' as := by
  induction as with
  | nil => trivial
  | cons a as ih =>
    cases a with
    | plain B => exact ih h
    | recur Θ idx =>
      exact ⟨⟨⟨h.1.1.len, fun i hi ↦
        let ⟨A, hAe, hA⟩ := h.1.1.typed i hi
        ⟨A, hAe, Bidir.mono hT hS hK hA⟩⟩, h.1.2⟩, ih h.2⟩

theorem KCtorTyped.mono {E E' : Env} {c : Ctor}
    (hT : ∀ c x, E.type? c = some x → E'.type? c = some x)
    (hS : ∀ {t u}, E.rules.R t u → E'.rules.R t u) (hK : E.KGLe E' E'.rules)
    (h : d.KCtorTyped E c) : d.KCtorTyped E' c :=
  ⟨KWfCtx.mono' hT hS hK h.args, ⟨h.indices.len, fun i hi ↦
      let ⟨A, hAe, hA⟩ := h.indices.typed i hi
      ⟨A, hAe, Bidir.mono hT hS hK hA⟩⟩,
    h.indices_length, IndDecl.KArgsRecurTyped.mono d hT hS hK h.recur⟩

end IndDecl

/-! ### Closedness from the kernel's constructor condition -/

/-- A well-formed context of K₁ is well formed. -/
theorem KWfCtx.sound (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    (h : KWfCtx E S U k1 Γ) : WfCtx E S U Γ := by
  induction h with
  | nil => exact .empty
  | cons _ hA ih =>
    obtain ⟨m, hm⟩ := hA.sound_sort hE hS hL ih
    exact .ext hm

/-- A declaration whose family type is a type and whose constructors meet the kernel's
condition in K₁ is closed (`closed_of_typed` in K₁). -/
theorem IndDecl.closed_of_ktyped {d : IndDecl} {E : Env} (hE : E.ClosedTypes)
    (hfam : ∃ ℓ, HasType E E.rules d.nlevels [] d.familyType (Term.sort ℓ))
    (hctors : ∀ c ∈ d.ctors, d.KCtorTyped (d.withFamily E) c) : d.Closed := by
  obtain ⟨ℓ, hF⟩ := hfam
  have hFc : ClosedN d.familyType 0 := (hF.closed hE).1
  obtain ⟨hp, hI⟩ := ClosedN.pis_inv hFc
  obtain ⟨hI, -⟩ := ClosedN.pis_inv hI
  refine ⟨hp, by simpa using hI, fun c hc ↦ ?_⟩
  have hE' := IndDecl.withFamily_closedTypes hE hFc
  have hC := hctors c hc
  have hS : (d.withFamily E).rules.Stable := Env.rules_stable _
  have hL : (d.withFamily E).rules.LevelCompat := Env.rules_levelCompat _
  have hargsW := hC.args.sound hE' hS hL
  have hargs := (hargsW.closed hE').teleClosed_append
  refine ⟨d.argsClosed_of_argTypes hargs, fun t ht ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
  obtain ⟨A, -, hA⟩ := hC.indices.typed i hi
  have := ((hA.sound hE' hS hL hargsW).closedN hE').1
  rwa [List.length_append, IndDecl.argTypes_length] at this

/-- The checked indices of the recursive arguments are typed against the index telescope, when
the family is typed at its declared type (`CtorTyped.recur` from `KCtorTyped.recur`). -/
theorem IndDecl.KArgsRecurTyped.sound {d : IndDecl} {E : Env} (hE : E.ClosedTypes)
    (hT : E.TypedDecls E.rules) (hDty : HasType E E.rules d.nlevels [] d.self d.familyType) :
    ∀ {as : List CtorArg}, KWfCtx E E.rules d.nlevels true (d.argTypes as ++ d.params) →
    d.KArgsRecurTyped E as → d.ArgsRecurTyped E as
  | [], _, _ => trivial
  | .plain _ :: rest, hΓ, h => IndDecl.KArgsRecurTyped.sound hE hT hDty (as := rest) hΓ.tail h
  | .recur Θ idx :: rest, hΓ, h => by
    simp only [IndDecl.argTypes, IndDecl.argType, List.cons_append] at hΓ
    cases hΓ with
    | cons hΓ hA =>
      obtain ⟨hΘ, -⟩ := KType.pis_inv hΓ hA
      rw [← List.append_assoc] at hΘ
      have hS : E.rules.Stable := Env.rules_stable _
      have hL : E.rules.LevelCompat := Env.rules_levelCompat _
      have hΘW := hΘ.sound hE hS hL
      have hfap := IndDecl.family_app_params_of hE hDty (Δ := Θ ++ d.argTypes rest) hΘW
      rw [List.length_append, IndDecl.argTypes_length] at hfap
      refine ⟨⟨ArgsTyped.of_defEq hE hT hfap
          (Nat.le_of_eq (by rw [liftTele_length, h.1.2])) fun i hi ↦ ?_, h.1.2⟩,
        IndDecl.KArgsRecurTyped.sound hE hT hDty hΓ h.2⟩
      obtain ⟨A, hAe, hA⟩ := h.1.1.typed i hi
      exact ⟨A, RuleSet.DefEq.of_erase_eq hAe, hA.sound hE hS hL hΘW⟩

/-- The kernel's constructor condition in K₁ implies the declarative one, when the family is
typed at its declared type: the checked arguments are typed against the entries, which are
types by validity. -/
theorem IndDecl.KCtorTyped.sound {d : IndDecl} {E : Env} {c : Ctor} (hE : E.ClosedTypes)
    (hT : E.TypedDecls E.rules) (hDty : HasType E E.rules d.nlevels [] d.self d.familyType)
    (h : d.KCtorTyped E c) : d.CtorTyped E c := by
  have hS : E.rules.Stable := Env.rules_stable _
  have hL : E.rules.LevelCompat := Env.rules_levelCompat _
  have hΓ := h.args.sound hE hS hL
  have hfap := IndDecl.family_app_params_of hE hDty (Δ := d.argTypes c.args) hΓ
  rw [IndDecl.argTypes_length] at hfap
  refine ⟨hΓ, ArgsTyped.of_defEq hE hT hfap
      (Nat.le_of_eq (by rw [liftTele_length, h.indices_length])) fun i hi ↦ ?_,
    h.indices_length, IndDecl.KArgsRecurTyped.sound hE hT hDty h.args h.recur⟩
  obtain ⟨A, hAe, hA⟩ := h.indices.typed i hi
  exact ⟨A, RuleSet.DefEq.of_erase_eq hAe, hA.sound hE hS hL hΓ⟩

/-- The type of a constructor checked in K₁ is a type of K₁ over the parameters
(`CtorTyped.ctorType_sort` in K₁). -/
theorem IndDecl.KCtorTyped.ctorType_ktype {d : IndDecl} {E : Env} {c : Ctor}
    (hE : E.ClosedTypes) (hD : E.type? d.name = some (d.nlevels, d.familyType))
    (hF : d.familyType.LevelWF d.nlevels)
    (hfam : KType E E.rules d.nlevels true [] d.familyType) (h : d.KCtorTyped E c) :
    KType E E.rules d.nlevels true d.params
      (pis (d.argTypes c.args)
        (mkApp d.self (varsFrom c.args.length d.params.length ++ c.indices))) := by
  have hDty : Inf E E.rules d.nlevels true [] d.self d.familyType := by
    have := Bidir.const (E := E) (S := E.rules) (U := d.nlevels) (k1 := true) (Γ := []) hD
      (Level.params_length _) (Level.params_wf d.nlevels)
    rwa [Term.instL_params hF] at this
  have hlv : d.level.WF d.nlevels := by
    obtain ⟨-, hsort⟩ := KType.pis_inv .nil (show KType E E.rules d.nlevels true []
      (pis (d.indices ++ d.params) (sort d.level)) by rw [pis_append]; exact hfam)
    obtain ⟨D, ℓ, hD, _⟩ := hsort
    exact hD.sort_inv.1
  obtain ⟨T₁, h₁, h₁K, h₁e⟩ := Inf.app_vars hE (Θ := d.params) (Γ := []) (f := d.self)
    (T := pis d.indices (sort d.level)) hDty hfam rfl
  rw [List.append_nil] at h₁ h₁K
  have h₂ := Inf.weakenMany hE (d.argTypes c.args) h₁
  have h₂K := KType.weakenMany hE (d.argTypes c.args) h₁K
  rw [IndDecl.argTypes_length] at h₂ h₂K
  rw [liftN_mkApp, map_liftN_varsFrom_of_le (Nat.zero_le _), Nat.zero_add] at h₂
  simp only [IndDecl.self, Term.liftN] at h₂
  obtain ⟨T₂, h₃, -, h₃e⟩ := Inf.mkApp_of_kargsTyped hE E.rules_stable E.rules_levelCompat
    c.indices (R := sort d.level) (by rw [liftTele_length, h.indices_length]) h₂ h₂K
    (by rw [erase_liftN, h₁e, ← erase_liftN, liftN_pis]; simp [Term.liftN]) h.indices
  rw [← mkApp_append] at h₃
  refine KType.pis_sort h.args ⟨T₂, d.level, h₃, .sort (RuleSet.DefEq.of_erase_eq ?_) hlv⟩
  rw [h₃e, instRev_sort]

/-! ### Induction hypotheses and minor premises in K₁ -/

/-- The induction hypothesis of a recursive argument is a type of K₁ over the hypotheses
before it, all arguments, the entries below the arguments, and the parameters
(`ih_sort` in K₁). -/
theorem IndDecl.kih_sort (hE : E.ClosedTypes) {d : IndDecl} (hv : d.elimLevel.WF U)
    {args : List CtorArg}
    (hargs : KWfCtx E E.rules U true (d.argTypes args ++ d.params))
    {i : Nat} (hi : i < args.length) {Θ idx : List Term} (hai : args[i] = .recur Θ idx)
    (hrecT : KArgsTyped E E.rules U true (Θ ++ d.argTypes (args.drop (i + 1)) ++ d.params)
      (liftTele (Θ.length + (args.length - 1 - i)) 0 d.indices) idx)
    (hidx : idx.length = d.indices.length)
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1) (hmot : Δ₁[k₀]'(by omega) = d.motiveType)
    {ihs : Ctx}
    (hΓ : KWfCtx E E.rules U true
      (ihs ++ liftTele (k₀ + 1) 0 (d.argTypes args) ++ Δ₁ ++ d.params)) :
    KType E E.rules U true (ihs ++ liftTele (k₀ + 1) 0 (d.argTypes args) ++ Δ₁ ++ d.params)
      (pis (liftTele (ihs.length + i + 1) 0 (liftTele (k₀ + 1) (args.length - 1 - i) Θ))
        (mkApp (bvar (Θ.length + ihs.length + i + 1 + (args.length - 1 - i) + (k₀ + 1) - 1))
          (idx.map (fun s ↦ (s.liftN (k₀ + 1) (Θ.length + (args.length - 1 - i))).liftN
              (ihs.length + i + 1) Θ.length) ++
            [mkApp (bvar (Θ.length + ihs.length + i)) (varsFrom 0 Θ.length)]))) := by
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
  have hpiX : KType E E.rules U true (Pre ++ d.params) (pis Θ X) := by
    rw [hsplit, List.append_assoc, List.cons_append] at hargs
    exact KWfCtx.entry' hargs
  have hPreP : KWfCtx E E.rules U true (Pre ++ d.params) := by
    have := hargs.drop (i + 1)
    rwa [List.drop_append_of_le_length (by simp; omega), IndDecl.argTypes_drop] at this
  obtain ⟨hΘ, hXty⟩ := KType.pis_inv hPreP hpiX
  rw [← List.append_assoc] at hΘ hXty
  -- the entries below the arguments are well formed over the parameters
  have hΔP : KWfCtx E E.rules U true (Δ₁ ++ d.params) := by
    have := hΓ.drop (ihs.length + args.length)
    rwa [List.append_assoc (ihs ++ _) Δ₁, List.drop_left' (by simp)] at this
  -- insert them below the earlier arguments
  have h₃ := hXty.weakenMid hE Δ₁
  have hΘ₃ := KWfCtx.weakenMid hE hΔP hΘ
  rw [hΔ, liftTele_append, Nat.zero_add, hPreLen, List.length_append, hPreLen] at h₃
  rw [hΔ, liftTele_append, Nat.zero_add, hPreLen] at hΘ₃
  simp only [List.append_assoc] at h₃ hΘ₃
  -- insert the hypotheses and the arguments from the current one on, below the telescope
  have hA_split : liftTele nC 0 (d.argTypes args) =
      liftTele nC (args.length - 1 - i) ((d.argTypes args).take (i + 1)) ++ liftTele nC 0 Pre := by
    conv_lhs => rw [hsplit']
    rw [liftTele_append, Nat.zero_add, hPreLen]
  have hΓ' : KWfCtx E E.rules U true ((ihs ++ liftTele nC (args.length - 1 - i)
      ((d.argTypes args).take (i + 1))) ++ (liftTele nC 0 Pre ++ (Δ₁ ++ d.params))) := by
    rw [hA_split] at hΓ
    simpa only [List.append_assoc] using hΓ
  have hlen₂ : (ihs ++ liftTele nC (args.length - 1 - i)
      ((d.argTypes args).take (i + 1))).length = ihs.length + i + 1 := by
    rw [List.length_append, liftTele_length,
      List.length_take_of_le (show i + 1 ≤ (d.argTypes args).length by simp; omega)]
    omega
  have h₄ := h₃.weakenMid hE (ihs ++ liftTele nC (args.length - 1 - i)
    ((d.argTypes args).take (i + 1)))
  have hWf'' := KWfCtx.weakenMid hE hΓ' hΘ₃
  rw [hlen₂, liftTele_length] at h₄
  rw [hlen₂] at hWf''
  have hctx : liftTele (ihs.length + i + 1) 0 (liftTele nC (args.length - 1 - i) Θ) ++
      (ihs ++ liftTele nC (args.length - 1 - i) ((d.argTypes args).take (i + 1))) ++
      (liftTele nC 0 Pre ++ (Δ₁ ++ d.params)) =
      liftTele (ihs.length + i + 1) 0 (liftTele nC (args.length - 1 - i) Θ) ++
      (ihs ++ liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params) := by
    simp only [hA_split, List.append_assoc]
  rw [hctx] at h₄ hWf''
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
  have hlooky := henty ▸ Ctx.Lookup.of_getElem _ (ihs.length + i) hposy
  have hvary : Inf E E.rules U true (ihs ++ liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params)
      (bvar (ihs.length + i)) (((pis Θ X).liftN nC (args.length - 1 - i)).liftN
        (ihs.length + i + 1)) := .var hlooky
  have hvaryK := hΓ.lookup hE hlooky
  rw [liftN_pis, liftN_pis, Nat.zero_add, liftTele_length, Nat.add_comm (args.length - 1 - i),
    hXlift] at hvary hvaryK
  obtain ⟨Ty, hyθ, -, hye⟩ := Inf.app_vars hE
    (Θ := liftTele (ihs.length + i + 1) 0 (liftTele nC (args.length - 1 - i) Θ))
    (T := mkApp d.self (varsFrom (Θ.length + (args.length - 1 - i) + nC +
      (ihs.length + i + 1)) d.params.length ++ idx'')) hvary hvaryK rfl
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
  have hrec₁ := hrecT.weakenMid hE Δ₁
  rw [hΔ, List.length_append, hPreLen, liftTele_liftTele' (Nat.zero_le _) (by omega),
    liftTele_append, Nat.zero_add, hPreLen] at hrec₁
  simp only [List.append_assoc] at hrec₁
  have hrec₂ := hrec₁.weakenMid hE (ihs ++ liftTele nC (args.length - 1 - i)
    ((d.argTypes args).take (i + 1)))
  rw [hlen₂, liftTele_length, liftTele_liftTele' (Nat.zero_le _) (by omega), List.map_map,
    hctx] at hrec₂
  obtain ⟨Tc, hmot', hmotK, hce⟩ := IndDecl.kmotive_app hE E.rules_stable E.rules_levelCompat
    hposC hentC hWf'' (s := idx'') (by simp [hidx'', hidx])
    (by rw [show Θ.length + ihs.length + i + 1 + (args.length - 1 - i) + nC - 1 + 1 =
          Θ.length + (args.length - 1 - i) + nC + (ihs.length + i + 1) by omega]
        simpa only [Function.comp_def] using hrec₂)
  rw [show Θ.length + ihs.length + i + 1 + (args.length - 1 - i) + nC - 1 + 1 =
    Θ.length + (args.length - 1 - i) + nC + (ihs.length + i + 1) by omega] at hce
  -- the motive applied to the argument applied to its telescope
  obtain ⟨A₀, B₀, hs, hA₀, hB₀⟩ := stripAnn_eq_pi_of_erase (t := Tc) hce
  obtain ⟨ℓ, hpi⟩ := hmotK.pi_of_stripAnn hs
  obtain ⟨hA₀K, -, -⟩ := hpi.pi_inv
  have hy' : Chk E E.rules U true _ (mkApp (bvar (Θ.length + ihs.length + i)) (varsFrom 0 Θ.length))
      A₀ :=
    hA₀K.chkSub hyθ (.subConv (RuleSet.DefEq.of_erase_eq (by rw [hye, hA₀])))
  have hbody := Bidir.infApp hmot' (hs ▸ RuleSet.DefEq.stripAnn Tc) hpi hy'
  have hbody' : Inf E E.rules U true
      (liftTele (ihs.length + i + 1) 0 (liftTele nC (args.length - 1 - i) Θ) ++
        (ihs ++ liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params))
      (mkApp (bvar (Θ.length + ihs.length + i + 1 + (args.length - 1 - i) + nC - 1))
        (idx'' ++ [mkApp (bvar (Θ.length + ihs.length + i)) (varsFrom 0 Θ.length)]))
      (B₀.inst (ann (mkApp (bvar (Θ.length + ihs.length + i)) (varsFrom 0 Θ.length)) A₀)) := by
    simpa [mkApp_append, mkApp] using hbody
  have hbodyK : KType E E.rules U true
      (liftTele (ihs.length + i + 1) 0 (liftTele nC (args.length - 1 - i) Θ) ++
        (ihs ++ liftTele nC 0 (d.argTypes args) ++ Δ₁ ++ d.params))
      (mkApp (bvar (Θ.length + ihs.length + i + 1 + (args.length - 1 - i) + nC - 1))
        (idx'' ++ [mkApp (bvar (Θ.length + ihs.length + i)) (varsFrom 0 Θ.length)])) :=
    ⟨_, _, hbody', .sort (RuleSet.DefEq.of_erase_eq (by rw [erase_inst, hB₀]; rfl)) hv⟩
  exact KType.pis_sort hWf'' hbodyK

/-- The telescope of induction hypotheses of the arguments `as`, a suffix of the arguments in
application order, is well formed in K₁ over the hypotheses before them (`ihs_wf` in K₁). -/
theorem IndDecl.kihs_wf (hE : E.ClosedTypes) {d : IndDecl} (hv : d.elimLevel.WF U)
    {args : List CtorArg} (hargs : KWfCtx E E.rules U true (d.argTypes args ++ d.params))
    (hrec : d.KRecurTyped E U args)
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1) (hmot : Δ₁[k₀]'(by omega) = d.motiveType) :
    ∀ (as : List CtorArg) (nearlier : Nat) (ihs : Ctx), as = args.reverse.drop nearlier →
    KWfCtx E E.rules U true (ihs ++ liftTele (k₀ + 1) 0 (d.argTypes args) ++ Δ₁ ++ d.params) →
    KWfCtx E E.rules U true (IndDecl.ihTypesFrom (k₀ + 1) as nearlier ihs.length ++ ihs ++
      liftTele (k₀ + 1) 0 (d.argTypes args) ++ Δ₁ ++ d.params)
  | [], _, ihs, _, hΓ => by simpa [IndDecl.ihTypesFrom] using hΓ
  | .plain B :: rest, nearlier, ihs, has, hΓ => by
    have has' : rest = args.reverse.drop (nearlier + 1) := by
      rw [← List.drop_drop, ← has]; rfl
    exact IndDecl.kihs_wf hE hv hargs hrec hΔ hmot rest (nearlier + 1) ihs has' hΓ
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
    have hih := IndDecl.kih_sort hE hv hargs (i := args.length - 1 - nearlier) (by omega) hai
      hrecT hidxlen hΔ hmot hΓ
    rw [show args.length - 1 - (args.length - 1 - nearlier) = nearlier by omega,
      show args.length - 1 - nearlier = rest.length by omega] at hih
    have := IndDecl.kihs_wf hE hv hargs hrec hΔ hmot rest (nearlier + 1) (_ :: ihs) has'
      (.cons hΓ hih)
    simpa [IndDecl.ihTypesFrom, List.append_assoc] using this

/-- A minor premise is a type of K₁ over the earlier minor premises, the motive, and the
parameters (`minorType_sort` in K₁). The type of the constructor is a type of K₁, as the
kernel has checked it. -/
theorem IndDecl.kminorType_sort (hE : E.ClosedTypes) {d : IndDecl} {c : Ctor}
    (hc : E.type? c.name = some (d.nlevels, d.ctorType c))
    (hclw : (d.ctorType c).LevelWF d.nlevels) (hv : d.elimLevel.WF U)
    (hcK : KType E E.rules U true [] (d.ctorType c))
    (hargs : KWfCtx E E.rules U true (d.argTypes c.args ++ d.params))
    (hidx : KArgsTyped E E.rules U true (d.argTypes c.args ++ d.params)
      (liftTele c.args.length 0 d.indices) c.indices)
    (hidxlen : c.indices.length = d.indices.length) (hrec : d.KRecurTyped E U c.args)
    {k₀ : Nat} {Δ₁ : Ctx} (hΔ : Δ₁.length = k₀ + 1) (hmot : Δ₁[k₀]'(by omega) = d.motiveType)
    (hΓ : KWfCtx E E.rules U true (Δ₁ ++ d.params))
    (hls : ∀ l ∈ Level.params d.nlevels, l.WF U) :
    KType E E.rules U true (Δ₁ ++ d.params) (d.minorType c k₀) := by
  set nC := k₀ + 1 with hnC
  set A := d.argTypes c.args with hA
  set m := c.args.length with hm
  -- the arguments, lifted over the entries below them
  have hA' : KWfCtx E E.rules U true (liftTele nC 0 A ++ Δ₁ ++ d.params) := by
    have := KWfCtx.weakenMid hE hΓ hargs
    rwa [hΔ] at this
  -- the induction hypotheses
  have hihs := IndDecl.kihs_wf hE hv hargs hrec hΔ hmot c.args.reverse 0 [] (by simp)
    (by simpa using hA')
  simp only [List.length_nil, List.append_nil] at hihs
  set ihs := IndDecl.ihTypesFrom nC c.args.reverse 0 0 with hihs_def
  have hihs' : KWfCtx E E.rules U true (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params) := by
    simpa only [List.append_assoc] using hihs
  -- the constructor applied to the parameters and the arguments
  have hcT : Inf E E.rules U true [] (const c.name (Level.params d.nlevels))
      (pis (A ++ d.params) (mkApp d.self (varsFrom m d.params.length ++ c.indices))) := by
    have := Bidir.const (E := E) (S := E.rules) (U := U) (k1 := true) (Γ := []) hc
      (Level.params_length _) hls
    rwa [Term.instL_params hclw, IndDecl.ctorType, ← pis_append] at this
  have hcK' : KType E E.rules U true []
      (pis (A ++ d.params) (mkApp d.self (varsFrom m d.params.length ++ c.indices))) := by
    rwa [IndDecl.ctorType, ← pis_append] at hcK
  obtain ⟨Tc, hctor, -, hctore⟩ := Inf.app_vars_mid hE (Θ₂ := A) (Θ₁ := d.params) (Γ := [])
    Δ₁ hcT hcK' rfl
  simp only [List.append_nil, Term.liftN, hΔ] at hctor
  have hAlen : A.length = m := by simp [hA, hm]
  rw [hAlen] at hctor
  rw [hΔ, hAlen] at hctore
  have hctor' := Inf.weakenMany hE ihs hctor
  rw [liftN_mkApp, List.map_append, map_liftN_varsFrom_of_le (Nat.zero_le _),
    map_liftN_varsFrom_of_le (Nat.zero_le _)] at hctor'
  simp only [Term.liftN, Nat.zero_add] at hctor'
  have hctorInf : Inf E E.rules U true (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params)
      (mkApp (const c.name (Level.params d.nlevels))
        (varsFrom (m + nC + ihs.length) d.params.length ++ varsFrom ihs.length m))
      (Tc.liftN ihs.length) := by
    simpa only [List.append_assoc] using hctor'
  have hTe : (Tc.liftN ihs.length).erase = (mkApp d.self (varsFrom (m + nC + ihs.length)
      d.params.length ++ c.indices.map (fun t ↦ (t.liftN nC m).liftN ihs.length 0))).erase := by
    rw [erase_liftN, hctore, ← erase_liftN, liftN_mkApp, liftN_mkApp, List.map_append,
      List.map_append, map_liftN_varsFrom_of_le (Nat.le_refl _),
      map_liftN_varsFrom_of_le (Nat.zero_le _), List.map_map]
    simp only [Term.liftN, IndDecl.self, Function.comp_def]
  -- the motive applied to the lifted result indices
  have hposC : ihs.length + m + k₀ < (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params).length := by
    simp [hΔ, hA]; omega
  have hentC : (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params)[ihs.length + m + k₀]'hposC =
      d.motiveType := by
    rw [List.getElem_append_left (by simp [hΔ, hA]; omega),
      List.getElem_append_right (by simp [hA]; omega),
      getElem_congr_idx (show ihs.length + m + k₀ - (ihs ++ liftTele nC 0 A).length = k₀ by
        simp [hA]; omega), hmot]
  have hidx₁ := hidx.weakenMid hE Δ₁
  rw [hΔ, liftTele_liftTele' (Nat.zero_le _) (by omega), hAlen] at hidx₁
  have hidx₂ := hidx₁.weakenMany hE ihs
  rw [liftTele_liftTele' (Nat.zero_le _) (Nat.zero_le _), List.map_map] at hidx₂
  obtain ⟨Tm, hmot', hmotK, hce⟩ := IndDecl.kmotive_app hE E.rules_stable E.rules_levelCompat
    hposC hentC hihs' (s := c.indices.map (fun t ↦ (t.liftN nC m).liftN ihs.length 0))
    (by simp [hidxlen])
    (by rw [show ihs.length + m + k₀ + 1 = m + nC + ihs.length by omega]
        simpa only [List.append_assoc, Function.comp_def] using hidx₂)
  rw [show ihs.length + m + k₀ + 1 = m + nC + ihs.length by omega] at hce
  -- the motive applied to the constructor application
  obtain ⟨A₀, B₀, hs, hA₀, hB₀⟩ := stripAnn_eq_pi_of_erase (t := Tm) hce
  obtain ⟨ℓ, hpi⟩ := hmotK.pi_of_stripAnn hs
  obtain ⟨hA₀K, -, -⟩ := hpi.pi_inv
  have hctor'' : Chk E E.rules U true (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params)
      (mkApp (const c.name (Level.params d.nlevels))
        (varsFrom (m + nC + ihs.length) d.params.length ++ varsFrom ihs.length m)) A₀ :=
    hA₀K.chkSub hctorInf (.subConv (RuleSet.DefEq.of_erase_eq (by rw [hTe, hA₀])))
  have hbody := Bidir.infApp hmot' (hs ▸ RuleSet.DefEq.stripAnn Tm) hpi hctor''
  have hbody' : Inf E E.rules U true (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params)
      (mkApp (bvar (ihs.length + m + k₀))
        (c.indices.map (fun t ↦ (t.liftN nC m).liftN ihs.length 0) ++
          [mkApp (const c.name (Level.params d.nlevels))
            (varsFrom (m + nC + ihs.length) d.params.length ++ varsFrom ihs.length m)]))
      (B₀.inst (ann (mkApp (const c.name (Level.params d.nlevels))
        (varsFrom (m + nC + ihs.length) d.params.length ++ varsFrom ihs.length m)) A₀)) := by
    simpa [mkApp_append, mkApp] using hbody
  have hbodyK : KType E E.rules U true (ihs ++ liftTele nC 0 A ++ Δ₁ ++ d.params)
      (mkApp (bvar (ihs.length + m + k₀))
        (c.indices.map (fun t ↦ (t.liftN nC m).liftN ihs.length 0) ++
          [mkApp (const c.name (Level.params d.nlevels))
            (varsFrom (ihs.length + m + nC) d.params.length ++ varsFrom ihs.length m)])) := by
    rw [show ihs.length + m + nC = m + nC + ihs.length by omega]
    exact ⟨_, _, hbody', .sort (RuleSet.DefEq.of_erase_eq (by rw [erase_inst, hB₀]; rfl)) hv⟩
  have h₁ := KType.pis_sort (Θ := ihs) (by simpa [List.append_assoc] using hihs)
    (by simpa [List.append_assoc] using hbodyK)
  have h₂ := KType.pis_sort (Θ := liftTele nC 0 A)
    (by simpa [List.append_assoc] using hA') (by simpa [List.append_assoc] using h₁)
  simpa [IndDecl.minorType] using h₂

/-! ### The type of the recursor -/

/-- The type of the recursor is a type of K₁ in every environment `E₂` that extends the
environment of the family and declares the constructors, from the typing of the family in K₁
and the kernel's check of the constructors (`recType_sort` in K₁). The recursor itself need not
be declared in `E₂`. -/
theorem IndDecl.krecType_sort_of {E E₂ : Env} {d : IndDecl} (hE : E.ClosedTypes)
    (hfresh : ∀ c ∈ d.names, E.find? c = none)
    (hfam : KType E E.rules d.nlevels true [] d.familyType)
    (hctors : ∀ c ∈ d.ctors, d.KCtorTyped (d.withFamily E) c) (hE₂ : E₂.ClosedTypes)
    (hT₂ : ∀ c x, (d.withFamily E).type? c = some x → E₂.type? c = some x)
    (hR₂ : ∀ {t u}, (d.withFamily E).rules.R t u → E₂.rules.R t u)
    (hK₂ : (d.withFamily E).KGLe E₂ E₂.rules)
    (hC₂ : ∀ c ∈ d.ctors, E₂.type? c.name = some (d.nlevels, d.ctorType c)) :
    KType E₂ E₂.rules d.recLevels true [] d.recType := by
  obtain ⟨ℓF, hF⟩ := hfam.sound_sort hE E.rules_stable E.rules_levelCompat .empty
  have hFc : ClosedN d.familyType 0 := (hF.closed hE).1
  have hE' : (d.withFamily E).ClosedTypes := IndDecl.withFamily_closedTypes hE hFc
  have hU : d.nlevels ≤ d.recLevels := Nat.le_add_right _ _
  have hls : ∀ l ∈ Level.params d.nlevels, l.WF d.recLevels :=
    fun l hl ↦ (Level.params_wf _ l hl).mono hU
  have hFlw : d.familyType.LevelWF d.nlevels := hF.levelWF.1
  have hfam' : KType (d.withFamily E) (d.withFamily E).rules d.nlevels true [] d.familyType :=
    hfam.env_weakening
  have hF₁ : KType E₂ E₂.rules d.recLevels true [] d.familyType :=
    (hfam'.mono' hT₂ hR₂ hK₂).monoU hU
  have hD' : (d.withFamily E).type? d.name = some (d.nlevels, d.familyType) := by
    unfold Env.type? IndDecl.withFamily
    rw [Env.find?_append_singleton_new (hfresh _ (by simp [IndDecl.names]))
      (by simp [Decl.names])]
    simp [Decl.typeOf?]
  have hD₁ : E₂.type? d.name = some (d.nlevels, d.familyType) := hT₂ _ _ hD'
  -- the telescopes of the family
  have hFpis : KType E₂ E₂.rules d.recLevels true []
      (pis (d.indices ++ d.params) (sort d.level)) := by
    rw [pis_append]; exact hF₁
  obtain ⟨hPI, hsortK⟩ := KType.pis_inv .nil hFpis
  rw [List.append_nil] at hPI hsortK
  have hP : KWfCtx E₂ E₂.rules d.recLevels true d.params := by
    have := hPI.drop d.indices.length
    rwa [List.drop_left] at this
  have hv := d.elimLevel_wf
  have hlv : d.level.WF d.recLevels := by
    obtain ⟨D, ℓ, hD, _⟩ := hsortK
    exact hD.sort_inv.1
  -- the family at its level parameters
  have hDty : Inf E₂ E₂.rules d.recLevels true []
      d.self (pis (d.indices ++ d.params) (sort d.level)) := by
    have := Bidir.const (E := E₂) (S := E₂.rules) (U := d.recLevels) (k1 := true) (Γ := [])
      hD₁ (Level.params_length _) hls
    rwa [Term.instL_params hFlw, IndDecl.familyType, ← pis_append] at this
  -- the motive type
  have hDpi : KType E₂ E₂.rules d.recLevels true (d.indices ++ d.params)
      (mkApp d.self (varsFrom d.indices.length d.params.length ++
        varsFrom 0 d.indices.length)) := by
    obtain ⟨T', hT', -, hTe⟩ :=
      Inf.app_vars hE₂ (Θ := d.indices ++ d.params) (Γ := []) hDty hFpis rfl
    rw [List.append_nil, List.length_append, Nat.add_comm, varsFrom_add, Nat.zero_add] at hT'
    have hT'' : Inf E₂ E₂.rules d.recLevels true (d.indices ++ d.params)
        (mkApp d.self (varsFrom d.indices.length d.params.length ++
          varsFrom 0 d.indices.length)) T' := by
      simpa [IndDecl.self, Term.liftN] using hT'
    exact ⟨_, _, hT'', .sort (RuleSet.DefEq.of_erase_eq (by rw [hTe])) hlv⟩
  have hMsort : KType E₂ E₂.rules d.recLevels true d.params d.motiveType :=
    KType.pis_sort hPI (hDpi.pi (KType.sort hv))
  have hΓ₀ : KWfCtx E₂ E₂.rules d.recLevels true (d.motiveType :: d.params) := .cons hP hMsort
  -- the constructors, over the extended environment
  have hC₁ : ∀ c ∈ d.ctors, d.KCtorTyped E₂ c := fun c hc ↦
    IndDecl.KCtorTyped.mono d hT₂ hR₂ hK₂ (hctors c hc)
  have hcK₀ : ∀ c ∈ d.ctors,
      KType (d.withFamily E) (d.withFamily E).rules d.nlevels true [] (d.ctorType c) := by
    intro c hc
    have hP' : KWfCtx (d.withFamily E) (d.withFamily E).rules d.nlevels true d.params := by
      have := (hctors c hc).args.drop (d.argTypes c.args).length
      rwa [List.drop_left] at this
    exact KType.pis_sort (Θ := d.params) (Γ := []) (by simpa using hP')
      (by simpa using (hctors c hc).ctorType_ktype hE' hD' hFlw hfam')
  have hclw : ∀ c ∈ d.ctors, (d.ctorType c).LevelWF d.nlevels := by
    intro c hc
    obtain ⟨m, hm⟩ := KType.sound_sort hE' (Env.rules_stable _) (Env.rules_levelCompat _) .empty
      (hcK₀ c hc)
    exact hm.levelWF.1
  have hcK : ∀ c ∈ d.ctors,
      KType E₂ E₂.rules d.recLevels true [] (d.ctorType c) :=
    fun c hc ↦ ((hcK₀ c hc).mono' hT₂ hR₂ hK₂).monoU hU
  -- the minor premises, by induction over the constructors
  have hminors : ∀ (cs pre : List Ctor), d.ctors = pre ++ cs →
      KWfCtx E₂ E₂.rules d.recLevels true
        (d.minorsFrom pre 0 ++ d.motiveType :: d.params) →
      KWfCtx E₂ E₂.rules d.recLevels true
        (d.minorsFrom cs pre.length ++ d.minorsFrom pre 0 ++ d.motiveType :: d.params) := by
    intro cs
    induction cs with
    | nil => intro pre _ h; simpa [IndDecl.minorsFrom] using h
    | cons c cs ih =>
      intro pre hpre h
      have hc : c ∈ d.ctors := by rw [hpre]; simp
      have hC := hC₁ c hc
      have hk : (d.minorsFrom pre 0).length = pre.length := d.minorsFrom_length _ _
      have hmin : KType E₂ E₂.rules d.recLevels true
          (d.minorsFrom pre 0 ++ d.motiveType :: d.params) (d.minorType c pre.length) := by
        have := IndDecl.kminorType_sort hE₂ (hC₂ c hc) (hclw c hc) hv
          (hcK c hc) (hC.args.monoU hU) (hC.indices.monoU hU) hC.indices_length
          (fun i hi Θ idx hai ↦
            let ⟨h₁, h₂⟩ := IndDecl.KArgsRecurTyped.get d hC.recur i hi hai
            ⟨h₁.monoU hU, h₂⟩)
          (k₀ := pre.length) (Δ₁ := d.minorsFrom pre 0 ++ [d.motiveType]) (by simp [hk])
          (by rw [List.getElem_append_right (by omega)]; simp [hk])
          (by simpa [List.append_assoc] using h) hls
        simpa [List.append_assoc] using this
      have := ih (pre ++ [c]) (by rw [hpre, List.append_assoc]; rfl)
        (by rw [IndDecl.minorsFrom_append]
            simpa [IndDecl.minorsFrom, List.append_assoc] using KWfCtx.cons h hmin)
      rw [IndDecl.minorsFrom_append] at this
      simpa [IndDecl.minorsFrom, List.append_assoc] using this
  have hΓn : KWfCtx E₂ E₂.rules d.recLevels true
      (d.minorsFrom d.ctors 0 ++ d.motiveType :: d.params) := by
    have := hminors d.ctors [] rfl (by simpa [IndDecl.minorsFrom] using hΓ₀)
    simpa [IndDecl.minorsFrom] using this
  -- the conclusion: the indices, the major premise, and the motive applied to them
  have hΔlen : (d.minorsFrom d.ctors 0 ++ [d.motiveType]).length = d.ctors.length + 1 := by
    simp [d.minorsFrom_length]
  have hΓn' : KWfCtx E₂ E₂.rules d.recLevels true
      ((d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params) := by
    simpa [List.append_assoc] using hΓn
  have hind : KWfCtx E₂ E₂.rules d.recLevels true
      (liftTele (d.ctors.length + 1) 0 d.indices ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++
        d.params) := by
    have := KWfCtx.weakenMid hE₂ hΓn' hPI
    rwa [hΔlen] at this
  have hDpi' : KType E₂ E₂.rules d.recLevels true
      (liftTele (d.ctors.length + 1) 0 d.indices ++ (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++
        d.params)
      (mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
        varsFrom 0 d.indices.length)) := by
    obtain ⟨T', hT', -, hTe⟩ := Inf.app_vars_mid hE₂ (Θ₂ := d.indices) (Θ₁ := d.params)
      (Γ := []) (d.minorsFrom d.ctors 0 ++ [d.motiveType]) hDty hFpis rfl
    rw [hΔlen] at hT'
    have hT'' : Inf E₂ E₂.rules d.recLevels true
        (liftTele (d.ctors.length + 1) 0 d.indices ++
          (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params)
        (mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
          varsFrom 0 d.indices.length)) T' := by
      simpa [IndDecl.self, Term.liftN, Nat.add_assoc] using hT'
    exact ⟨_, _, hT'', .sort (RuleSet.DefEq.of_erase_eq (by rw [hTe]; rfl)) hlv⟩
  have hΓx := KWfCtx.cons hind hDpi'
  have hvars := KArgsTyped.vars_liftTele hE₂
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
  obtain ⟨Tc, hmot', hmotK, hce⟩ := IndDecl.kmotive_app hE₂
    (Env.rules_stable E₂) (Env.rules_levelCompat E₂)
    hposC hentC hΓx (s := varsFrom 1 d.indices.length) (by simp)
    (by rw [show 1 + d.indices.length + d.ctors.length + 1 =
          1 + d.indices.length + (d.ctors.length + 1) by omega]
        simpa [List.append_assoc] using hvars)
  have hx : Inf E₂ E₂.rules d.recLevels true
      (mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
        varsFrom 0 d.indices.length) :: (liftTele (d.ctors.length + 1) 0 d.indices ++
        (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params))
      (bvar 0) (mkApp d.self (varsFrom (1 + d.indices.length + d.ctors.length + 1)
        d.params.length ++ varsFrom 1 d.indices.length)) := by
    have : Inf E₂ E₂.rules d.recLevels true
        (mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
          varsFrom 0 d.indices.length) :: (liftTele (d.ctors.length + 1) 0 d.indices ++
          (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params))
        (bvar 0) ((mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1)
          d.params.length ++ varsFrom 0 d.indices.length)).lift) := .var .zero
    rw [Term.lift, liftN_mkApp, List.map_append, map_liftN_varsFrom_of_le (Nat.zero_le _),
      map_liftN_varsFrom_of_le (Nat.zero_le _), Nat.zero_add,
      show d.indices.length + d.ctors.length + 1 + 1 =
        1 + d.indices.length + d.ctors.length + 1 by omega] at this
    simpa [IndDecl.self, Term.liftN] using this
  obtain ⟨A₀, B₀, hs, hA₀, hB₀⟩ := stripAnn_eq_pi_of_erase (t := Tc) hce
  obtain ⟨ℓ, hpi⟩ := hmotK.pi_of_stripAnn hs
  obtain ⟨hA₀K, -, -⟩ := hpi.pi_inv
  have hxChk := hA₀K.chkSub hx (.subConv (RuleSet.DefEq.of_erase_eq (by rw [hA₀])))
  have hbody := Bidir.infApp hmot' (hs ▸ RuleSet.DefEq.stripAnn Tc) hpi hxChk
  have hCx : Inf E₂ E₂.rules d.recLevels true
      (mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
        varsFrom 0 d.indices.length) :: (liftTele (d.ctors.length + 1) 0 d.indices ++
        (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params))
      (mkApp (bvar (1 + d.indices.length + d.ctors.length))
        (varsFrom 1 d.indices.length ++ [bvar 0])) (B₀.inst (ann (bvar 0) A₀)) := by
    simpa [mkApp_append, mkApp] using hbody
  have hCx' : KType E₂ E₂.rules d.recLevels true
      (mkApp d.self (varsFrom (d.indices.length + d.ctors.length + 1) d.params.length ++
        varsFrom 0 d.indices.length) :: (liftTele (d.ctors.length + 1) 0 d.indices ++
        (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params))
      (mkApp (bvar (1 + d.indices.length + d.ctors.length))
        (varsFrom 1 d.indices.length ++ [bvar 0])) :=
    ⟨_, _, hCx, .sort (RuleSet.DefEq.of_erase_eq (by rw [erase_inst, hB₀]; rfl)) hv⟩
  have htail := hDpi'.pi hCx'
  have h₁ := KType.pis_sort (Θ := liftTele (d.ctors.length + 1) 0 d.indices)
    (Γ := (d.minorsFrom d.ctors 0 ++ [d.motiveType]) ++ d.params)
    (by simpa [List.append_assoc] using hind) (by simpa [List.append_assoc] using htail)
  have h₂ := KType.pis_sort (Θ := d.minorsFrom d.ctors 0)
    (Γ := d.motiveType :: d.params) hΓn (by simpa [List.append_assoc] using h₁)
  have h₃ := hMsort.pi h₂
  have h₄ := KType.pis_sort (Θ := d.params) (Γ := []) (by simpa using hP) (by simpa using h₃)
  simpa [IndDecl.recType] using h₄

/-- The type of the recursor is a type of K₁ over the declaration, from the typing of the
family in K₁ and the kernel's check of the constructors (`recType_sort` in K₁). -/
theorem IndDecl.krecType_sort {E : Env} {d : IndDecl} (hE : E.ClosedTypes)
    (hfresh : ∀ c ∈ d.names, E.find? c = none) (hdist : d.NamesDistinct)
    (hfam : KType E E.rules d.nlevels true [] d.familyType)
    (hctors : ∀ c ∈ d.ctors, d.KCtorTyped (d.withFamily E) c) :
    KType (E ++ [Decl.ind d]) (E ++ [Decl.ind d]).rules d.recLevels true [] d.recType := by
  obtain ⟨ℓF, hF⟩ := hfam.sound_sort hE E.rules_stable E.rules_levelCompat .empty
  exact IndDecl.krecType_sort_of hE hfresh hfam hctors
    (Env.closedTypes_ind hE (IndDecl.closed_of_ktyped hE ⟨ℓF, hF⟩ hctors))
    Env.withFamily_type?_le Env.withFamily_rules_le Env.withFamily_kgLe
    fun c hc ↦ Env.type?_ind_ctor hfresh hdist hc

end Eigenius
