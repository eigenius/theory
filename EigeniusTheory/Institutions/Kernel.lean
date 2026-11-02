module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Set.Finite.Basic
public import EigeniusTheory.TypeTheory.Wellformed
public import EigeniusTheory.TypeTheory.Irrel
public import EigeniusTheory.Institutions.Transport

/-!
# The kernel calculus

Chapter 4, Section 4.3 (`def:inst-kernel-sign`, `def:inst-kernel-sen`, `def:inst-kernel-ent`,
`def:inst-kernel-proofs`, `thm:inst-refl`, `thm:inst-mono`, `thm:inst-trans`,
`thm:inst-ent-trans`, `thm:inst-nat`, `thm:inst-kernel-pc`, `thm:inst-collapse`) and Section 4.4
(`thm:inst-adopt`, `thm:inst-discharge`, `thm:inst-relativise` (a) and (b)).

The kernel type theory of Chapter 2 as a proof calculus. Signatures are the well-formed
environments, with the inclusions `Σ ≤ Σ'`, extension at the end, as the signature morphisms:
the general signature morphisms of `def:inst-kernel-sign` and Lemma `thm:inst-translation` are
not formalized, and for inclusions translation is environment weakening. Sentences are the
closed propositions `Σ; · ⊢ φ : Prop`. With de Bruijn indices the axiom names of a finite
`Γ₀ ⊆ Γ` are the entries of a context listing the sentences of `Γ₀`, and `Γ ⊢_Σ φ` holds when
some term is typed against such a context. Reflexivity is the variable rule, monotonicity is
immediate, transitivity is weakening followed by substitution, and `⊢`-translation is
environment weakening. A witness records its axiom context, its term, and its sentence; `π`
returns the sentence, and its image is the set of theorems. When the signature declares the axiom
of proof irrelevance, two witnesses of one sentence are provably identical in the union of their
axiom contexts, by Rule PI, so the witnesses modulo provable identity are the theorems.
Adoption, discharge, and relativization are the axiom witness, the cut, and the abstraction over
the axiom context.
-/

@[expose] public section

namespace Eigenius

open CategoryTheory Term

/-! ### Signatures and sentences -/

/-- Kernel signatures (`def:inst-kernel-sign`): the well-formed environments, with `Σ ≤ Σ'` when
`Σ'` extends `Σ` at the end. -/
abbrev KSign : Type :=
  {E : Env // Env.WF E}

namespace KSign

instance : Preorder KSign where
  le E E' := E.1 <+: E'.1
  le_refl _ := List.prefix_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂

/-- Typing over a kernel signature, under its rules, with no level parameters in scope. -/
abbrev HasType (E : KSign) (Γ : Ctx) (a A : Term) : Prop :=
  Eigenius.HasType E.1 E.1.rules 0 Γ a A

/-- Context formation over a kernel signature. -/
abbrev WfCtx (E : KSign) (Γ : Ctx) : Prop :=
  Eigenius.WfCtx E.1 E.1.rules 0 Γ

/-- Environment weakening along an inclusion of signatures. -/
theorem derivable_mono {E E' : KSign} (h : E ≤ E') {j : Judgment}
    (hj : Derivable E.1 E.1.rules 0 j) : Derivable E'.1 E'.1.rules 0 j := by
  obtain ⟨ext, hext⟩ := h
  have := hj.env_weakening (E' := ext)
  rwa [hext] at this

/-- A closed judgment over the empty context holds over every well-formed context: the lifts
are the identity on closed terms. -/
theorem HasType.weaken_closed {E : KSign} {Γ : Ctx} (hΓ : E.WfCtx Γ) {a A : Term}
    (ha : E.HasType [] a A) : E.HasType Γ a A := by
  have hE := E.2.closedTypes
  have h : Eigenius.HasType E.1 E.1.rules 0 (Γ ++ []) (a.liftN Γ.length) (A.liftN Γ.length) :=
    Eigenius.HasType.weakenMany hE Γ (by simpa using hΓ) ha
  obtain ⟨hac, hAc⟩ := Eigenius.HasType.closedN hE ha
  rwa [List.append_nil, hac.liftN_eq (j := 0) (Nat.le_refl _),
    hAc.liftN_eq (j := 0) (Nat.le_refl _)] at h

end KSign

/-- Kernel sentences over `Σ` (`def:inst-kernel-sen`): the propositions `Σ; · ⊢ φ : Prop`, closed
in variables and in level parameters by the judgment. -/
abbrev KSen (E : KSign) : Type :=
  {φ : Term // E.HasType [] φ (sort .zero)}

namespace KSen

/-- A sentence is closed. -/
theorem closed {E : KSign} (φ : KSen E) : φ.1.Closed :=
  (Eigenius.HasType.closedN E.2.closedTypes φ.2).1

/-- The translation of a sentence along an inclusion, `Sen(σ) = σ̂`, the identity on the term. -/
def map {E E' : KSign} (h : E ≤ E') (φ : KSen E) : KSen E' :=
  ⟨φ.1, KSign.derivable_mono h φ.2⟩

end KSen

/-- The sentence functor `Sen_K` (`def:inst-kernel-sen`), given directly so that `KSenF.obj E`
is `KSen E` by reducible unfolding. -/
abbrev KSenF : KSign ⥤ Type where
  obj := KSen
  map f := ↾(KSen.map (leOfHom f))
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-! ### Axiom contexts and entailment -/

/-- The axiom context `ax Γ₀` of a list of sentences: one declaration per sentence, the axiom
names being the de Bruijn indices. -/
def axCtx {E : KSign} (L : List (KSen E)) : Ctx :=
  L.map Subtype.val

theorem axCtx_append {E : KSign} (L M : List (KSen E)) : axCtx (L ++ M) = axCtx L ++ axCtx M :=
  List.map_append ..

theorem axCtx_length {E : KSign} (L : List (KSen E)) : (axCtx L).length = L.length :=
  List.length_map ..

/-- The entries of an axiom context are closed. -/
theorem axCtx_closed {E : KSign} (L : List (KSen E)) : ∀ B ∈ axCtx L, B.Closed := by
  intro B hB
  obtain ⟨φ, -, rfl⟩ := List.mem_map.mp hB
  exact KSen.closed φ

/-- Translation leaves an axiom context unchanged. -/
theorem axCtx_map {E E' : KSign} (h : E ≤ E') (L : List (KSen E)) :
    axCtx (L.map (KSen.map h)) = axCtx L := by
  unfold axCtx
  rw [List.map_map]
  rfl

/-- An axiom context is well formed: each entry is a closed proposition. -/
theorem KSign.WfCtx.axCtx {E : KSign} : ∀ L : List (KSen E), E.WfCtx (axCtx L)
  | [] => .empty
  | φ :: L => .ext (KSign.HasType.weaken_closed (KSign.WfCtx.axCtx L) φ.2)

/-- Lifting a telescope of closed entries is the identity. -/
theorem liftTele_eq_of_closed {n k : Nat} :
    ∀ {Θ : Ctx}, (∀ B ∈ Θ, B.Closed) → liftTele n k Θ = Θ
  | [], _ => rfl
  | B :: Θ, h => by
    rw [liftTele_cons, (h B (List.mem_cons_self ..)).liftN_eq (Nat.zero_le _),
      liftTele_eq_of_closed fun B' hB' ↦ h B' (List.mem_cons_of_mem _ hB')]

/-- Weakening below an axiom context: a judgment over `ax L` holds over `ax L ++ Δ`, with the
terms unchanged, since they are closed under `ax L`. -/
theorem KSign.HasType.weaken_bot {E : KSign} {L : List (KSen E)} {Δ : Ctx} {a A : Term}
    (h : E.HasType (axCtx L) a A) (hΔ : E.WfCtx Δ) : E.HasType (axCtx L ++ Δ) a A := by
  have hE := E.2.closedTypes
  have h' := Eigenius.HasType.weakenMid hE (Θ := axCtx L) (Γ := []) (Δ := Δ) (a := a) (A := A)
    (by simpa using h) (by simpa using hΔ)
  obtain ⟨hac, hAc⟩ := Eigenius.HasType.closedN hE h
  rw [liftTele_eq_of_closed (axCtx_closed L), List.append_nil, hac.liftN_eq (Nat.le_refl _),
    hAc.liftN_eq (Nat.le_refl _)] at h'
  exact h'

/-- Kernel entailment (`def:inst-kernel-ent`): `Γ ⊢_Σ φ` iff some finite `Γ₀ ⊆ Γ`, listed, and
some term `t` have `Σ; ax Γ₀ ⊢ t : φ`. -/
def KEnt (E : KSign) (Γ : Set (KSen E)) (φ : KSen E) : Prop :=
  ∃ (L : List (KSen E)) (t : Term), (∀ χ ∈ L, χ ∈ Γ) ∧ E.HasType (axCtx L) t φ.1

namespace KEnt

/-- Lemma `thm:inst-refl`: `{φ} ⊢ φ`, by the variable rule. -/
theorem refl (E : KSign) (φ : KSen E) : KEnt E {φ} φ := by
  refine ⟨[φ], bvar 0, fun χ hχ ↦ by simpa using hχ, ?_⟩
  have := Derivable.var (KSign.WfCtx.axCtx [φ]) (Ctx.Lookup.zero (Γ := []) (A := φ.1))
  rwa [(KSen.closed φ).lift_eq] at this

/-- Lemma `thm:inst-mono`. -/
theorem mono {E : KSign} {Γ Γ' : Set (KSen E)} {φ : KSen E} (h : KEnt E Γ φ) (hΓ : Γ ⊆ Γ') :
    KEnt E Γ' φ :=
  let ⟨L, t, hL, ht⟩ := h
  ⟨L, t, fun χ hχ ↦ hΓ (hL χ hχ), ht⟩

/-- Lemma `thm:inst-ent-trans`: `⊢`-translation along an inclusion is environment weakening. -/
theorem translation {E E' : KSign} (f : E ≤ E') {Γ : Set (KSen E)} {φ : KSen E}
    (h : KEnt E Γ φ) : KEnt E' (KSen.map f '' Γ) (KSen.map f φ) := by
  obtain ⟨L, t, hL, ht⟩ := h
  refine ⟨L.map (KSen.map f), t, ?_, ?_⟩
  · intro χ hχ
    obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp hχ
    exact ⟨χ', hL χ' hχ', rfl⟩
  · rw [axCtx_map]
    exact KSign.derivable_mono f ht

/-- Cut is substitution (Lemma `thm:inst-trans`): a term over `ax (L ++ M)` whose hypotheses in
`L` are each provable over an axiom context within `Γ` yields, by weakening and substitution, a
term over an axiom context within `Γ`, provided `M` lies in `Γ`. -/
theorem cut {E : KSign} {Γ : Set (KSen E)} {ψ : KSen E} :
    ∀ (L M : List (KSen E)) (t : Term), (∀ χ ∈ M, χ ∈ Γ) → E.HasType (axCtx (L ++ M)) t ψ.1 →
    (∀ χ ∈ L, ∃ (Lχ : List (KSen E)) (tχ : Term),
      (∀ χ' ∈ Lχ, χ' ∈ Γ) ∧ E.HasType (axCtx Lχ) tχ χ.1) →
    ∃ (M' : List (KSen E)) (s : Term), (∀ χ ∈ M', χ ∈ Γ) ∧ E.HasType (axCtx M') s ψ.1
  | [], M, t, hM, ht, _ => ⟨M, t, hM, by simpa using ht⟩
  | χ :: L, M, t, hM, ht, hL => by
    obtain ⟨Lχ, tχ, hLχ, htχ⟩ := hL χ (List.mem_cons_self ..)
    have hE := E.2.closedTypes
    have ht' : E.HasType (axCtx (χ :: (L ++ (M ++ Lχ)))) t ψ.1 := by
      have := KSign.HasType.weaken_bot (L := χ :: (L ++ M)) ht (KSign.WfCtx.axCtx Lχ)
      simpa [axCtx, List.map_append, List.append_assoc] using this
    have htχ' : E.HasType (axCtx (L ++ (M ++ Lχ))) (tχ.liftN (axCtx (L ++ M)).length) χ.1 := by
      have hwf : E.WfCtx (axCtx (L ++ M) ++ axCtx Lχ) := by
        rw [← axCtx_append, List.append_assoc]
        exact KSign.WfCtx.axCtx _
      have := Eigenius.HasType.weakenMany hE (axCtx (L ++ M)) hwf htχ
      rw [(KSen.closed χ).liftN_eq (Nat.zero_le _), ← axCtx_append, List.append_assoc] at this
      exact this
    have hcut := Eigenius.HasType.subst₀ hE ht' htχ'
    rw [(KSen.closed ψ).instN_eq (Nat.zero_le _)] at hcut
    exact cut L (M ++ Lχ) _
      (fun χ' hχ' ↦ (List.mem_append.mp hχ').elim (hM χ') (hLχ χ')) hcut
      (fun χ' hχ' ↦ hL χ' (List.mem_cons_of_mem _ hχ'))

/-- Lemma `thm:inst-trans`: transitivity. -/
theorem trans {E : KSign} {Γ Δ : Set (KSen E)} {ψ : KSen E} (hΔ : ∀ φ ∈ Δ, KEnt E Γ φ)
    (h : KEnt E (Γ ∪ Δ) ψ) : KEnt E Γ ψ := by
  obtain ⟨L, t, hL, ht⟩ := h
  have hprem : ∀ χ ∈ L, ∃ (Lχ : List (KSen E)) (tχ : Term),
      (∀ χ' ∈ Lχ, χ' ∈ Γ) ∧ E.HasType (axCtx Lχ) tχ χ.1 := by
    intro χ hχ
    rcases hL χ hχ with hΓ | hΔ'
    · obtain ⟨Lχ, tχ, h1, h2⟩ := KEnt.refl E χ
      exact ⟨Lχ, tχ, fun χ' hχ' ↦ by rw [Set.mem_singleton_iff.mp (h1 χ' hχ')]; exact hΓ, h2⟩
    · exact hΔ χ hΔ'
  obtain ⟨M', s, hM', hs⟩ := KEnt.cut L [] t (fun _ h ↦ by simp at h) (by simpa using ht) hprem
  exact ⟨M', s, hM', hs⟩

/-- Compactness (Theorem `thm:inst-kernel-pc`): a finite subset suffices, by definition. -/
theorem compact {E : KSign} {Γ : Set (KSen E)} {φ : KSen E} (h : KEnt E Γ φ) :
    ∃ Γ₀ ⊆ Γ, Γ₀.Finite ∧ KEnt E Γ₀ φ :=
  let ⟨L, t, hL, ht⟩ := h
  ⟨{χ | χ ∈ L}, hL, List.finite_toSet L, L, t, fun _ h ↦ h, ht⟩

end KEnt

/-- The kernel entailment system (Lemmas `thm:inst-refl` to `thm:inst-ent-trans`). -/
def KEntSystem : EntailmentSystem KSign where
  Sen := KSenF
  Ent := KEnt
  refl := KEnt.refl
  mono _ _ _ _ h hΓ := KEnt.mono h hΓ
  trans _ _ _ _ hΔ h := KEnt.trans hΔ h
  translation H _ _ h := KEnt.translation (leOfHom H) h

/-! ### Witnesses -/

/-- A kernel witness in `T = (Σ, Γ)` (`def:inst-kernel-proofs`): a term with the sentence it
proves and the finite axiom context `Γ₀ ⊆ Γ` over which `Σ; ax Γ₀ ⊢ t : φ`. -/
@[ext]
structure KWitness (T : Theory KSenF) where
  /-- The axiom context `Γ₀ ⊆ Γ`. -/
  ctx : List (KSen T.sig)
  /-- The term. -/
  term : Term
  /-- The sentence proved. -/
  sen : KSen T.sig
  /-- `Γ₀ ⊆ Γ`. -/
  ctx_subset : ∀ χ ∈ ctx, χ ∈ T.ax
  /-- `Σ; ax Γ₀ ⊢ t : φ`. -/
  typed : T.sig.HasType (axCtx ctx) term sen.1

namespace KWitness

/-- `P_K(H)` for an axiom-preserving `H` (`def:inst-kernel-proofs`): the axiom context is
translated, the term is unchanged. -/
def map {T T' : Theory KSenF} (H : T ⟶ T') (w : KWitness T) : KWitness T' where
  ctx := w.ctx.map (KSen.map (leOfHom H.toHom))
  term := w.term
  sen := KSen.map (leOfHom H.toHom) w.sen
  ctx_subset χ hχ := by
    obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp hχ
    exact H.ax_subset ⟨χ', w.ctx_subset χ' hχ', rfl⟩
  typed := by
    rw [axCtx_map]
    exact KSign.derivable_mono (leOfHom H.toHom) w.typed

/-- The witness `(ax_φ, φ)` of an axiom `φ ∈ Γ` (Section `sec:inst-axioms`,
Proposition `thm:inst-adopt`). -/
def ofAxiom (T : Theory KSenF) (φ : KSen T.sig) (hφ : φ ∈ T.ax) : KWitness T where
  ctx := [φ]
  term := bvar 0
  sen := φ
  ctx_subset χ hχ := by
    rw [List.mem_singleton] at hχ
    exact hχ ▸ hφ
  typed := by
    have := Derivable.var (KSign.WfCtx.axCtx [φ]) (Ctx.Lookup.zero (Γ := []) (A := φ.1))
    rwa [(KSen.closed φ).lift_eq] at this

/-- `P_K(1) = 1`. -/
theorem map_id (T : Theory KSenF) (w : KWitness T) : KWitness.map (𝟙 T) w = w :=
  KWitness.ext ((List.map_congr_left fun _ _ ↦ rfl).trans (List.map_id _)) rfl rfl

/-- `P_K(H ≫ H') = P_K(H) ≫ P_K(H')`. -/
theorem map_comp {T T' T'' : Theory KSenF} (H : T ⟶ T') (H' : T' ⟶ T'') (w : KWitness T) :
    KWitness.map (H ≫ H') w = KWitness.map H' (KWitness.map H w) := by
  refine KWitness.ext ?_ rfl rfl
  show w.ctx.map _ = (w.ctx.map _).map _
  rw [List.map_map]
  rfl

end KWitness

/-- `proofs_K = Pr ∘ P_K` on `Th₀` (`def:inst-kernel-proofs`, Lemma `thm:inst-nat`), given
directly so that `KProofs.obj T` is `KWitness T` by reducible unfolding. -/
abbrev KProofs : Theory KSenF ⥤ Type where
  obj := KWitness
  map H := ↾(KWitness.map H)
  map_id T := ConcreteCategory.hom_ext _ _ (KWitness.map_id T)
  map_comp H H' := ConcreteCategory.hom_ext _ _ (KWitness.map_comp H H')

/-- `π_T(t, φ) = φ` (`def:inst-kernel-proofs`), natural by construction (Lemma `thm:inst-nat`). -/
def KPi : KProofs ⟶ Theory.sentences KSenF where
  app _ := ↾fun w ↦ w.sen
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- Theorem `thm:inst-kernel-pc`, for inclusions of environments: the kernel is a proof
calculus; the image of `π_T` is the set of theorems of `T`. -/
def KCalc : ProofCalculus KSign where
  Sen := KSenF
  Ent := KEnt
  refl := KEnt.refl
  mono _ _ _ _ h hΓ := KEnt.mono h hΓ
  trans _ _ _ _ hΔ h := KEnt.trans hΔ h
  translation H _ _ h := KEnt.translation (leOfHom H) h
  Struct := Type
  P := KProofs
  Pr := 𝟭 Type
  π := KPi
  range_π T := by
    ext φ
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.ctx, w.term, w.ctx_subset, w.typed⟩
    · intro h
      obtain ⟨L, t, hL, ht⟩ := (h : KEnt T.sig T.ax φ)
      exact ⟨⟨L, t, φ, hL, ht⟩, rfl⟩

/-- The entailment system of the kernel calculus is `KEntSystem`. -/
theorem KCalc_toEntailmentSystem : KCalc.toEntailmentSystem = KEntSystem :=
  rfl

/-! ### Proof irrelevance and the collapse of the witness level -/

namespace KWitness

/-- Proposition `thm:inst-collapse`: when the signature declares the axiom of proof
irrelevance, two witnesses of one sentence are provably identical in the union of their axiom
contexts, by weakening and Rule PI. -/
theorem proofIrrel {T : Theory KSenF} (hc : T.sig.1.type? irrelName = some (0, irrelType))
    (w w' : KWitness T) (h : w.sen = w'.sen) :
    T.sig.HasType (axCtx (w.ctx ++ w'.ctx))
      (irrelTm w.sen.1 w.term (w'.term.liftN w.ctx.length))
      (ident w.sen.1 w.term (w'.term.liftN w.ctx.length)) := by
  have hE := T.sig.2.closedTypes
  have hΓ : T.sig.WfCtx (axCtx (w.ctx ++ w'.ctx)) := KSign.WfCtx.axCtx _
  have h1 : T.sig.HasType (axCtx (w.ctx ++ w'.ctx)) w.term w.sen.1 := by
    have := KSign.HasType.weaken_bot w.typed (KSign.WfCtx.axCtx w'.ctx)
    rwa [← axCtx_append] at this
  have h2 : T.sig.HasType (axCtx (w.ctx ++ w'.ctx)) (w'.term.liftN w.ctx.length) w.sen.1 := by
    have hwf : T.sig.WfCtx (axCtx w.ctx ++ axCtx w'.ctx) := by
      rw [← axCtx_append]
      exact hΓ
    have := Eigenius.HasType.weakenMany hE (axCtx w.ctx) hwf w'.typed
    rw [← axCtx_append, axCtx_length, (KSen.closed w'.sen).liftN_eq (Nat.zero_le _), ← h] at this
    exact this
  exact HasType.irrel hc (KSign.HasType.weaken_closed hΓ w.sen.2) h1 h2

/-- Provable identity of witnesses (`thm:inst-collapse`): `(t, φ) ∼ (t', φ)` when some `e` proves
`Id φ t t'` over the union of their axiom contexts. -/
def Equiv {T : Theory KSenF} (w w' : KWitness T) : Prop :=
  w.sen = w'.sen ∧ ∃ e : Term, T.sig.HasType (axCtx (w.ctx ++ w'.ctx)) e
    (ident w.sen.1 w.term (w'.term.liftN w.ctx.length))

/-- Proposition `thm:inst-collapse`: when the signature declares the axiom of proof
irrelevance, provable identity is equality of the sentences, so `π` is injective on the
quotient. -/
theorem equiv_iff {T : Theory KSenF} (hc : T.sig.1.type? irrelName = some (0, irrelType))
    (w w' : KWitness T) : w.Equiv w' ↔ w.sen = w'.sen :=
  ⟨And.left, fun h ↦ ⟨h, _, proofIrrel hc w w' h⟩⟩

/-- Proposition `thm:inst-collapse`: when the signature declares the axiom of proof
irrelevance, the witnesses of `T` modulo provable identity are the theorems of `T`, which is
`ent(K)^♮` at `T`. -/
noncomputable def quotEquiv (T : Theory KSenF)
    (hc : T.sig.1.type? irrelName = some (0, irrelType)) :
    Quot (Equiv (T := T)) ≃ {φ : KSen T.sig // KEnt T.sig T.ax φ} where
  toFun := Quot.lift (fun w ↦ ⟨w.sen, w.ctx, w.term, w.ctx_subset, w.typed⟩)
    fun _ _ h ↦ Subtype.ext h.1
  invFun φ := Quot.mk _ ⟨φ.2.choose, φ.2.choose_spec.choose, φ.1,
    φ.2.choose_spec.choose_spec.1, φ.2.choose_spec.choose_spec.2⟩
  left_inv := by
    rintro ⟨w⟩
    exact Quot.sound ((equiv_iff hc _ _).mpr rfl)
  right_inv _ := Subtype.ext rfl

end KWitness

/-! ### Axiom policies: adoption, discharge, relativization -/

namespace KWitness

/-- Proposition `thm:inst-adopt`, the axiom witnesses: `π` of the axiom witness of `φ` is `φ`, so
the assignment `(ax_φ, φ) ↦ (ax_{α(φ)}, α(φ))` satisfies the transport invariant. -/
theorem π_ofAxiom (T : Theory KSenF) (φ : KSen T.sig) (hφ : φ ∈ T.ax) :
    KPi.app T (ofAxiom T φ hφ) = φ :=
  rfl

/-- Proposition `thm:inst-discharge`, for the kernel: a witness in `(Σ, Γ)` and a discharge, a
witness in `(Σ, Γ'')` of each of its axioms, give a witness in `(Σ, Γ'')` of the same sentence,
by weakening and substitution (Lemma `thm:inst-trans`). -/
theorem discharge {E : KSign} {Γ Γ'' : Set (KSen E)} (w : KWitness ⟨E, Γ⟩)
    (d : ∀ χ ∈ w.ctx, KWitness ⟨E, Γ''⟩) (hd : ∀ χ hχ, (d χ hχ).sen = χ) :
    ∃ w' : KWitness ⟨E, Γ''⟩, w'.sen = w.sen := by
  obtain ⟨M', s, hM', hs⟩ := KEnt.cut (Γ := Γ'') (ψ := w.sen) w.ctx [] w.term
    (fun _ h ↦ by simp at h) (by simpa using w.typed)
    (fun χ hχ ↦ ⟨(d χ hχ).ctx, (d χ hχ).term, (d χ hχ).ctx_subset, by
      have := (d χ hχ).typed
      rw [hd χ hχ] at this
      exact this⟩)
  exact ⟨⟨M', s, w.sen, hM', hs⟩, rfl⟩

end KWitness

/-- `imax 0 0` is below `0` in the order of cumulativity: the universe of an implication between
propositions is `Prop`. -/
theorem Level.imax_zero_zero_le : (Level.imax .zero .zero).CumLe Level.zero :=
  Level.CumLe.of_equiv (Level.imax_zero _)

/-- Abstraction over a telescope (Proposition `thm:inst-relativise` (a), `thm:inst-cut-redex`):
`λ Θ. t : Π Θ. T` over the context below the telescope. -/
theorem KSign.HasType.lams {E : KSign} :
    ∀ (Θ Γ : Ctx) {t T : Term}, E.HasType (Θ ++ Γ) t T → E.HasType Γ (lams Θ t) (pis Θ T)
  | [], _, _, _, h => by simpa using h
  | A :: Θ, Γ, t, T, h => by
    rw [lams_cons, pis_cons]
    exact KSign.HasType.lams Θ Γ (Derivable.piI (by simpa using h))

/-- `Π Θ. P` is a proposition when `Θ` consists of closed propositions and `P` is a proposition
under it: `imax 0 0 ≤ 0` by cumulativity. -/
theorem KSign.HasType.pis_prop {E : KSign} :
    ∀ (Θ Γ : Ctx) {P : Term}, (∀ B ∈ Θ, E.HasType [] B (sort .zero)) →
    E.HasType (Θ ++ Γ) P (sort .zero) → E.HasType Γ (pis Θ P) (sort .zero)
  | [], _, _, _, h => by simpa using h
  | A :: Θ, Γ, P, hΘ, h => by
    rw [pis_cons]
    have hΓ : E.WfCtx (Θ ++ Γ) := (Eigenius.HasType.wfCtx h).tail
    have hA : E.HasType (Θ ++ Γ) A (sort .zero) :=
      KSign.HasType.weaken_closed hΓ (hΘ A (List.mem_cons_self ..))
    have hpi := Derivable.piF hA (by simpa using h)
    refine KSign.HasType.pis_prop Θ Γ (fun B hB ↦ hΘ B (List.mem_cons_of_mem _ hB)) ?_
    exact Derivable.sub hpi (Derivable.subCum hΓ Level.imax_zero_zero_le ⟨trivial, trivial⟩ trivial)
      (Derivable.sort hΓ trivial)

/-- `α_rel(ψ) = Γ₀ ⇒ ψ`: the relativized sentence (Proposition `thm:inst-relativise`). -/
def KSen.pis {E : KSign} (L : List (KSen E)) (ψ : KSen E) : KSen E :=
  ⟨Term.pis (axCtx L) ψ.1, KSign.HasType.pis_prop (axCtx L) []
    (fun B hB ↦ by obtain ⟨φ, -, rfl⟩ := List.mem_map.mp hB; exact φ.2)
    (by simpa using KSign.HasType.weaken_closed (KSign.WfCtx.axCtx L) ψ.2)⟩

/-- Proposition `thm:inst-relativise` (a) and (b): the witness `ρ(t, ψ) = (λ Γ₀. t, Γ₀ ⇒ ψ)` in
the axiom-free theory, whose `π`-image is `α_rel(ψ)`. The naturality (c) and the entailment
condition (d) are not stated. -/
def KWitness.relativize {E : KSign} {Γ : Set (KSen E)} (w : KWitness ⟨E, Γ⟩) :
    KWitness ⟨E, ∅⟩ where
  ctx := []
  term := lams (axCtx w.ctx) w.term
  sen := KSen.pis w.ctx w.sen
  ctx_subset _ h := by simp at h
  typed := KSign.HasType.lams (axCtx w.ctx) [] (by simpa using w.typed)

/-- `π(ρ(t, ψ)) = α_rel(ψ)`. -/
theorem KWitness.sen_relativize {E : KSign} {Γ : Set (KSen E)} (w : KWitness ⟨E, Γ⟩) :
    w.relativize.sen = KSen.pis w.ctx w.sen :=
  rfl

end Eigenius
