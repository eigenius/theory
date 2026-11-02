module

public import EigeniusTheory.Institutions.KernelCalcC
public import EigeniusTheory.Institutions.Transport

/-!
# Axiom policies along signature morphisms

Chapter 4, Section 4.4 (`thm:inst-adopt`, `thm:inst-discharge`, `thm:inst-relativise`), into the
kernel calculus over `Sign_K` (`KCalcC`).

Adoption is Lemma `thm:inst-invariant` for an α-plain extension
(`ProofCalculusMap.ofTransportPlain`) with `KCalcC` as the target; with canonical axiom names the
axiom witness `(ax_φ, φ)` is `KWitnessC.ofAxiom`. Discharge and relativization rest on one
operation, the simultaneous substitution of terms over a common axiom context for the variables
of another (`Term.substAx`, `KSign.HasType.substAx`), which commutes with `σ̂`
(`Term.mapC_substAx`).

Discharge substitutes for each axiom of a witness the term of its discharge, a witness of the
axiom in the target theory, over the concatenation of their axiom contexts
(`KWitnessC.discharge`); the discharge is indexed by the translated axioms, so that two source
axioms with one translation have one discharge. It commutes with translation when the discharge
does (`KWitnessC.map_discharge`), so on a category of theories with functorial target theories
and a natural discharge it is a map of proof calculi (`ProofCalculusMap.dischargeOn`), in the
theory-relative form `ProofCalculusMapOn`.

Relativization renames the axiom variables of a transported witness to the variables of the
translated axiom list and abstracts over them (`KWitnessC.relativizeTo`, (a) and (b)); the
renaming takes the first position of each axiom in the list, and naturality (c) holds along
signature morphisms injective on the list, which the distinctness of the translated axioms of
`Th_lst` (`ThLst`) provides (`KWitnessC.map_relativizeTo`). The entailment condition (d) follows
from modus ponens for iterated implications (`KEnt.mp`) and the deduction theorem for kernel
entailment (`KEnt.deduction`), as `KEnt.relativize`. Together they form the map of proof calculi
on `Th_lst` (`ProofCalculusMap.relativizeOn`), for maps whose translated theories have the
translated axioms, as adopting maps do (`ProofCalculusMap.ofTransportPlain_ax`).
-/

@[expose] public section

namespace Eigenius

open CategoryTheory Term

universe u v w s t

/-! ### Simultaneous substitution for the variables of an axiom context -/

namespace Term

variable {σ : Name → List Level → Term}

/-- `σ̂` commutes with `Π` over a telescope. -/
theorem mapC_pis (σ : Name → List Level → Term) :
    ∀ (Θ : List Term) (T : Term), (pis Θ T).mapC σ = pis (Θ.map (mapC σ)) (T.mapC σ)
  | [], _ => rfl
  | A :: Θ, T => by rw [pis_cons, mapC_pis σ Θ, List.map_cons, pis_cons]; rfl

/-- `σ̂` commutes with `λ` over a telescope. -/
theorem mapC_lams (σ : Name → List Level → Term) :
    ∀ (Θ : List Term) (t : Term), (lams Θ t).mapC σ = lams (Θ.map (mapC σ)) (t.mapC σ)
  | [], _ => rfl
  | A :: Θ, t => by rw [lams_cons, mapC_lams σ Θ, List.map_cons, lams_cons]; rfl

/-- Simultaneous substitution of `t₀, …, tₙ₋₁` for the variables `0, …, n - 1` of an axiom
context: the innermost first, each term lifted above the variables still to be substituted. -/
def substAx : List Term → Term → Term
  | [], s => s
  | t :: ts, s => substAx ts (s.inst (t.liftN ts.length))

theorem mapC_substAx (hσ : ∀ c ls, (σ c ls).Closed) :
    ∀ (ts : List Term) (s : Term), (substAx ts s).mapC σ = substAx (ts.map (mapC σ)) (s.mapC σ)
  | [], _ => rfl
  | t :: ts, s => by
    simp only [substAx, List.map_cons, List.length_map]
    rw [mapC_substAx hσ ts, mapC_inst hσ, mapC_liftN hσ]

end Term

/-- The variable `i` of an axiom context has the `i`-th sentence as its type. -/
theorem KSign.HasType.var_axCtx {E : KSign} (N : List (KSen E)) (i : Nat) (hi : i < N.length) :
    E.HasType (axCtx N) (bvar i) (N[i]).1 := by
  have hl := Ctx.Lookup.of_getElem (axCtx N) i (by rwa [axCtx_length])
  have he : (axCtx N)[i]'(by rwa [axCtx_length]) = (N[i]).1 := by simp [axCtx]
  rw [he, (KSen.closed _).liftN_eq (Nat.zero_le _)] at hl
  exact Derivable.var (KSign.WfCtx.axCtx N) hl

/-- Substituting, for the variables of `ax L`, terms over `ax N` of the sentences of `L` turns a
term over `ax (L ++ N)` into a term over `ax N` of the same closed type. -/
theorem KSign.HasType.substAx {E : KSign} (N : List (KSen E)) :
    ∀ (L : List (KSen E)) (ts : List Term) {s A : Term},
      List.Forall₂ (fun t χ ↦ E.HasType (axCtx N) t χ.1) ts L →
      E.HasType (axCtx (L ++ N)) s A → A.Closed → E.HasType (axCtx N) (substAx ts s) A
  | [], [], s, A, .nil, hs, _ => by
    show E.HasType (axCtx N) s A
    simpa using hs
  | χ :: L, t :: ts, s, A, .cons ht hts, hs, hA => by
    have hE := E.2.closedTypes
    have hlen : ts.length = (axCtx L).length := by rw [axCtx_length]; exact hts.length_eq
    have hwf : E.WfCtx (axCtx L ++ axCtx N) := by
      rw [← axCtx_append]
      exact KSign.WfCtx.axCtx _
    have ht' := Eigenius.HasType.weakenMany hE (axCtx L) hwf ht
    rw [(KSen.closed χ).liftN_eq (Nat.zero_le _), ← hlen, ← axCtx_append] at ht'
    have hs' : E.HasType (χ.1 :: axCtx (L ++ N)) s A := by simpa [axCtx] using hs
    have h := Eigenius.HasType.subst₀ hE hs' ht'
    rw [ClosedN.instN_eq hA (Nat.zero_le _)] at h
    exact KSign.HasType.substAx N L ts hts h hA

theorem axCtx_appendC {E : KSigCat} (L M : List (KSen E)) :
    axCtx (E := E) (L ++ M) = axCtx (E := E) L ++ axCtx (E := E) M :=
  axCtx_append L M

theorem axCtx_lengthC {E : KSigCat} (L : List (KSen E)) : (axCtx (E := E) L).length = L.length :=
  axCtx_length L

/-! ### Adopt -/

namespace KWitnessC

/-- The witness `(ax_φ, φ)` of an axiom `φ ∈ Γ` (Proposition `thm:inst-adopt`): with canonical
axiom names, the transport of an axiom witness is the axiom witness of its translation. -/
def ofAxiom (T : Theory KSenC) (φ : KSen T.sig) (hφ : φ ∈ T.ax) : KWitnessC T where
  ctx := [φ]
  term := bvar 0
  sen := φ
  ctx_subset χ hχ := by
    rw [List.mem_singleton] at hχ
    exact hχ ▸ hφ
  typed := KSign.HasType.var_axCtx [φ] 0 (by simp)

/-- `π(ax_φ, φ) = φ`. -/
theorem sen_ofAxiom (T : Theory KSenC) (φ : KSen T.sig) (hφ : φ ∈ T.ax) :
    (ofAxiom T φ hφ).sen = φ :=
  rfl

/-! ### Discharge -/

/-- The terms of a list of witnesses over the concatenation of their axiom contexts, each lifted
above the contexts before it. -/
def dischargeTerms {T : Theory KSenC} : List (KWitnessC T) → List Term
  | [] => []
  | w :: ws => w.term :: (dischargeTerms ws).map (·.liftN w.ctx.length)

theorem typed_dischargeTerms {T : Theory KSenC} : ∀ ws : List (KWitnessC T),
    List.Forall₂ (fun t χ ↦ KSign.HasType T.sig (axCtx (ws.map KWitnessC.ctx).flatten) t χ.1)
      (dischargeTerms ws) (ws.map KWitnessC.sen)
  | [] => .nil
  | w :: ws => by
    have hE := T.sig.2.closedTypes
    refine .cons ?_ ?_
    · rw [List.map_cons, List.flatten_cons, axCtx_appendC]
      exact KSign.HasType.weaken_bot w.typed (KSign.WfCtx.axCtx _)
    · have ih := typed_dischargeTerms ws
      rw [List.forall₂_map_left_iff]
      refine ih.imp fun t χ ht ↦ ?_
      have hwf : KSign.WfCtx T.sig (axCtx w.ctx ++ axCtx (ws.map KWitnessC.ctx).flatten) := by
        rw [← axCtx_appendC]
        exact KSign.WfCtx.axCtx _
      have h := Eigenius.HasType.weakenMany hE (axCtx w.ctx) hwf ht
      rw [(KSen.closed χ).liftN_eq (Nat.zero_le _), axCtx_lengthC, ← axCtx_appendC] at h
      simpa using h

theorem dischargeTerms_map {T T' : Theory KSenC} (H : T ⟶ T') : ∀ ws : List (KWitnessC T),
    dischargeTerms (ws.map (KWitnessC.map H)) = (dischargeTerms ws).map (mapC H.toHom.map)
  | [] => rfl
  | w :: ws => by
    simp only [List.map_cons, dischargeTerms, dischargeTerms_map H ws, List.map_map]
    refine congrArg _ (List.map_congr_left fun t _ ↦ ?_)
    simp [KWitnessC.map, Function.comp, Term.mapC_liftN H.toHom.closed]

/-- Proposition `thm:inst-discharge`: a witness over the axioms `A`, with a discharge `d`, a
witness in `T''` of each axiom, gives a witness in `T''` of the same sentence, the term of the
discharge of each axiom substituted for its variable. -/
def discharge {E : KSigCat} {A Γ'' : Set (KSen E)} (w : KWitnessC ⟨E, A⟩)
    (d : ∀ χ ∈ A, KWitnessC ⟨E, Γ''⟩) (hd : ∀ χ h, (d χ h).sen = χ) :
    KWitnessC ⟨E, Γ''⟩ where
  ctx := ((w.ctx.pmap d w.ctx_subset).map KWitnessC.ctx).flatten
  term := substAx (dischargeTerms (w.ctx.pmap d w.ctx_subset)) w.term
  sen := w.sen
  ctx_subset χ hχ := by
    obtain ⟨l, hl, hχl⟩ := List.mem_flatten.mp hχ
    obtain ⟨w', -, rfl⟩ := List.mem_map.mp hl
    exact w'.ctx_subset χ hχl
  typed := by
    have hsen : (w.ctx.pmap d w.ctx_subset).map KWitnessC.sen = w.ctx := by
      simp [List.map_pmap, hd, List.pmap_eq_map]
    have h₁ := typed_dischargeTerms (w.ctx.pmap d w.ctx_subset)
    rw [hsen] at h₁
    refine KSign.HasType.substAx _ w.ctx _ h₁ ?_ (KSen.closed w.sen)
    rw [axCtx_appendC]
    exact KSign.HasType.weaken_bot w.typed (KSign.WfCtx.axCtx _)

/-- The discharge commutes with translation along a signature morphism when the discharge of each
translated axiom is the translated discharge (Proposition `thm:inst-discharge`). -/
theorem map_discharge {E E' : KSigCat} {A Γ'' : Set (KSen E)} {A' Γ''' : Set (KSen E')}
    (H : (⟨E, A⟩ : Theory KSenC) ⟶ ⟨E', A'⟩) (H' : (⟨E, Γ''⟩ : Theory KSenC) ⟶ ⟨E', Γ'''⟩)
    (hH : H.toHom = H'.toHom) (w : KWitnessC ⟨E, A⟩)
    (d : ∀ χ ∈ A, KWitnessC ⟨E, Γ''⟩) (hd : ∀ χ h, (d χ h).sen = χ)
    (d' : ∀ χ ∈ A', KWitnessC ⟨E', Γ'''⟩) (hd' : ∀ χ h, (d' χ h).sen = χ)
    (hnat : ∀ χ h h', d' (KSen.mapC H.toHom χ) h' = KWitnessC.map H' (d χ h)) :
    KWitnessC.map H' (discharge w d hd) = discharge (KWitnessC.map H w) d' hd' := by
  have hds : (KWitnessC.map H w).ctx.pmap d' (KWitnessC.map H w).ctx_subset =
      (w.ctx.pmap d w.ctx_subset).map (KWitnessC.map H') := by
    show (w.ctx.map (KSen.mapC H.toHom)).pmap d' _ = _
    exact (List.pmap_map _).trans ((List.pmap_congr_left _ fun χ _ h₁ h₂ ↦ hnat χ h₂ h₁).trans
      (List.map_pmap _).symm)
  refine KWitnessC.ext ?_ ?_ ?_
  · show (((w.ctx.pmap d w.ctx_subset).map KWitnessC.ctx).flatten).map (KSen.mapC H'.toHom) =
      (((KWitnessC.map H w).ctx.pmap d' (KWitnessC.map H w).ctx_subset).map
        KWitnessC.ctx).flatten
    rw [hds, List.map_flatten, List.map_map, List.map_map]
    rfl
  · show (substAx (dischargeTerms (w.ctx.pmap d w.ctx_subset)) w.term).mapC H'.toHom.map =
      substAx (dischargeTerms ((KWitnessC.map H w).ctx.pmap d' (KWitnessC.map H w).ctx_subset))
        (w.term.mapC H.toHom.map)
    rw [hds, dischargeTerms_map, Term.mapC_substAx H'.toHom.closed, hH]
  · show KSen.mapC H'.toHom w.sen = KSen.mapC H.toHom w.sen
    rw [hH]

end KWitnessC

/-! ### Relativization in the kernel: modus ponens and the deduction theorem -/

/-- `() ⇒ χ` is `χ`. -/
theorem KSen.pis_nil {E : KSign} (χ : KSen E) : KSen.pis [] χ = χ :=
  Subtype.ext rfl

/-- `L ⇒ (φ ⇒ χ)` is `(φ :: L) ⇒ χ`. -/
theorem KSen.pis_cons {E : KSign} (φ : KSen E) (L : List (KSen E)) (χ : KSen E) :
    KSen.pis (φ :: L) χ = KSen.pis L (KSen.pis [φ] χ) :=
  rfl

/-- Modus ponens: `φ ⇒ χ` and `φ` entail `χ`. -/
theorem KEnt.mp_one {E : KSign} (φ χ : KSen E) :
    KEnt E (insert (KSen.pis [φ] χ) {φ}) χ := by
  refine ⟨[KSen.pis [φ] χ, φ], app (bvar 0) (bvar 1), ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (by simpa using hx)
  · have hf := KSign.HasType.var_axCtx [KSen.pis [φ] χ, φ] 0 (by simp)
    have ha := KSign.HasType.var_axCtx [KSen.pis [φ] χ, φ] 1 (by simp)
    have h := Derivable.piE hf ha
    rwa [ClosedN.instN_eq (KSen.closed χ) (Nat.zero_le _)] at h

/-- Modus ponens for an iterated implication: `L ⇒ χ` and the sentences of `L` entail `χ`. -/
theorem KEnt.mp {E : KSign} : ∀ (L : List (KSen E)) (χ : KSen E),
    KEnt E (insert (KSen.pis L χ) {x | x ∈ L}) χ
  | [], χ => by
    rw [KSen.pis_nil]
    exact KEnt.mono (KEnt.refl E χ) (by simp)
  | φ :: L, χ => by
    rw [KSen.pis_cons]
    refine KEnt.trans (Δ := insert (KSen.pis [φ] χ) {φ}) ?_
      (KEnt.mono (KEnt.mp_one φ χ) Set.subset_union_right)
    rintro x (rfl | hx)
    · refine KEnt.mono (KEnt.mp L (KSen.pis [φ] χ)) ?_
      rintro y (rfl | hy)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (List.mem_cons_of_mem _ hy)
    · rw [Set.mem_singleton_iff.mp hx]
      exact KEnt.mono (KEnt.refl E φ) (by simp)

/-- The deduction theorem for kernel entailment: hypotheses from `L` become the premises of
`L ⇒ ψ`; the axiom variables are renamed to those of `ax L` and of the other axioms. -/
theorem KEnt.deduction {E : KSign} (L : List (KSen E)) {G : Set (KSen E)} {ψ : KSen E}
    (h : KEnt E (G ∪ {χ | χ ∈ L}) ψ) : KEnt E G (KSen.pis L ψ) := by
  classical
  obtain ⟨M, s, hM, hs⟩ := h
  let MG := M.filter (· ∉ L)
  let var : KSen E → Term := fun χ ↦
    if χ ∈ L then bvar (L.idxOf χ) else bvar (L.length + MG.idxOf χ)
  refine ⟨MG, lams (axCtx L) (substAx (M.map var) s), ?_, ?_⟩
  · intro χ hχ
    obtain ⟨hχM, hχL⟩ := List.mem_filter.mp hχ
    exact (hM χ hχM).resolve_right (by simpa using hχL)
  · have hvars : List.Forall₂ (fun t χ ↦ E.HasType (axCtx (L ++ MG)) t χ.1) (M.map var) M := by
      rw [List.forall₂_map_left_iff]
      refine List.forall₂_same.mpr fun χ hχ ↦ ?_
      by_cases hL : χ ∈ L
      · have hi : L.idxOf χ < L.length := List.idxOf_lt_length_iff.mpr hL
        have := KSign.HasType.var_axCtx (L ++ MG) (L.idxOf χ) (by simp; omega)
        simp only [List.getElem_append_left hi, List.getElem_idxOf hi] at this
        simpa [var, hL] using this
      · have hmem : χ ∈ MG := List.mem_filter.mpr ⟨hχ, by simpa using hL⟩
        have hi : MG.idxOf χ < MG.length := List.idxOf_lt_length_iff.mpr hmem
        have := KSign.HasType.var_axCtx (L ++ MG) (L.length + MG.idxOf χ) (by simp; omega)
        simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem_idxOf hi] at this
        simpa [var, hL] using this
    have hs' := KSign.HasType.substAx (L ++ MG) M (M.map var) hvars
      (by rw [axCtx_append]; exact KSign.HasType.weaken_bot hs (KSign.WfCtx.axCtx _))
      (KSen.closed ψ)
    rw [axCtx_append] at hs'
    exact KSign.HasType.lams (axCtx L) (axCtx MG) hs'

/-- Relativization of an entailment: if the sentences of `L` and `D` entail `ψ`, then the
relativized sentences `L ⇒ δ` for `δ ∈ D` entail `L ⇒ ψ` (Proposition `thm:inst-relativise`
(d)). -/
theorem KEnt.relativize {E : KSign} (L : List (KSen E)) {D : Set (KSen E)} {ψ : KSen E}
    (h : KEnt E ({χ | χ ∈ L} ∪ D) ψ) : KEnt E ((KSen.pis L ·) '' D) (KSen.pis L ψ) := by
  refine KEnt.deduction L (KEnt.trans (Δ := {χ | χ ∈ L} ∪ D) ?_
    (KEnt.mono h Set.subset_union_right))
  rintro χ (hχ | hχ)
  · exact KEnt.mono (KEnt.refl E χ) (Set.singleton_subset_iff.mpr (Or.inr hχ))
  · refine KEnt.mono (KEnt.mp L χ) ?_
    rintro y (rfl | hy)
    · exact Or.inl ⟨χ, hχ, rfl⟩
    · exact Or.inr hy

section

variable {Sign : Type u} [Category.{v} Sign] {P : ProofCalculus.{u, v, 0} Sign}
  (m : ProofCalculusMap P KCalcC) {C : Type s} [Category.{t} C] (ι : C ⥤ Theory P.Sen)

/-- Proposition `thm:inst-discharge`, the map: on a category `C` of theories, with target theories
`(Φ◇Σ, Γ''_c)` that are functorial in `c` and a discharge `d` of the axioms of the translated
theories that is natural in `c`, the discharged transport is a map of proof calculi on `C`. -/
def ProofCalculusMap.dischargeOn
    (Γ'' : ∀ c : C, Set (KSen (m.ent.sig.obj (ι.obj c).sig)))
    (hΓ'' : ∀ {c c' : C} (f : c ⟶ c'),
      KSen.mapC (m.ent.sig.map (ι.map f).toHom) '' Γ'' c ⊆ Γ'' c')
    (d : ∀ c : C, ∀ χ ∈ m.ent.ax (ι.obj c),
      KWitnessC ⟨m.ent.sig.obj (ι.obj c).sig, Γ'' c⟩)
    (hd : ∀ c χ h, (d c χ h).sen = χ)
    (hnat : ∀ {c c' : C} (f : c ⟶ c') χ h h',
      d c' (KSen.mapC (m.ent.sig.map (ι.map f).toHom) χ) h' =
        KWitnessC.map (T := ⟨_, Γ'' c⟩) (T' := ⟨_, Γ'' c'⟩)
          ⟨m.ent.sig.map (ι.map f).toHom, hΓ'' f⟩ (d c χ h)) :
    ProofCalculusMapOn ι KCalcC where
  Φ :=
    { obj c := ⟨m.ent.sig.obj (ι.obj c).sig, Γ'' c⟩
      map f := ⟨m.ent.sig.map (ι.map f).toHom, hΓ'' f⟩
      map_id c := Theory.Hom.ext (by simp)
      map_comp f g := Theory.Hom.ext (by simp) }
  α c := m.ent.α (ι.obj c).sig
  α_natural f φ := m.ent.α_natural (ι.map f).toHom φ
  γ :=
    { app c := ↾fun p ↦ KWitnessC.discharge (m.γ.app (ι.obj c) p) (d c) (hd c)
      naturality c c' f := by
        ext p
        let H' : (⟨_, Γ'' c⟩ : Theory KSenC) ⟶ ⟨_, Γ'' c'⟩ :=
          ⟨m.ent.sig.map (ι.map f).toHom, hΓ'' f⟩
        show KWitnessC.discharge (m.γ.app (ι.obj c') (P.proofs.map (ι.map f) p)) (d c') (hd c') =
          KWitnessC.map H' (KWitnessC.discharge (m.γ.app (ι.obj c) p) (d c) (hd c))
        rw [NatTrans.naturality_apply m.γ (ι.map f) p]
        exact (KWitnessC.map_discharge (m.ent.theoryFunctor.map (ι.map f)) H' rfl _ _ _ _ _
          (hnat f)).symm }
  transport c p := m.transport (ι.obj c) p
  preserves c Δ ψ h := by
    have h₁ : KEnt (m.ent.sig.obj (ι.obj c).sig) (m.ent.ax (ι.obj c) ∪ m.ent.α _ '' Δ)
        (m.ent.α _ ψ) := m.forget.preserves (ι.obj c) Δ ψ h
    show KEnt (m.ent.sig.obj (ι.obj c).sig) (Γ'' c ∪ m.ent.α _ '' Δ) (m.ent.α _ ψ)
    refine KEnt.trans (Δ := m.ent.ax (ι.obj c) ∪ m.ent.α _ '' Δ) ?_
      (KEnt.mono h₁ Set.subset_union_right)
    rintro χ (hχ | hχ)
    · refine ⟨(d c χ hχ).ctx, (d c χ hχ).term, fun x hx ↦ Or.inl ((d c χ hχ).ctx_subset x hx), ?_⟩
      have := (d c χ hχ).typed
      rwa [hd c χ hχ] at this
    · exact KEnt.mono (KEnt.refl _ χ) (Set.singleton_subset_iff.mpr (Or.inr hχ))

end

/-! ### Relativize -/

/-- `σ̂(L ⇒ ψ) = σ̂(L) ⇒ σ̂(ψ)`. -/
theorem KSen.mapC_pis {E E' : KSigCat} (σ : E ⟶ E') (L : List (KSen E)) (ψ : KSen E) :
    KSen.mapC σ (KSen.pis L ψ) = KSen.pis (L.map (KSen.mapC σ)) (KSen.mapC σ ψ) := by
  refine Subtype.ext ?_
  show (Term.pis (axCtx L) ψ.1).mapC σ.map = Term.pis (axCtx (L.map (KSen.mapC σ))) (ψ.1.mapC σ.map)
  rw [Term.mapC_pis]
  simp [axCtx, KSen.mapC, Function.comp_def]

/-- An injective map on a list preserves the positions of its elements. -/
theorem List.idxOf_map_of_nodup {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} :
    ∀ {L : List α} {a : α}, (L.map f).Nodup → a ∈ L → (L.map f).idxOf (f a) = L.idxOf a
  | b :: L, a, hnd, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp
    · by_cases hab : a = b
      · subst hab
        simp
      · have hfab : f a ≠ f b := fun h ↦ hab (List.inj_on_of_nodup_map hnd
          (List.mem_cons_of_mem _ ha') List.mem_cons_self h)
        rw [List.map_cons, List.idxOf_cons_ne _ (Ne.symm hfab), List.idxOf_cons_ne _ (Ne.symm hab),
          List.idxOf_map_of_nodup (List.nodup_cons.mp hnd).2 ha']

namespace KWitnessC

/-- `ρ(t, ψ) = (λ h⃗. t[h⃗/ax], L ⇒ ψ)` (Proposition `thm:inst-relativise` (a), (b)): a witness
whose axioms are among the sentences of `L` becomes a witness of `L ⇒ ψ` without axioms, each axiom
variable renamed to the variable of its first position in `L`. -/
def relativizeTo {E : KSigCat} {A : Set (KSen E)} (w : KWitnessC ⟨E, A⟩) (L : List (KSen E))
    (hL : ∀ χ ∈ w.ctx, χ ∈ L) : KWitnessC ⟨E, ∅⟩ where
  ctx := []
  term := lams (axCtx L) (substAx (w.ctx.map fun χ ↦ bvar (L.idxOf χ)) w.term)
  sen := KSen.pis L w.sen
  ctx_subset _ h := by simp at h
  typed := by
    have hvars : List.Forall₂ (fun t χ ↦ KSign.HasType E (axCtx L) t χ.1)
        (w.ctx.map fun χ ↦ bvar (L.idxOf χ)) w.ctx := by
      rw [List.forall₂_map_left_iff]
      refine List.forall₂_same.mpr fun χ hχ ↦ ?_
      have hi : L.idxOf χ < L.length := List.idxOf_lt_length_iff.mpr (hL χ hχ)
      have := KSign.HasType.var_axCtx L (L.idxOf χ) hi
      rwa [List.getElem_idxOf hi] at this
    have h := KSign.HasType.substAx L w.ctx _ hvars
      (by rw [axCtx_appendC]; exact KSign.HasType.weaken_bot w.typed (KSign.WfCtx.axCtx _))
      (KSen.closed w.sen)
    exact KSign.HasType.lams (axCtx L) [] (by simpa using h)

theorem relativizeTo_congr {E : KSigCat} {A : Set (KSen E)} {w w' : KWitnessC ⟨E, A⟩}
    {L L' : List (KSen E)} (hL : ∀ χ ∈ w.ctx, χ ∈ L) (hL' : ∀ χ ∈ w'.ctx, χ ∈ L') (hw : w = w')
    (h : L = L') : w.relativizeTo L hL = w'.relativizeTo L' hL' := by
  subst hw h
  rfl

/-- `ρ` is natural along a signature morphism that is injective on the axiom list
(Proposition `thm:inst-relativise` (c)). -/
theorem map_relativizeTo {E E' : KSigCat} {A : Set (KSen E)} {A' : Set (KSen E')}
    (H : (⟨E, A⟩ : Theory KSenC) ⟶ ⟨E', A'⟩) (H₀ : (⟨E, ∅⟩ : Theory KSenC) ⟶ ⟨E', ∅⟩)
    (hH : H.toHom = H₀.toHom) (w : KWitnessC ⟨E, A⟩) (L : List (KSen E))
    (hL : ∀ χ ∈ w.ctx, χ ∈ L) (hnd : (L.map (KSen.mapC H.toHom)).Nodup)
    (hL' : ∀ χ ∈ (KWitnessC.map H w).ctx, χ ∈ L.map (KSen.mapC H.toHom)) :
    KWitnessC.map H₀ (w.relativizeTo L hL) =
      (KWitnessC.map H w).relativizeTo (L.map (KSen.mapC H.toHom)) hL' := by
  refine KWitnessC.ext rfl ?_ ?_
  · show (lams (axCtx L) (substAx (w.ctx.map fun χ ↦ bvar (L.idxOf χ)) w.term)).mapC H₀.toHom.map =
      lams (axCtx (L.map (KSen.mapC H.toHom)))
        (substAx ((w.ctx.map (KSen.mapC H.toHom)).map fun χ ↦
          bvar ((L.map (KSen.mapC H.toHom)).idxOf χ)) (w.term.mapC H.toHom.map))
    have hax : (axCtx L).map (mapC H.toHom.map) = axCtx (L.map (KSen.mapC H.toHom)) := by
      simp [axCtx, KSen.mapC, Function.comp_def]
    have hvars : (w.ctx.map fun χ ↦ bvar (L.idxOf χ)).map (mapC H.toHom.map) =
        (w.ctx.map (KSen.mapC H.toHom)).map fun χ ↦ bvar ((L.map (KSen.mapC H.toHom)).idxOf χ) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun χ hχ ↦ ?_
      simp only [Function.comp, Term.mapC]
      exact congrArg bvar (List.idxOf_map_of_nodup hnd (hL χ hχ)).symm
    rw [Term.mapC_lams, Term.mapC_substAx H₀.toHom.closed, ← hH, hax, hvars]
  · show KSen.mapC H₀.toHom (KSen.pis L w.sen) =
      KSen.pis (L.map (KSen.mapC H.toHom)) (KSen.mapC H.toHom w.sen)
    rw [KSen.mapC_pis, hH]

end KWitnessC

section

variable {Sign : Type u} [Category.{v} Sign] {P : ProofCalculus.{u, v, 0} Sign}

/-- The category `Th_lst` of Proposition `thm:inst-relativise`, for a map `m` into the kernel
calculus: theories with a finite list of axioms whose translations are pairwise distinct, and
signature morphisms that map the lists positionwise. -/
structure ThLst (m : ProofCalculusMap P KCalcC) where
  /-- The signature. -/
  sig : Sign
  /-- The list of axioms. -/
  ax : List (P.Sen.obj sig)
  /-- The translations of the axioms are pairwise distinct. -/
  nodup : (ax.map (m.ent.α sig)).Nodup

namespace ThLst

variable {m : ProofCalculusMap P KCalcC}

/-- A morphism of `Th_lst`: a signature morphism that maps the axiom lists positionwise. -/
@[ext]
structure Hom (T T' : ThLst m) where
  /-- The underlying signature morphism. -/
  toHom : T.sig ⟶ T'.sig
  /-- The axioms are mapped positionwise. -/
  ax_eq : T.ax.map (P.Sen.map toHom) = T'.ax

instance : Category (ThLst m) where
  Hom := Hom
  id T := ⟨𝟙 T.sig,
    (List.map_congr_left (g := id) fun φ _ ↦ by simp).trans (List.map_id _)⟩
  comp f g := ⟨f.toHom ≫ g.toHom, by
    rw [Functor.map_comp, types_comp, ← List.map_map, f.ax_eq, g.ax_eq]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- The theory `(Σ, {φ⃗})` of a theory with a list of axioms. -/
def ι (m : ProofCalculusMap P KCalcC) : ThLst m ⥤ Theory P.Sen where
  obj T := ⟨T.sig, {φ | φ ∈ T.ax}⟩
  map f := ⟨f.toHom, by
    rintro _ ⟨φ, hφ, rfl⟩
    rw [← f.ax_eq]
    exact List.mem_map_of_mem hφ⟩
  map_id _ := Theory.Hom.ext rfl
  map_comp _ _ := Theory.Hom.ext rfl

end ThLst

variable (m : ProofCalculusMap P KCalcC)

/-- The axioms of a transported witness are among the translated axioms of the list. -/
theorem ProofCalculusMap.mem_relList
    (hplain : ∀ T : Theory P.Sen, m.ent.ax T = m.ent.α T.sig '' T.ax)
    (T : ThLst m) (w : KWitnessC (m.ent.theoryFunctor.obj ((ThLst.ι m).obj T))) :
    ∀ χ ∈ w.ctx, χ ∈ T.ax.map (m.ent.α T.sig) := fun χ hχ ↦ by
  have h := w.ctx_subset χ hχ
  rw [show (m.ent.theoryFunctor.obj ((ThLst.ι m).obj T)).ax = m.ent.ax _ from rfl, hplain] at h
  obtain ⟨φ, hφ, rfl⟩ := h
  exact List.mem_map_of_mem hφ

/-- Proposition `thm:inst-relativise`: for an adopting map `m` into the kernel calculus, whose
translated theories have the translated axioms, relativization is a map of proof calculi on
`Th_lst`: `Φ_rel(Σ, φ⃗) = (Φ◇Σ, ∅)`, `α_rel(ψ) = α(φ⃗) ⇒ α(ψ)`, and `ρ` abstracts the transported
witness over the translated axioms. Naturality (c) uses the distinctness of the translated axioms;
the entailment condition (d) is `KEnt.relativize`. -/
def ProofCalculusMap.relativizeOn
    (hplain : ∀ T : Theory P.Sen, m.ent.ax T = m.ent.α T.sig '' T.ax) :
    ProofCalculusMapOn (ThLst.ι m) KCalcC where
  Φ :=
    { obj T := ⟨m.ent.sig.obj T.sig, ∅⟩
      map f := ⟨m.ent.sig.map f.toHom, by simp⟩
      map_id _ := Theory.Hom.ext (m.ent.sig.map_id _)
      map_comp _ _ := Theory.Hom.ext (m.ent.sig.map_comp _ _) }
  α T ψ := KSen.pis (T.ax.map (m.ent.α T.sig)) (m.ent.α T.sig ψ)
  α_natural {T T'} f ψ := by
    show KSen.pis (T'.ax.map (m.ent.α T'.sig)) (m.ent.α T'.sig (P.Sen.map f.toHom ψ)) =
      KSen.mapC (m.ent.sig.map f.toHom) (KSen.pis (T.ax.map (m.ent.α T.sig)) (m.ent.α T.sig ψ))
    refine Eq.trans ?_ (KSen.mapC_pis _ _ _).symm
    rw [← f.ax_eq]
    refine congrArg₂ KSen.pis (List.map_map.trans (Eq.trans ?_ List.map_map.symm))
      (m.ent.α_natural f.toHom ψ)
    exact List.map_congr_left fun φ _ ↦ m.ent.α_natural f.toHom φ
  γ :=
    { app T := ↾fun p ↦ (m.γ.app ((ThLst.ι m).obj T) p).relativizeTo (T.ax.map (m.ent.α T.sig))
        (m.mem_relList hplain T _)
      naturality T T' f := by
        ext p
        have hLL : T'.ax.map (m.ent.α T'.sig) =
            (T.ax.map (m.ent.α T.sig)).map (KSen.mapC (m.ent.sig.map f.toHom)) := by
          rw [← f.ax_eq]
          exact List.map_map.trans ((List.map_congr_left fun φ _ ↦ m.ent.α_natural f.toHom φ).trans
            List.map_map.symm)
        have hnd := T'.nodup
        rw [hLL] at hnd
        show KWitnessC.relativizeTo
            (m.γ.app ((ThLst.ι m).obj T') (P.proofs.map ((ThLst.ι m).map f) p))
            (T'.ax.map (m.ent.α T'.sig)) (m.mem_relList hplain T' _) =
          KWitnessC.map ⟨m.ent.sig.map f.toHom, by simp⟩
            (KWitnessC.relativizeTo (m.γ.app ((ThLst.ι m).obj T) p) (T.ax.map (m.ent.α T.sig))
              (m.mem_relList hplain T _))
        refine (KWitnessC.relativizeTo_congr _ ?_
          (NatTrans.naturality_apply m.γ ((ThLst.ι m).map f) p) hLL).trans
          (KWitnessC.map_relativizeTo (m.ent.theoryFunctor.map ((ThLst.ι m).map f))
            ⟨m.ent.sig.map f.toHom, by simp⟩ rfl _ _ _ hnd _).symm
        intro χ hχ
        obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
        exact List.mem_map_of_mem (m.mem_relList hplain T _ χ₀ hχ₀) }
  transport T p := by
    show KSen.pis _ (m.γ.app ((ThLst.ι m).obj T) p).sen = KSen.pis _ _
    rw [show (m.γ.app ((ThLst.ι m).obj T) p).sen = _ from m.transport ((ThLst.ι m).obj T) p]
    rfl
  preserves T Δ ψ h := by
    have h₁ : KEnt (m.ent.sig.obj T.sig) (m.ent.ax ((ThLst.ι m).obj T) ∪ m.ent.α T.sig '' Δ)
        (m.ent.α T.sig ψ) := m.forget.preserves ((ThLst.ι m).obj T) Δ ψ h
    have hax : m.ent.ax ((ThLst.ι m).obj T) = {χ | χ ∈ T.ax.map (m.ent.α T.sig)} := by
      rw [hplain]
      ext χ
      simp only [ThLst.ι, List.mem_map]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
    rw [hax] at h₁
    show KEnt (m.ent.sig.obj T.sig) (∅ ∪ _ '' Δ) _
    refine KEnt.mono (KEnt.relativize (T.ax.map (m.ent.α T.sig)) h₁) ?_
    rintro _ ⟨_, ⟨ψ', hψ', rfl⟩, rfl⟩
    exact Or.inr ⟨ψ', hψ', rfl⟩

end

end Eigenius
