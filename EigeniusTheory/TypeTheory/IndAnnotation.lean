module

public import EigeniusTheory.TypeTheory.Environment
public import EigeniusTheory.TypeTheory.Erasure

/-!
# Annotated inductive declarations

Chapter 2, Section 2.9.3 (`lem:mltt-env-annotation`, the inductive case).

An inductive declaration annotates another when they bind the same names and levels and
their telescopes, indices, and constructor arguments have the same erasures. The types the two
declarations derive, of the family, the constructors, the motive, the minor premises, and the
recursor, then have the same erasures, since erasure commutes with the operations that build
them, and so do the right-hand sides of their `ι`-rules: a redex of one is a redex of the
other, with reducts of the same erasure, hence definitionally equal over any rule set.
-/

@[expose] public section

namespace Eigenius

open Term

/-! ### Erasure of telescopes, spines, and instances -/

namespace Term

theorem erase_mkApp : ∀ (f : Term) (as : List Term),
    erase (mkApp f as) = mkApp (erase f) (as.map erase)
  | _, [] => rfl
  | f, a :: as => by rw [mkApp, erase_mkApp (app f a) as, List.map_cons, mkApp]; rfl

theorem erase_pis : ∀ (Θ : List Term) (T : Term), erase (pis Θ T) = pis (Θ.map erase) (erase T)
  | [], _ => rfl
  | A :: Θ, T => by rw [pis_cons, erase_pis Θ, List.map_cons, pis_cons]; rfl

theorem erase_lams : ∀ (Θ : List Term) (t : Term), erase (lams Θ t) = lams (Θ.map erase) (erase t)
  | [], _ => rfl
  | A :: Θ, t => by rw [lams_cons, erase_lams Θ, List.map_cons, lams_cons]; rfl

theorem map_erase_liftTele (n k : Nat) : ∀ Θ : List Term,
    (liftTele n k Θ).map erase = liftTele n k (Θ.map erase)
  | [] => rfl
  | B :: Θ => by
    rw [liftTele_cons, List.map_cons, map_erase_liftTele n k Θ, List.map_cons, liftTele_cons,
      List.length_map, erase_liftN]

theorem map_erase_varsFrom (k n : Nat) : (varsFrom k n).map erase = varsFrom k n := by
  simp only [varsFrom, List.map_map]
  exact List.map_congr_left (fun _ _ ↦ rfl)

/-- Erasure commutes with the two liftings applied to index terms. -/
theorem map_erase_lifts (a b c e : Nat) (l : List Term) :
    (l.map (fun s ↦ (s.liftN a b).liftN c e)).map erase =
      (l.map erase).map (fun s ↦ (s.liftN a b).liftN c e) := by
  simp only [List.map_map]
  exact List.map_congr_left (fun s _ ↦ by simp [Function.comp, erase_liftN])

theorem erase_instRev : ∀ (as : List Term) (t : Term),
    erase (instRev t as) = instRev (erase t) (as.map erase)
  | [], _ => rfl
  | a :: as, t => by
    rw [instRev_cons, erase_instRev as, erase_inst, List.map_cons, instRev_cons, List.length_map]

end Term

/-! ### Annotated declarations -/

/-- A constructor argument annotates another: the same kind, with telescope and indices of the
same erasures. -/
inductive CtorArg.Annotates : CtorArg → CtorArg → Prop
  | plain {B' B : Term} : B'.erase = B.erase → CtorArg.Annotates (.plain B') (.plain B)
  | recur {Θ' Θ idx' idx : List Term} : Θ'.map erase = Θ.map erase →
      idx'.map erase = idx.map erase → CtorArg.Annotates (.recur Θ' idx') (.recur Θ idx)

theorem CtorArg.Annotates.refl : ∀ a : CtorArg, a.Annotates a
  | .plain _ => .plain rfl
  | .recur _ _ => .recur rfl rfl

theorem CtorArg.Annotates.symm {a' a : CtorArg} (h : a'.Annotates a) : a.Annotates a' := by
  cases h with
  | plain h => exact .plain h.symm
  | recur h₁ h₂ => exact .recur h₁.symm h₂.symm

/-- A constructor annotates another: the same name, arguments annotating arguments, and result
indices of the same erasures. -/
structure Ctor.Annotates (c' c : Ctor) : Prop where
  name : c'.name = c.name
  args : Pointwise CtorArg.Annotates c'.args c.args
  indices : c'.indices.map erase = c.indices.map erase

theorem Pointwise.reverse {α : Type} {R : α → α → Prop} {l l' : List α}
    (h : Pointwise R l l') : Pointwise R l.reverse l'.reverse := by
  obtain ⟨hlen, h⟩ := h
  refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
  rw [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  rw [getElem_congr_idx (show l'.length - 1 - i = l.length - 1 - i by omega)]
  exact h _ (by omega)

theorem Ctor.Annotates.refl (c : Ctor) : c.Annotates c :=
  ⟨rfl, Pointwise.refl CtorArg.Annotates.refl _, rfl⟩

theorem Ctor.Annotates.symm {c' c : Ctor} (h : c'.Annotates c) : c.Annotates c' :=
  ⟨h.name.symm, h.args.symm CtorArg.Annotates.symm, h.indices.symm⟩

theorem Ctor.Annotates.args_length {c' c : Ctor} (h : c'.Annotates c) :
    c'.args.length = c.args.length :=
  h.args.1

/-- Membership in pointwise-related lists, for properties that correspond along the relation. -/
theorem Pointwise.forall_mem_iff {α : Type} {R : α → α → Prop} {P Q : α → Prop}
    {l' l : List α} (h : Pointwise R l' l) (hPQ : ∀ {x' x}, R x' x → (P x' ↔ Q x)) :
    (∀ x ∈ l', P x) ↔ ∀ x ∈ l, Q x := by
  obtain ⟨hlen, h⟩ := h
  constructor
  · intro hl x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hPQ (h i (by omega))).mp (hl _ (List.getElem_mem _))
  · intro hl x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hPQ (h i hi)).mpr (hl _ (List.getElem_mem _))

/-- A property of the erasures of the members of a list depends on the erasures only. -/
theorem forall_mem_erase_iff {P : Term → Prop} {l' l : List Term}
    (h : l'.map Term.erase = l.map Term.erase) :
    (∀ t ∈ l', P t.erase) ↔ ∀ t ∈ l, P t.erase := by
  constructor
  · intro hl t ht
    have : t.erase ∈ l'.map Term.erase := h ▸ List.mem_map_of_mem ht
    obtain ⟨t', ht', he⟩ := List.mem_map.mp this
    rw [← he]; exact hl t' ht'
  · intro hl t ht
    have : t.erase ∈ l.map Term.erase := h ▸ List.mem_map_of_mem ht
    obtain ⟨t', ht', he⟩ := List.mem_map.mp this
    rw [← he]; exact hl t' ht'

/-- Positivity is read on the erasures (`def:mltt-positivity`), so it corresponds along
annotation. -/
theorem CtorArg.Annotates.positive_iff {D : Name} {a' a : CtorArg} (h : a'.Annotates a) :
    a'.Positive D ↔ a.Positive D := by
  cases h with
  | plain hB => simp only [CtorArg.Positive, hB]
  | recur hΘ hidx =>
    simp only [CtorArg.Positive]
    exact and_congr (forall_mem_erase_iff (P := fun x ↦ ¬ Mentions D x) hΘ)
      (forall_mem_erase_iff (P := fun x ↦ ¬ Mentions D x) hidx)

theorem TeleFree.of_map_erase {i : Nat} : ∀ {Θ' Θ : List Term}, Θ'.map erase = Θ.map erase →
    (TeleFree i Θ' ↔ TeleFree i Θ)
  | [], [], _ => Iff.rfl
  | B' :: Θ', B :: Θ, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hlen : Θ'.length = Θ.length := by simpa using congrArg List.length h.2
    simp only [TeleFree, h.1, hlen, TeleFree.of_map_erase h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem CtorArg.Annotates.isRecur_iff {a' a : CtorArg} (h : a'.Annotates a) :
    a'.IsRecur ↔ a.IsRecur := by
  cases h <;> exact Iff.rfl

theorem CtorArg.Annotates.freeOf_iff {i : Nat} {a' a : CtorArg} (h : a'.Annotates a) :
    a'.FreeOf i ↔ a.FreeOf i := by
  cases h with
  | plain hB => simp only [CtorArg.FreeOf, hB]
  | recur hΘ _ => exact TeleFree.of_map_erase hΘ

theorem argsNondep_of_pointwise : ∀ {as' as : List CtorArg},
    Pointwise CtorArg.Annotates as' as → (IndDecl.argsNondep as' ↔ IndDecl.argsNondep as)
  | [], [], _ => Iff.rfl
  | a' :: rest', a :: rest, h => by
    obtain ⟨b, l, he, hab, hrest⟩ := h.cons_inv
    cases he
    have hlen : rest'.length = rest.length := hrest.1
    simp only [IndDecl.argsNondep]
    refine and_congr ⟨fun H j hj hr ↦ ?_, fun H j hj hr ↦ ?_⟩ (argsNondep_of_pointwise hrest)
    · exact hab.freeOf_iff.mp (H j (hlen ▸ hj) ((hrest.2 j (hlen ▸ hj)).isRecur_iff.mpr hr))
    · exact hab.freeOf_iff.mpr (H j (hlen ▸ hj) ((hrest.2 j hj).isRecur_iff.mp hr))
  | [], _ :: _, h => by simp [Pointwise] at h
  | _ :: _, [], h => by obtain ⟨b, l, he, -⟩ := h.cons_inv; cases he

theorem Ctor.Annotates.positive_iff {D : Name} {c' c : Ctor} (h : c'.Annotates c) :
    ((∀ a ∈ c'.args, a.Positive D) ∧ ∀ t ∈ c'.indices, ¬ Mentions D t.erase) ↔
      (∀ a ∈ c.args, a.Positive D) ∧ ∀ t ∈ c.indices, ¬ Mentions D t.erase :=
  and_congr (h.args.forall_mem_iff (fun ha ↦ ha.positive_iff))
    (forall_mem_erase_iff (P := fun x ↦ ¬ Mentions D x) h.indices)

/-- An inductive declaration annotates another: the same names, levels, and elimination, with
telescopes, indices, and constructors annotating those of the other. -/
structure IndDecl.Annotates (d' d : IndDecl) : Prop where
  name : d'.name = d.name
  recName : d'.recName = d.recName
  nlevels : d'.nlevels = d.nlevels
  params : d'.params.map erase = d.params.map erase
  indices : d'.indices.map erase = d.indices.map erase
  level : d'.level = d.level
  largeElim : d'.largeElim = d.largeElim
  ctors : Pointwise Ctor.Annotates d'.ctors d.ctors

theorem IndDecl.Annotates.refl (d : IndDecl) : d.Annotates d :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Pointwise.refl Ctor.Annotates.refl _⟩

namespace IndDecl.Annotates

variable {d' d : IndDecl} (h : d'.Annotates d)
include h

theorem symm : d.Annotates d' :=
  ⟨h.name.symm, h.recName.symm, h.nlevels.symm, h.params.symm, h.indices.symm, h.level.symm,
    h.largeElim.symm, h.ctors.symm Ctor.Annotates.symm⟩

theorem params_length : d'.params.length = d.params.length := by
  have := congrArg List.length h.params; simpa using this

/-- An annotation of a declaration is strictly positive exactly when the declaration is. -/
theorem positive_iff : d'.Positive ↔ d.Positive := by
  unfold IndDecl.Positive
  rw [h.name]
  exact h.ctors.forall_mem_iff (fun hc ↦ hc.positive_iff)

theorem nondep_iff : d'.Nondep ↔ d.Nondep :=
  h.ctors.forall_mem_iff fun hc ↦ argsNondep_of_pointwise hc.args

theorem indices_length : d'.indices.length = d.indices.length := by
  have := congrArg List.length h.indices; simpa using this

theorem ctors_length : d'.ctors.length = d.ctors.length := h.ctors.1

theorem ctor_annotates (i : Nat) (hi : i < d'.ctors.length) :
    (d'.ctors[i]).Annotates (d.ctors[i]'(h.ctors_length ▸ hi)) :=
  h.ctors.2 i hi

theorem names_eq : d'.names = d.names := by
  have hm : d'.ctors.map Ctor.name = d.ctors.map Ctor.name := by
    apply List.ext_getElem (by simp [h.ctors_length])
    intro i hi hi'
    simp only [List.getElem_map]
    exact (h.ctor_annotates i (by simpa using hi)).name
  simp [IndDecl.names, h.name, h.recName, hm]

theorem recLevels_eq : d'.recLevels = d.recLevels := by
  unfold IndDecl.recLevels; rw [h.nlevels, h.largeElim]

theorem elimLevel_eq : d'.elimLevel = d.elimLevel := by
  unfold IndDecl.elimLevel; rw [h.nlevels, h.largeElim]

theorem recArity_eq : d'.recArity = d.recArity := by
  unfold IndDecl.recArity; rw [h.params_length, h.ctors_length, h.indices_length]

theorem self_eq : d'.self = d.self := by
  unfold IndDecl.self; rw [h.name, h.nlevels]

theorem argType_erase {n : Nat} {a' a : CtorArg} (ha : a'.Annotates a) :
    erase (d'.argType n a') = erase (d.argType n a) := by
  cases ha with
  | plain hB => simpa [IndDecl.argType] using hB
  | recur hΘ hidx =>
    have hΘl : _ = _ := congrArg List.length hΘ
    simp only [List.length_map] at hΘl
    simp only [IndDecl.argType, erase_pis, erase_mkApp, List.map_append, map_erase_varsFrom,
      hΘ, hidx, hΘl, h.self_eq, h.params_length]

theorem argTypes_erase : ∀ {as' as : List CtorArg}, Pointwise CtorArg.Annotates as' as →
    (d'.argTypes as').map erase = (d.argTypes as).map erase
  | [], as, hp => by
    obtain ⟨hlen, -⟩ := hp
    cases as with
    | nil => rfl
    | cons _ _ => simp at hlen
  | a' :: as', _, hp => by
    obtain ⟨a, as, rfl, ha, hp⟩ := hp.cons_inv
    have hlen : as'.length = as.length := hp.1
    simp only [IndDecl.argTypes, List.map_cons, hlen, h.argType_erase ha, argTypes_erase hp]

theorem familyType_erase : erase d'.familyType = erase d.familyType := by
  simp only [IndDecl.familyType, erase_pis, h.params, h.indices, h.level]

theorem ctorType_erase {c' c : Ctor} (hc : c'.Annotates c) :
    erase (d'.ctorType c') = erase (d.ctorType c) := by
  simp only [IndDecl.ctorType, erase_pis, erase_mkApp, List.map_append, map_erase_varsFrom,
    h.params, h.argTypes_erase hc.args, hc.indices, hc.args_length, h.params_length, h.self_eq]

theorem motiveType_erase : erase d'.motiveType = erase d.motiveType := by
  simp only [IndDecl.motiveType, erase_pis, h.indices, h.indices_length, h.params_length,
    h.self_eq, h.elimLevel_eq]

omit h in
theorem ihTypesFrom_erase (nC : Nat) : ∀ {as' as : List CtorArg},
    Pointwise CtorArg.Annotates as' as → ∀ (nearlier q : Nat),
    (IndDecl.ihTypesFrom nC as' nearlier q).map erase =
      (IndDecl.ihTypesFrom nC as nearlier q).map erase
  | [], as, hp, _, _ => by
    obtain ⟨hlen, -⟩ := hp
    cases as with
    | nil => rfl
    | cons _ _ => simp at hlen
  | a' :: as', _, hp, nearlier, q => by
    obtain ⟨a, as, rfl, ha, hp'⟩ := hp.cons_inv
    have hlen : as'.length = as.length := hp'.1
    cases ha with
    | plain _ =>
      simp only [IndDecl.ihTypesFrom]
      exact ihTypesFrom_erase nC hp' (nearlier + 1) q
    | recur hΘ hidx =>
      have hΘl : _ = _ := congrArg List.length hΘ
      simp only [List.length_map] at hΘl
      simp only [IndDecl.ihTypesFrom, List.map_append]
      rw [ihTypesFrom_erase nC hp' (nearlier + 1) (q + 1)]
      congr 1
      simp only [List.map_cons, List.map_nil, erase_pis, map_erase_liftTele, hΘ, hΘl, hlen,
        erase_mkApp, List.map_append, map_erase_varsFrom, map_erase_lifts, hidx]

theorem minorType_erase {c' c : Ctor} (hc : c'.Annotates c) (k₀ : Nat) :
    erase (d'.minorType c' k₀) = erase (d.minorType c k₀) := by
  have hQ : (IndDecl.ihTypesFrom (k₀ + 1) c'.args.reverse 0 0).length =
      (IndDecl.ihTypesFrom (k₀ + 1) c.args.reverse 0 0).length := by
    have := congrArg List.length (ihTypesFrom_erase (k₀ + 1) hc.args.reverse 0 0)
    simpa using this
  simp only [IndDecl.minorType, erase_pis, map_erase_liftTele, h.argTypes_erase hc.args,
    ihTypesFrom_erase (k₀ + 1) hc.args.reverse 0 0, hQ, hc.args_length, erase_mkApp,
    List.map_append, List.map_cons, List.map_nil, map_erase_varsFrom, map_erase_lifts, hc.indices,
    hc.name, h.nlevels, h.params_length]

theorem minorsFrom_erase : ∀ {cs' cs : List Ctor}, Pointwise Ctor.Annotates cs' cs →
    ∀ k₀ : Nat, (d'.minorsFrom cs' k₀).map erase = (d.minorsFrom cs k₀).map erase
  | [], cs, hp, _ => by
    obtain ⟨hlen, -⟩ := hp
    cases cs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | c' :: cs', _, hp, k₀ => by
    obtain ⟨c, cs, rfl, hc, hp⟩ := hp.cons_inv
    simp only [IndDecl.minorsFrom, List.map_append, minorsFrom_erase hp (k₀ + 1),
      List.map_cons, List.map_nil, h.minorType_erase hc k₀]

theorem recType_erase : erase d'.recType = erase d.recType := by
  simp only [IndDecl.recType, erase_pis, Term.erase, h.params, h.motiveType_erase,
    h.minorsFrom_erase h.ctors, map_erase_liftTele, h.indices, h.ctors_length, h.indices_length,
    h.params_length, erase_mkApp, List.map_append, map_erase_varsFrom, h.self_eq, List.map_cons,
    List.map_nil]

theorem ihTermsFrom_erase (m : Nat) : ∀ {as' as : List CtorArg},
    Pointwise CtorArg.Annotates as' as → ∀ (nearlier : Nat),
    (d'.ihTermsFrom m as' nearlier).map erase = (d.ihTermsFrom m as nearlier).map erase
  | [], as, hp, _ => by
    obtain ⟨hlen, -⟩ := hp
    cases as with
    | nil => rfl
    | cons _ _ => simp at hlen
  | a' :: as', _, hp, nearlier => by
    obtain ⟨a, as, rfl, ha, hp'⟩ := hp.cons_inv
    have hlen : as'.length = as.length := hp'.1
    cases ha with
    | plain _ =>
      simp only [IndDecl.ihTermsFrom]
      exact ihTermsFrom_erase m hp' (nearlier + 1)
    | recur hΘ hidx =>
      have hΘl : _ = _ := congrArg List.length hΘ
      simp only [List.length_map] at hΘl
      simp only [IndDecl.ihTermsFrom, List.map_cons]
      rw [ihTermsFrom_erase m hp' (nearlier + 1)]
      congr 1
      simp only [erase_lams, map_erase_liftTele, hΘ, hΘl, hlen, erase_mkApp, List.map_append,
        map_erase_varsFrom, map_erase_lifts, hidx, h.ctors_length, h.recName, h.recLevels_eq,
        h.params_length, List.map_cons, List.map_nil, Term.erase]

theorem template_erase {c' c : Ctor} (hc : c'.Annotates c) (k₀ : Nat) :
    erase (d'.template c' k₀) = erase (d.template c k₀) := by
  simp only [IndDecl.template, erase_mkApp, List.map_append, map_erase_varsFrom,
    h.ihTermsFrom_erase _ hc.args.reverse 0, hc.args_length, h.ctors_length]

/-- The forced fields of an annotated constructor are those of the constructor it annotates:
the condition reads only erasures. -/
theorem forcedIndex_eq {c' c : Ctor} (hc : c'.Annotates c) (l : Nat) :
    d'.forcedIndex c' l = d.forcedIndex c l := by
  have hil : c'.indices.length = c.indices.length := by
    have := congrArg List.length hc.indices; simpa using this
  have hal := hc.args_length
  have h1 : ∀ i, (c'.indices.getD i (sort .zero)).erase = (c.indices.getD i (sort .zero)).erase :=
    fun i ↦ by
      rw [← List.getD_map c'.indices (sort .zero) erase,
        ← List.getD_map c.indices (sort .zero) erase]
      exact congrArg (fun L ↦ L.getD i (erase (sort .zero))) hc.indices
  have hI : ∀ j, (d'.indices.getD j (sort .zero)).erase = (d.indices.getD j (sort .zero)).erase :=
    fun j ↦ by
      rw [← List.getD_map d'.indices (sort .zero) erase,
        ← List.getD_map d.indices (sort .zero) erase]
      exact congrArg (fun L ↦ L.getD j (erase (sort .zero))) h.indices
  have hA : ∀ k, (c'.args.getD k (.plain (sort .zero))).Annotates
      (c.args.getD k (.plain (sort .zero))) := fun k ↦ by
    by_cases hk : k < c'.args.length
    · rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (hal ▸ hk)]
      exact hc.args.2 k hk
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact CtorArg.Annotates.refl _
  have htake : ∀ i, (c'.indices.take i).map erase = (c.indices.take i).map erase := fun i ↦ by
    rw [List.map_take, List.map_take, hc.indices]
  unfold IndDecl.forcedIndex
  rw [hil, hal, h.indices_length]
  congr 1
  funext i
  simp only [h1 i, erase_liftN, h.argType_erase (hA _), erase_instRev, hI, htake]

theorem forceFields_eq {c' c : Ctor} (hc : c'.Annotates c) (is as : List Term) :
    d'.forceFields c' is as = d.forceFields c is as := by
  have key : ∀ (l : Nat) (as : List Term), d'.forceFieldsFrom c' is l as =
      d.forceFieldsFrom c is l as := by
    intro l as
    induction as generalizing l with
    | nil => rfl
    | cons a as ih =>
      simp only [IndDecl.forceFieldsFrom, IndDecl.forceField, h.forcedIndex_eq hc l, ih]
  exact key 0 as

/-- A redex of the `ι`-rules of a declaration is a redex of those of a declaration it
annotates, with reducts of the same erasure. -/
theorem iotaR_corr {t u : Term} (hι : d'.iotaR t u) :
    ∃ u₀, d.iotaR t u₀ ∧ erase u₀ = erase u := by
  obtain ⟨ls, k₀, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, hps', has, rfl, rfl⟩ := hι
  have hk' : k₀ < d.ctors.length := h.ctors_length ▸ hk
  have hc := h.ctor_annotates k₀ hk
  refine ⟨_, ⟨ls, k₀, hk', ps, C, ms, is, ls', ps', as, h.recLevels_eq ▸ hls,
    h.params_length ▸ hps, h.ctors_length ▸ hms, h.indices_length ▸ his,
    h.params_length ▸ hps', hc.args_length ▸ has, ?_, rfl⟩, ?_⟩
  · rw [h.recName, hc.name]
  · rw [erase_instRev, erase_instRev, erase_instL, erase_instL, h.template_erase hc,
      h.forceFields_eq hc]

end IndDecl.Annotates

end Eigenius
