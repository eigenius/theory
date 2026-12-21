module

public import EigeniusTheory.TypeTheory.Completeness
public import EigeniusTheory.TypeTheory.IndAnnotation

/-!
# Annotation of an environment

Chapter 2, Section 2.9.3 (`lem:mltt-env-annotation`), for environments of axioms and
definitions.

A well-formed environment is annotated declaration by declaration, each over the annotation of
the declarations before it: the type of a declaration is translated by
`prop:mltt-k1-complete` into a type of K₁, and the body of a definition into a term that checks
against it. The annotated environment `E'` annotates `E` (`Env.Annotates`: the same constants
in order, with the same parameter counts and transparency, and types and bodies with the same
erasures), is well formed, declares types of K₁ (`Env.KTyped`), and types the original declared
types as well (`Env.AnnotatedBy`). Definitional equality over the two environments is the
same relation, since the `δ`-rules of the two unfold a constant to bodies with one erasure,
which reduce to it (`AnnotatedBy.defEq`), and every judgment derivable over `E` is derivable
over `E'`, with `Conv` at each constant (`AnnotatedBy.transport`). The model clause of the
lemma is not formalized.
-/

@[expose] public section

namespace Eigenius

open Term

/-! ### Reduction under rule sets with the same definitional equality -/

namespace RuleSet

variable {S S' : RuleSet}

/-- A step of `S` is a definitional equality of `S'` when every rule of `S` is one. -/
theorem Red.defEq_of_rules (h₁ : ∀ {t u : Term}, S.R t u → S'.DefEq t u) {a b : Term}
    (h : S.Red a b) : S'.DefEq a b := by
  induction h with
  | beta A b a => exact DefEq.of_red (.beta A b a)
  | fstPair a b => exact DefEq.of_red (.fstPair a b)
  | sndPair a b => exact DefEq.of_red (.sndPair a b)
  | annE a A => exact DefEq.of_red (.annE a A)
  | jRefl a C d b a' => exact DefEq.of_red (.jRefl a C d b a')
  | rule hR => exact h₁ hR
  | pi₁ _ ih => exact DefEq.pi ih (DefEq.refl _)
  | pi₂ _ ih => exact DefEq.pi (DefEq.refl _) ih
  | lam₁ _ ih => exact DefEq.lam ih (DefEq.refl _)
  | lam₂ _ ih => exact DefEq.lam (DefEq.refl _) ih
  | app₁ _ ih => exact DefEq.app ih (DefEq.refl _)
  | app₂ _ ih => exact DefEq.app (DefEq.refl _) ih
  | sigma₁ _ ih => exact DefEq.sigma ih (DefEq.refl _)
  | sigma₂ _ ih => exact DefEq.sigma (DefEq.refl _) ih
  | pair₁ _ ih => exact DefEq.pair ih (DefEq.refl _)
  | pair₂ _ ih => exact DefEq.pair (DefEq.refl _) ih
  | fst₁ _ ih => exact DefEq.fst ih
  | snd₁ _ ih => exact DefEq.snd ih
  | ident₁ _ ih => exact DefEq.ident ih (DefEq.refl _) (DefEq.refl _)
  | ident₂ _ ih => exact DefEq.ident (DefEq.refl _) ih (DefEq.refl _)
  | ident₃ _ ih => exact DefEq.ident (DefEq.refl _) (DefEq.refl _) ih
  | refl₁ _ ih => exact DefEq.reflC ih
  | jelim₀ _ ih =>
    exact DefEq.jelim ih (DefEq.refl _) (DefEq.refl _) (DefEq.refl _) (DefEq.refl _)
  | jelim₁ _ ih =>
    exact DefEq.jelim (DefEq.refl _) ih (DefEq.refl _) (DefEq.refl _) (DefEq.refl _)
  | jelim₂ _ ih =>
    exact DefEq.jelim (DefEq.refl _) (DefEq.refl _) ih (DefEq.refl _) (DefEq.refl _)
  | jelim₃ _ ih =>
    exact DefEq.jelim (DefEq.refl _) (DefEq.refl _) (DefEq.refl _) ih (DefEq.refl _)
  | jelim₄ _ ih =>
    exact DefEq.jelim (DefEq.refl _) (DefEq.refl _) (DefEq.refl _) (DefEq.refl _) ih
  | ann₁ _ ih => exact DefEq.ann ih (DefEq.refl _)
  | ann₂ _ ih => exact DefEq.ann (DefEq.refl _) ih
  | projHit l a r => exact DefEq.of_red (.projHit l a r)
  | projMiss hne a r => exact DefEq.of_red (.projMiss hne a r)
  | recCons₁ _ ih => exact DefEq.recCons _ ih (DefEq.refl _)
  | recCons₂ _ ih => exact DefEq.recCons _ (DefEq.refl _) ih
  | rvalCons₁ _ ih => exact DefEq.rvalCons _ ih (DefEq.refl _)
  | rvalCons₂ _ ih => exact DefEq.rvalCons _ (DefEq.refl _) ih
  | proj₁ _ ih => exact DefEq.proj _ ih

theorem RedStar.defEq_of_rules (hS' : S'.Stable) (hL' : S'.LevelCompat)
    (h₁ : ∀ {t u : Term}, S.R t u → S'.DefEq t u) {a b : Term} (h : S.RedStar a b) :
    S'.DefEq a b := by
  induction h with
  | refl => exact DefEq.refl _
  | tail _ h ih => exact ih.trans hS' hL' (Red.defEq_of_rules h₁ h)

/-- Definitional equality of `S` is contained in that of `S'` when every rule of `S` is a
definitional equality of `S'`. -/
theorem DefEq.of_rules (hS' : S'.Stable) (hL' : S'.LevelCompat)
    (h₁ : ∀ {t u : Term}, S.R t u → S'.DefEq t u) {a b : Term} (h : S.DefEq a b) :
    S'.DefEq a b := by
  obtain ⟨a', b', ha, hb, hl⟩ := h
  exact (RedStar.defEq_of_rules hS' hL' h₁ ha).trans hS' hL'
    ((DefEq.of_lequiv hl).trans hS' hL' (RedStar.defEq_of_rules hS' hL' h₁ hb).symm)

/-- Two rule sets whose rules are definitional equalities of each other have one definitional
equality. -/
theorem DefEq.iff_of_rules (hS : S.Stable) (hL : S.LevelCompat) (hS' : S'.Stable)
    (hL' : S'.LevelCompat) (h₁ : ∀ {t u : Term}, S.R t u → S'.DefEq t u)
    (h₂ : ∀ {t u : Term}, S'.R t u → S.DefEq t u) {a b : Term} :
    S.DefEq a b ↔ S'.DefEq a b :=
  ⟨DefEq.of_rules hS' hL' h₁, DefEq.of_rules hS hL h₂⟩

end RuleSet

/-! ### Monotonicity of K₀ and K₁ in the environment -/

variable {E E' : Env} {S S' : RuleSet} {U : Nat} {k1 : Bool}

/-- A judgment of K₀ or K₁ holds in every environment whose lookups and class systems extend
the given one, under every rule set that contains the given one (the bidirectional form of
`Derivable.mono`). -/
theorem Bidir.mono (hT : ∀ c x, E.type? c = some x → E'.type? c = some x)
    (hS : ∀ {t u}, S.R t u → S'.R t u) (hK : E.KGLe E' S') {j : KJudgment}
    (h : Bidir E S U k1 j) : Bidir E' S' U k1 j := by
  induction h with
  | var hi => exact .var hi
  | sort hℓ => exact .sort hℓ
  | const hc hlen hls => exact .const (hT _ _ hc) hlen hls
  | piF _ hC₁ _ hC₂ ih₁ ih₂ =>
    exact .piF ih₁ (Env.TypeSort.mono hS hK hC₁) ih₂ (Env.TypeSort.mono hS hK hC₂)
  | infLam _ hC _ ih₁ ih₂ => exact .infLam ih₁ (Env.TypeSort.mono hS hK hC) ih₂
  | infApp _ hC _ _ ih₁ ih₂ ih₃ => exact .infApp ih₁ (RuleSet.DefEq.mono hS hC) ih₂ ih₃
  | sigmaF _ hC₁ _ hC₂ ih₁ ih₂ =>
    exact .sigmaF ih₁ (Env.TypeSort.mono hS hK hC₁) ih₂ (Env.TypeSort.mono hS hK hC₂)
  | infFst _ hC _ ih₁ ih₂ => exact .infFst ih₁ (RuleSet.DefEq.mono hS hC) ih₂
  | infSnd _ hC _ ih₁ ih₂ => exact .infSnd ih₁ (RuleSet.DefEq.mono hS hC) ih₂
  | idF _ hC _ _ ih₁ ih₂ ih₃ => exact .idF ih₁ (Env.TypeSort.mono hS hK hC) ih₂ ih₃
  | infJ _ hT' _ _ _ _ _ ih₁ ih₂ ihA ih₃ ih₄ ih₅ =>
    exact .infJ ih₁ (RuleSet.DefEq.mono hS hT') ih₂ ihA ih₃ ih₄ ih₅
  | infAnn _ hC _ ih₁ ih₂ => exact .infAnn ih₁ (Env.TypeSort.mono hS hK hC) ih₂
  | chkLam _ hD hC _ _ hC' hAA' _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkLam ih₁ (Env.TypeSort.mono hS hK hD) (RuleSet.DefEq.mono hS hC) ih₂ ih₃
      (Env.TypeSort.mono hS hK hC') (RuleSet.DefEq.mono hS hAA') ih₄
  | chkPair _ hD hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkPair ih₁ (Env.TypeSort.mono hS hK hD) (RuleSet.DefEq.mono hS hC) ih₂ ih₃ ih₄
  | chkRefl _ hD hC _ _ hxa hay ih₁ ih₂ ih₃ =>
    exact .chkRefl ih₁ (Env.TypeSort.mono hS hK hD) (RuleSet.DefEq.mono hS hC) ih₂ ih₃
      (RuleSet.DefEq.mono hS hxa) (RuleSet.DefEq.mono hS hay)
  | chkSub _ hD _ _ ih₁ ih₂ ih₃ =>
    exact .chkSub ih₁ (Env.TypeSort.mono hS hK hD) ih₂ ih₃
  | subConv hAB => exact .subConv (RuleSet.DefEq.mono hS hAB)
  | subCum hAm hBn hmn hm hn =>
    exact .subCum (RuleSet.DefEq.mono hS hAm) (RuleSet.DefEq.mono hS hBn) hmn hm hn
  | subPi hk hA hB _ _ hAA _ ih₁ ih₂ ih₃ =>
    exact .subPi hk (RuleSet.DefEq.mono hS hA) (RuleSet.DefEq.mono hS hB) ih₁ ih₂
      (RuleSet.DefEq.mono hS hAA) ih₃
  | subClassEnt hk hA hB hC =>
    exact .subClassEnt hk (RuleSet.DefEq.mono hS hA) (RuleSet.DefEq.mono hS hB) (hC.mono hK)
  | subClassSub hk hA hB hC =>
    exact .subClassSub hk (RuleSet.DefEq.mono hS hA) (RuleSet.DefEq.mono hS hB) (hC.mono hK)
  | chkSing hk _ hD hC hs hl _ _ ih₁ ih₂ ih₃ =>
    exact .chkSing hk ih₁ (Env.TypeSort.mono hS hK hD) (RuleSet.DefEq.mono hS hC) (hs.mono hK) hl
      ih₂ ih₃
  | chkJoin hk _ hD hC hj hl _ _ hT _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkJoin hk ih₁ (Env.TypeSort.mono hS hK hD) (RuleSet.DefEq.mono hS hC) (hj.mono hK) hl
      ih₂ ih₃ hT ih₄
  | subJoinI hk hB hj hl _ _ hT _ ih₁ ih₂ ih₃ =>
    exact .subJoinI hk (RuleSet.DefEq.mono hS hB) (hj.mono hK) hl ih₁ ih₂ hT ih₃
  | subJoinL hk hA hj hl _ _ hB _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact .subJoinL hk (RuleSet.DefEq.mono hS hA) (hj.mono hK) hl ih₁ ih₂
      (Env.IsJoinTarget.mono hS hK hB) ih₃ ih₄
  | subSing hk hA hs hl _ _ hB _ ih₁ ih₂ ih₃ =>
    exact .subSing hk (RuleSet.DefEq.mono hS hA) (hs.mono hK) hl ih₁ ih₂
      (Env.IsGraphType.mono hS hK hB) ih₃
  | recEmptyF hk hw => exact .recEmptyF hk hw
  | recConsF hk _ hC₁ hu _ hRt hfr ih₁ ih₂ =>
    exact .recConsF hk ih₁ (Env.TypeSort.mono hS hK hC₁) hu ih₂ hRt hfr
  | infProj hk _ hC _ hRt hf ih₁ ih₂ =>
    exact .infProj hk ih₁ (RuleSet.DefEq.mono hS hC) ih₂ hRt hf
  | chkRvalEmpty hk _ hD hC hw ih =>
    exact .chkRvalEmpty hk ih (Env.TypeSort.mono hS hK hD) (RuleSet.DefEq.mono hS hC) hw
  | chkRvalConsHit hk _ hD hC _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact .chkRvalConsHit hk ih₁ (Env.TypeSort.mono hS hK hD) (RuleSet.DefEq.mono hS hC)
      ih₂ ih₃ ih₄
  | chkRvalConsExtra hk _ hD hC _ hRt hfr _ hTT₀ _ hUT hu _ ih₁ ih₂ ih₃ ih₄ ih₅ =>
    exact .chkRvalConsExtra hk ih₁ (Env.TypeSort.mono hS hK hD) (RuleSet.DefEq.mono hS hC)
      ih₂ hRt hfr ih₃ (RuleSet.DefEq.mono hS hTT₀) ih₄ (Env.TypeSort.mono hS hK hUT) hu ih₅
  | subRec hk hA hB _ _ hw hsub _ ih₁ ih₂ ih₃ =>
    exact .subRec hk (RuleSet.DefEq.mono hS hA) (RuleSet.DefEq.mono hS hB) ih₁ ih₂ hw hsub ih₃
  | chkClassMem hk _ hD hT hc ih =>
    exact .chkClassMem hk ih (Env.TypeSort.mono hS hK hD) (RuleSet.DefEq.mono hS hT) (hc.mono hK)
  | subClassSet hk hA hB hc hcum hℓ =>
    exact .subClassSet hk (RuleSet.DefEq.mono hS hA) (RuleSet.DefEq.mono hS hB)
      (hc.mono hK) hcum hℓ
  | subClassVar hk hc _ _ hD hB ih₁ ih₂ =>
    exact .subClassVar hk (hc.mono hK) ih₁ ih₂ (RuleSet.DefEq.mono hS hD)
      (RuleSet.DefEq.mono hS hB)
  | subRef hk hr hl hl' hA hB hR hR' hcs hcs' hC hC' _ _ _ hanc ih₁ ih₂ ih₃ =>
    exact .subRef hk (hr.mono hK) hl hl' (RuleSet.DefEq.mono hS hA) (RuleSet.DefEq.mono hS hB)
      hR hR' hcs hcs' (fun C hCm ↦ (hC C hCm).mono hK) (fun C hCm ↦ (hC' C hCm).mono hK)
      ih₁ ih₂ ih₃ (fun D' hD' ↦ let ⟨D, hD, hA'⟩ := hanc D' hD'; ⟨D, hD, hA'.mono hK⟩)

/-- Environment weakening for K₀ and K₁. -/
theorem Bidir.env_weakening {E' : Env} {j : KJudgment} (h : Bidir E E.rules U k1 j) :
    Bidir (E ++ E') (E ++ E').rules U k1 j :=
  h.mono (fun _ _ ↦ Env.type?_append) Env.rules_append Env.KGLe.append

theorem KType.env_weakening {E' : Env} {Γ : Ctx} {A : Term} (h : KType E E.rules U k1 Γ A) :
    KType (E ++ E') (E ++ E').rules U k1 Γ A := by
  obtain ⟨D, ℓ, hD, hDℓ⟩ := h
  exact ⟨D, ℓ, hD.env_weakening, Env.TypeSort.mono Env.rules_append Env.KGLe.append hDℓ⟩

/-! ### Annotated declarations and environments -/

/-- `d'` annotates `d`: the same constant, parameter count, and transparency, with a type and a
body of the same erasures. -/
inductive Decl.Annotates : Decl → Decl → Prop
  | ax {c : Name} {n : Nat} {A' A : Term} :
      A'.erase = A.erase → Decl.Annotates (.ax c n A') (.ax c n A)
  | defn {c : Name} {n : Nat} {A' A t' t : Term} {tr : Bool} :
      A'.erase = A.erase → t'.erase = t.erase →
      Decl.Annotates (.defn c n A' t' tr) (.defn c n A t tr)
  | ind {d' d : IndDecl} : d'.Annotates d → Decl.Annotates (.ind d') (.ind d)
  /-- A class system annotates itself: its declared types have no annotations. -/
  | kg {k : KGDecl} : Decl.Annotates (.kg k) (.kg k)

theorem Decl.Annotates.refl : ∀ d : Decl, d.Annotates d
  | .ax _ _ _ => .ax rfl
  | .defn _ _ _ _ _ => .defn rfl rfl
  | .ind d => .ind (IndDecl.Annotates.refl d)
  | .kg _ => .kg

/-- A constructor found by its name among constructors annotating others corresponds to the
one found among the latter. -/
theorem Pointwise.find?_ctor {c : Name} : ∀ {cs' cs : List Ctor},
    Pointwise Ctor.Annotates cs' cs → ∀ {k : Ctor}, cs.find? (fun k ↦ k.name = c) = some k →
    ∃ k', cs'.find? (fun k ↦ k.name = c) = some k' ∧ k'.Annotates k
  | [], cs, hp, k, hk => by
    obtain ⟨hlen, -⟩ := hp
    cases cs with
    | nil => simp at hk
    | cons _ _ => simp at hlen
  | k₀' :: cs', _, hp, k, hk => by
    obtain ⟨k₀, cs, rfl, hk₀, hp'⟩ := hp.cons_inv
    by_cases hn : k₀.name = c
    · rw [List.find?_cons_of_pos (by simpa using hn)] at hk
      cases hk
      exact ⟨k₀', List.find?_cons_of_pos (by simpa [hk₀.name] using hn), hk₀⟩
    · rw [List.find?_cons_of_neg (by simpa using hn)] at hk
      obtain ⟨k', hk', hkk⟩ := Pointwise.find?_ctor hp' hk
      exact ⟨k', by rw [List.find?_cons_of_neg (by simpa [hk₀.name] using hn)]; exact hk', hkk⟩

namespace Decl.Annotates

theorem names_eq {d' d : Decl} (h : d'.Annotates d) : d'.names = d.names := by
  cases h with
  | ax _ => rfl
  | defn _ _ => rfl
  | ind h => simpa [Decl.names] using h.names_eq
  | kg => rfl

theorem typeOf?_corr {d' d : Decl} (h : d'.Annotates d) {c : Name} {n : Nat} {A : Term}
    (hc : d.typeOf? c = some (n, A)) : ∃ A', d'.typeOf? c = some (n, A') ∧ A'.erase = A.erase := by
  cases h with
  | ax hA =>
    simp only [Decl.typeOf?] at hc ⊢
    split_ifs at hc ⊢
    cases hc
    exact ⟨_, rfl, hA⟩
  | defn hA _ =>
    simp only [Decl.typeOf?] at hc ⊢
    split_ifs at hc ⊢
    cases hc
    exact ⟨_, rfl, hA⟩
  | ind hd =>
    simp only [Decl.typeOf?] at hc ⊢
    rw [hd.name, hd.recName]
    split_ifs at hc ⊢
    · cases hc
      exact ⟨_, by rw [hd.nlevels], hd.familyType_erase⟩
    · cases hc
      exact ⟨_, by rw [hd.recLevels_eq], hd.recType_erase⟩
    · obtain ⟨k, hk, hkx⟩ := Option.map_eq_some_iff.mp hc
      cases hkx
      obtain ⟨k', hk', hkk⟩ := Pointwise.find?_ctor hd.ctors hk
      exact ⟨_, by rw [hk', Option.map_some, hd.nlevels], hd.ctorType_erase hkk⟩
  | kg => exact ⟨_, hc, rfl⟩

theorem bodyOf?_erase {d' d : Decl} (h : d'.Annotates d) (c : Name) :
    (d'.bodyOf? c).map Term.erase = (d.bodyOf? c).map Term.erase := by
  cases h with
  | ax _ => rfl
  | defn _ ht =>
    rename_i tr _
    cases tr with
    | true =>
      simp only [Decl.bodyOf?]
      split_ifs <;> simp [ht]
    | false => rfl
  | ind _ => rfl
  | kg => rfl

end Decl.Annotates

/-- The names of each declaration of an environment are not bound by an earlier one. -/
def Env.FreshNames (E : Env) : Prop :=
  ∀ i j (hi : i < E.length) (hj : j < E.length), i < j → ∀ c ∈ E[j].names, c ∉ E[i].names

/-- A well-formed environment binds each name once. -/
theorem Env.WF.freshNames {E : Env} (h : E.WF) : E.FreshNames := by
  have key : ∀ {E₀ : Env} {D : Decl}, E₀.FreshNames → (∀ c ∈ D.names, E₀.find? c = none) →
      (E₀ ++ [D]).FreshNames := by
    intro E₀ D hf hD i j hi hj hij c hc
    rw [List.length_append, List.length_singleton] at hi hj
    by_cases hj' : j < E₀.length
    · rw [List.getElem_append_left hj'] at hc
      rw [List.getElem_append_left (by omega)]
      exact hf i j (by omega) hj' hij c hc
    · have hjE : j = E₀.length := by omega
      rw [List.getElem_append_right (by omega), getElem_congr_idx (show j - E₀.length = 0 by
        omega), List.getElem_singleton] at hc
      rw [List.getElem_append_left (by omega)]
      have := hD c hc
      unfold Env.find? at this
      rw [List.find?_eq_none] at this
      intro hmem
      exact this _ (List.getElem_mem _) (by simpa using hmem)
  induction h with
  | empty => intro i j hi _ _ _ _; simp at hi
  | ax _ hc _ ih => exact key ih (fun c' hc' ↦ by simp [Decl.names] at hc'; subst hc'; exact hc)
  | defn _ hc _ _ ih =>
    exact key ih (fun c' hc' ↦ by simp [Decl.names] at hc'; subst hc'; exact hc)
  | ind _ hfresh _ _ ih => exact key ih (fun c' hc' ↦ hfresh c' (by simpa [Decl.names] using hc'))
  | kg _ hfresh _ ih => exact key ih hfresh

/-- A declaration with a name occurs at one position of an environment with fresh names. -/
theorem Env.FreshNames.eq_of_getElem_eq {E : Env} (hf : E.FreshNames) {D : Decl}
    (hne : D.names ≠ []) {i j : Nat} (hi : i < E.length) (hj : j < E.length)
    (h₁ : E[i] = D) (h₂ : E[j] = D) : i = j := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil D.names hne
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd (h₁ ▸ hc) (hf i j hi hj hij c (h₂ ▸ hc))
  · exact hij
  · exact absurd (h₂ ▸ hc) (hf j i hj hi hij c (h₁ ▸ hc))

/-- An inductive declaration of a well-formed environment is closed. -/
theorem Env.WF.closed_of_mem {E : Env} (h : E.WF) {d : IndDecl} (hd : Decl.ind d ∈ E) :
    d.Closed := by
  induction h with
  | empty => simp at hd
  | ax _ _ _ ih =>
    rcases List.mem_append.mp hd with hd | hd
    · exact ih hd
    · simp at hd
  | defn _ _ _ _ ih =>
    rcases List.mem_append.mp hd with hd | hd
    · exact ih hd
    · simp at hd
  | ind hW _ _ hadm ih =>
    rcases List.mem_append.mp hd with hd | hd
    · exact ih hd
    · rw [List.mem_singleton] at hd
      cases hd
      exact hadm.closed hW.closedTypes
  | kg _ _ _ ih =>
    rcases List.mem_append.mp hd with hd | hd
    · exact ih hd
    · simp at hd

/-- `E'` annotates `E`: declaration by declaration, in order. -/
inductive Env.Annotates : Env → Env → Prop
  | nil : Env.Annotates [] []
  | snoc {E' E : Env} {d' d : Decl} :
      Env.Annotates E' E → d'.Annotates d → Env.Annotates (E' ++ [d']) (E ++ [d])

namespace Env.Annotates

theorem refl (E : Env) : E.Annotates E := by
  induction E using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton E d ih => exact .snoc ih (Decl.Annotates.refl d)

/-- The lookups of annotated environments correspond. -/
theorem find?_corr {E' E : Env} (h : E'.Annotates E) (c : Name) :
    (E'.find? c = none ∧ E.find? c = none) ∨
    ∃ d' d, E'.find? c = some d' ∧ E.find? c = some d ∧ d'.Annotates d := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | snoc _ hd ih =>
    rename_i d' d _
    rw [Env.find?_append_singleton, Env.find?_append_singleton]
    rcases ih with ⟨h₁, h₂⟩ | ⟨d₁', d₁, h₁, h₂, hd₁⟩
    · rw [h₁, h₂, Option.none_or, Option.none_or, hd.names_eq]
      by_cases hc : c ∈ d.names
      · rw [ite_eq_left hc, ite_eq_left hc]
        exact Or.inr ⟨d', d, rfl, rfl, hd⟩
      · rw [ite_eq_right hc, ite_eq_right hc]
        exact Or.inl ⟨rfl, rfl⟩
    · rw [h₁, h₂, Option.some_or, Option.some_or]
      exact Or.inr ⟨d₁', d₁, rfl, rfl, hd₁⟩

theorem find?_none {E' E : Env} (h : E'.Annotates E) {c : Name} (hc : E.find? c = none) :
    E'.find? c = none := by
  rcases h.find?_corr c with ⟨h₁, -⟩ | ⟨_, _, -, h₂, -⟩
  · exact h₁
  · rw [hc] at h₂; cases h₂

/-- A class system in force over `E` is in force over an annotation of `E`, its constants
without rules there. -/
theorem kgLe {E' E : Env} (h : E'.Annotates E) : E.KGLe E' E'.rules := by
  intro c k hc
  rcases h.find?_corr c with ⟨-, h₂⟩ | ⟨d', d, h₁, h₂, hd⟩
  · rw [hc] at h₂; cases h₂
  · rw [hc] at h₂
    cases h₂
    cases hd
    exact ⟨h₁, Env.arity_kg h₁⟩

theorem type?_corr {E' E : Env} (h : E'.Annotates E) {c : Name} {n : Nat} {A : Term}
    (hc : E.type? c = some (n, A)) : ∃ A', E'.type? c = some (n, A') ∧ A'.erase = A.erase := by
  unfold Env.type? at hc ⊢
  rcases h.find?_corr c with ⟨-, h₂⟩ | ⟨d', d, h₁, h₂, hd⟩
  · rw [h₂] at hc; cases hc
  · rw [h₂] at hc
    rw [h₁]
    exact hd.typeOf?_corr hc

/-- The bodies of annotated environments erase to the same terms. -/
theorem body?_erase {E' E : Env} (h : E'.Annotates E) (c : Name) :
    (E'.body? c).map Term.erase = (E.body? c).map Term.erase := by
  unfold Env.body?
  rcases h.find?_corr c with ⟨h₁, h₂⟩ | ⟨d', d, h₁, h₂, hd⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂]
    exact hd.bodyOf?_erase c

theorem length_eq {E' E : Env} (h : E'.Annotates E) : E'.length = E.length := by
  induction h with
  | nil => rfl
  | snoc _ _ ih => simp [ih]

theorem find?_none' {E' E : Env} (h : E'.Annotates E) {c : Name} (hc : E'.find? c = none) :
    E.find? c = none := by
  rcases h.find?_corr c with ⟨-, h₂⟩ | ⟨_, _, h₁, -, -⟩
  · exact h₂
  · rw [hc] at h₁; cases h₁

/-- The lookups of annotated environments find the declarations at one position. -/
theorem find?_pos {E' E : Env} (h : E'.Annotates E) {c : Name} {D' : Decl}
    (hc : E'.find? c = some D') :
    ∃ (i : Nat) (hi : i < E'.length) (hi' : i < E.length), E'[i] = D' ∧ E.find? c = some E[i] ∧
      D'.Annotates E[i] := by
  induction h with
  | nil => simp [Env.find?] at hc
  | snoc hE hd ih =>
    rename_i E₀' E₀ d' d
    rw [Env.find?_append_singleton] at hc
    cases hf : E₀'.find? c with
    | some D₀ =>
      rw [hf, Option.some_or] at hc
      cases hc
      obtain ⟨i, hi, hi', h₁, h₂, h₃⟩ := ih hf
      refine ⟨i, by simp; omega, by simp; omega, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hi]; exact h₁
      · rw [Env.find?_append_singleton, h₂, Option.some_or, List.getElem_append_left hi']
      · rw [List.getElem_append_left hi']; exact h₃
    | none =>
      rw [hf, Option.none_or] at hc
      split_ifs at hc with hmem
      cases hc
      have hlen := hE.length_eq
      refine ⟨E₀'.length, by simp, by simp [hlen], ?_, ?_, ?_⟩
      · rw [List.getElem_append_right (Nat.le_refl _)]; simp
      · rw [Env.find?_append_singleton, hE.find?_none' hf, Option.none_or,
          ite_eq_left (hd.names_eq ▸ hmem), List.getElem_append_right (by omega)]
        simp [hlen]
      · rw [List.getElem_append_right (by omega)]
        simpa [hlen] using hd

/-- The lookups of annotated environments find the declarations at one position, from the
original environment. -/
theorem find?_pos' {E' E : Env} (h : E'.Annotates E) {c : Name} {D : Decl}
    (hc : E.find? c = some D) :
    ∃ (i : Nat) (hi : i < E'.length) (hi' : i < E.length), E[i] = D ∧ E'.find? c = some E'[i] ∧
      E'[i].Annotates D := by
  induction h with
  | nil => simp [Env.find?] at hc
  | snoc hE hd ih =>
    rename_i E₀' E₀ d' d
    rw [Env.find?_append_singleton] at hc
    cases hf : E₀.find? c with
    | some D₀ =>
      rw [hf, Option.some_or] at hc
      cases hc
      obtain ⟨i, hi, hi', h₁, h₂, h₃⟩ := ih hf
      refine ⟨i, by simp; omega, by simp; omega, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hi']; exact h₁
      · rw [Env.find?_append_singleton, h₂, Option.some_or, List.getElem_append_left hi]
      · rw [List.getElem_append_left hi]; exact h₃
    | none =>
      rw [hf, Option.none_or] at hc
      split_ifs at hc with hmem
      cases hc
      have hlen := hE.length_eq
      refine ⟨E₀.length, by simp [hlen], by simp, ?_, ?_, ?_⟩
      · rw [List.getElem_append_right (Nat.le_refl _)]; simp
      · rw [Env.find?_append_singleton, hE.find?_none hf, Option.none_or,
          ite_eq_left (hd.names_eq ▸ hmem), List.getElem_append_right (by omega)]
        simp [hlen]
      · rw [List.getElem_append_right (by omega)]
        simpa [hlen] using hd

/-- An inductive declaration in force in an annotated environment with fresh names annotates
one in force in the original environment. -/
theorem inForce_corr {E' E : Env} (h : E'.Annotates E) (hf : E'.FreshNames) {d' : IndDecl}
    (hin : E'.InForce d') : ∃ d, d'.Annotates d ∧ E.InForce d := by
  obtain ⟨i, hi, hi', h₁, h₂, h₃⟩ := h.find?_pos hin.1
  generalize hEi : E[i] = D at h₂ h₃
  obtain ⟨d, hd, rfl⟩ : ∃ d, d'.Annotates d ∧ D = Decl.ind d := by
    cases h₃ with
    | ind hd => exact ⟨_, hd, rfl⟩
  have hne : (Decl.ind d').names ≠ [] := by simp [Decl.names, IndDecl.names]
  have same : ∀ {c : Name}, E'.find? c = some (Decl.ind d') → E.find? c = some (Decl.ind d) := by
    intro c hc
    obtain ⟨j, hj, hj', hj₁, hj₂, -⟩ := h.find?_pos hc
    have := hf.eq_of_getElem_eq hne hj hi hj₁ h₁
    subst this
    rwa [hEi] at hj₂
  refine ⟨d, hd, hd.name ▸ h₂, ?_, ?_⟩
  · have := same hin.2.1
    rwa [hd.recName] at this
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hj' : j < d'.ctors.length := by rw [hd.ctors_length]; exact hj
    have hc' := hd.ctor_annotates j hj'
    have := same (hin.2.2 (d'.ctors[j]'hj') (List.getElem_mem hj'))
    rwa [hc'.name] at this

/-- An inductive declaration in force in the original environment with fresh names is
annotated by one in force in the annotated environment. -/
theorem inForce_corr' {E' E : Env} (h : E'.Annotates E) (hf : E.FreshNames) {d : IndDecl}
    (hin : E.InForce d) : ∃ d', d'.Annotates d ∧ E'.InForce d' := by
  obtain ⟨i, hi, hi', h₁, h₂, h₃⟩ := h.find?_pos' hin.1
  generalize hEi : E'[i] = D' at h₂ h₃
  obtain ⟨d', hd, rfl⟩ : ∃ d', d'.Annotates d ∧ D' = Decl.ind d' := by
    cases h₃ with
    | ind hd => exact ⟨_, hd, rfl⟩
  have hne : (Decl.ind d).names ≠ [] := by simp [Decl.names, IndDecl.names]
  have same : ∀ {c : Name}, E.find? c = some (Decl.ind d) → E'.find? c = some (Decl.ind d') := by
    intro c hc
    obtain ⟨j, hj, hj', hj₁, hj₂, -⟩ := h.find?_pos' hc
    have := hf.eq_of_getElem_eq hne hj' hi' hj₁ h₁
    subst this
    rwa [hEi] at hj₂
  refine ⟨d', hd, hd.name.symm ▸ h₂, ?_, ?_⟩
  · have := same hin.2.1
    rwa [← hd.recName] at this
  · intro c' hc'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
    have hc := hd.ctor_annotates j hj
    have hj' : j < d.ctors.length := by rw [← hd.ctors_length]; exact hj
    have := same (hin.2.2 (d.ctors[j]'hj') (List.getElem_mem hj'))
    rwa [← hc.name] at this

end Env.Annotates

/-- From equal erasures of optional bodies: a body on one side gives one on the other. -/
theorem Option.map_erase_eq_some {o o' : Option Term} {t : Term}
    (h : o.map Term.erase = o'.map Term.erase) (ht : o = some t) :
    ∃ t', o' = some t' ∧ t'.erase = t.erase := by
  subst ht
  cases o' with
  | none => simp at h
  | some t' => exact ⟨t', rfl, (Option.some.inj h).symm⟩

/-! ### The invariant of the annotation -/

/-- `E'` is an annotation of `E` in the sense of `lem:mltt-env-annotation`: it annotates `E`,
is well formed, declares types of K₁, and types the original declared types. -/
structure Env.AnnotatedBy (E' E : Env) : Prop where
  ann : E'.Annotates E
  wf : E'.WF
  ktyped : E'.KTyped E'.rules true
  typed : ∀ c n A, E.type? c = some (n, A) → ∃ ℓ, HasType E' E'.rules n [] A (Term.sort ℓ)

namespace Env.AnnotatedBy

/-- A well-formed environment whose declared types are types of K₁, as the kernel checks them,
is an annotation of itself. -/
theorem refl {E : Env} (hW : E.WF) (hK : E.KTyped E.rules true) : E.AnnotatedBy E :=
  ⟨Env.Annotates.refl E, hW, hK, hW.typedDecls⟩

/-- `lem:mltt-env-annotation` (2): definitional equality over the two environments is one
relation. A `δ`-step of either environment unfolds a constant to a body of the same erasure as
the other's, and an `ι`-step of either rewrites a redex of a declaration of the other with a
reduct of the same erasure. -/
theorem defEq {E' E : Env} (hW : E.WF) (h : E'.AnnotatedBy E) {a b : Term} :
    E.rules.DefEq a b ↔ E'.rules.DefEq a b := by
  have hE := hW.closedBodies
  have hE' := h.wf.closedBodies
  refine RuleSet.DefEq.iff_of_rules (Env.rules_stable E) (Env.rules_levelCompat E)
    (Env.rules_stable E') (Env.rules_levelCompat E') ?_ ?_
  · rintro t u (hR | ⟨d, hin, -, hdist, hι⟩)
    · obtain ⟨c, ls, body, hb, -, rfl, rfl⟩ := hR
      obtain ⟨body', hb', he⟩ := Option.map_erase_eq_some (h.ann.body?_erase c).symm hb
      have hstep : E'.rules.DefEq (const c ls) (body'.instL ls) :=
        RuleSet.DefEq.of_red (.rule (Or.inl ⟨c, ls, body', hb', hE' c body' hb', rfl, rfl⟩))
      exact hstep.trans (Env.rules_stable E') (Env.rules_levelCompat E')
        (RuleSet.DefEq.of_erase_eq (by rw [erase_instL, erase_instL, he]))
    · obtain ⟨d', hd, hin'⟩ := h.ann.inForce_corr' hW.freshNames hin
      obtain ⟨u', hι', he⟩ := hd.symm.iotaR_corr hι
      have hdist' : d'.NamesDistinct := by
        unfold IndDecl.NamesDistinct; rw [hd.names_eq]; exact hdist
      have hstep : E'.rules.DefEq t u' :=
        RuleSet.DefEq.of_red (.rule (Or.inr ⟨d', hin',
          h.wf.closed_of_mem (List.mem_of_find?_eq_some hin'.1), hdist', hι'⟩))
      exact hstep.trans (Env.rules_stable E') (Env.rules_levelCompat E')
        (RuleSet.DefEq.of_erase_eq he)
  · rintro t u (hR | ⟨d', hin', -, hdist', hι'⟩)
    · obtain ⟨c, ls, body', hb', -, rfl, rfl⟩ := hR
      obtain ⟨body, hb, he⟩ := Option.map_erase_eq_some (h.ann.body?_erase c) hb'
      have hstep : E.rules.DefEq (const c ls) (body.instL ls) :=
        RuleSet.DefEq.of_red (.rule (Or.inl ⟨c, ls, body, hb, hE c body hb, rfl, rfl⟩))
      exact hstep.trans (Env.rules_stable E) (Env.rules_levelCompat E)
        (RuleSet.DefEq.of_erase_eq (by rw [erase_instL, erase_instL, he]))
    · obtain ⟨d, hd, hin⟩ := h.ann.inForce_corr h.wf.freshNames hin'
      obtain ⟨u₀, hι, he⟩ := hd.iotaR_corr hι'
      have hdist : d.NamesDistinct := by
        unfold IndDecl.NamesDistinct; rw [← hd.names_eq]; exact hdist'
      have hstep : E.rules.DefEq t u₀ :=
        RuleSet.DefEq.of_red (.rule (Or.inr ⟨d, hin,
          hW.closed_of_mem (List.mem_of_find?_eq_some hin.1), hdist, hι⟩))
      exact hstep.trans (Env.rules_stable E) (Env.rules_levelCompat E)
        (RuleSet.DefEq.of_erase_eq he)

/-- `lem:mltt-env-annotation` (3): every judgment over `E` holds over `E'`, with `Conv` at each
constant. -/
theorem transport {E' E : Env} (hW : E.WF) (h : E'.AnnotatedBy E) {U : Nat} {j : Judgment}
    (hj : Derivable E E.rules U j) : Derivable E' E'.rules U j := by
  have hE' : E'.ClosedTypes := h.wf.closedTypes
  have hD : ∀ {a b : Term}, E.rules.DefEq a b → E'.rules.DefEq a b :=
    fun hab ↦ (h.defEq hW).mp hab
  induction hj with
  | empty => exact .empty
  | ext _ ih => exact .ext ih
  | var _ hi ih => exact .var ih hi
  | conv _ hAB _ ih₁ ih₂ => exact .conv ih₁ (hD hAB) ih₂
  | sub _ _ _ ih₁ ih₂ ih₃ => exact .sub ih₁ ih₂ ih₃
  | sort _ hℓ ih => exact .sort ih hℓ
  | const hΓ hc hlen hls ih =>
    rename_i Γ c ls n A
    obtain ⟨A', hc', hAe⟩ := h.ann.type?_corr hc
    obtain ⟨ℓ, hA⟩ := h.typed c n A hc
    have hA₁ := Derivable.instL hls hA
    dsimp only [Judgment.instL] at hA₁
    simp only [Ctx.instL_nil] at hA₁
    have hA₂ := HasType.weakenMany hE' Γ (by simpa using ih) hA₁
    rw [List.append_nil, (hW.closedTypes _ _ _ hc).instL.liftN_eq (Nat.zero_le _)] at hA₂
    exact (Derivable.const ih hc' hlen hls).conv
      (RuleSet.DefEq.of_erase_eq (by rw [erase_instL, erase_instL, hAe])) hA₂
  | piF _ _ ih₁ ih₂ => exact .piF ih₁ ih₂
  | piI _ ih => exact .piI ih
  | piE _ _ ih₁ ih₂ => exact .piE ih₁ ih₂
  | sigmaF _ _ ih₁ ih₂ => exact .sigmaF ih₁ ih₂
  | sigmaI _ _ _ ih₁ ih₂ ih₃ => exact .sigmaI ih₁ ih₂ ih₃
  | sigmaE₁ _ ih => exact .sigmaE₁ ih
  | sigmaE₂ _ ih => exact .sigmaE₂ ih
  | ann _ _ ih₁ ih₂ => exact .ann ih₁ ih₂
  | idF _ _ _ ih₁ ih₂ ih₃ => exact .idF ih₁ ih₂ ih₃
  | idI _ ih => exact .idI ih
  | idE _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact .idE ih₁ ih₂ ih₃ ih₄
  | subConv hAB _ _ ih₁ ih₂ => exact .subConv (hD hAB) ih₁ ih₂
  | subCum _ hmn hm hn ih => exact .subCum ih hmn hm hn
  | subTrans _ _ _ ih₁ ih₂ ih₃ => exact .subTrans ih₁ ih₂ ih₃
  | subPi hAA _ _ _ ih₁ ih₂ ih₃ => exact .subPi (hD hAA) ih₁ ih₂ ih₃
  | subClassEnt _ hC ih => exact .subClassEnt ih (hC.mono h.ann.kgLe)
  | subClassSub _ hC ih => exact .subClassSub ih (hC.mono h.ann.kgLe)
  | singI hs _ _ ih₁ ih₂ => exact .singI (hs.mono h.ann.kgLe) ih₁ ih₂
  | subJoinI hj _ _ hT ih₁ ih₂ => exact .subJoinI (hj.mono h.ann.kgLe) ih₁ ih₂ hT
  | subJoinL hj _ _ hB _ _ ih₁ ih₂ ih₃ ih₄ =>
    refine .subJoinL (hj.mono h.ann.kgLe) ih₁ ih₂ ?_ ih₃ ih₄
    cases hB with
    | mk hBe hc => exact .mk (hD hBe) (hc.mono h.ann.kgLe)
  | subSing hs _ _ hB _ ih₁ ih₂ ih₃ =>
    refine .subSing (hs.mono h.ann.kgLe) ih₁ ih₂ ?_ ih₃
    cases hB with
    | kgConst hBe hc => exact .kgConst (hD hBe) (hc.mono h.ann.kgLe)
    | recTy hBe hR => exact .recTy (hD hBe) hR
  | recEmptyF _ hw ih => exact .recEmptyF ih hw
  | recConsF _ hu _ hR hfr ih₁ ih₂ => exact .recConsF ih₁ hu ih₂ hR hfr
  | rvalEmpty _ hw ih => exact .rvalEmpty ih hw
  | rvalConsHit _ _ _ ih₁ ih₂ ih₃ => exact .rvalConsHit ih₁ ih₂ ih₃
  | rvalConsExtra _ _ hu _ hR hfr ih₁ ih₂ ih₃ => exact .rvalConsExtra ih₁ ih₂ hu ih₃ hR hfr
  | recE _ hR hf ih => exact .recE ih hR hf
  | subRec _ _ hw hsub _ ih₁ ih₂ ih₃ => exact .subRec ih₁ ih₂ hw hsub ih₃
  | classMem _ hc ih => exact .classMem ih (hc.mono h.ann.kgLe)
  | subClassSet _ hc ih => exact .subClassSet ih (hc.mono h.ann.kgLe)
  | subClassVar hc _ ih => exact .subClassVar (hc.mono h.ann.kgLe) ih
  | subRef hr hl hl' hR hR' hcs hcs' hC hC' _ _ _ hanc ih₁ ih₂ ih₃ =>
    exact .subRef (hr.mono h.ann.kgLe) hl hl' hR hR' hcs hcs'
      (fun C hCm ↦ (hC C hCm).mono h.ann.kgLe) (fun C hCm ↦ (hC' C hCm).mono h.ann.kgLe)
      ih₁ ih₂ ih₃ (fun D' hD' ↦ let ⟨D, hD, hA'⟩ := hanc D' hD'; ⟨D, hD, hA'.mono h.ann.kgLe⟩)

end Env.AnnotatedBy

/-! ### The annotation -/

/-- A type of K₁ in the empty context is a declarative type. -/
theorem KType.sound_sort {Γ : Ctx} {A : Term} (hE : E.ClosedTypes) (hS : S.Stable)
    (hL : S.LevelCompat) (hΓ : WfCtx E S U Γ) (h : KType E S U k1 Γ A) :
    ∃ m, HasType E S U Γ A (Term.sort m) := by
  obtain ⟨D, m, hD, hDm⟩ := h
  exact ⟨m, hDm.hasType hΓ (Inf.sound hE hS hL hΓ hD)⟩

/-- The declaration's type, translated over an annotated prefix: a type of K₁ in the empty
context that annotates the original. -/
theorem Env.AnnotatedBy.translate_type {E' E : Env} (hW : E.WF) (h : E'.AnnotatedBy E)
    {n : Nat} {A : Term} {ℓ : Level} (hA : HasType E E.rules n [] A (Term.sort ℓ)) :
    ∃ A', A'.erase = A.erase ∧ KType E' E'.rules n true [] A' := by
  have hA' := h.transport hW hA
  obtain ⟨A', T', hAe, hTe, -, -, hChk⟩ := HasType.translate_closed h.wf.closedTypes
    h.wf.typedDecls h.ktyped (Env.rules_stable E') (Env.rules_levelCompat E') hA'
  exact ⟨A', hAe, Chk.ktype_of_sort (Env.rules_stable E') (Env.rules_levelCompat E') hChk
    (RuleSet.DefEq.of_erase_eq hTe) (HasType.sort_wf h.wf.closedTypes h.wf.typedDecls hA')⟩

end Eigenius
