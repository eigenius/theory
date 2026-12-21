module

public import EigeniusTheory.Institutions.Kernel

/-!
# Kernel signature morphisms

Chapter 4, Section 4.3 (`def:inst-kernel-sign`, `thm:inst-translation`, `thm:inst-ent-trans`).

A signature morphism `σ : Σ → Σ'` assigns a closed term of `Σ'` to each constant of `Σ` at each
list of levels: `σ c ℓ̄` is the chapter's `σ(c)[ℓ̄/ū]`, so the assignment commutes with level
instantiation and respects equivalent levels. Its homomorphic extension `σ̂` (`Term.mapC`)
replaces each constant by its image. The conditions are (S1) at every instance of a constant's
levels; the image of each `δ`- and `ι`-rule of `Σ` a definitional equality of `Σ'`, which is (S2)
and (S3); and, for the class systems of Chapter 5, the constants of a class system fixed and the
class systems of `Σ` in force in `Σ'`, which preserves the base cases of subsumption that
Chapter 5 adds. Since the images are closed, `σ̂` commutes with lifting and substitution, and by
naturality with level instantiation; it maps each step of reduction to a definitional equality of
`Σ'`, so definitional equality to definitional equality (`KSigMor.defEq`). The translation lemma
follows by induction on the derivation (`Derivable.mapC`). With the assignment indexed by levels,
identities and composition satisfy the laws of a category exactly (`KSigCat`); inclusions of
environments are signature morphisms (`KSigMor.ofPrefix`, `KSign.toSigCat`), and the sentence
functor and the kernel entailment system extend to the category (`KSenC`, `KEntSystemC`).
-/

@[expose] public section

namespace Eigenius

open CategoryTheory Term

/-! ### The homomorphic extension -/

namespace Term

/-- The homomorphic extension `σ̂` of an assignment of terms to constants at levels: each
constant `c.{ℓ̄}` becomes `σ c ℓ̄`. -/
def mapC (σ : Name → List Level → Term) : Term → Term
  | bvar i => bvar i
  | sort ℓ => sort ℓ
  | const c ls => σ c ls
  | pi A B => pi (A.mapC σ) (B.mapC σ)
  | lam A b => lam (A.mapC σ) (b.mapC σ)
  | app f a => app (f.mapC σ) (a.mapC σ)
  | sigma A B => sigma (A.mapC σ) (B.mapC σ)
  | pair a b => pair (a.mapC σ) (b.mapC σ)
  | fst p => fst (p.mapC σ)
  | snd p => snd (p.mapC σ)
  | ident A a b => ident (A.mapC σ) (a.mapC σ) (b.mapC σ)
  | refl a => refl (a.mapC σ)
  | jelim a C d b p => jelim (a.mapC σ) (C.mapC σ) (d.mapC σ) (b.mapC σ) (p.mapC σ)
  | ann a A => ann (a.mapC σ) (A.mapC σ)
  | recEmpty w => recEmpty w
  | recCons l A R => recCons l (A.mapC σ) (R.mapC σ)
  | rvalEmpty => rvalEmpty
  | rvalCons l a r => rvalCons l (a.mapC σ) (r.mapC σ)
  | proj r l => proj (r.mapC σ) l

variable {σ : Name → List Level → Term}

@[simp] theorem mapC_const (c : Name) (ls : List Level) : (const c ls).mapC σ = σ c ls := rfl

/-- The identity assignment extends to the identity. -/
@[simp] theorem mapC_const_id (t : Term) : t.mapC Term.const = t := by
  induction t <;> simp_all [mapC]

/-- Extensions compose. -/
theorem mapC_mapC (σ' : Name → List Level → Term) (t : Term) :
    (t.mapC σ).mapC σ' = t.mapC fun c ls ↦ (σ c ls).mapC σ' := by
  induction t <;> simp_all [mapC]

theorem mapC_mkApp (f : Term) (args : List Term) :
    (mkApp f args).mapC σ = mkApp (f.mapC σ) (args.map (mapC σ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => simp [mkApp, ih, mapC]

/-- With closed images, `σ̂` keeps terms closed. -/
theorem mapC_closedN (hσ : ∀ c ls, (σ c ls).Closed) {t : Term} {k : Nat} (h : t.ClosedN k) :
    (t.mapC σ).ClosedN k := by
  induction t generalizing k with
  | const c ls => exact (hσ c ls).mono (Nat.zero_le k)
  | _ => simp_all [mapC, ClosedN]

/-- With closed images, `σ̂` commutes with lifting. -/
theorem mapC_liftN (hσ : ∀ c ls, (σ c ls).Closed) (t : Term) (n k : Nat) :
    (t.liftN n k).mapC σ = (t.mapC σ).liftN n k := by
  induction t generalizing k with
  | const c ls => exact ((hσ c ls).liftN_eq (Nat.zero_le k)).symm
  | _ => simp_all [liftN, mapC]

theorem mapC_instVar (hσ : ∀ c ls, (σ c ls).Closed) (i : Nat) (e : Term) (k : Nat) :
    (instVar i e k).mapC σ = instVar i (e.mapC σ) k := by
  unfold instVar
  split_ifs <;> simp [mapC, mapC_liftN hσ]

/-- With closed images, `σ̂` commutes with substitution. -/
theorem mapC_inst (hσ : ∀ c ls, (σ c ls).Closed) (t e : Term) (k : Nat) :
    (t.inst e k).mapC σ = (t.mapC σ).inst (e.mapC σ) k := by
  induction t generalizing k with
  | bvar i => exact mapC_instVar hσ i e k
  | const c ls => exact ((hσ c ls).instN_eq (Nat.zero_le k)).symm
  | _ => simp_all [inst, mapC]

/-- With an assignment natural in the levels, `σ̂` commutes with level instantiation. -/
theorem mapC_instL (hnat : ∀ c ls ls', σ c (ls.map (Level.inst ls')) = (σ c ls).instL ls')
    (t : Term) (ls : List Level) : (t.instL ls).mapC σ = (t.mapC σ).instL ls := by
  induction t <;> simp_all [instL, mapC]

/-- With closed images, `σ̂` commutes with de Bruijn renaming. -/
theorem mapC_rename (hσ : ∀ c ls, (σ c ls).Closed) (r : Nat → Nat) (t : Term) :
    (t.rename r).mapC σ = (t.mapC σ).rename r := by
  induction t generalizing r with
  | const c ls => exact ((hσ c ls).rename_eq r).symm
  | _ => simp_all [rename, mapC]

/-- With closed images, `σ̂` commutes with simultaneous list instantiation. -/
theorem mapC_instList (hσ : ∀ c ls, (σ c ls).Closed) (es : List Term) (t : Term) :
    (t.instList es).mapC σ = (t.mapC σ).instList (es.map (mapC σ)) := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [instList, List.map_cons, ih, mapC_inst hσ, List.length_map]

/-- `σ̂` preserves the field labels of a record type. -/
theorem IsRecTy.recLabels_mapC {R : Term} {w : Level} (h : R.IsRecTy w) :
    (Term.mapC σ R).recLabels = R.recLabels := by
  induction h with
  | empty _ => rfl
  | cons _ _ _ _ _ ih => simp only [Term.mapC, recLabels, ih]

/-- `σ̂` preserves the record-type shape predicate `IsRecTy`. -/
theorem IsRecTy.mapC {R : Term} {w : Level} (h : R.IsRecTy w) : (Term.mapC σ R).IsRecTy w := by
  induction h with
  | empty w => exact .empty w
  | cons l A R hR hfresh ih =>
    exact .cons l (Term.mapC σ A) (Term.mapC σ R) ih (by rwa [hR.recLabels_mapC])

/-- `σ̂` commutes with building a record type from a field list. -/
theorem mapC_mkRecTy (w : Level) (fs : List (Name × Term)) :
    (mkRecTy w fs).mapC σ = mkRecTy w (fs.map fun p ↦ (p.1, p.2.mapC σ)) := by
  induction fs with
  | nil => rfl
  | cons p fs ih => simp only [mkRecTy, mapC, List.map_cons, ih]

/-- `σ̂` commutes with `recTel`. -/
theorem mapC_recTel (fs : List (Name × Term)) :
    (recTel fs).map (mapC σ) = recTel (fs.map fun p ↦ (p.1, p.2.mapC σ)) := by
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    simp only [recTel, List.map_append, List.map_cons, List.map_nil, ih]

theorem IsRecTy.recFieldTypeAux_mapC (hσ : ∀ c ls, (σ c ls).Closed) {R : Term} {w : Level}
    (hR : R.IsRecTy w) (r : Term) (l : Name) :
    ∀ (es : List Term),
      (recFieldTypeAux r l es R).map (Term.mapC σ) =
        recFieldTypeAux (Term.mapC σ r) l (es.map (Term.mapC σ)) (Term.mapC σ R) := by
  induction hR with
  | empty w => intro _; rfl
  | cons k A R' _ _ ih =>
    intro es
    simp only [recFieldTypeAux, Term.mapC]
    by_cases h : k = l
    · simp only [h, ↓reduceIte, Option.map_some, mapC_instList hσ]
    · simp only [h, ↓reduceIte]
      simpa only [List.map_append, List.map_cons, List.map_nil, Term.mapC]
        using ih (es ++ [proj r k])

/-- With closed images, `σ̂` commutes with `recFieldType?` on record types. -/
theorem IsRecTy.recFieldType?_mapC (hσ : ∀ c ls, (σ c ls).Closed) {R : Term} {w : Level}
    (hR : R.IsRecTy w) (r : Term) (l : Name) :
    (recFieldType? r l R).map (Term.mapC σ) = recFieldType? (Term.mapC σ r) l (Term.mapC σ R) :=
  hR.recFieldTypeAux_mapC hσ r l []

/-- `σ̂` commutes with `mkRefs` when it fixes the refinement constant and every class in `cs`. -/
theorem mapC_mkRefs {r : Name} {l : Level} {R : Term} {cs : List Name}
    (hr : σ r [l] = const r [l]) (hcs : ∀ C ∈ cs, σ C [] = const C []) :
    (mkRefs r l R cs).mapC σ = mkRefs r l (R.mapC σ) cs := by
  induction cs with
  | nil => rfl
  | cons C cs ih =>
    simp only [mkRefs, mkRef, mapC, hr, hcs C (List.mem_cons_self ..)]
    rw [ih fun D hD ↦ hcs D (List.mem_cons_of_mem _ hD)]

end Term

/-- With images that respect equivalent levels, `σ̂` respects level equivalence. -/
theorem LEquiv.mapC {σ : Name → List Level → Term}
    (hσ : ∀ c ls ls', Pointwise (· ≈ ·) ls ls' → LEquiv (σ c ls) (σ c ls')) {t t' : Term}
    (h : LEquiv t t') : LEquiv (t.mapC σ) (t'.mapC σ) := by
  induction h with
  | bvar i => exact .bvar i
  | sort h => exact .sort h
  | const c hls => exact hσ c _ _ hls
  | pi _ _ ih₁ ih₂ => exact .pi ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | sigma _ _ ih₁ ih₂ => exact .sigma ih₁ ih₂
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | ident _ _ _ ih₁ ih₂ ih₃ => exact .ident ih₁ ih₂ ih₃
  | reflC _ ih => exact .reflC ih
  | jelim _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ ih₄ => exact .jelim ih₀ ih₁ ih₂ ih₃ ih₄
  | ann _ _ ih₁ ih₂ => exact .ann ih₁ ih₂
  | recEmpty h => exact .recEmpty h
  | recCons l _ _ ih₁ ih₂ => exact .recCons l ih₁ ih₂
  | rvalEmpty => exact .rvalEmpty
  | rvalCons l _ _ ih₁ ih₂ => exact .rvalCons l ih₁ ih₂
  | proj l _ ih => exact .proj l ih

/-- The judgment `j` under `σ̂`. -/
def Judgment.mapC (σ : Name → List Level → Term) : Judgment → Judgment
  | .ctx Γ => .ctx (Γ.map (Term.mapC σ))
  | .typ Γ a A => .typ (Γ.map (Term.mapC σ)) (a.mapC σ) (A.mapC σ)
  | .sub Γ A B => .sub (Γ.map (Term.mapC σ)) (A.mapC σ) (B.mapC σ)

/-! ### Signature morphisms -/

/-- A kernel signature morphism `σ : E → E'` (`def:inst-kernel-sign`), with the assignment
indexed by the levels of each constant: `map c ℓ̄` is the chapter's `σ(c)[ℓ̄/ū]`. -/
@[ext]
structure KSigMor (E E' : Env) where
  /-- The assignment: the image of `c.{ℓ̄}`. -/
  map : Name → List Level → Term
  /-- The images are closed. -/
  closed : ∀ c ls, (map c ls).Closed
  /-- The assignment commutes with level instantiation. -/
  nat : ∀ c ls ls', map c (ls.map (Level.inst ls')) = (map c ls).instL ls'
  /-- Equivalent levels have equivalent images. -/
  lequiv : ∀ c ls ls', Pointwise (· ≈ ·) ls ls' → LEquiv (map c ls) (map c ls')
  /-- (S1): each image has the translated type, at every instance of the constant's levels. -/
  type : ∀ {c n A}, E.type? c = some (n, A) → ∀ {U : Nat} {ls : List Level}, ls.length = n →
    (∀ l ∈ ls, l.WF U) → HasType E' E'.rules U [] (map c ls) ((A.instL ls).mapC map)
  /-- (S2) and (S3): the image of each rule of `E`, `δ` or `ι`, is a definitional equality of
  `E'`. -/
  rules : ∀ {t u}, E.rules.R t u → E'.rules.DefEq (t.mapC map) (u.mapC map)
  /-- The constants of the class systems of Chapter 5 are fixed. -/
  kg : ∀ {c k} (ls : List Level), E.find? c = some (.kg k) → map c ls = const c ls
  /-- The class systems of `E` are in force in `E'`. -/
  kgLe : E.KGLe E' E'.rules

namespace KSigMor

variable {E E' : Env} (σ : KSigMor E E')

/-- `σ̂` maps each step of reduction of `E` to a definitional equality of `E'`. -/
theorem defEq_of_red {t u : Term} (h : E.rules.Red t u) :
    E'.rules.DefEq (t.mapC σ.map) (u.mapC σ.map) := by
  induction h with
  | beta A b a =>
    have h := RuleSet.DefEq.of_red (S := E'.rules)
      (RuleSet.Red.beta (A.mapC σ.map) (b.mapC σ.map) (a.mapC σ.map))
    rwa [← Term.mapC_inst σ.closed] at h
  | fstPair a b => exact RuleSet.DefEq.of_red (.fstPair _ _)
  | sndPair a b => exact RuleSet.DefEq.of_red (.sndPair _ _)
  | annE a A => exact RuleSet.DefEq.of_red (.annE _ _)
  | jRefl a C d b a' => exact RuleSet.DefEq.of_red (.jRefl _ _ _ _ _)
  | rule h => exact σ.rules h
  | pi₁ _ ih => exact .pi ih (.refl _)
  | pi₂ _ ih => exact .pi (.refl _) ih
  | lam₁ _ ih => exact .lam ih (.refl _)
  | lam₂ _ ih => exact .lam (.refl _) ih
  | app₁ _ ih => exact .app ih (.refl _)
  | app₂ _ ih => exact .app (.refl _) ih
  | sigma₁ _ ih => exact .sigma ih (.refl _)
  | sigma₂ _ ih => exact .sigma (.refl _) ih
  | pair₁ _ ih => exact .pair ih (.refl _)
  | pair₂ _ ih => exact .pair (.refl _) ih
  | fst₁ _ ih => exact .fst ih
  | snd₁ _ ih => exact .snd ih
  | ident₁ _ ih => exact .ident ih (.refl _) (.refl _)
  | ident₂ _ ih => exact .ident (.refl _) ih (.refl _)
  | ident₃ _ ih => exact .ident (.refl _) (.refl _) ih
  | refl₁ _ ih => exact .reflC ih
  | jelim₀ _ ih => exact .jelim ih (.refl _) (.refl _) (.refl _) (.refl _)
  | jelim₁ _ ih => exact .jelim (.refl _) ih (.refl _) (.refl _) (.refl _)
  | jelim₂ _ ih => exact .jelim (.refl _) (.refl _) ih (.refl _) (.refl _)
  | jelim₃ _ ih => exact .jelim (.refl _) (.refl _) (.refl _) ih (.refl _)
  | jelim₄ _ ih => exact .jelim (.refl _) (.refl _) (.refl _) (.refl _) ih
  | ann₁ _ ih => exact .ann ih (.refl _)
  | ann₂ _ ih => exact .ann (.refl _) ih
  | projHit l _ _ => exact RuleSet.DefEq.of_red (.projHit l _ _)
  | projMiss hne _ _ => exact RuleSet.DefEq.of_red (.projMiss hne _ _)
  | recCons₁ _ ih => exact .recCons _ ih (.refl _)
  | recCons₂ _ ih => exact .recCons _ (.refl _) ih
  | rvalCons₁ _ ih => exact .rvalCons _ ih (.refl _)
  | rvalCons₂ _ ih => exact .rvalCons _ (.refl _) ih
  | proj₁ _ ih => exact .proj _ ih

theorem defEq_of_redStar {t u : Term} (h : E.rules.RedStar t u) :
    E'.rules.DefEq (t.mapC σ.map) (u.mapC σ.map) := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih =>
    exact ih.trans (Env.rules_stable E') (Env.rules_levelCompat E') (σ.defEq_of_red h)

/-- `σ̂` maps definitional equality of `E` to definitional equality of `E'`. -/
theorem defEq {t u : Term} (h : E.rules.DefEq t u) :
    E'.rules.DefEq (t.mapC σ.map) (u.mapC σ.map) := by
  obtain ⟨t', u', ht, hu, hl⟩ := h
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  exact ((σ.defEq_of_redStar ht).trans hS hL (.of_lequiv (LEquiv.mapC σ.lequiv hl))).trans hS hL
    (σ.defEq_of_redStar hu).symm

theorem lookup {Γ : Ctx} {i : Nat} {A : Term} (h : Γ.Lookup i A) :
    Ctx.Lookup (Γ.map (Term.mapC σ.map)) i (A.mapC σ.map) := by
  induction h with
  | zero => rw [List.map_cons, Term.mapC_liftN σ.closed]; exact .zero
  | succ _ ih => rw [List.map_cons, Term.mapC_liftN σ.closed]; exact .succ ih

/-- `σ̂` maps graph data of `E` to graph data of `E'`: it fixes the constants of a class
system. -/
theorem isData {D : Term} (h : E.IsData E.rules D) : E'.IsData E'.rules (D.mapC σ.map) := by
  induction h with
  | set hc ht =>
    obtain ⟨k, hck, -⟩ := id hc
    rw [Term.mapC_const, σ.kg _ hck]
    exact .set (Env.KGData.mono σ.kgLe hc) (by rw [Env.type?_of_kgLe σ.kgLe hck]; exact ht)
  | join hj =>
    obtain ⟨k, hjk, -⟩ := id hj
    simp only [Term.mkJoin, Term.mapC, σ.kg _ hjk]
    exact .join (Env.KGJoin.mono σ.kgLe hj)
  | ref hr =>
    obtain ⟨k, hrk, -⟩ := id hr
    simp only [Term.mkRef, Term.mapC, σ.kg _ hrk]
    exact .ref (Env.KGRef.mono σ.kgLe hr)
  | sing hs _ ih =>
    obtain ⟨k, hsk, -⟩ := id hs
    simp only [Term.mkSing, Term.mapC, σ.kg _ hsk]
    exact .sing (Env.KGSing.mono σ.kgLe hs) ih
  | recEmpty w => exact .recEmpty w
  | recCons _ _ hR hl ihA ihR =>
    simp only [Term.mapC]
    exact .recCons ihA ihR hR.mapC (by rwa [hR.recLabels_mapC])

end KSigMor

/-- Lemma `thm:inst-translation`: a signature morphism maps every derivation of `E` to one of
`E'`, for context formation, typing, and subsumption; definitional equality is
`KSigMor.defEq`. -/
theorem Derivable.mapC {E E' : Env} (σ : KSigMor E E') (hE' : E'.ClosedTypes) {U : Nat}
    {j : Judgment} (h : Derivable E E.rules U j) : Derivable E' E'.rules U (j.mapC σ.map) := by
  induction h with
  | empty => exact .empty
  | ext _ ih => exact .ext ih
  | var _ hi ih => exact .var ih (σ.lookup hi)
  | conv _ hAB _ ih₁ ih₂ => exact .conv ih₁ (σ.defEq hAB) ih₂
  | sub _ _ _ ih₁ ih₂ ih₃ => exact .sub ih₁ ih₂ ih₃
  | sort _ hℓ ih => exact .sort ih hℓ
  | @const Γ c ls n A _ hc hlen hls ih =>
    have h₀ := σ.type hc hlen hls
    have hcl := HasType.closedN hE' h₀
    have h₁ := HasType.weakenMany hE' (Γ.map (Term.mapC σ.map))
      (by simpa [Judgment.mapC] using ih) h₀
    rw [List.append_nil, hcl.1.liftN_eq (Nat.zero_le _), hcl.2.liftN_eq (Nat.zero_le _)] at h₁
    exact h₁
  | piF _ _ ih₁ ih₂ => exact .piF ih₁ ih₂
  | piI _ ih => exact .piI ih
  | piE _ _ ih₁ ih₂ =>
    dsimp only [Judgment.mapC]
    rw [Term.mapC_inst σ.closed]
    exact .piE ih₁ ih₂
  | sigmaF _ _ ih₁ ih₂ => exact .sigmaF ih₁ ih₂
  | sigmaI _ _ _ ih₁ ih₂ ih₃ =>
    dsimp only [Judgment.mapC] at ih₂
    rw [Term.mapC_inst σ.closed] at ih₂
    exact .sigmaI ih₁ ih₂ ih₃
  | sigmaE₁ _ ih => exact .sigmaE₁ ih
  | sigmaE₂ _ ih =>
    dsimp only [Judgment.mapC]
    rw [Term.mapC_inst σ.closed]
    exact .sigmaE₂ ih
  | ann _ _ ih₁ ih₂ => exact .ann ih₁ ih₂
  | idF _ _ _ ih₁ ih₂ ih₃ => exact .idF ih₁ ih₂ ih₃
  | idI _ ih => exact .idI ih
  | idE _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    dsimp only [Judgment.mapC] at ih₁
    simp only [Term.mapC, Term.mapC_liftN σ.closed] at ih₁
    exact .idE ih₁ ih₂ ih₃ ih₄
  | subConv hAB _ _ ih₁ ih₂ => exact .subConv (σ.defEq hAB) ih₁ ih₂
  | subCum _ hmn hm hn ih => exact .subCum ih hmn hm hn
  | subTrans _ _ _ ih₁ ih₂ ih₃ => exact .subTrans ih₁ ih₂ ih₃
  | subPi hAA _ _ _ ih₁ ih₂ ih₃ => exact .subPi (σ.defEq hAA) ih₁ ih₂ ih₃
  | subClassEnt _ hC ih =>
    obtain ⟨k, hCk, hek, -⟩ := id hC
    dsimp only [Judgment.mapC, Term.mapC]
    rw [σ.kg [] hCk, σ.kg [] hek]
    exact .subClassEnt ih (Env.KGClass.mono σ.kgLe hC)
  | subClassSub _ hC ih =>
    obtain ⟨k, hCk, hDk, -⟩ := id hC
    dsimp only [Judgment.mapC, Term.mapC]
    rw [σ.kg [] hCk, σ.kg [] hDk]
    exact .subClassSub ih (Env.KGAnc.mono σ.kgLe hC)
  | singI hs _ _ ih₁ ih₂ =>
    obtain ⟨k, hsk, -⟩ := id hs
    dsimp only [Judgment.mapC]
    simp only [Term.mkSing, Term.mapC, σ.kg _ hsk]
    exact .singI (Env.KGSing.mono σ.kgLe hs) ih₁ ih₂
  | subJoinI hj _ _ hT ih₁ ih₂ =>
    obtain ⟨k, hjk, -⟩ := id hj
    dsimp only [Judgment.mapC]
    simp only [Term.mkJoin, Term.mapC, σ.kg _ hjk]
    exact .subJoinI (Env.KGJoin.mono σ.kgLe hj) ih₁ ih₂
      (hT.imp (congrArg (Term.mapC σ.map)) (congrArg (Term.mapC σ.map)))
  | @subJoinL Γ T₁ T₂ B j l hj _ _ hB _ _ ih₁ ih₂ ih₃ ih₄ =>
    obtain ⟨k, hjk, -⟩ := id hj
    have hB' : E'.IsJoinTarget E'.rules (B.mapC σ.map) := by
      cases hB with
      | mk hdeq hD => exact .mk (σ.defEq hdeq) (σ.isData hD)
    dsimp only [Judgment.mapC]
    simp only [Term.mkJoin, Term.mapC, σ.kg _ hjk]
    exact .subJoinL (Env.KGJoin.mono σ.kgLe hj) ih₁ ih₂ hB' ih₃ ih₄
  | @subSing Γ T a B s l hs _ _ hB _ ih₁ ih₂ ih₃ =>
    obtain ⟨k, hsk, -⟩ := id hs
    have hB' : E'.IsGraphType E'.rules (B.mapC σ.map) := by
      cases hB with
      | kgConst hdeq hc =>
        obtain ⟨k', hck, -⟩ := id hc
        have hdeq' := σ.defEq hdeq
        rw [Term.mapC_mkApp, Term.mapC_const, σ.kg _ hck] at hdeq'
        exact .kgConst hdeq' (Env.KGConst.mono σ.kgLe hc)
      | recTy hdeq hR => exact .recTy (σ.defEq hdeq) hR.mapC
    dsimp only [Judgment.mapC]
    simp only [Term.mkSing, Term.mapC, σ.kg _ hsk]
    exact .subSing (Env.KGSing.mono σ.kgLe hs) ih₁ ih₂ hB' ih₃
  | recEmptyF _ hw ih => exact .recEmptyF ih hw
  | recConsF _ hu _ hR hfresh ihA ihR =>
    exact .recConsF ihA hu ihR hR.mapC (by rwa [hR.recLabels_mapC])
  | rvalEmpty _ hw ih => exact .rvalEmpty ih hw
  | rvalConsHit _ _ _ iha ihr ihR =>
    dsimp only [Judgment.mapC] at ihr
    rw [Term.mapC_inst σ.closed] at ihr
    exact .rvalConsHit iha ihr ihR
  | rvalConsExtra _ _ hu _ hR hfresh iha ihT ihr =>
    exact .rvalConsExtra iha ihT hu ihr hR.mapC (by rwa [hR.recLabels_mapC])
  | @recE Γ r R A l w _ hR hft ihr =>
    have hft' : Term.recFieldType? (r.mapC σ.map) l (R.mapC σ.map) = some (A.mapC σ.map) := by
      rw [← hR.recFieldType?_mapC σ.closed, hft]; rfl
    exact .recE ihr hR.mapC hft'
  | @subRec Γ w w' fs fs' _ _ hw hsub _ ihR ihR' ihf =>
    let fs₁ := fs.map fun p ↦ (p.1, p.2.mapC σ.map)
    let fs₁' := fs'.map fun p ↦ (p.1, p.2.mapC σ.map)
    have hmap1 : fs₁.map Prod.fst = fs.map Prod.fst := by
      simp only [fs₁, List.map_map]; rfl
    have hmap2 : fs₁'.map Prod.fst = fs'.map Prod.fst := by
      simp only [fs₁', List.map_map]; rfl
    dsimp only [Judgment.mapC] at ihR ihR' ⊢
    simp only [Term.mapC_mkRecTy] at ihR ihR' ⊢
    refine .subRec ihR ihR' hw (fun j l A' hj ↦ ?_) (fun j l A' i A hj hi ↦ ?_)
    · rw [List.getElem?_map] at hj
      cases h : fs'[j]? with
      | none => simp only [h, Option.map_none] at hj; cases hj
      | some p =>
        rcases p with ⟨l₀, A₀⟩
        simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
        rcases hj with ⟨rfl, rfl⟩
        rw [hmap1]; exact hsub j l₀ A₀ h
    · rw [List.getElem?_map] at hj hi
      cases h1 : fs'[j]? with
      | none => simp only [h1, Option.map_none] at hj; cases hj
      | some p' =>
        cases h2 : fs[i]? with
        | none => simp only [h2, Option.map_none] at hi; cases hi
        | some p =>
          rcases p' with ⟨l₁', A₁'⟩
          rcases p with ⟨l₁, A₁⟩
          simp only [h1, h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj hi
          rcases hj with ⟨rfl, rfl⟩
          rcases hi with ⟨rfl, rfl⟩
          have hsub' := ihf j l₁ A₁' i A₁ h1 h2
          dsimp only [Judgment.mapC] at hsub'
          rw [List.map_append, Term.mapC_recTel, Term.mapC_liftN σ.closed,
            Term.mapC_rename σ.closed] at hsub'
          simpa only [fs₁, fs₁', List.length_map, hmap1, hmap2] using hsub'
  | classMem _ hC ih =>
    obtain ⟨k, hCk, hclsk, -⟩ := id hC
    dsimp only [Judgment.mapC, Term.mapC]
    rw [σ.kg [] hCk, σ.kg [] hclsk]
    exact .classMem ih (Env.KGClassCls.mono σ.kgLe hC)
  | subClassSet _ hcls ih =>
    obtain ⟨k, hclsk, -⟩ := id hcls
    dsimp only [Judgment.mapC, Term.mapC]
    rw [σ.kg [] hclsk]
    exact .subClassSet ih (Env.KGCls.mono σ.kgLe hcls)
  | subClassVar hce _ ih =>
    obtain ⟨k, hclsk, hek, -⟩ := id hce
    dsimp only [Judgment.mapC, Term.mapC] at ih ⊢
    rw [σ.kg [] hclsk] at ih
    rw [σ.kg [] hek]
    exact .subClassVar (Env.KGClassEnt.mono σ.kgLe hce) ih
  | @subRef Γ r l l' w w' R R' cs cs' hr hl hl' hR hR' hcs hcs' hin hin' _ _ _ hanc ihR ihR'
      ihsub =>
    obtain ⟨k, hrk, -⟩ := id hr
    have hfix : ∀ C ∈ cs, σ.map C [] = Term.const C [] := fun C hC ↦ by
      obtain ⟨k', hCk', -⟩ := id (hin C hC); exact σ.kg [] hCk'
    have hfix' : ∀ C ∈ cs', σ.map C [] = Term.const C [] := fun C hC ↦ by
      obtain ⟨k', hCk', -⟩ := id (hin' C hC); exact σ.kg [] hCk'
    dsimp only [Judgment.mapC]
    rw [Term.mapC_mkRefs (σ.kg [l] hrk) hfix, Term.mapC_mkRefs (σ.kg [l'] hrk) hfix']
    exact .subRef (Env.KGRef.mono σ.kgLe hr) hl hl' hR.mapC hR'.mapC hcs hcs'
      (fun C hC ↦ Env.KGClassIn.mono σ.kgLe (hin C hC))
      (fun C hC ↦ Env.KGClassIn.mono σ.kgLe (hin' C hC))
      ihR ihR' ihsub
      (fun D' hD' ↦ let ⟨D, hD, ha⟩ := hanc D' hD'; ⟨D, hD, Env.KGAnc.mono σ.kgLe ha⟩)

namespace KSigMor

/-- The identity signature morphism. -/
def id (E : Env) : KSigMor E E where
  map := Term.const
  closed _ _ := trivial
  nat _ _ _ := rfl
  lequiv c _ _ h := .const c h
  type := fun {_ _ _} hc {_ _} hlen hls ↦ by
    rw [Term.mapC_const_id]
    exact .const .empty hc hlen hls
  rules h := by
    simp only [Term.mapC_const_id]
    exact RuleSet.DefEq.of_red (.rule h)
  kg _ _ := rfl
  kgLe _ _ h := ⟨h, Env.arity_kg h⟩

/-- The composite of signature morphisms: `c.{ℓ̄} ↦ σ̂'(σ c ℓ̄)`. -/
def comp {E E' E'' : Env} (σ : KSigMor E E') (σ' : KSigMor E' E'') (hE'' : E''.ClosedTypes) :
    KSigMor E E'' where
  map c ls := (σ.map c ls).mapC σ'.map
  closed c ls := Term.mapC_closedN σ'.closed (σ.closed c ls)
  nat c ls ls' := by rw [σ.nat, Term.mapC_instL σ'.nat]
  lequiv c ls ls' h := LEquiv.mapC σ'.lequiv (σ.lequiv c ls ls' h)
  type := fun {_ _ _} hc {_ _} hlen hls ↦ by
    have h := Derivable.mapC σ' hE'' (σ.type hc hlen hls)
    simpa [Judgment.mapC, Term.mapC_mapC] using h
  rules h := by
    have h' := σ'.defEq (σ.rules h)
    simpa [Term.mapC_mapC] using h'
  kg ls h := by
    obtain ⟨h', -⟩ := σ.kgLe _ _ h
    simp only [σ.kg ls h, Term.mapC, σ'.kg ls h']
  kgLe := σ.kgLe.trans σ'.kgLe

/-- An inclusion of environments is a signature morphism, with the identity assignment. -/
def ofPrefix {E E' : Env} (h : E <+: E') : KSigMor E E' where
  map := Term.const
  closed _ _ := trivial
  nat _ _ _ := rfl
  lequiv c _ _ h := .const c h
  type := fun {_ _ _} hc {_ _} hlen hls ↦ by
    obtain ⟨ext, rfl⟩ := h
    rw [Term.mapC_const_id]
    exact .const .empty (Env.type?_append hc) hlen hls
  rules h' := by
    obtain ⟨ext, rfl⟩ := h
    simp only [Term.mapC_const_id]
    exact RuleSet.DefEq.of_red (.rule (Env.rules_append h'))
  kg _ _ := rfl
  kgLe := by
    obtain ⟨ext, rfl⟩ := h
    exact Env.KGLe.append

end KSigMor

/-! ### Assignments that fix the rules -/

namespace Term

variable {σ : Name → List Level → Term}

theorem mentions_instL {x : Name} {ls : List Level} {t : Term} :
    Mentions x (t.instL ls) ↔ Mentions x t := by
  induction t <;> simp_all [instL, Mentions]

/-- `σ̂` fixes a term that mentions no constant that `σ` moves. -/
theorem mapC_eq_self {X : Name → Prop} (hσ : ∀ c ls, ¬ X c → σ c ls = const c ls) {t : Term}
    (ht : ∀ c, Mentions c t → ¬ X c) : t.mapC σ = t := by
  induction t with
  | bvar | sort | recEmpty | rvalEmpty => rfl
  | const c ls => exact hσ c ls (ht c rfl)
  | pi A B ihA ihB | lam A B ihA ihB | app A B ihA ihB | sigma A B ihA ihB | pair A B ihA ihB
  | ann A B ihA ihB | recCons _ A B ihA ihB | rvalCons _ A B ihA ihB =>
    simp only [mapC]
    rw [ihA fun c h ↦ ht c (.inl h), ihB fun c h ↦ ht c (.inr h)]
  | fst p ih | snd p ih | refl p ih | proj p _ ih =>
    simp only [mapC]
    rw [ih ht]
  | ident A a b ih₁ ih₂ ih₃ =>
    simp only [mapC]
    rw [ih₁ fun c h ↦ ht c (.inl h), ih₂ fun c h ↦ ht c (.inr (.inl h)),
      ih₃ fun c h ↦ ht c (.inr (.inr h))]
  | jelim a C d b p ih₀ ih₁ ih₂ ih₃ ih₄ =>
    simp only [mapC]
    rw [ih₀ fun c h ↦ ht c (.inl h), ih₁ fun c h ↦ ht c (.inr (.inl h)),
      ih₂ fun c h ↦ ht c (.inr (.inr (.inl h))),
      ih₃ fun c h ↦ ht c (.inr (.inr (.inr (.inl h)))),
      ih₄ fun c h ↦ ht c (.inr (.inr (.inr (.inr h))))]

/-- With closed images, `σ̂` commutes with the instantiation of a pattern. -/
theorem mapC_instRev (hσ : ∀ c ls, (σ c ls).Closed) :
    ∀ (as : List Term) (t : Term), (t.instRev as).mapC σ = (t.mapC σ).instRev (as.map (mapC σ))
  | [], _ => rfl
  | a :: as, t => by
    rw [instRev_cons, mapC_instRev hσ as, mapC_inst hσ, List.map_cons, instRev_cons,
      List.length_map]

end Term

/-- An assignment with closed images that fixes the recursor, the constructors, and the
templates of a declaration maps its `ι`-steps to `ι`-steps. -/
theorem IndDecl.iotaR_mapC {d : IndDecl} {σ : Name → List Level → Term}
    (hcl : ∀ c ls, (σ c ls).Closed) (hrec : ∀ ls, σ d.recName ls = const d.recName ls)
    (hctor : ∀ k ∈ d.ctors, ∀ ls, σ k.name ls = const k.name ls)
    (htmpl : ∀ k ∈ d.ctors, ∀ k₀ ls,
      ((d.template k k₀).instL ls).mapC σ = (d.template k k₀).instL ls)
    {t u : Term} (h : d.iotaR t u) : d.iotaR (t.mapC σ) (u.mapC σ) := by
  obtain ⟨ls, k₀, hk, ps, C, ms, is, ls', ps', as, hls, hps, hms, his, hps', has, rfl, rfl⟩ := h
  refine ⟨ls, k₀, hk, ps.map (Term.mapC σ), C.mapC σ, ms.map (Term.mapC σ),
    is.map (Term.mapC σ), ls', ps'.map (Term.mapC σ), as.map (Term.mapC σ), hls, by simp [hps],
    by simp [hms], by simp [his], by simp [hps'], by simp [has], ?_, ?_⟩
  · rw [Term.mapC_mkApp, Term.mapC_const, hrec, IndDecl.redexArgs_map, Term.mapC_mkApp,
      Term.mapC_const, hctor _ (List.getElem_mem hk), List.map_append]
  · rw [Term.mapC_instRev hcl, htmpl _ (List.getElem_mem hk)]
    simp [List.map_append, List.map_cons, IndDecl.forceFields_map]

/-- The names `X` are fresh for `E`: bound by no declaration of `E`, and mentioned by no declared
type, no body, and no `ι`-template of `E`. -/
structure Env.FreshFor (E : Env) (X : Name → Prop) : Prop where
  unbound : ∀ c, X c → E.find? c = none
  type : ∀ {c n A}, E.type? c = some (n, A) → ∀ x, Mentions x A → ¬ X x
  body : ∀ {c b}, E.body? c = some b → ∀ x, Mentions x b → ¬ X x
  template : ∀ {d}, E.InForce d → ∀ k ∈ d.ctors, ∀ k₀ x, Mentions x (d.template k k₀) → ¬ X x

/-- The rules of an environment are closed under an assignment with closed images that moves
only names fresh for it. -/
theorem Env.rules_mapC {E : Env} {X : Name → Prop} (hF : E.FreshFor X)
    {σ : Name → List Level → Term} (hσ : ∀ c ls, ¬ X c → σ c ls = const c ls)
    (hcl : ∀ c ls, (σ c ls).Closed) {t u : Term} (h : E.rules.R t u) :
    E.rules.R (t.mapC σ) (u.mapC σ) := by
  have hbound : ∀ c, E.find? c ≠ none → ¬ X c := fun c hc hX ↦ hc (hF.unbound c hX)
  rcases h with ⟨c, ls, body, hb, hbc, rfl, rfl⟩ | ⟨d, hin, hdc, hdist, hι⟩
  · refine Or.inl ⟨c, ls, body, hb, hbc, ?_, ?_⟩
    · rw [Term.mapC_const, hσ c ls (hbound c fun hn ↦ by simp [Env.body?, hn] at hb)]
    · exact Term.mapC_eq_self hσ fun x hm ↦ hF.body hb x (Term.mentions_instL.mp hm)
  · refine Or.inr ⟨d, hin, hdc, hdist, IndDecl.iotaR_mapC hcl ?_ ?_ ?_ hι⟩
    · exact fun ls ↦ hσ _ ls (hbound _ (by rw [hin.2.1]; simp))
    · exact fun k hk ls ↦ hσ _ ls (hbound _ (by rw [hin.2.2 k hk]; simp))
    · exact fun k hk k₀ ls ↦ Term.mapC_eq_self hσ fun x hm ↦
        hF.template hin k hk k₀ x (Term.mentions_instL.mp hm)

/-! ### The category of kernel signatures -/

/-- The kernel signatures with their signature morphisms, `Sign_K` (`def:inst-kernel-sign`). -/
def KSigCat : Type := KSign

instance : Category KSigCat where
  Hom E E' := KSigMor E.1 E'.1
  id E := KSigMor.id E.1
  comp {_ _ Z} σ σ' := σ.comp σ' Z.2.closedTypes
  id_comp _ := KSigMor.ext rfl
  comp_id σ := KSigMor.ext (funext fun c ↦ funext fun ls ↦ Term.mapC_const_id (σ.map c ls))
  assoc σ _ σ'' :=
    KSigMor.ext (funext fun c ↦ funext fun ls ↦ Term.mapC_mapC σ''.map (σ.map c ls))

/-- The inclusions of environments as signature morphisms. -/
def KSign.toSigCat : KSign ⥤ KSigCat where
  obj E := E
  map f := KSigMor.ofPrefix (leOfHom f)
  map_id _ := KSigMor.ext rfl
  map_comp _ _ := KSigMor.ext rfl

/-- The translation of a sentence along a signature morphism, `Sen(σ) = σ̂`. -/
def KSen.mapC {E E' : KSigCat} (σ : E ⟶ E') (φ : KSen E) : KSen E' :=
  ⟨φ.1.mapC σ.map, by
    simpa [Judgment.mapC, Term.mapC] using Derivable.mapC σ E'.2.closedTypes φ.2⟩

/-- The sentence functor on `Sign_K` (`def:inst-kernel-sen`). -/
def KSenC : KSigCat ⥤ Type where
  obj E := KSen E
  map σ := ↾(KSen.mapC σ)
  map_id _ := ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext (Term.mapC_const_id φ.1)
  map_comp _ σ' := ConcreteCategory.hom_ext _ _ fun φ ↦
    Subtype.ext (Term.mapC_mapC σ'.map φ.1).symm

/-- Lemma `thm:inst-ent-trans` along a signature morphism: `Γ ⊢_Σ φ` gives
`σ̂(Γ) ⊢_Σ' σ̂(φ)`. -/
theorem KEnt.mapC {E E' : KSigCat} (σ : E ⟶ E') {Γ : Set (KSen E)} {φ : KSen E}
    (h : KEnt E Γ φ) : KEnt E' (KSen.mapC σ '' Γ) (KSen.mapC σ φ) := by
  obtain ⟨L, t, hL, ht⟩ := h
  refine ⟨L.map (KSen.mapC σ), t.mapC σ.map, ?_, ?_⟩
  · intro χ hχ
    obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp hχ
    exact ⟨χ', hL χ' hχ', rfl⟩
  · have h := Derivable.mapC σ E'.2.closedTypes ht
    simpa [Judgment.mapC, axCtx, List.map_map, Function.comp_def, KSen.mapC] using h

/-- The kernel entailment system on `Sign_K`, with `⊢`-translation along signature morphisms. -/
def KEntSystemC : EntailmentSystem KSigCat where
  Sen := KSenC
  Ent := KEnt
  refl := KEnt.refl
  mono _ _ _ _ h hΓ := KEnt.mono h hΓ
  trans _ _ _ _ hΔ h := KEnt.trans hΔ h
  translation H _ _ h := KEnt.mapC H h

end Eigenius
