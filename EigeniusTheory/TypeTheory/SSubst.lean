module

public import EigeniusTheory.TypeTheory.SModel

/-!
# Weakening and substitution in the stratified model

Chapter 2, Section 2.9.3 (`lem:mltt-k0-strat` (1)).

The interpretation of a typed term commutes with weakening and substitution: the sorts it
consults commute with them (`KStrata.lean`), and its clauses with the environments. Both are
proved by induction on a derivation, so that every subterm comes with a derivation of its own
(`Bidir.sWeak`, `Bidir.sSubst`). A defined value of a proof is `∅` (`interp_proof`), which the
substitution of a term for a variable that is a proof needs. Iterated, they give the weakening
by a telescope inserted below another (`SModel.interp_weakenMid`) and the instantiation of the
telescope of a record type by a list of terms, as Rule `Rec-E` instantiates the type of a field
by the projections at the fields before it (`SModel.interp_instList`), over environments
extended by lists of values (`SModel.pushAll`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

namespace SModel

variable {M : SModel.{u}} {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}
  {cv : Name → (Nat → Nat) → M.Val} {lv : Nat → Nat}

/-! ### Congruence of the clauses -/

theorem interp_bvar_eq {E' : Env} {S' : RuleSet} {U' : Nat} {cv' : Name → (Nat → Nat) → M.Val}
    {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {i i' : Nat} {ρ ρ' : Nat → M.Val}
    (hP : KIsProof E S U k1 lv Γ (.bvar i) ↔ KIsProof E' S' U' k1 lv' Γ' (.bvar i'))
    (hv : ρ i = ρ' i') :
    M.interp E S U k1 cv lv Γ (.bvar i) ρ = M.interp E' S' U' k1 cv' lv' Γ' (.bvar i') ρ' := by
  simp only [interp]
  exact ifProof_congr hP fun _ ↦ by rw [hv]

theorem interp_const_eq {Γ Γ' : Ctx} {c : Name} {ls : List Level} {ρ ρ' : Nat → M.Val}
    (hP : KIsProof E S U k1 lv Γ (.const c ls) ↔ KIsProof E S U k1 lv Γ' (.const c ls)) :
    M.interp E S U k1 cv lv Γ (.const c ls) ρ = M.interp E S U k1 cv lv Γ' (.const c ls) ρ' := by
  simp only [interp]
  exact ifProof_congr hP fun _ ↦ rfl

/-- The constant clause across environments and valuations of the constants that agree on the
constant. -/
theorem interp_const_eq_cv {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {Γ Γ' : Ctx} {c : Name} {ls : List Level}
    {ρ ρ' : Nat → M.Val}
    (hP : KIsProof E S U k1 lv Γ (.const c ls) ↔ KIsProof E' S' U' k1 lv Γ' (.const c ls))
    (hc : cv c (ModelStructure.levelsVal lv ls) = cv' c (ModelStructure.levelsVal lv ls)) :
    M.interp E S U k1 cv lv Γ (.const c ls) ρ =
      M.interp E' S' U' k1 cv' lv Γ' (.const c ls) ρ' := by
  simp only [interp]
  exact ifProof_congr hP fun _ ↦ by rw [hc]

theorem interp_pi_eq {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {A A' B B' : Term} {ρ ρ' : Nat → M.Val}
    (hP : KIsProp E S U k1 lv Γ (.pi A B) ↔ KIsProp E' S' U' k1 lv' Γ' (.pi A' B'))
    (hA : M.interp E S U k1 cv lv Γ A ρ = M.interp E' S' U' k1 cv' lv' Γ' A' ρ')
    (hB : ∀ v, M.interp E S U k1 cv lv (A :: Γ) B (SemEnv.push ρ v) =
      M.interp E' S' U' k1 cv' lv' (A' :: Γ') B' (SemEnv.push ρ' v)) :
    M.interp E S U k1 cv lv Γ (.pi A B) ρ = M.interp E' S' U' k1 cv' lv' Γ' (.pi A' B') ρ' := by
  simp only [interp]
  rw [hA, piV_congr hP]
  congr 1
  funext a
  congr 1
  exact fam_congr hB

theorem interp_sigma_eq {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {A A' B B' : Term} {ρ ρ' : Nat → M.Val}
    (hP : KIsProp E S U k1 lv Γ (.sigma A B) ↔ KIsProp E' S' U' k1 lv' Γ' (.sigma A' B'))
    (hA : M.interp E S U k1 cv lv Γ A ρ = M.interp E' S' U' k1 cv' lv' Γ' A' ρ')
    (hB : ∀ v, M.interp E S U k1 cv lv (A :: Γ) B (SemEnv.push ρ v) =
      M.interp E' S' U' k1 cv' lv' (A' :: Γ') B' (SemEnv.push ρ' v)) :
    M.interp E S U k1 cv lv Γ (.sigma A B) ρ =
      M.interp E' S' U' k1 cv' lv' Γ' (.sigma A' B') ρ' := by
  simp only [interp]
  rw [hA, sigmaV_congr hP]
  congr 1
  funext a
  congr 1
  exact fam_congr hB

theorem interp_lam_eq {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {A A' b b' : Term} {ρ ρ' : Nat → M.Val}
    (hP : KIsProof E S U k1 lv Γ (.lam A b) ↔ KIsProof E' S' U' k1 lv' Γ' (.lam A' b'))
    (hA : M.interp E S U k1 cv lv Γ A ρ = M.interp E' S' U' k1 cv' lv' Γ' A' ρ')
    (hb : ∀ v, M.interp E S U k1 cv lv (A :: Γ) b (SemEnv.push ρ v) =
      M.interp E' S' U' k1 cv' lv' (A' :: Γ') b' (SemEnv.push ρ' v)) :
    M.interp E S U k1 cv lv Γ (.lam A b) ρ = M.interp E' S' U' k1 cv' lv' Γ' (.lam A' b') ρ' := by
  simp only [interp]
  refine ifProof_congr hP fun _ ↦ ?_
  rw [hA]
  congr 1
  funext a
  congr 1
  exact fam_congr hb

theorem interp_app_eq {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {f f' a a' : Term} {ρ ρ' : Nat → M.Val}
    (hP : KIsProof E S U k1 lv Γ (.app f a) ↔ KIsProof E' S' U' k1 lv' Γ' (.app f' a'))
    (hf : M.interp E S U k1 cv lv Γ f ρ = M.interp E' S' U' k1 cv' lv' Γ' f' ρ')
    (ha : M.interp E S U k1 cv lv Γ a ρ = M.interp E' S' U' k1 cv' lv' Γ' a' ρ') :
    M.interp E S U k1 cv lv Γ (.app f a) ρ = M.interp E' S' U' k1 cv' lv' Γ' (.app f' a') ρ' := by
  simp only [interp]
  exact ifProof_congr hP fun _ ↦ by rw [hf, ha]

theorem interp_pair_eq {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {a a' b b' : Term} {ρ ρ' : Nat → M.Val}
    (hP : KIsProof E S U k1 lv Γ (.pair a b) ↔ KIsProof E' S' U' k1 lv' Γ' (.pair a' b'))
    (ha : M.interp E S U k1 cv lv Γ a ρ = M.interp E' S' U' k1 cv' lv' Γ' a' ρ')
    (hb : M.interp E S U k1 cv lv Γ b ρ = M.interp E' S' U' k1 cv' lv' Γ' b' ρ') :
    M.interp E S U k1 cv lv Γ (.pair a b) ρ = M.interp E' S' U' k1 cv' lv' Γ' (.pair a' b') ρ' := by
  simp only [interp]
  exact ifProof_congr hP fun _ ↦ by rw [ha, hb]

theorem interp_fst_eq {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {p p' : Term} {ρ ρ' : Nat → M.Val}
    (hP : KIsProof E S U k1 lv Γ (.fst p) ↔ KIsProof E' S' U' k1 lv' Γ' (.fst p'))
    (hp : M.interp E S U k1 cv lv Γ p ρ = M.interp E' S' U' k1 cv' lv' Γ' p' ρ') :
    M.interp E S U k1 cv lv Γ (.fst p) ρ = M.interp E' S' U' k1 cv' lv' Γ' (.fst p') ρ' := by
  simp only [interp]
  exact ifProof_congr hP fun _ ↦ by rw [hp]

theorem interp_snd_eq {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {p p' : Term} {ρ ρ' : Nat → M.Val}
    (hP : KIsProof E S U k1 lv Γ (.snd p) ↔ KIsProof E' S' U' k1 lv' Γ' (.snd p'))
    (hp : M.interp E S U k1 cv lv Γ p ρ = M.interp E' S' U' k1 cv' lv' Γ' p' ρ') :
    M.interp E S U k1 cv lv Γ (.snd p) ρ = M.interp E' S' U' k1 cv' lv' Γ' (.snd p') ρ' := by
  simp only [interp]
  exact ifProof_congr hP fun _ ↦ by rw [hp]

theorem interp_ident_eq {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {A A' a a' b b' : Term} {ρ ρ' : Nat → M.Val}
    (ha : M.interp E S U k1 cv lv Γ a ρ = M.interp E' S' U' k1 cv' lv' Γ' a' ρ')
    (hb : M.interp E S U k1 cv lv Γ b ρ = M.interp E' S' U' k1 cv' lv' Γ' b' ρ') :
    M.interp E S U k1 cv lv Γ (.ident A a b) ρ =
      M.interp E' S' U' k1 cv' lv' Γ' (.ident A' a' b') ρ' := by
  simp only [interp]
  rw [ha, hb]

theorem interp_jelim_eq {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {a a' C C' d d' b b' p p' : Term} {ρ ρ' : Nat → M.Val}
    (hP : KIsProof E S U k1 lv Γ (.jelim a C d b p) ↔
      KIsProof E' S' U' k1 lv' Γ' (.jelim a' C' d' b' p'))
    (hd : M.interp E S U k1 cv lv Γ d ρ = M.interp E' S' U' k1 cv' lv' Γ' d' ρ') :
    M.interp E S U k1 cv lv Γ (.jelim a C d b p) ρ =
      M.interp E' S' U' k1 cv' lv' Γ' (.jelim a' C' d' b' p') ρ' := by
  simp only [interp]
  exact ifProof_congr hP fun _ ↦ hd

theorem interp_recCons_eq {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {l : Name} {A A' R R' : Term} {ρ ρ' : Nat → M.Val}
    (hA : M.interp E S U k1 cv lv Γ A ρ = M.interp E' S' U' k1 cv' lv' Γ' A' ρ')
    (hR : ∀ v, M.interp E S U k1 cv lv (A :: Γ) R (SemEnv.push ρ v) =
      M.interp E' S' U' k1 cv' lv' (A' :: Γ') R' (SemEnv.push ρ' v)) :
    M.interp E S U k1 cv lv Γ (.recCons l A R) ρ =
      M.interp E' S' U' k1 cv' lv' Γ' (.recCons l A' R') ρ' := by
  simp only [interp]
  rw [hA]
  congr 1
  funext a
  congr 1
  exact fam_congr hR

theorem interp_rvalEmpty_eq {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {ρ ρ' : Nat → M.Val}
    (hP : KIsProof E S U k1 lv Γ .rvalEmpty ↔ KIsProof E' S' U' k1 lv' Γ' .rvalEmpty) :
    M.interp E S U k1 cv lv Γ .rvalEmpty ρ = M.interp E' S' U' k1 cv' lv' Γ' .rvalEmpty ρ' := by
  simp only [interp]
  exact ifProof_congr hP fun _ ↦ rfl

theorem interp_rvalCons_eq {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {l : Name} {a a' r r' : Term} {ρ ρ' : Nat → M.Val}
    (hP : KIsProof E S U k1 lv Γ (.rvalCons l a r) ↔
      KIsProof E' S' U' k1 lv' Γ' (.rvalCons l a' r'))
    (ha : M.interp E S U k1 cv lv Γ a ρ = M.interp E' S' U' k1 cv' lv' Γ' a' ρ')
    (hr : M.interp E S U k1 cv lv Γ r ρ = M.interp E' S' U' k1 cv' lv' Γ' r' ρ') :
    M.interp E S U k1 cv lv Γ (.rvalCons l a r) ρ =
      M.interp E' S' U' k1 cv' lv' Γ' (.rvalCons l a' r') ρ' := by
  simp only [interp]
  exact ifProof_congr hP fun _ ↦ by rw [ha, hr]

theorem interp_proj_eq {E' : Env} {S' : RuleSet} {U' : Nat}
    {cv' : Name → (Nat → Nat) → M.Val} {lv' : Nat → Nat}
    {Γ Γ' : Ctx} {r r' : Term} {l : Name} {ρ ρ' : Nat → M.Val}
    (hP : KIsProof E S U k1 lv Γ (.proj r l) ↔ KIsProof E' S' U' k1 lv' Γ' (.proj r' l))
    (hr : M.interp E S U k1 cv lv Γ r ρ = M.interp E' S' U' k1 cv' lv' Γ' r' ρ') :
    M.interp E S U k1 cv lv Γ (.proj r l) ρ = M.interp E' S' U' k1 cv' lv' Γ' (.proj r' l) ρ' := by
  simp only [interp]
  exact ifProof_congr hP fun _ ↦ by rw [hr]

/-! ### The value of a proof -/

section Facts

variable (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable) (hL : S.LevelCompat)
  (hJ : SortJoin E S U k1)
include hE hK hS hL hJ

/-- A defined value of a proof is `∅`, typed or not. -/
theorem interp_proof : ∀ (t : Term) {Γ : Ctx} {ρ : Nat → M.Val} {w : M.Val},
    KIsProof E S U k1 lv Γ t → M.interp E S U k1 cv lv Γ t ρ = some w → w = M.empty
  | .bvar _, _, _, _, hP, h | .const _ _, _, _, _, hP, h | .lam _ _, _, _, _, hP, h
  | .app _ _, _, _, _, hP, h | .pair _ _, _, _, _, hP, h | .fst _, _, _, _, hP, h
  | .snd _, _, _, _, hP, h | .jelim _ _ _ _ _, _, _, _, hP, h => by
    simp only [interp, ifProof] at h
    rw [ite_eq_left hP] at h
    exact (Option.some.inj h).symm
  | .refl _, _, _, _, _, h => by
    simp only [interp] at h
    exact (Option.some.inj h).symm
  | .ann a _, Γ, _, _, hP, h =>
    interp_proof a (KIsProof.congr hS hL (CtxJoin.refl Γ) (LEquiv.refl _) hP) h
  | .sort _, _, _, _, hP, _ => (KIsProof.not_sort hE hK hS hL hJ hP).elim
  | .pi _ _, _, _, _, hP, _ => (KIsProof.not_pi hE hK hS hL hJ hP).elim
  | .sigma _ _, _, _, _, hP, _ => (KIsProof.not_sigma hE hK hS hL hJ hP).elim
  | .ident _ _ _, _, _, _, hP, _ => (KIsProof.not_ident hE hK hS hL hJ hP).elim
  | .recEmpty _, _, _, _, hP, _ => (KIsProof.not_recEmpty hE hK hS hL hJ hP).elim
  | .recCons _ _ _, _, _, _, hP, _ => (KIsProof.not_recCons hE hK hS hL hJ hP).elim
  | .rvalEmpty, _, _, _, hP, h | .rvalCons _ _ _, _, _, _, hP, h
  | .proj _ _, _, _, _, hP, h => by
    simp only [interp, ifProof] at h
    rw [ite_eq_left hP] at h
    exact (Option.some.inj h).symm

end Facts

/-! ### Weakening -/

variable (M E S U k1 cv lv) in
/-- Weakening for the interpretation of `t` in `Γ`: inserting an entry into the context at depth
`k` and lifting the term reads the term through the lifted environment. -/
def SWeak (Γ : Ctx) (t : Term) : Prop :=
  KWfCtx E S U k1 Γ → ∀ {B : Term} {Γ₁ : Ctx} {k : Nat} {Γ' : Ctx},
    Ctx.InsertAt B Γ₁ k Γ Γ' → KWfCtx E S U k1 Γ' → ∀ ρ : Nat → M.Val,
      M.interp E S U k1 cv lv Γ' (t.liftN 1 k) ρ =
        M.interp E S U k1 cv lv Γ t (SemEnv.liftEnv 1 k ρ)

variable (M E S U k1 cv lv) in
/-- Substitution for the interpretation of `t` in `Γ`: substituting `a` at depth `k` reads the
term through the environment with the value of `a` at `k`. -/
def SSubst (Γ : Ctx) (t : Term) : Prop :=
  KWfCtx E S U k1 Γ → ∀ {a A : Term} {Γ₁ : Ctx} {k : Nat} {Γ' : Ctx},
    Ctx.SubstAt a A Γ₁ k Γ Γ' → Inf E S U k1 Γ₁ a A → ∀ (ρ : Nat → M.Val) (w : M.Val),
      M.interp E S U k1 cv lv Γ₁ a (SemEnv.dropEnv k ρ) = some w →
      M.interp E S U k1 cv lv Γ' (t.inst a k) ρ = M.interp E S U k1 cv lv Γ t (SemEnv.instEnv ρ k w)

end SModel

variable {M : SModel.{u}} {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}
  {cv : Name → (Nat → Nat) → M.Val} {lv : Nat → Nat}

variable (M E S U k1 cv lv) in
/-- Weakening by judgment shape. -/
def KJudgment.SWeakMotive : KJudgment → Prop
  | .inf Γ t _ => SModel.SWeak M E S U k1 cv lv Γ t
  | .chk Γ t _ => SModel.SWeak M E S U k1 cv lv Γ t
  | .sub _ _ _ => True

variable (M E S U k1 cv lv) in
/-- Substitution by judgment shape. -/
def KJudgment.SSubstMotive : KJudgment → Prop
  | .inf Γ t _ => SModel.SSubst M E S U k1 cv lv Γ t
  | .chk Γ t _ => SModel.SSubst M E S U k1 cv lv Γ t
  | .sub _ _ _ => True

section Induction

variable (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable) (hL : S.LevelCompat)
  (hJ : SortJoin E S U k1)
include hE hK hS hL hJ

/-- Weakening for the interpretation of a typed term. -/
theorem Bidir.sWeak {j : KJudgment} (h : Bidir E S U k1 j) : j.SWeakMotive M E S U k1 cv lv := by
  induction h with
  | var hi =>
    intro hΓ B Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_bvar_eq (KIsProof.weaken_inf hE hK hS hL hJ hW hΓ hΓ' (.var hi)).symm
      (by simp only [liftVar, SemEnv.liftEnv]; split_ifs <;> rfl)
  | sort hℓ =>
    intro hΓ B Γ₁ k Γ' hW hΓ' ρ
    rfl
  | const hc hlen hls =>
    intro hΓ B Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_const_eq
      (KIsProof.weaken_inf hE hK hS hL hJ hW hΓ hΓ' (.const hc hlen hls)).symm
  | piF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_pi_eq
      (KIsProp.weaken hE hK hS hL hW hΓ hΓ' (.piF hA hC₁ hB hC₂)
        (RuleSet.DefEq.refl _)).symm
      (ihA hΓ hW hΓ' ρ) fun v ↦ by
        rw [ihB (.cons hΓ ⟨_, _, hA, hC₁⟩) (.succ hW)
          (.cons hΓ' ⟨_, _, Bidir.weakenAt hE hA hW, hC₁.liftN 1 k⟩)
          (SemEnv.push ρ v), SemEnv.liftEnv_push]
  | infLam hA hC hb ihA ihb =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_lam_eq
      (KIsProof.weaken_inf hE hK hS hL hJ hW hΓ hΓ' (.infLam hA hC hb)).symm
      (ihA hΓ hW hΓ' ρ) fun v ↦ by
        rw [ihb (.cons hΓ ⟨_, _, hA, hC⟩) (.succ hW)
          (.cons hΓ' ⟨_, _, Bidir.weakenAt hE hA hW, hC.liftN 1 k⟩)
          (SemEnv.push ρ v), SemEnv.liftEnv_push]
  | infApp hf hC hpi ha ihf ihpi iha =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_app_eq
      (KIsProof.weaken_inf hE hK hS hL hJ hW hΓ hΓ' (.infApp hf hC hpi ha)).symm
      (ihf hΓ hW hΓ' ρ) (iha hΓ hW hΓ' ρ)
  | sigmaF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_sigma_eq
      (KIsProp.weaken hE hK hS hL hW hΓ hΓ' (.sigmaF hA hC₁ hB hC₂)
        (RuleSet.DefEq.refl _)).symm
      (ihA hΓ hW hΓ' ρ) fun v ↦ by
        rw [ihB (.cons hΓ ⟨_, _, hA, hC₁⟩) (.succ hW)
          (.cons hΓ' ⟨_, _, Bidir.weakenAt hE hA hW, hC₁.liftN 1 k⟩)
          (SemEnv.push ρ v), SemEnv.liftEnv_push]
  | infFst hp hC hsig ihp ihsig =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_fst_eq
      (KIsProof.weaken_inf hE hK hS hL hJ hW hΓ hΓ' (.infFst hp hC hsig)).symm
      (ihp hΓ hW hΓ' ρ)
  | infSnd hp hC hsig ihp ihsig =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_snd_eq
      (KIsProof.weaken_inf hE hK hS hL hJ hW hΓ hΓ' (.infSnd hp hC hsig)).symm
      (ihp hΓ hW hΓ' ρ)
  | idF hA hC ha hb ihA iha ihb =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_ident_eq (iha hΓ hW hΓ' ρ) (ihb hΓ hW hΓ' ρ)
  | infJ hCm hT hM ha hd hb hp ihCm ihM iha ihd ihb ihp =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_jelim_eq
      (KIsProof.weaken_inf hE hK hS hL hJ hW hΓ hΓ' (.infJ hCm hT hM ha hd hb hp)).symm
      (ihd hΓ hW hΓ' ρ)
  | infAnn hA hC ha ihA iha =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    simp only [liftN, SModel.interp]
    exact iha hΓ hW hΓ' ρ
  | chkLam hC hD hCpi hpi hA hC' hAA' hb ihC ihpi ihA ihb =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_lam_eq
      (KIsProof.weaken_chk hE hK hS hL hJ hW hΓ hΓ'
        (.chkLam hC hD hCpi hpi hA hC' hAA' hb)).symm
      (ihA hΓ hW hΓ' ρ) fun v ↦ by
        rw [ihb (.cons hΓ ⟨_, _, hA, hC'⟩) (.succ hW)
          (.cons hΓ' ⟨_, _, Bidir.weakenAt hE hA hW, hC'.liftN 1 k⟩)
          (SemEnv.push ρ v), SemEnv.liftEnv_push]
  | chkPair hC hD hCsig hsig ha hb ihC ihsig iha ihb =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_pair_eq
      (KIsProof.weaken_chk hE hK hS hL hJ hW hΓ hΓ' (.chkPair hC hD hCsig hsig ha hb)).symm
      (iha hΓ hW hΓ' ρ) (ihb hΓ hW hΓ' ρ)
  | chkRefl hC hD hCid hid ha hxa hay ihC ihid iha =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    rfl
  | chkSub hB hD ha hsub ihB iha ihsub =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact iha hΓ hW hΓ' ρ
  | chkSing _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | chkJoin _ _ _ _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | recEmptyF _ _ =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    rfl
  | recConsF hk hA hC hu hR hRs hl ihA ihR =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_recCons_eq (ihA hΓ hW hΓ' ρ) fun v ↦ by
      rw [ihR (.cons hΓ ⟨_, _, hA, hC⟩) (.succ hW)
        (.cons hΓ' ⟨_, _, Bidir.weakenAt hE hA hW, hC.liftN 1 k⟩)
        (SemEnv.push ρ v), SemEnv.liftEnv_push]
  | infProj hk hr hC hR hRs hf ihr ihR =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_proj_eq
      (KIsProof.weaken_inf hE hK hS hL hJ hW hΓ hΓ' (.infProj hk hr hC hR hRs hf)).symm
      (ihr hΓ hW hΓ' ρ)
  | chkRvalEmpty hk hC hD hCe hw ihC =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_rvalEmpty_eq
      (KIsProof.weaken_chk hE hK hS hL hJ hW hΓ hΓ' (.chkRvalEmpty hk hC hD hCe hw)).symm
  | chkRvalConsHit hk hC hD hCe hRt ha hr ihC ihRt iha ihr =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_rvalCons_eq
      (KIsProof.weaken_chk hE hK hS hL hJ hW hΓ hΓ'
        (.chkRvalConsHit hk hC hD hCe hRt ha hr)).symm
      (iha hΓ hW hΓ' ρ) (ihr hΓ hW hΓ' ρ)
  | chkRvalConsExtra hk hC hD hCR hR hrec hfresh ha hTT₀ hT₀ hUT hu hr ihC ihR iha ihT₀ ihr =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_rvalCons_eq
      (KIsProof.weaken_chk hE hK hS hL hJ hW hΓ hΓ'
        (.chkRvalConsExtra hk hC hD hCR hR hrec hfresh ha hTT₀ hT₀ hUT hu hr)).symm
      (iha hΓ hW hΓ' ρ) (ihr hΓ hW hΓ' ρ)
  | chkClassMem hk hT hD hTc hc ihT =>
    intro hΓ B' Γ₁ k Γ' hW hΓ' ρ
    exact SModel.interp_const_eq
      (KIsProof.weaken_chk hE hK hS hL hJ hW hΓ hΓ' (.chkClassMem hk hT hD hTc hc)).symm
  | subConv _ => trivial
  | subCum _ _ _ _ _ => trivial
  | subPi => trivial
  | subClassEnt => trivial
  | subClassSub => trivial
  | subJoinI => trivial
  | subJoinL => trivial
  | subSing => trivial
  | subRec => trivial
  | subClassSet => trivial
  | subClassVar => trivial
  | subRef => trivial

/-- Weakening by a list of entries at the outermost position, for an inferring term. -/
theorem SModel.interp_liftMany {Γ₁ : Ctx} {a A : Term} (ha : Inf E S U k1 Γ₁ a A) :
    ∀ (Γ₂ : Ctx), KWfCtx E S U k1 (Γ₂ ++ Γ₁) → ∀ ρ : Nat → M.Val,
      M.interp E S U k1 cv lv (Γ₂ ++ Γ₁) (a.liftN Γ₂.length) ρ =
        M.interp E S U k1 cv lv Γ₁ a (SemEnv.dropEnv Γ₂.length ρ)
  | [], _, ρ => by simp [SemEnv.dropEnv_zero]
  | C :: Γ₂, hΓ, ρ => by
    have hΓ₂ := hΓ.tail
    have hW : Ctx.InsertAt C (Γ₂ ++ Γ₁) 0 (Γ₂ ++ Γ₁) (C :: (Γ₂ ++ Γ₁)) := .zero
    have h₁ := Bidir.sWeak (M := M) (cv := cv) (lv := lv) hE hK hS hL hJ
      (Inf.weakenMany hE Γ₂ ha) hΓ₂ hW hΓ ρ
    rw [List.length_cons, liftN_succ, lift, List.cons_append, h₁,
      SModel.interp_liftMany ha Γ₂ hΓ₂]
    congr 1
    funext i
    simp only [SemEnv.dropEnv, SemEnv.liftEnv, Nat.not_lt_zero, ite_false]
    congr 1
    omega

/-- Substitution for the interpretation of a typed term. -/
theorem Bidir.sSubst {j : KJudgment} (h : Bidir E S U k1 j) :
    j.SSubstMotive M E S U k1 cv lv := by
  induction h with
  | var hi =>
    rename_i Γ i T
    intro hΓ a A Γ₁ k Γ' hW ha ρ w haw
    have hP := KIsProof.subst_inf hE hK hS hL hJ (lv := lv) hW hΓ ha (.var hi)
    simp only [Term.inst, instVar] at hP ⊢
    split_ifs at hP ⊢ with h₁ h₂
    · exact SModel.interp_bvar_eq hP.symm (by simp [SemEnv.instEnv, h₁])
    · subst h₂
      obtain ⟨Γ₂, rfl, hlen⟩ := hW.exists_append
      have hΓ' := KWfCtx.substAt hE ha hW hΓ
      have hval : M.interp E S U k1 cv lv (Γ₂ ++ Γ₁) (a.liftN i) ρ = some w := by
        rw [← hlen, SModel.interp_liftMany hE hK hS hL hJ ha Γ₂ hΓ' ρ, hlen, haw]
      rw [hval]
      simp only [SModel.interp, SModel.ifProof, SemEnv.instEnv, Nat.lt_irrefl, ite_false,
        ite_true]
      by_cases hp : KIsProof E S U k1 lv Γ (bvar i)
      · rw [ite_eq_left hp,
          SModel.interp_proof hE hK hS hL hJ _ (hP.mp hp) hval]
      · rw [ite_eq_right hp]
    · exact SModel.interp_bvar_eq hP.symm (by
        simp only [SemEnv.instEnv, h₁, h₂, ite_false])
  | sort hℓ =>
    intro hΓ a A Γ₁ k Γ' hW ha ρ w haw
    rfl
  | const hc hlen hls =>
    intro hΓ a A Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_const_eq
      (KIsProof.subst_inf hE hK hS hL hJ hW hΓ ha (.const hc hlen hls)).symm
  | piF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_pi_eq
      (KIsProp.subst hE hK hS hL hW hΓ ha (.piF hA hC₁ hB hC₂)
        (RuleSet.DefEq.refl _)).symm
      (ihA hΓ hW ha ρ w haw) fun v ↦ by
        rw [ihB (.cons hΓ ⟨_, _, hA, hC₁⟩) (.succ hW) ha (SemEnv.push ρ v) w
          (by rw [SemEnv.dropEnv_succ_push]; exact haw), SemEnv.instEnv_push]
  | infLam hA hC hb ihA ihb =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_lam_eq
      (KIsProof.subst_inf hE hK hS hL hJ hW hΓ ha (.infLam hA hC hb)).symm
      (ihA hΓ hW ha ρ w haw) fun v ↦ by
        rw [ihb (.cons hΓ ⟨_, _, hA, hC⟩) (.succ hW) ha (SemEnv.push ρ v) w
          (by rw [SemEnv.dropEnv_succ_push]; exact haw), SemEnv.instEnv_push]
  | infApp hf hC hpi ha' ihf ihpi iha =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_app_eq
      (KIsProof.subst_inf hE hK hS hL hJ hW hΓ ha (.infApp hf hC hpi ha')).symm
      (ihf hΓ hW ha ρ w haw) (iha hΓ hW ha ρ w haw)
  | sigmaF hA hC₁ hB hC₂ ihA ihB =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_sigma_eq
      (KIsProp.subst hE hK hS hL hW hΓ ha (.sigmaF hA hC₁ hB hC₂)
        (RuleSet.DefEq.refl _)).symm
      (ihA hΓ hW ha ρ w haw) fun v ↦ by
        rw [ihB (.cons hΓ ⟨_, _, hA, hC₁⟩) (.succ hW) ha (SemEnv.push ρ v) w
          (by rw [SemEnv.dropEnv_succ_push]; exact haw), SemEnv.instEnv_push]
  | infFst hp hC hsig ihp ihsig =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_fst_eq
      (KIsProof.subst_inf hE hK hS hL hJ hW hΓ ha (.infFst hp hC hsig)).symm
      (ihp hΓ hW ha ρ w haw)
  | infSnd hp hC hsig ihp ihsig =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_snd_eq
      (KIsProof.subst_inf hE hK hS hL hJ hW hΓ ha (.infSnd hp hC hsig)).symm
      (ihp hΓ hW ha ρ w haw)
  | idF hA hC ha' hb ihA iha ihb =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_ident_eq (iha hΓ hW ha ρ w haw) (ihb hΓ hW ha ρ w haw)
  | infJ hCm hT hM haJ hd hb hp ihCm ihM ihaJ ihd ihb ihp =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_jelim_eq
      (KIsProof.subst_inf hE hK hS hL hJ hW hΓ ha (.infJ hCm hT hM haJ hd hb hp)).symm
      (ihd hΓ hW ha ρ w haw)
  | infAnn hA hC ha' ihA iha =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    simp only [Term.inst, SModel.interp]
    exact iha hΓ hW ha ρ w haw
  | chkLam hC hD hCpi hpi hA hC' hAA' hb ihC ihpi ihA ihb =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_lam_eq
      (KIsProof.subst_chk hE hK hS hL hJ hW hΓ ha
        (.chkLam hC hD hCpi hpi hA hC' hAA' hb)).symm
      (ihA hΓ hW ha ρ w haw) fun v ↦ by
        rw [ihb (.cons hΓ ⟨_, _, hA, hC'⟩) (.succ hW) ha (SemEnv.push ρ v) w
          (by rw [SemEnv.dropEnv_succ_push]; exact haw), SemEnv.instEnv_push]
  | chkPair hC hD hCsig hsig ha' hb ihC ihsig iha ihb =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_pair_eq
      (KIsProof.subst_chk hE hK hS hL hJ hW hΓ ha (.chkPair hC hD hCsig hsig ha' hb)).symm
      (iha hΓ hW ha ρ w haw) (ihb hΓ hW ha ρ w haw)
  | chkRefl hC hD hCid hid ha' hxa hay ihC ihid iha =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    rfl
  | chkSub hB hD ha' hsub ihB iha ihsub =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact iha hΓ hW ha ρ w haw
  | chkSing _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | chkJoin _ _ _ _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | recEmptyF _ _ =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    rfl
  | recConsF hk hA hC hu hR hRs hl ihA ihR =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_recCons_eq (ihA hΓ hW ha ρ w haw) fun v ↦ by
      rw [ihR (.cons hΓ ⟨_, _, hA, hC⟩) (.succ hW) ha (SemEnv.push ρ v) w
        (by rw [SemEnv.dropEnv_succ_push]; exact haw), SemEnv.instEnv_push]
  | infProj hk hr hC hR hRs hf ihr ihR =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_proj_eq
      (KIsProof.subst_inf hE hK hS hL hJ hW hΓ ha (.infProj hk hr hC hR hRs hf)).symm
      (ihr hΓ hW ha ρ w haw)
  | chkRvalEmpty hk hC hD hCe hw ihC =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_rvalEmpty_eq
      (KIsProof.subst_chk hE hK hS hL hJ hW hΓ ha (.chkRvalEmpty hk hC hD hCe hw)).symm
  | chkRvalConsHit hk hC hD hCe hRt ha' hr ihC ihRt iha ihr =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_rvalCons_eq
      (KIsProof.subst_chk hE hK hS hL hJ hW hΓ ha
        (.chkRvalConsHit hk hC hD hCe hRt ha' hr)).symm
      (iha hΓ hW ha ρ w haw) (ihr hΓ hW ha ρ w haw)
  | chkRvalConsExtra hk hC hD hCR hR hrec hfresh ha' hTT₀ hT₀ hUT hu hr ihC ihR iha ihT₀ ihr =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_rvalCons_eq
      (KIsProof.subst_chk hE hK hS hL hJ hW hΓ ha
        (.chkRvalConsExtra hk hC hD hCR hR hrec hfresh ha' hTT₀ hT₀ hUT hu hr)).symm
      (iha hΓ hW ha ρ w haw) (ihr hΓ hW ha ρ w haw)
  | chkClassMem hk hT hD hTc hc ihT =>
    intro hΓ a A' Γ₁ k Γ' hW ha ρ w haw
    exact SModel.interp_const_eq
      (KIsProof.subst_chk hE hK hS hL hJ hW hΓ ha (.chkClassMem hk hT hD hTc hc)).symm
  | subConv _ => trivial
  | subCum _ _ _ _ _ => trivial
  | subPi => trivial
  | subClassEnt => trivial
  | subClassSub => trivial
  | subJoinI => trivial
  | subJoinL => trivial
  | subSing => trivial
  | subRec => trivial
  | subClassSet => trivial
  | subClassVar => trivial
  | subRef => trivial

end Induction

/-! ### Telescopes

Environments extended by lists of values, weakening by a telescope inserted below another, and
the instantiation of a record telescope by a list of terms. -/

namespace SModel

/-- The environment extended by a list of values, innermost first. -/
def pushAll (ρ : Nat → M.Val) : List M.Val → Nat → M.Val
  | [] => ρ
  | v :: vs => SemEnv.push (pushAll ρ vs) v

/-- Extending by no value changes nothing. -/
@[simp] theorem pushAll_nil (ρ : Nat → M.Val) : pushAll ρ [] = ρ := rfl

/-- Extending by a list of values pushes its head onto the extension by its tail. -/
@[simp] theorem pushAll_cons (ρ : Nat → M.Val) (v : M.Val) (vs : List M.Val) :
    pushAll ρ (v :: vs) = SemEnv.push (pushAll ρ vs) v := rfl

/-- Extending by a concatenation extends by the outer values first. -/
theorem pushAll_append (ρ : Nat → M.Val) (vs₂ : List M.Val) : ∀ vs₁ : List M.Val,
    pushAll ρ (vs₁ ++ vs₂) = pushAll (pushAll ρ vs₂) vs₁
  | [] => rfl
  | v :: vs₁ => by simp only [List.cons_append, pushAll_cons, pushAll_append ρ vs₂ vs₁]

/-- Below the length of the list, the extended environment reads the list. -/
theorem pushAll_lt (ρ : Nat → M.Val) : ∀ {vs : List M.Val} {i : Nat} (h : i < vs.length),
    pushAll ρ vs i = vs[i]
  | _ :: _, 0, _ => rfl
  | _ :: vs, i + 1, h => pushAll_lt ρ (vs := vs) (by simp at h; omega)

/-- From the length of the list on, the extended environment reads the environment. -/
theorem pushAll_ge (ρ : Nat → M.Val) : ∀ {vs : List M.Val} {i : Nat}, vs.length ≤ i →
    pushAll ρ vs i = ρ (i - vs.length)
  | [], _, _ => by simp
  | _ :: vs, i + 1, h => by
    simp only [pushAll_cons, SemEnv.push, List.length_cons, Nat.add_sub_add_right]
    exact pushAll_ge ρ (vs := vs) (by simp at h; omega)
  | _ :: _, 0, h => by simp at h

/-- Dropping the values an environment was extended by gives the environment back. -/
theorem dropEnv_pushAll (ρ : Nat → M.Val) (hs : List M.Val) :
    SemEnv.dropEnv hs.length (pushAll ρ hs) = ρ := by
  funext i
  simp only [SemEnv.dropEnv]
  rw [pushAll_ge _ (by omega)]
  congr 1
  omega

/-- Skipping a value below the values `vs` removes it from the extension. -/
theorem liftEnv_pushAll (ρ : Nat → M.Val) (u : M.Val) (us vs : List M.Val) :
    SemEnv.liftEnv 1 vs.length (pushAll (pushAll ρ (u :: us)) vs) = pushAll (pushAll ρ us) vs := by
  funext i
  unfold SemEnv.liftEnv
  split_ifs with h
  · rw [pushAll_lt _ h, pushAll_lt _ h]
  · rw [pushAll_ge (pushAll ρ (u :: us)) (show vs.length ≤ 1 + i by omega),
      pushAll_ge (pushAll ρ us) (show vs.length ≤ i by omega), pushAll_cons]
    have : 1 + i - vs.length = (i - vs.length) + 1 := by omega
    rw [this]
    rfl

/-- Inserting a value below the values `xs` extends them by it. -/
theorem instEnv_pushAll (ρ : Nat → M.Val) (xs : List M.Val) (w : M.Val) :
    SemEnv.instEnv (pushAll ρ xs) xs.length w = pushAll ρ (xs ++ [w]) := by
  funext i
  simp only [SemEnv.instEnv]
  split_ifs with h₁ h₂
  · rw [pushAll_lt _ h₁, pushAll_lt _ (by simp; omega), List.getElem_append_left h₁]
  · subst h₂
    rw [pushAll_append, pushAll_ge _ (Nat.le_refl _), Nat.sub_self]
    rfl
  · rw [pushAll_ge _ (by omega), pushAll_append, pushAll_ge _ (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, i - xs.length = j + 1 := ⟨i - xs.length - 1, by omega⟩
    rw [hj]
    show ρ (i - 1 - xs.length) = ρ j
    congr 1
    omega

/-- The telescope of a lifted field list is the lifted telescope of the field list. -/
theorem _root_.Eigenius.Term.recTel_liftRec (n : Nat) : ∀ (fs : List (Name × Term)) (k : Nat),
    recTel (liftRec n fs k) = liftTele n k (recTel fs)
  | [], _ => rfl
  | (l, A) :: fs, k => by
    rw [liftRec, recTel_cons, recTel_cons, Term.recTel_liftRec n fs (k + 1), liftTele_append]
    simp [liftTele]

/-- The telescope of a concatenation of field lists. -/
theorem _root_.Eigenius.Term.recTel_append : ∀ (fs₁ fs₂ : List (Name × Term)),
    recTel (fs₁ ++ fs₂) = recTel fs₂ ++ recTel fs₁
  | [], _ => by simp
  | (l, A) :: fs₁, fs₂ => by
    rw [List.cons_append, recTel_cons, recTel_cons, Term.recTel_append fs₁ fs₂, List.append_assoc]

section Telescopes

variable (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable) (hL : S.LevelCompat)
  (hJ : SortJoin E S U k1)
include hE hK hS hL hJ

/-- Weakening of the interpretation by a telescope `Δ` inserted below `Θ`: the lifted term reads
the environment without the values of `Δ`. -/
theorem interp_weakenMid {Θ Γ : Ctx} {t T : Term}
    (ht : Chk E S U k1 (Θ ++ Γ) t T) (hΘΓ : KWfCtx E S U k1 (Θ ++ Γ)) :
    ∀ (Δ : Ctx), KWfCtx E S U k1 (Δ ++ Γ) → ∀ (ρ : Nat → M.Val) (us vs : List M.Val),
      us.length = Δ.length → vs.length = Θ.length →
      M.interp E S U k1 cv lv (liftTele Δ.length 0 Θ ++ Δ ++ Γ) (t.liftN Δ.length Θ.length)
        (pushAll (pushAll ρ us) vs) = M.interp E S U k1 cv lv (Θ ++ Γ) t (pushAll ρ vs)
  | [], _, ρ, [], vs, _, _ => by simp [liftTele_zero]
  | [], _, _, _ :: _, _, hus, _ => by simp at hus
  | _ :: _, _, _, [], _, hus, _ => by simp at hus
  | B :: Δ, hΔ, ρ, u :: us, vs, hus, hvs => by
    have hΔ' : KWfCtx E S U k1 (Δ ++ Γ) := hΔ.tail
    have ih := interp_weakenMid ht hΘΓ Δ hΔ' ρ us vs (by simpa using hus) hvs
    have hj : Chk E S U k1 (liftTele Δ.length 0 Θ ++ Δ ++ Γ) (t.liftN Δ.length Θ.length)
        (T.liftN Δ.length Θ.length) := Chk.weakenMid hE ht Δ
    have hins := Ctx.InsertAt.tele B (Δ ++ Γ) (liftTele Δ.length 0 Θ)
    rw [liftTele_length, liftTele_liftTele] at hins
    have hΓj : KWfCtx E S U k1 (liftTele Δ.length 0 Θ ++ Δ ++ Γ) := KWfCtx.weakenMid hE hΔ' hΘΓ
    have hΓ' : KWfCtx E S U k1 (liftTele (Δ.length + 1) 0 Θ ++ B :: (Δ ++ Γ)) := by
      have := KWfCtx.weakenMid hE hΔ hΘΓ
      simpa [List.append_assoc] using this
    have hw := Bidir.sWeak (M := M) (cv := cv) (lv := lv) hE hK hS hL hJ hj
      (by simpa [List.append_assoc] using hΓj) (by simpa [List.append_assoc] using hins) hΓ'
      (pushAll (pushAll ρ (u :: us)) vs)
    have hlift : (t.liftN Δ.length Θ.length).liftN 1 Θ.length = t.liftN (Δ.length + 1) Θ.length :=
      liftN'_liftN' (Nat.le_refl _) (Nat.le_add_left _ _)
    rw [hlift, ← hvs, liftEnv_pushAll, hvs] at hw
    simpa [List.append_assoc] using hw.trans ih

/-- A term inferring a type over a record telescope, instantiated by terms inferring the fields
of the telescope, has the value of the term at the values of the terms, outermost first (the
semantic form of `Bidir.substRecTel`). -/
theorem interp_instList {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {es : List Term} {fs : List (Name × Term)} {vs : List M.Val} {t T : Term},
      KWfCtx E S U k1 (recTel fs ++ Γ) → es.length = fs.length → vs.length = fs.length →
      Inf E S U k1 (recTel fs ++ Γ) t T →
      (∀ (m : Nat) (l : Name) (A e : Term), fs[m]? = some (l, A) → es[m]? = some e →
        Inf E S U k1 Γ e (A.instList (es.take m))) →
      (∀ (m : Nat) (e : Term) (v : M.Val), es[m]? = some e → vs[m]? = some v →
        M.interp E S U k1 cv lv Γ e ρ = some v) →
      M.interp E S U k1 cv lv Γ (t.instList es) ρ =
        M.interp E S U k1 cv lv (recTel fs ++ Γ) t (pushAll ρ vs.reverse)
  | [], fs, vs, t, T, _, hlen, hvlen, _, _, _ => by
    obtain rfl : fs = [] := List.length_eq_zero_iff.mp hlen.symm
    obtain rfl : vs = [] := List.length_eq_zero_iff.mp hvlen
    rfl
  | e :: es, [], _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | e :: es, _ :: fs, [], _, _, _, _, hvlen, _, _, _ => by simp at hvlen
  | e :: es, (l₀, A₀) :: fs, v :: vs, t, T, hΓ, hlen, hvlen, ht, hes, hvs => by
    have he₀ : Inf E S U k1 Γ e A₀ := hes 0 l₀ A₀ e rfl rfl
    have hv₀ : M.interp E S U k1 cv lv Γ e ρ = some v := hvs 0 e v rfl rfl
    have hctx : recTel ((l₀, A₀) :: fs) ++ Γ = recTel fs ++ A₀ :: Γ := by
      simp only [recTel, List.append_assoc, List.singleton_append]
    rw [hctx] at hΓ ht ⊢
    have hW := Ctx.SubstAt.recTel fs (Ctx.SubstAt.zero (A := A₀) (a := e) (Γ₁ := Γ))
    simp only [Nat.zero_add] at hW
    have hΓ' := KWfCtx.substAt hE he₀ hW hΓ
    have ht' : Inf E S U k1 (recTel (instRec e fs 0) ++ Γ) (t.inst e fs.length)
        (T.inst e fs.length) := Bidir.substAt hE ht hW he₀
    have hlen' : es.length = fs.length := by simpa using hlen
    have hvlen' : vs.length = fs.length := by simpa using hvlen
    have hes' : ∀ (m : Nat) (l : Name) (A' : Term) (e' : Term),
        (instRec e fs 0)[m]? = some (l, A') → es[m]? = some e' →
        Inf E S U k1 Γ e' (A'.instList (es.take m)) := by
      intro m l A' e' hm he'
      rw [instRec_getElem?, Option.map_eq_some_iff] at hm
      obtain ⟨⟨l₁, A₁⟩, hm₁, heq⟩ := hm
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hmlt : m < es.length := (List.getElem?_eq_some_iff.1 he').1
      have hstep := hes (m + 1) l₁ A₁ e' hm₁ he'
      have htake : (e :: es).take (m + 1) = e :: es.take m := rfl
      have htake_len : (es.take m).length = m := by simp [Nat.min_eq_left (Nat.le_of_lt hmlt)]
      rw [htake, Term.instList, htake_len] at hstep
      simpa only [Nat.zero_add] using hstep
    have ih := interp_instList (fs := instRec e fs 0) (es := es) (vs := vs) hΓ'
      (by rw [instRec_length]; exact hlen') (by rw [instRec_length]; exact hvlen') ht' hes'
      (fun m e' v' he' hv' ↦ hvs (m + 1) e' v' he' hv')
    have hk : vs.reverse.length = fs.length := by rw [List.length_reverse]; exact hvlen'
    have hsub := Bidir.sSubst (M := M) (cv := cv) (lv := lv) hE hK hS hL hJ ht hΓ hW he₀
      (pushAll ρ vs.reverse) v (by rw [← hk, dropEnv_pushAll]; exact hv₀)
    have henv : SemEnv.instEnv (pushAll ρ vs.reverse) fs.length v =
        pushAll ρ (v :: vs).reverse := by
      rw [← hk, instEnv_pushAll, List.reverse_cons]
    rw [henv] at hsub
    rw [Term.instList, hlen', ih]
    exact hsub

end Telescopes

end SModel

end Eigenius
