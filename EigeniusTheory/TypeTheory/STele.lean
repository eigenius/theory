module

public import EigeniusTheory.TypeTheory.SEnvWeak

/-!
# Telescopes in the stratified model

Chapter 2, Section 2.9.3 (the stratified model) and Section 2.6 (the types of the constants of an
inductive declaration).

The types of the family, the constructors, and the recursor of an inductive declaration are
`Π`-types over telescopes. A telescope over `Γ` at an environment `ρ` has as values the lists,
innermost first, whose entries lie in the interpretations of the telescope's entries at the
values outside them (`TeleVals`); `pushAll` extends the environment by such a list. A function
of the value lists has a curried code (`lamTele`), built from the innermost binder outward as
`pis` builds the type. Where the codomain is not a proposition, the curried code lies in the
interpretation of the `Π`-type over the telescope; where it is one, `∅` does
(`pis_mem_lamTele`, `pis_mem_empty`), since a `Π`-type is a proposition exactly when its
codomain is. Applied to a value list, the curried code returns the function's value
(`appVals_lamTele`).
-/

@[expose] public section

namespace Eigenius

universe u

open Term

namespace SModel

variable {M : SModel.{u}}

/-- The environment extended by a list of values, innermost first. -/
def pushAll (ρ : Nat → M.Val) : List M.Val → Nat → M.Val
  | [] => ρ
  | v :: vs => SemEnv.push (pushAll ρ vs) v

@[simp] theorem pushAll_nil (ρ : Nat → M.Val) : pushAll ρ [] = ρ := rfl
@[simp] theorem pushAll_cons (ρ : Nat → M.Val) (v : M.Val) (vs : List M.Val) :
    pushAll ρ (v :: vs) = SemEnv.push (pushAll ρ vs) v := rfl

theorem pushAll_append (ρ : Nat → M.Val) (vs₂ : List M.Val) : ∀ vs₁ : List M.Val,
    pushAll ρ (vs₁ ++ vs₂) = pushAll (pushAll ρ vs₂) vs₁
  | [] => rfl
  | v :: vs₁ => by simp only [List.cons_append, pushAll_cons, pushAll_append ρ vs₂ vs₁]

theorem pushAll_lt (ρ : Nat → M.Val) : ∀ {vs : List M.Val} {i : Nat} (h : i < vs.length),
    pushAll ρ vs i = vs[i]
  | _ :: _, 0, _ => rfl
  | _ :: vs, i + 1, h => pushAll_lt ρ (vs := vs) (by simp at h; omega)

theorem pushAll_ge (ρ : Nat → M.Val) : ∀ {vs : List M.Val} {i : Nat}, vs.length ≤ i →
    pushAll ρ vs i = ρ (i - vs.length)
  | [], _, _ => by simp
  | _ :: vs, i + 1, h => by
    simp only [pushAll_cons, SemEnv.push, List.length_cons, Nat.add_sub_add_right]
    exact pushAll_ge ρ (vs := vs) (by simp at h; omega)
  | _ :: _, 0, h => by simp at h

theorem dropEnv_pushAll (ρ : Nat → M.Val) (hs : List M.Val) :
    SemEnv.dropEnv hs.length (pushAll ρ hs) = ρ := by
  funext i
  simp only [SemEnv.dropEnv]
  rw [pushAll_ge _ (by omega)]
  congr 1
  omega

variable (M) (E : Env) (S : RuleSet) (U : Nat) (k1 : Bool) (cv : Name → (Nat → Nat) → M.Val)
  (lv : Nat → Nat)

/-- The value lists of a telescope over `Γ` at `ρ`, innermost first: each value lies in the
interpretation of its entry at the values outside it. -/
def TeleVals (Γ : Ctx) (ρ : Nat → M.Val) : List Term → List M.Val → Prop
  | [], [] => True
  | A :: Δ, v :: vs => TeleVals Γ ρ Δ vs ∧
      ∃ W, M.interp E S U k1 cv lv (Δ ++ Γ) A (pushAll ρ vs) = some W ∧ v ∈ M.El W ∧
        (KIsProp E S U k1 lv (Δ ++ Γ) A → M.IsProp W)
  | _, _ => False

/-- Every entry of a telescope is defined at the value lists of the entries outside it. -/
def TeleDefined (Γ : Ctx) (ρ : Nat → M.Val) : List Term → Prop
  | [] => True
  | A :: Δ => TeleDefined Γ ρ Δ ∧ ∀ vs, TeleVals M E S U k1 cv lv Γ ρ Δ vs →
      ∃ W, M.interp E S U k1 cv lv (Δ ++ Γ) A (pushAll ρ vs) = some W ∧
        (KIsProp E S U k1 lv (Δ ++ Γ) A → M.IsProp W)

open Classical in
/-- The curried code of a function of the value lists of a telescope, built from the innermost
binder outward. -/
noncomputable def lamTele (Γ : Ctx) (ρ : Nat → M.Val) :
    List Term → (List M.Val → M.Val) → M.Val
  | [], F => F []
  | A :: Δ, F => lamTele Γ ρ Δ fun vs ↦
      M.lam ((M.interp E S U k1 cv lv (Δ ++ Γ) A (pushAll ρ vs)).getD M.empty)
        fun v ↦ F (v :: vs)

/-- A code applied to a list of values, outermost first. -/
def appVals (f : M.Val) : List M.Val → Option M.Val
  | [] => some f
  | v :: vs => (appVals f vs).bind fun g ↦ M.app g v

/-- A code applied to a list of values, in order. -/
def appList (f : M.Val) : List M.Val → Option M.Val
  | [] => some f
  | v :: vs => (M.app f v).bind fun g ↦ appList g vs

/-- The values of a list of terms, in order, when each is defined. -/
noncomputable def interpList (Γ : Ctx) (ρ : Nat → M.Val) : List Term → Option (List M.Val)
  | [] => some []
  | t :: ts => (M.interp E S U k1 cv lv Γ t ρ).bind fun v ↦ (interpList Γ ρ ts).map (v :: ·)

variable {M E S U k1 cv lv}

theorem TeleVals.length {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {Δ : List Term} {vs : List M.Val}, TeleVals M E S U k1 cv lv Γ ρ Δ vs →
      vs.length = Δ.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [h.1.length]

/-- Applied to a value list, the curried code returns the function's value. -/
theorem appVals_lamTele {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {Δ : List Term} (F : List M.Val → M.Val) {vs : List M.Val},
      TeleVals M E S U k1 cv lv Γ ρ Δ vs →
      appVals M (lamTele M E S U k1 cv lv Γ ρ Δ F) vs = some (F vs)
  | [], F, [], _ => rfl
  | A :: Δ, F, v :: vs, h => by
    obtain ⟨hvs, W, hW, hv, -⟩ := h
    simp only [lamTele, appVals]
    rw [appVals_lamTele _ hvs, Option.bind_some, hW, Option.getD_some]
    exact M.app_lam W _ v hv

/-- An application spine none of whose partial applications is a proof denotes the value of
its head applied to the values of its arguments. -/
theorem interp_mkApp {Γ : Ctx} {ρ : Nat → M.Val} : ∀ {f : Term} {args : List Term},
    (∀ i, 1 ≤ i → i ≤ args.length → ¬ KIsProof E S U k1 lv Γ (mkApp f (args.take i))) →
    M.interp E S U k1 cv lv Γ (mkApp f args) ρ =
      (M.interp E S U k1 cv lv Γ f ρ).bind fun fv ↦
        (interpList M E S U k1 cv lv Γ ρ args).bind (appList M fv)
  | f, [], _ => by
    simp only [mkApp_nil, interpList, Option.bind_some, appList]
    cases M.interp E S U k1 cv lv Γ f ρ <;> rfl
  | f, a :: as, h => by
    have h₁ : ¬ KIsProof E S U k1 lv Γ (Term.app f a) := by
      simpa using h 1 le_rfl (by simp)
    have h' : ∀ i, 1 ≤ i → i ≤ as.length →
        ¬ KIsProof E S U k1 lv Γ (mkApp (Term.app f a) (as.take i)) := by
      intro i hi hle
      simpa [List.take_succ_cons] using h (i + 1) (by omega) (by simp; omega)
    rw [mkApp, interp_mkApp h']
    simp only [interp, ifProof_neg h₁, interpList]
    cases M.interp E S U k1 cv lv Γ f ρ with
    | none => rfl
    | some fv =>
      cases M.interp E S U k1 cv lv Γ a ρ with
      | none => rfl
      | some av =>
        simp only [Option.bind_some, Option.map]
        cases interpList M E S U k1 cv lv Γ ρ as with
        | none => cases M.app fv av <;> rfl
        | some avs => simp [appList]

/-- The value lists of an appended telescope split into those of its two parts. -/
theorem teleVals_append {Γ : Ctx} {ρ : Nat → M.Val} (Δ₂ : List Term) (vs₂ : List M.Val) :
    ∀ {Δ₁ : List Term} {vs₁ : List M.Val}, vs₁.length = Δ₁.length →
      (TeleVals M E S U k1 cv lv Γ ρ (Δ₁ ++ Δ₂) (vs₁ ++ vs₂) ↔
        TeleVals M E S U k1 cv lv Γ ρ Δ₂ vs₂ ∧
          TeleVals M E S U k1 cv lv (Δ₂ ++ Γ) (pushAll ρ vs₂) Δ₁ vs₁)
  | [], [], _ => by simp [TeleVals]
  | A :: Δ₁, v :: vs₁, hlen => by
    simp only [List.cons_append, TeleVals]
    rw [teleVals_append Δ₂ vs₂ (by simpa using hlen), pushAll_append, List.append_assoc]
    exact and_assoc
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

/-- Curried codes agree when their functions agree on the value lists of a telescope whose
entries are defined. -/
theorem lamTele_congr {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {Δ : List Term} {F G : List M.Val → M.Val}, TeleDefined M E S U k1 cv lv Γ ρ Δ →
      (∀ vs, TeleVals M E S U k1 cv lv Γ ρ Δ vs → F vs = G vs) →
      lamTele M E S U k1 cv lv Γ ρ Δ F = lamTele M E S U k1 cv lv Γ ρ Δ G
  | [], _, _, _, h => h [] trivial
  | A :: Δ, F, G, hD, h => by
    simp only [lamTele]
    refine lamTele_congr hD.1 fun vs hvs ↦ ?_
    obtain ⟨a, ha, hpa⟩ := hD.2 vs hvs
    rw [ha, Option.getD_some]
    exact M.lam_ext _ _ _ fun x hx ↦ h (x :: vs) ⟨hvs, a, ha, hx, hpa⟩

variable (M E S U k1 cv lv) in
/-- Every entry of a telescope interprets alike at two environments, at every value list of the
length of the entries outside it. -/
def TeleAgree (Γ : Ctx) (ρ₁ ρ₂ : Nat → M.Val) : List Term → Prop
  | [] => True
  | A :: Θ => TeleAgree Γ ρ₁ ρ₂ Θ ∧ ∀ vs : List M.Val, vs.length = Θ.length →
      M.interp E S U k1 cv lv (Θ ++ Γ) A (pushAll ρ₁ vs) =
        M.interp E S U k1 cv lv (Θ ++ Γ) A (pushAll ρ₂ vs)

/-- A telescope whose entries interpret alike at two environments has the same value lists
there. -/
theorem TeleAgree.teleVals {Γ : Ctx} {ρ₁ ρ₂ : Nat → M.Val} :
    ∀ {Θ : List Term}, TeleAgree M E S U k1 cv lv Γ ρ₁ ρ₂ Θ → ∀ vs,
      (TeleVals M E S U k1 cv lv Γ ρ₁ Θ vs ↔ TeleVals M E S U k1 cv lv Γ ρ₂ Θ vs)
  | [], _, [] => Iff.rfl
  | [], _, _ :: _ => Iff.rfl
  | _ :: _, _, [] => Iff.rfl
  | _ :: Θ, h, v :: vs => by
    simp only [TeleVals]
    constructor
    · rintro ⟨hvs, W, hW, hv, hp⟩
      refine ⟨(TeleAgree.teleVals h.1 vs).1 hvs, W, ?_, hv, hp⟩
      rw [← h.2 vs hvs.length]
      exact hW
    · rintro ⟨hvs, W, hW, hv, hp⟩
      have hvs' := (TeleAgree.teleVals h.1 vs).2 hvs
      refine ⟨hvs', W, ?_, hv, hp⟩
      rw [h.2 vs hvs'.length]
      exact hW

/-- A telescope whose entries interpret alike at two environments, and are defined at the
second, has the same curried codes there. -/
theorem TeleAgree.lamTele {Γ : Ctx} {ρ₁ ρ₂ : Nat → M.Val} :
    ∀ {Θ : List Term}, TeleAgree M E S U k1 cv lv Γ ρ₁ ρ₂ Θ →
      TeleDefined M E S U k1 cv lv Γ ρ₂ Θ → ∀ F,
      lamTele M E S U k1 cv lv Γ ρ₁ Θ F = lamTele M E S U k1 cv lv Γ ρ₂ Θ F
  | [], _, _, _ => rfl
  | _ :: Θ, h, hD, F => by
    simp only [SModel.lamTele]
    rw [TeleAgree.lamTele h.1 hD.1]
    refine lamTele_congr hD.1 fun vs hvs ↦ ?_
    rw [h.2 vs hvs.length]

/-- The entries of an environment extended by a list, read from the outermost, are the list
reversed. -/
theorem map_range_reverse_pushAll (ρ : Nat → M.Val) (ps : List M.Val) :
    (List.range ps.length).reverse.map (fun i ↦ pushAll ρ ps i) = ps.reverse := by
  apply List.ext_getElem (by simp)
  intro j _ h₂
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
  rw [List.length_reverse] at h₂
  exact pushAll_lt ρ (by omega)

/-- The values of a list of terms mapped by `f` are those of the list read another way when the
two readings agree term by term. -/
theorem interpList_map_eq {E₂ : Env} {S₂ : RuleSet} {U₂ : Nat}
    {cv₂ : Name → (Nat → Nat) → M.Val} {lv₂ : Nat → Nat} {Γ₁ Γ₂ : Ctx} {ρ₁ ρ₂ : Nat → M.Val}
    (f : Term → Term) : ∀ (l : List Term), (∀ s ∈ l, M.interp E S U k1 cv lv Γ₁ (f s) ρ₁ =
      M.interp E₂ S₂ U₂ k1 cv₂ lv₂ Γ₂ s ρ₂) →
      interpList M E S U k1 cv lv Γ₁ ρ₁ (l.map f) = interpList M E₂ S₂ U₂ k1 cv₂ lv₂ Γ₂ ρ₂ l
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.map_cons, interpList, h s List.mem_cons_self,
      interpList_map_eq f l fun t ht ↦ h t (List.mem_cons_of_mem _ ht)]

/-- An entry of a telescope, at the values of the entries outside it, holds the value at its
position. -/
theorem TeleVals.entry {Γ : Ctx} {ρ : Nat → M.Val} {A : Term} (Y : List Term) :
    ∀ {X : List Term} {vs : List M.Val}, TeleVals M E S U k1 cv lv Γ ρ (X ++ A :: Y) vs →
      ∃ (h : X.length < vs.length) (W : M.Val),
        M.interp E S U k1 cv lv (Y ++ Γ) A (pushAll ρ (vs.drop (X.length + 1))) = some W ∧
        vs[X.length] ∈ M.El W ∧ (KIsProp E S U k1 lv (Y ++ Γ) A → M.IsProp W)
  | [], _ :: vs, ⟨_, W, hW, hv, hp⟩ => ⟨by simp, W, by simpa using hW, by simpa using hv, hp⟩
  | [], [], h => h.elim
  | _ :: X, _ :: vs, ⟨h, _⟩ => by
    obtain ⟨hlt, W, hW, hv, hp⟩ := TeleVals.entry Y h
    exact ⟨by simpa using hlt, W, by simpa using hW, by simpa using hv, hp⟩
  | _ :: _, [], h => h.elim

theorem TeleAgree.symm {Γ : Ctx} {ρ₁ ρ₂ : Nat → M.Val} :
    ∀ {Θ : List Term}, TeleAgree M E S U k1 cv lv Γ ρ₁ ρ₂ Θ → TeleAgree M E S U k1 cv lv Γ ρ₂ ρ₁ Θ
  | [], _ => trivial
  | _ :: _, h => ⟨TeleAgree.symm h.1, fun vs hvs ↦ (h.2 vs hvs).symm⟩

/-- A curried code applied to a value list of the telescope's length is defined only at the
value lists of the telescope, where it returns the function's value. -/
theorem appVals_lamTele_inv {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {Δ : List Term} (F : List M.Val → M.Val) {vs : List M.Val} {w : M.Val},
      TeleDefined M E S U k1 cv lv Γ ρ Δ → vs.length = Δ.length →
      appVals M (lamTele M E S U k1 cv lv Γ ρ Δ F) vs = some w →
      TeleVals M E S U k1 cv lv Γ ρ Δ vs ∧ w = F vs
  | [], F, [], w, _, _, h => ⟨trivial, (Option.some.inj h).symm⟩
  | A :: Δ, F, v :: vs, w, hD, hlen, h => by
    simp only [lamTele, appVals] at h
    obtain ⟨g, hg, hgv⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hvs, rfl⟩ := appVals_lamTele_inv _ hD.1 (by simpa using hlen) hg
    obtain ⟨a, ha, hpa⟩ := hD.2 vs hvs
    rw [ha, Option.getD_some] at hgv
    have hv := M.app_lam_dom a _ v w hgv
    rw [M.app_lam a _ v hv] at hgv
    exact ⟨⟨hvs, a, ha, hv, hpa⟩, (Option.some.inj hgv).symm⟩
  | [], _, _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, _, [], _, _, hlen, _ => by simp at hlen

theorem interpList_append {Γ : Ctx} {ρ : Nat → M.Val} (ys : List Term) : ∀ xs : List Term,
    interpList M E S U k1 cv lv Γ ρ (xs ++ ys) =
      (interpList M E S U k1 cv lv Γ ρ xs).bind fun as ↦
        (interpList M E S U k1 cv lv Γ ρ ys).map (as ++ ·)
  | [] => by
    simp only [List.nil_append, interpList, Option.bind_some]
    cases interpList M E S U k1 cv lv Γ ρ ys <;> rfl
  | x :: xs => by
    simp only [List.cons_append, interpList, interpList_append ys xs]
    cases M.interp E S U k1 cv lv Γ x ρ with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      cases interpList M E S U k1 cv lv Γ ρ xs with
      | none => rfl
      | some as =>
        simp only [Option.bind_some, Option.map_some]
        cases interpList M E S U k1 cv lv Γ ρ ys <;> rfl

theorem interpList_append_eq_some {Γ : Ctx} {ρ : Nat → M.Val} {xs ys : List Term}
    {vs : List M.Val} (h : interpList M E S U k1 cv lv Γ ρ (xs ++ ys) = some vs) :
    ∃ as bs, interpList M E S U k1 cv lv Γ ρ xs = some as ∧
      interpList M E S U k1 cv lv Γ ρ ys = some bs ∧ vs = as ++ bs := by
  rw [interpList_append] at h
  obtain ⟨as, has, h'⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.1 h'
  exact ⟨as, bs, has, hbs, rfl⟩

theorem interpList_length {Γ : Ctx} {ρ : Nat → M.Val} : ∀ {ts : List Term} {vs : List M.Val},
    interpList M E S U k1 cv lv Γ ρ ts = some vs → vs.length = ts.length
  | [], vs, h => by cases h; rfl
  | t :: ts, vs, h => by
    simp only [interpList] at h
    obtain ⟨v, -, h'⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.1 h'
    simp [interpList_length hws]

/-- The value lists of a telescope do not depend on the valuation of the constants when its
entries' values do not. -/
theorem teleVals_cv_congr {cv' : Name → (Nat → Nat) → M.Val} {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {Θ : List Term}, (∀ A ∈ Θ, ∀ (Γ' : Ctx) (ρ' : Nat → M.Val),
      M.interp E S U k1 cv lv Γ' A ρ' = M.interp E S U k1 cv' lv Γ' A ρ') → ∀ vs,
      (TeleVals M E S U k1 cv lv Γ ρ Θ vs ↔ TeleVals M E S U k1 cv' lv Γ ρ Θ vs)
  | [], _, [] => Iff.rfl
  | [], _, _ :: _ => Iff.rfl
  | _ :: _, _, [] => Iff.rfl
  | A :: Θ, h, v :: vs => by
    simp only [TeleVals]
    rw [teleVals_cv_congr (fun B hB ↦ h B (List.mem_cons_of_mem _ hB)) vs,
      h A List.mem_cons_self]

theorem teleDefined_cv_congr {cv' : Name → (Nat → Nat) → M.Val} {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {Θ : List Term}, (∀ A ∈ Θ, ∀ (Γ' : Ctx) (ρ' : Nat → M.Val),
      M.interp E S U k1 cv lv Γ' A ρ' = M.interp E S U k1 cv' lv Γ' A ρ') →
      (TeleDefined M E S U k1 cv lv Γ ρ Θ ↔ TeleDefined M E S U k1 cv' lv Γ ρ Θ)
  | [], _ => Iff.rfl
  | A :: Θ, h => by
    have h' : ∀ B ∈ Θ, ∀ (Γ' : Ctx) (ρ' : Nat → M.Val),
        M.interp E S U k1 cv lv Γ' B ρ' = M.interp E S U k1 cv' lv Γ' B ρ' :=
      fun B hB ↦ h B (List.mem_cons_of_mem _ hB)
    simp only [TeleDefined]
    rw [teleDefined_cv_congr h']
    simp only [teleVals_cv_congr h', h A List.mem_cons_self]

/-- The curried codes on a telescope do not depend on the valuation of the constants when its
entries' values do not. -/
theorem lamTele_cv_congr {cv' : Name → (Nat → Nat) → M.Val} {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {Θ : List Term}, (∀ A ∈ Θ, ∀ (Γ' : Ctx) (ρ' : Nat → M.Val),
      M.interp E S U k1 cv lv Γ' A ρ' = M.interp E S U k1 cv' lv Γ' A ρ') →
      ∀ F, lamTele M E S U k1 cv lv Γ ρ Θ F = lamTele M E S U k1 cv' lv Γ ρ Θ F
  | [], _, _ => rfl
  | A :: Θ, h, F => by
    simp only [lamTele]
    rw [lamTele_cv_congr (fun B hB ↦ h B (List.mem_cons_of_mem _ hB))]
    simp only [h A List.mem_cons_self]

/-- The values of a list of terms depend on the valuation only at the constants of their
erasures. -/
theorem interpList_cv_congr_erase (hS : S.Stable) (hL : S.LevelCompat)
    {cv' : Name → (Nat → Nat) → M.Val} {Γ : Ctx} {ρ : Nat → M.Val} : ∀ (ts : List Term),
      (∀ t ∈ ts, ∀ c, Mentions c t.erase → cv c = cv' c) →
      interpList M E S U k1 cv lv Γ ρ ts = interpList M E S U k1 cv' lv Γ ρ ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [interpList]
    rw [interp_cv_congr_erase hS hL t (h t List.mem_cons_self) Γ ρ,
      interpList_cv_congr_erase hS hL ts fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')]

variable (M) in
/-- Two telescopes, over two contexts at two environments and read in two ways, correspond: entry
by entry, at every value list of the length of the entries outside them, they have the same value
and are propositions alike. -/
def TeleCorr (E₁ : Env) (S₁ : RuleSet) (U₁ : Nat) (cv₁ : Name → (Nat → Nat) → M.Val)
    (lv₁ : Nat → Nat) (Γ₁ : Ctx) (ρ₁ : Nat → M.Val) (E₂ : Env) (S₂ : RuleSet) (U₂ : Nat)
    (cv₂ : Name → (Nat → Nat) → M.Val) (lv₂ : Nat → Nat) (Γ₂ : Ctx) (ρ₂ : Nat → M.Val)
    (k1 : Bool) : List Term → List Term → Prop
  | [], [] => True
  | A₁ :: Θ₁, A₂ :: Θ₂ => TeleCorr E₁ S₁ U₁ cv₁ lv₁ Γ₁ ρ₁ E₂ S₂ U₂ cv₂ lv₂ Γ₂ ρ₂ k1 Θ₁ Θ₂ ∧
      (∀ vs : List M.Val, vs.length = Θ₁.length →
        M.interp E₁ S₁ U₁ k1 cv₁ lv₁ (Θ₁ ++ Γ₁) A₁ (pushAll ρ₁ vs) =
          M.interp E₂ S₂ U₂ k1 cv₂ lv₂ (Θ₂ ++ Γ₂) A₂ (pushAll ρ₂ vs)) ∧
      (KIsProp E₁ S₁ U₁ k1 lv₁ (Θ₁ ++ Γ₁) A₁ ↔ KIsProp E₂ S₂ U₂ k1 lv₂ (Θ₂ ++ Γ₂) A₂)
  | _, _ => False

section Corr

variable {E₁ E₂ : Env} {S₁ S₂ : RuleSet} {U₁ U₂ : Nat} {cv₁ cv₂ : Name → (Nat → Nat) → M.Val}
  {lv₁ lv₂ : Nat → Nat} {Γ₁ Γ₂ : Ctx} {ρ₁ ρ₂ : Nat → M.Val}

theorem TeleCorr.length : ∀ {Θ₁ Θ₂ : List Term},
    TeleCorr M E₁ S₁ U₁ cv₁ lv₁ Γ₁ ρ₁ E₂ S₂ U₂ cv₂ lv₂ Γ₂ ρ₂ k1 Θ₁ Θ₂ → Θ₁.length = Θ₂.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [TeleCorr.length h.1]

theorem TeleCorr.teleVals : ∀ {Θ₁ Θ₂ : List Term},
    TeleCorr M E₁ S₁ U₁ cv₁ lv₁ Γ₁ ρ₁ E₂ S₂ U₂ cv₂ lv₂ Γ₂ ρ₂ k1 Θ₁ Θ₂ → ∀ vs,
      (TeleVals M E₁ S₁ U₁ k1 cv₁ lv₁ Γ₁ ρ₁ Θ₁ vs ↔ TeleVals M E₂ S₂ U₂ k1 cv₂ lv₂ Γ₂ ρ₂ Θ₂ vs)
  | [], [], _, [] => Iff.rfl
  | [], [], _, _ :: _ => Iff.rfl
  | _ :: _, _ :: _, _, [] => Iff.rfl
  | _ :: _, _ :: _, h, _ :: vs => by
    simp only [TeleVals]
    constructor
    · rintro ⟨hvs, W, hW, hv, hp⟩
      refine ⟨(TeleCorr.teleVals h.1 vs).1 hvs, W, ?_, hv, fun hp' ↦ hp (h.2.2.2 hp')⟩
      rw [← h.2.1 vs hvs.length]
      exact hW
    · rintro ⟨hvs, W, hW, hv, hp⟩
      have hvs' := (TeleCorr.teleVals h.1 vs).2 hvs
      refine ⟨hvs', W, ?_, hv, fun hp' ↦ hp (h.2.2.1 hp')⟩
      rw [h.2.1 vs hvs'.length]
      exact hW

theorem TeleCorr.teleDefined : ∀ {Θ₁ Θ₂ : List Term},
    TeleCorr M E₁ S₁ U₁ cv₁ lv₁ Γ₁ ρ₁ E₂ S₂ U₂ cv₂ lv₂ Γ₂ ρ₂ k1 Θ₁ Θ₂ →
      (TeleDefined M E₁ S₁ U₁ k1 cv₁ lv₁ Γ₁ ρ₁ Θ₁ ↔ TeleDefined M E₂ S₂ U₂ k1 cv₂ lv₂ Γ₂ ρ₂ Θ₂)
  | [], [], _ => Iff.rfl
  | _ :: _, _ :: _, h => by
    simp only [TeleDefined]
    rw [TeleCorr.teleDefined h.1]
    constructor
    · rintro ⟨hD, hA⟩
      refine ⟨hD, fun vs hvs ↦ ?_⟩
      obtain ⟨W, hW, hp⟩ := hA vs ((TeleCorr.teleVals h.1 vs).2 hvs)
      refine ⟨W, ?_, fun hp' ↦ hp (h.2.2.2 hp')⟩
      rw [← h.2.1 vs (by rw [hvs.length, TeleCorr.length h.1])]
      exact hW
    · rintro ⟨hD, hA⟩
      refine ⟨hD, fun vs hvs ↦ ?_⟩
      obtain ⟨W, hW, hp⟩ := hA vs ((TeleCorr.teleVals h.1 vs).1 hvs)
      refine ⟨W, ?_, fun hp' ↦ hp (h.2.2.1 hp')⟩
      rw [h.2.1 vs hvs.length]
      exact hW

theorem TeleCorr.lamTele : ∀ {Θ₁ Θ₂ : List Term},
    TeleCorr M E₁ S₁ U₁ cv₁ lv₁ Γ₁ ρ₁ E₂ S₂ U₂ cv₂ lv₂ Γ₂ ρ₂ k1 Θ₁ Θ₂ →
      TeleDefined M E₂ S₂ U₂ k1 cv₂ lv₂ Γ₂ ρ₂ Θ₂ → ∀ F,
      lamTele M E₁ S₁ U₁ k1 cv₁ lv₁ Γ₁ ρ₁ Θ₁ F = lamTele M E₂ S₂ U₂ k1 cv₂ lv₂ Γ₂ ρ₂ Θ₂ F
  | [], [], _, _, _ => rfl
  | _ :: Θ₁, _ :: Θ₂, h, hD, F => by
    simp only [SModel.lamTele]
    have hD₁ : TeleDefined M E₁ S₁ U₁ k1 cv₁ lv₁ Γ₁ ρ₁ Θ₁ := (TeleCorr.teleDefined h.1).2 hD.1
    rw [TeleCorr.lamTele h.1 hD.1]
    refine lamTele_congr hD.1 fun vs hvs ↦ ?_
    rw [h.2.1 vs (by rw [hvs.length, TeleCorr.length h.1])]

theorem TeleCorr.symm : ∀ {Θ₁ Θ₂ : List Term},
    TeleCorr M E₁ S₁ U₁ cv₁ lv₁ Γ₁ ρ₁ E₂ S₂ U₂ cv₂ lv₂ Γ₂ ρ₂ k1 Θ₁ Θ₂ →
      TeleCorr M E₂ S₂ U₂ cv₂ lv₂ Γ₂ ρ₂ E₁ S₁ U₁ cv₁ lv₁ Γ₁ ρ₁ k1 Θ₂ Θ₁
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨TeleCorr.symm h.1,
      fun vs hvs ↦ (h.2.1 vs (by rw [hvs, TeleCorr.length h.1])).symm, h.2.2.symm⟩

theorem TeleCorr.trans {E₃ : Env} {S₃ : RuleSet} {U₃ : Nat} {cv₃ : Name → (Nat → Nat) → M.Val}
    {lv₃ : Nat → Nat} {Γ₃ : Ctx} {ρ₃ : Nat → M.Val} : ∀ {Θ₁ Θ₂ Θ₃ : List Term},
    TeleCorr M E₁ S₁ U₁ cv₁ lv₁ Γ₁ ρ₁ E₂ S₂ U₂ cv₂ lv₂ Γ₂ ρ₂ k1 Θ₁ Θ₂ →
      TeleCorr M E₂ S₂ U₂ cv₂ lv₂ Γ₂ ρ₂ E₃ S₃ U₃ cv₃ lv₃ Γ₃ ρ₃ k1 Θ₂ Θ₃ →
      TeleCorr M E₁ S₁ U₁ cv₁ lv₁ Γ₁ ρ₁ E₃ S₃ U₃ cv₃ lv₃ Γ₃ ρ₃ k1 Θ₁ Θ₃
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h, h' => ⟨TeleCorr.trans h.1 h'.1,
      fun vs hvs ↦ (h.2.1 vs hvs).trans (h'.2.1 vs (by rw [hvs, TeleCorr.length h.1])),
      h.2.2.trans h'.2.2⟩

theorem TeleAgree.teleCorr {cv : Name → (Nat → Nat) → M.Val} {lv : Nat → Nat} {Γ : Ctx}
    {ρ ρ' : Nat → M.Val} : ∀ {Θ : List Term}, TeleAgree M E S U k1 cv lv Γ ρ ρ' Θ →
      TeleCorr M E S U cv lv Γ ρ E S U cv lv Γ ρ' k1 Θ Θ
  | [], _ => trivial
  | _ :: _, h => ⟨TeleAgree.teleCorr h.1, h.2, Iff.rfl⟩

end Corr

variable (M) in
/-- Two readings of a telescope over `Γ` agree: at every environment each entry has the same
value in both, and is a proposition in both or in neither. -/
def TeleSame (E₁ : Env) (S₁ : RuleSet) (U₁ : Nat) (cv₁ : Name → (Nat → Nat) → M.Val)
    (E₂ : Env) (S₂ : RuleSet) (U₂ : Nat) (cv₂ : Name → (Nat → Nat) → M.Val) (k1 : Bool)
    (lv : Nat → Nat) (Γ : Ctx) : List Term → Prop
  | [] => True
  | A :: Θ => TeleSame E₁ S₁ U₁ cv₁ E₂ S₂ U₂ cv₂ k1 lv Γ Θ ∧
      (∀ ρ, M.interp E₁ S₁ U₁ k1 cv₁ lv (Θ ++ Γ) A ρ = M.interp E₂ S₂ U₂ k1 cv₂ lv (Θ ++ Γ) A ρ) ∧
      (KIsProp E₁ S₁ U₁ k1 lv (Θ ++ Γ) A ↔ KIsProp E₂ S₂ U₂ k1 lv (Θ ++ Γ) A)

section Same

variable {E₁ E₂ : Env} {S₁ S₂ : RuleSet} {U₁ U₂ : Nat} {cv₁ cv₂ : Name → (Nat → Nat) → M.Val}

theorem TeleSame.teleVals {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {Θ : List Term}, TeleSame M E₁ S₁ U₁ cv₁ E₂ S₂ U₂ cv₂ k1 lv Γ Θ → ∀ vs,
      (TeleVals M E₁ S₁ U₁ k1 cv₁ lv Γ ρ Θ vs ↔ TeleVals M E₂ S₂ U₂ k1 cv₂ lv Γ ρ Θ vs)
  | [], _, [] => Iff.rfl
  | [], _, _ :: _ => Iff.rfl
  | _ :: _, _, [] => Iff.rfl
  | _ :: _, h, _ :: vs => by
    simp only [TeleVals]
    rw [TeleSame.teleVals h.1 vs, h.2.1, h.2.2]

theorem TeleSame.teleDefined {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {Θ : List Term}, TeleSame M E₁ S₁ U₁ cv₁ E₂ S₂ U₂ cv₂ k1 lv Γ Θ →
      (TeleDefined M E₁ S₁ U₁ k1 cv₁ lv Γ ρ Θ ↔ TeleDefined M E₂ S₂ U₂ k1 cv₂ lv Γ ρ Θ)
  | [], _ => Iff.rfl
  | _ :: _, h => by
    simp only [TeleDefined]
    rw [TeleSame.teleDefined h.1]
    simp only [TeleSame.teleVals h.1, h.2.1, h.2.2]

theorem TeleSame.lamTele {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {Θ : List Term}, TeleSame M E₁ S₁ U₁ cv₁ E₂ S₂ U₂ cv₂ k1 lv Γ Θ → ∀ F,
      lamTele M E₁ S₁ U₁ k1 cv₁ lv Γ ρ Θ F = lamTele M E₂ S₂ U₂ k1 cv₂ lv Γ ρ Θ F
  | [], _, _ => rfl
  | _ :: _, h, F => by
    simp only [SModel.lamTele]
    rw [TeleSame.lamTele h.1]
    simp only [h.2.1]

theorem TeleSame.symm {Γ : Ctx} : ∀ {Θ : List Term},
    TeleSame M E₁ S₁ U₁ cv₁ E₂ S₂ U₂ cv₂ k1 lv Γ Θ →
      TeleSame M E₂ S₂ U₂ cv₂ E₁ S₁ U₁ cv₁ k1 lv Γ Θ
  | [], _ => trivial
  | _ :: _, h => ⟨TeleSame.symm h.1, fun ρ ↦ (h.2.1 ρ).symm, h.2.2.symm⟩

/-- A telescope whose entries do not mention, on their erasures, the constants at which two
valuations differ reads alike under both. -/
theorem teleSame_cv (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} :
    ∀ {Θ : List Term}, (∀ A ∈ Θ, ∀ c, Mentions c A.erase → cv₁ c = cv₂ c) →
      TeleSame M E S U cv₁ E S U cv₂ k1 lv Γ Θ
  | [], _ => trivial
  | A :: _, h => ⟨teleSame_cv hS hL fun B hB ↦ h B (List.mem_cons_of_mem _ hB),
      fun ρ ↦ interp_cv_congr_erase hS hL A (h A List.mem_cons_self) _ ρ, Iff.rfl⟩

/-- A correspondence of telescopes appended to telescopes of the same length gives, at the
environments extended by values of the appended parts, a correspondence of the inner parts. -/
theorem TeleCorr.inner {E₁ E₂ : Env} {S₁ S₂ : RuleSet} {U₁ U₂ : Nat}
    {cv₁ cv₂ : Name → (Nat → Nat) → M.Val} {lv₁ lv₂ : Nat → Nat} {Γ₁ Γ₂ : Ctx}
    {ρ₁ ρ₂ : Nat → M.Val} {Δ₁ Δ₂ : List Term} {vs : List M.Val} (hvs : vs.length = Δ₁.length)
    (hΔ : Δ₁.length = Δ₂.length) : ∀ {Θ₁ Θ₂ : List Term},
    TeleCorr M E₁ S₁ U₁ cv₁ lv₁ Γ₁ ρ₁ E₂ S₂ U₂ cv₂ lv₂ Γ₂ ρ₂ k1 (Θ₁ ++ Δ₁) (Θ₂ ++ Δ₂) →
      Θ₁.length = Θ₂.length →
      TeleCorr M E₁ S₁ U₁ cv₁ lv₁ (Δ₁ ++ Γ₁) (pushAll ρ₁ vs) E₂ S₂ U₂ cv₂ lv₂ (Δ₂ ++ Γ₂)
        (pushAll ρ₂ vs) k1 Θ₁ Θ₂
  | [], [], _, _ => trivial
  | A₁ :: Θ₁, A₂ :: Θ₂, h, hlen => by
    have hlen' : Θ₁.length = Θ₂.length := by simpa using hlen
    refine ⟨TeleCorr.inner hvs hΔ h.1 hlen', fun ws hws ↦ ?_, ?_⟩
    · have := h.2.1 (ws ++ vs) (by simp [hws, hvs])
      simpa [pushAll_append, List.append_assoc] using this
    · simpa [List.append_assoc] using h.2.2
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen

theorem TeleSame.teleCorr {lv : Nat → Nat} {Γ : Ctx} {ρ : Nat → M.Val} : ∀ {Θ : List Term},
    TeleSame M E₁ S₁ U₁ cv₁ E₂ S₂ U₂ cv₂ k1 lv Γ Θ →
      TeleCorr M E₁ S₁ U₁ cv₁ lv Γ ρ E₂ S₂ U₂ cv₂ lv Γ ρ k1 Θ Θ
  | [], _ => trivial
  | _ :: _, h => ⟨TeleSame.teleCorr h.1, fun _ _ ↦ h.2.1 _, h.2.2⟩

end Same

variable (hE : E.ClosedTypes) (hK : E.KTyped S k1) (hS : S.Stable) (hL : S.LevelCompat)
include hE hK hS hL

omit hE hK hS hL in
/-- The head of a typed application spine is typed. -/
theorem _root_.Eigenius.Inf.mkApp_head {Γ : Ctx} : ∀ {f : Term} {args : List Term} {T : Term},
    Inf E S U k1 Γ (mkApp f args) T → ∃ T', Inf E S U k1 Γ f T'
  | _, [], _, h => ⟨_, h⟩
  | f, a :: as, T, h => by
    obtain ⟨T', h'⟩ := Inf.mkApp_head (f := Term.app f a) (args := as) h
    obtain ⟨C, -, -, -, hf, -⟩ := Inf.app_inv h'
    exact ⟨C, hf⟩

/-- Every partial application of a typed spine is a proof exactly when its head is. -/
theorem _root_.Eigenius.KIsProof.mkApp_iff (hJ : SortJoin E S U k1) {Γ : Ctx}
    (hΓ : KWfCtx E S U k1 Γ) : ∀ {f : Term} {args : List Term} {T : Term},
      Inf E S U k1 Γ (mkApp f args) T →
      (KIsProof E S U k1 lv Γ (mkApp f args) ↔ KIsProof E S U k1 lv Γ f)
  | _, [], _, _ => Iff.rfl
  | f, a :: as, T, h => by
    rw [mkApp, KIsProof.mkApp_iff hJ hΓ (f := Term.app f a) (args := as) h]
    obtain ⟨T', h'⟩ := Inf.mkApp_head (f := Term.app f a) (args := as) h
    obtain ⟨C, A, B, ℓ, hf, hC, hpi, ha, -⟩ := Inf.app_inv h'
    exact KIsProof.app_iff hE hK hS hL hJ hΓ hf hC hpi ha

/-- No partial application of a typed spine whose head is not a proof is a proof. -/
theorem _root_.Eigenius.KIsProof.not_mkApp_take (hJ : SortJoin E S U k1) {Γ : Ctx}
    (hΓ : KWfCtx E S U k1 Γ) {f : Term} {args : List Term} {T : Term}
    (h : Inf E S U k1 Γ (mkApp f args) T) (hf : ¬ KIsProof E S U k1 lv Γ f) (i : Nat) :
    ¬ KIsProof E S U k1 lv Γ (mkApp f (args.take i)) := by
  have h' : Inf E S U k1 Γ (mkApp (mkApp f (args.take i)) (args.drop i)) T := by
    rw [← mkApp_append, List.take_append_drop]
    exact h
  obtain ⟨T', hT'⟩ := Inf.mkApp_head h'
  rw [KIsProof.mkApp_iff hE hK hS hL hJ hΓ hT']
  exact hf

/-- A `Π`-type over a telescope is a proposition exactly when its codomain is. -/
theorem _root_.Eigenius.KIsProp.pis_iff {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) :
    ∀ {Θ : List Term} {T : Term}, KType E S U k1 Γ (pis Θ T) →
      (KIsProp E S U k1 lv Γ (pis Θ T) ↔ KIsProp E S U k1 lv (Θ ++ Γ) T)
  | [], _, _ => Iff.rfl
  | A :: Θ, T, hT => by
    rw [pis_cons] at hT ⊢
    obtain ⟨hΘΓ, hpi⟩ := KType.pis_inv hΓ hT
    obtain ⟨D₀, ℓ₀, hpiD, -, -⟩ := hpi
    rw [KIsProp.pis_iff hΓ hT, KIsProp.pi_iff hE hK hS hL hΘΓ hpiD]
    rfl

/-- A `Π`-type over a telescope into a universe is not a proposition. -/
theorem _root_.Eigenius.KIsProp.not_pis_sort {Γ : Ctx} (hΓ : KWfCtx E S U k1 Γ) {Θ : List Term}
    {ℓ : Level} (h : KType E S U k1 Γ (pis Θ (sort ℓ))) :
    ¬ KIsProp E S U k1 lv Γ (pis Θ (sort ℓ)) := by
  rw [KIsProp.pis_iff hE hK hS hL hΓ h]
  obtain ⟨hΘΓ, D, m, hD, -, -⟩ := KType.pis_inv hΓ h
  exact KIsProp.not_sort hE hK hS hL hΘΓ (Inf.sort_inv hD).1

omit hE hK hS hL in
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

/-- Weakening of the interpretation by a telescope `Δ` inserted below `Θ`: the lifted term reads
the environment without the values of `Δ`. -/
theorem interp_weakenMid (hJ : SortJoin E S U k1) {Θ Γ : Ctx} {t T : Term}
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
    have ih := interp_weakenMid hJ ht hΘΓ Δ hΔ' ρ us vs (by simpa using hus) hvs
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

/-- Whether a type is a proposition does not change under weakening by a telescope inserted
below `Θ`. -/
theorem KIsProp.weakenMid' {Θ Γ : Ctx} {X D : Term} {m : Level} (Δ : Ctx)
    (hΘΓ : KWfCtx E S U k1 (Θ ++ Γ)) (hΔΓ : KWfCtx E S U k1 (Δ ++ Γ))
    (h : Inf E S U k1 (Θ ++ Γ) X D) (hD : S.DefEq D (sort m)) :
    KIsProp E S U k1 lv (Θ ++ Γ) X ↔
      KIsProp E S U k1 lv (liftTele Δ.length 0 Θ ++ Δ ++ Γ) (X.liftN Δ.length Θ.length) := by
  have h' := Inf.weakenMid hE h Δ
  rw [KIsProp.iff_inf hE hK hS hL hΘΓ h hD,
    KIsProp.iff_inf hE hK hS hL (KWfCtx.weakenMid hE hΔΓ hΘΓ) h'
      (by simpa [liftN] using RuleSet.DefEq.liftN hD Δ.length Θ.length)]

/-- A telescope over `Γ` corresponds to its lift over a telescope `Δ` inserted below it, at the
environment extended by values of `Δ`. -/
theorem teleCorr_weakenMid (hJ : SortJoin E S U k1) {Γ Δ : Ctx} (hΔ : KWfCtx E S U k1 (Δ ++ Γ))
    {ρ : Nat → M.Val} {us : List M.Val} (hus : us.length = Δ.length) :
    ∀ {Θ : List Term}, KWfCtx E S U k1 (Θ ++ Γ) →
      TeleCorr M E S U cv lv (Δ ++ Γ) (pushAll ρ us) E S U cv lv Γ ρ k1 (liftTele Δ.length 0 Θ) Θ
  | [], _ => trivial
  | A :: Θ, h => by
    cases h with
    | cons hΘ hA =>
      obtain ⟨D, m, hAD, hDm, -⟩ := hA
      refine ⟨teleCorr_weakenMid hJ hΔ hus hΘ, fun vs hvs ↦ ?_, ?_⟩
      · rw [liftTele_length] at hvs
        have := interp_weakenMid hE hK hS hL (cv := cv) (lv := lv) hJ
          (Inf.chk_self hAD (Inf.valid hE hK hS hL hΘ hAD)) hΘ Δ hΔ ρ us vs hus hvs
        simpa [List.append_assoc] using this
      · have := KIsProp.weakenMid' hE hK hS hL (lv := lv) Δ hΘ hΔ hAD hDm
        simpa [List.append_assoc] using this.symm

/-- A telescope typed with `n` level parameters corresponds to its level instance, read with `U`
level parameters, at the valuation of the instance's levels. -/
theorem teleCorr_instL {U n : Nat} (hJU : SortJoin E S U k1) (hJn : SortJoin E S n k1)
    {ls : List Level} (hls : ∀ l ∈ ls, l.WF U) (lv : Nat → Nat) {Γ : Ctx} {ρ : Nat → M.Val} :
    ∀ {Θ : List Term}, KWfCtx E S n k1 (Θ ++ Γ) →
      TeleCorr M E S U cv lv (Γ.instL ls) ρ E S n cv (ModelStructure.levelsVal lv ls) Γ ρ k1
        (Θ.map (Term.instL ls)) Θ
  | [], _ => trivial
  | A :: Θ, h => by
    cases h with
    | cons hΘ hA =>
      obtain ⟨D, m, hAD, hDm, -⟩ := hA
      refine ⟨teleCorr_instL hJU hJn hls lv hΘ, fun vs _ ↦ ?_, ?_⟩
      · have := Bidir.sInstL (M := M) (cv := cv) hE hK hS hL hJU hJn hls lv hAD hΘ (pushAll ρ vs)
        simpa [Ctx.instL] using this
      · have := KIsProp.instL hE hK hS hL (lv := lv) hls hΘ hAD hDm
        simpa [Ctx.instL] using this

/-- Where the codomain is not a proposition, the curried code of a function into the codomain
lies in the interpretation of the `Π`-type over the telescope. -/
theorem pis_mem_lamTele {Γ : Ctx} {ρ : Nat → M.Val} (hΓ : KWfCtx E S U k1 Γ) :
    ∀ {Δ : List Term} {T : Term} (F : List M.Val → M.Val),
      KType E S U k1 Γ (pis Δ T) → ¬ KIsProp E S U k1 lv (Δ ++ Γ) T →
      TeleDefined M E S U k1 cv lv Γ ρ Δ →
      (∀ vs, TeleVals M E S U k1 cv lv Γ ρ Δ vs →
        ∃ W, M.interp E S U k1 cv lv (Δ ++ Γ) T (pushAll ρ vs) = some W ∧ F vs ∈ M.El W) →
      ∃ W, M.interp E S U k1 cv lv Γ (pis Δ T) ρ = some W ∧
        lamTele M E S U k1 cv lv Γ ρ Δ F ∈ M.El W
  | [], T, F, _, _, _, hF => by
    obtain ⟨W, hW, hmem⟩ := hF [] trivial
    exact ⟨W, hW, hmem⟩
  | A :: Δ, T, F, hT, hnp, hD, hF => by
    rw [pis_cons] at hT
    obtain ⟨hΔΓ, hpi⟩ := KType.pis_inv hΓ hT
    obtain ⟨D₀, ℓ₀, hpiD, -, -⟩ := hpi
    have hnp' : ¬ KIsProp E S U k1 lv (Δ ++ Γ) (pi A T) := by
      rw [KIsProp.pi_iff hE hK hS hL hΔΓ hpiD]
      exact hnp
    refine pis_mem_lamTele hΓ (Δ := Δ) (T := pi A T) _ hT hnp' hD.1 fun vs hvs ↦ ?_
    obtain ⟨a, ha, hpa⟩ := hD.2 vs hvs
    have hcod : ∀ v ∈ M.El a, ∃ b, M.interp E S U k1 cv lv (A :: (Δ ++ Γ)) T
        (SemEnv.push (pushAll ρ vs) v) = some b ∧ F (v :: vs) ∈ M.El b := by
      intro v hv
      exact hF (v :: vs) ⟨hvs, a, ha, hv, hpa⟩
    obtain ⟨G, hG, hGmem⟩ := fam_of hcod
    refine ⟨M.piV (KIsProp E S U k1 lv (Δ ++ Γ) (pi A T)) a G, ?_, ?_⟩
    · show (M.interp E S U k1 cv lv (Δ ++ Γ) A (pushAll ρ vs)).bind _ = _
      rw [ha, Option.bind_some, hG]
      rfl
    · simp only [ha, Option.getD_some]
      unfold piV
      rw [ite_eq_right hnp', M.El_piD]
      exact ⟨fun v ↦ F (v :: vs), rfl, fun v hv ↦ (hGmem v hv).2⟩

/-- Where the codomain is a proposition with `∅` as an element at every value list, `∅` lies in
the interpretation of the `Π`-type over the telescope. -/
theorem pis_mem_empty {Γ : Ctx} {ρ : Nat → M.Val} (hΓ : KWfCtx E S U k1 Γ) :
    ∀ {Δ : List Term} {T : Term},
      KType E S U k1 Γ (pis Δ T) → KIsProp E S U k1 lv (Δ ++ Γ) T →
      TeleDefined M E S U k1 cv lv Γ ρ Δ →
      (∀ vs, TeleVals M E S U k1 cv lv Γ ρ Δ vs →
        ∃ W, M.interp E S U k1 cv lv (Δ ++ Γ) T (pushAll ρ vs) = some W ∧ M.empty ∈ M.El W) →
      ∃ W, M.interp E S U k1 cv lv Γ (pis Δ T) ρ = some W ∧ M.empty ∈ M.El W
  | [], T, _, _, _, hF => by
    obtain ⟨W, hW, hmem⟩ := hF [] trivial
    exact ⟨W, hW, hmem⟩
  | A :: Δ, T, hT, hp, hD, hF => by
    rw [pis_cons] at hT
    obtain ⟨hΔΓ, hpi⟩ := KType.pis_inv hΓ hT
    obtain ⟨D₀, ℓ₀, hpiD, -, -⟩ := hpi
    have hp' : KIsProp E S U k1 lv (Δ ++ Γ) (pi A T) := by
      rw [KIsProp.pi_iff hE hK hS hL hΔΓ hpiD]
      exact hp
    refine pis_mem_empty hΓ (Δ := Δ) (T := pi A T) hT hp' hD.1 fun vs hvs ↦ ?_
    obtain ⟨a, ha, hpa⟩ := hD.2 vs hvs
    have hcod : ∀ v ∈ M.El a, ∃ b, M.interp E S U k1 cv lv (A :: (Δ ++ Γ)) T
        (SemEnv.push (pushAll ρ vs) v) = some b ∧ M.empty ∈ M.El b := by
      intro v hv
      exact hF (v :: vs) ⟨hvs, a, ha, hv, hpa⟩
    obtain ⟨G, hG, hGmem⟩ := fam_of hcod
    refine ⟨M.piV (KIsProp E S U k1 lv (Δ ++ Γ) (pi A T)) a G, ?_, ?_⟩
    · show (M.interp E S U k1 cv lv (Δ ++ Γ) A (pushAll ρ vs)).bind _ = _
      rw [ha, Option.bind_some, hG]
      rfl
    · unfold piV
      rw [ite_eq_left hp', M.El_piP]
      exact ⟨rfl, fun v hv ↦ (hGmem v hv).2⟩

open Classical in
/-- Where the codomain is not a proposition, every element of the interpretation of a `Π`-type
over a telescope is the curried code of a function into the codomain. -/
theorem mem_pis_lamTele {Γ : Ctx} {ρ : Nat → M.Val} (hΓ : KWfCtx E S U k1 Γ) :
    ∀ {Δ : List Term} {T : Term} {W : M.Val} {v : M.Val},
      KType E S U k1 Γ (pis Δ T) → ¬ KIsProp E S U k1 lv (Δ ++ Γ) T →
      TeleDefined M E S U k1 cv lv Γ ρ Δ →
      M.interp E S U k1 cv lv Γ (pis Δ T) ρ = some W → v ∈ M.El W →
      ∃ g : List M.Val → M.Val, v = lamTele M E S U k1 cv lv Γ ρ Δ g ∧
        ∀ vs, TeleVals M E S U k1 cv lv Γ ρ Δ vs →
          ∃ W', M.interp E S U k1 cv lv (Δ ++ Γ) T (pushAll ρ vs) = some W' ∧ g vs ∈ M.El W'
  | [], T, W, v, _, _, _, hW, hv => ⟨fun _ ↦ v, rfl, fun vs hvs ↦ by
      cases vs with
      | nil => exact ⟨W, hW, hv⟩
      | cons _ _ => exact hvs.elim⟩
  | A :: Δ, T, W, v, hT, hnp, hDΔ, hW, hv => by
    rw [pis_cons] at hT hW
    have hD := hDΔ.1
    obtain ⟨hΔΓ, hpi⟩ := KType.pis_inv hΓ hT
    obtain ⟨D₀, ℓ₀, hpiD, -, -⟩ := hpi
    have hnp' : ¬ KIsProp E S U k1 lv (Δ ++ Γ) (pi A T) := by
      rw [KIsProp.pi_iff hE hK hS hL hΔΓ hpiD]
      exact hnp
    obtain ⟨g', rfl, hg'⟩ := mem_pis_lamTele hΓ hT hnp' hD hW hv
    -- each value of `g'` is a code on the domain `A`
    have hstep : ∀ vs, TeleVals M E S U k1 cv lv Γ ρ Δ vs → ∃ a h,
        M.interp E S U k1 cv lv (Δ ++ Γ) A (pushAll ρ vs) = some a ∧ g' vs = M.lam a h ∧
        ∀ x ∈ M.El a, ∃ W', M.interp E S U k1 cv lv (A :: (Δ ++ Γ)) T
          (SemEnv.push (pushAll ρ vs) x) = some W' ∧ h x ∈ M.El W' := by
      intro vs hvs
      obtain ⟨W₁, hW₁, hg'W₁⟩ := hg' vs hvs
      simp only [interp, Option.bind_eq_some_iff] at hW₁
      obtain ⟨a, ha, hfam⟩ := hW₁
      obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.1 hfam
      unfold piV at hg'W₁
      rw [ite_eq_right hnp', M.El_piD] at hg'W₁
      obtain ⟨h, hh, hhG⟩ := hg'W₁
      refine ⟨a, h, ha, hh, fun x hx ↦ ⟨G x, (fam_some hG x hx), hhG x hx⟩⟩
    refine ⟨fun ws ↦ match ws with
      | [] => M.empty
      | x :: vs => if h : TeleVals M E S U k1 cv lv Γ ρ Δ vs then
          (hstep vs h).choose_spec.choose x else M.empty, ?_, ?_⟩
    · show lamTele M E S U k1 cv lv Γ ρ Δ g' = lamTele M E S U k1 cv lv Γ ρ Δ _
      refine lamTele_congr hD fun vs h ↦ ?_
      obtain ⟨ha₀, hh₀, -⟩ := (hstep vs h).choose_spec.choose_spec
      have hget : (M.interp E S U k1 cv lv (Δ ++ Γ) A (pushAll ρ vs)).getD M.empty =
          (hstep vs h).choose :=
        (congrArg (fun o ↦ Option.getD o M.empty) ha₀).trans Option.getD_some
      rw [hh₀, hget]
      congr 1
      funext x
      simp only [dite_eq_left h]
    · rintro (_ | ⟨x, vs⟩) hvs
      · exact hvs.elim
      · obtain ⟨hvs', W', hW', hx, -⟩ := hvs
        obtain ⟨ha, -, hh⟩ := (hstep vs hvs').choose_spec.choose_spec
        rw [ha] at hW'
        cases hW'
        obtain ⟨W'', hW'', hmem⟩ := hh x hx
        exact ⟨W'', hW'', by simp only [dite_eq_left hvs']; exact hmem⟩

/-- Where the codomain is a proposition, an element of the interpretation of a `Π`-type over a
nonempty telescope is `∅`, and every instance of the codomain has `∅`. -/
theorem mem_pis_empty {Γ : Ctx} {ρ : Nat → M.Val} (hΓ : KWfCtx E S U k1 Γ) :
    ∀ {Δ : List Term} {A T : Term} {W : M.Val} {v : M.Val},
      KType E S U k1 Γ (pis (A :: Δ) T) → KIsProp E S U k1 lv ((A :: Δ) ++ Γ) T →
      M.interp E S U k1 cv lv Γ (pis (A :: Δ) T) ρ = some W → v ∈ M.El W →
      v = M.empty ∧ ∀ vs, TeleVals M E S U k1 cv lv Γ ρ (A :: Δ) vs →
        ∃ W', M.interp E S U k1 cv lv ((A :: Δ) ++ Γ) T (pushAll ρ vs) = some W' ∧
          M.empty ∈ M.El W'
  | [], A, T, W, v, hT, hp, hW, hv => by
    simp only [pis_cons, pis_nil] at hT hW
    obtain ⟨D₀, ℓ₀, hpiD, -, -⟩ := hT
    have hp' : KIsProp E S U k1 lv Γ (pi A T) := by
      rw [KIsProp.pi_iff hE hK hS hL hΓ hpiD]
      exact hp
    simp only [interp, Option.bind_eq_some_iff] at hW
    obtain ⟨a, ha, hfam⟩ := hW
    obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.1 hfam
    unfold piV at hv
    rw [ite_eq_left hp', M.El_piP] at hv
    refine ⟨hv.1, fun vs hvs ↦ ?_⟩
    cases vs with
    | nil => exact hvs.elim
    | cons x vs =>
      cases vs with
      | cons _ _ => exact hvs.1.elim
      | nil =>
        obtain ⟨-, a', ha', hx, -⟩ := hvs
        rw [pushAll_nil, List.nil_append, ha] at ha'
        cases ha'
        exact ⟨G x, fam_some hG x hx, hv.2 x hx⟩
  | B :: Δ, A, T, W, v, hT, hp, hW, hv => by
    rw [pis_cons] at hT hW
    have hp' : KIsProp E S U k1 lv ((B :: Δ) ++ Γ) (pi A T) := by
      obtain ⟨hΔΓ, hpi⟩ := KType.pis_inv hΓ hT
      obtain ⟨D₀, ℓ₀, hpiD, -, -⟩ := hpi
      rw [KIsProp.pi_iff hE hK hS hL hΔΓ hpiD]
      exact hp
    obtain ⟨hve, hrest⟩ := mem_pis_empty hΓ hT hp' hW hv
    refine ⟨hve, fun vs hvs ↦ ?_⟩
    cases vs with
    | nil => exact hvs.elim
    | cons x vs =>
      obtain ⟨hvs', a, ha, hx, -⟩ := hvs
      obtain ⟨W', hW', hW'e⟩ := hrest vs hvs'
      simp only [interp, ha, Option.bind_some] at hW'
      obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.1 hW'
      have hpA : KIsProp E S U k1 lv ((B :: Δ) ++ Γ) (pi A T) := hp'
      unfold piV at hW'e
      rw [ite_eq_left hpA, M.El_piP] at hW'e
      exact ⟨G x, fam_some hG x hx, hW'e.2 x hx⟩

/-- Where the codomain is not a proposition, an element of the interpretation of a `Π`-type over
a telescope applied to a value list of the telescope is defined, with its value in the codomain
there. -/
theorem appVals_mem_pis {Γ : Ctx} {ρ : Nat → M.Val} (hΓ : KWfCtx E S U k1 Γ) :
    ∀ {Δ : List Term} {T : Term} {W m : M.Val} {ws : List M.Val},
      KType E S U k1 Γ (pis Δ T) → ¬ KIsProp E S U k1 lv (Δ ++ Γ) T →
      M.interp E S U k1 cv lv Γ (pis Δ T) ρ = some W → m ∈ M.El W →
      TeleVals M E S U k1 cv lv Γ ρ Δ ws →
      ∃ y W', appVals M m ws = some y ∧
        M.interp E S U k1 cv lv (Δ ++ Γ) T (pushAll ρ ws) = some W' ∧ y ∈ M.El W'
  | [], T, W, m, [], _, _, hW, hm, _ => ⟨m, W, rfl, hW, hm⟩
  | A :: Δ, T, W, m, w :: ws, hT, hnp, hW, hm, ⟨hws, a, ha, hw, _⟩ => by
    rw [pis_cons] at hT hW
    obtain ⟨hΔΓ, hpi⟩ := KType.pis_inv hΓ hT
    obtain ⟨D₀, ℓ₀, hpiD, -, -⟩ := hpi
    have hnp' : ¬ KIsProp E S U k1 lv (Δ ++ Γ) (pi A T) := by
      rw [KIsProp.pi_iff hE hK hS hL hΔΓ hpiD]
      exact hnp
    obtain ⟨y', W₁, hy', hW₁, hy'W₁⟩ := appVals_mem_pis hΓ hT hnp' hW hm hws
    simp only [interp, ha, Option.bind_some] at hW₁
    obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.1 hW₁
    unfold piV at hy'W₁
    rw [ite_eq_right hnp', M.El_piD] at hy'W₁
    obtain ⟨g, rfl, hg⟩ := hy'W₁
    refine ⟨g w, G w, ?_, fam_some hG w hw, hg w hw⟩
    simp only [appVals, hy', Option.bind_some]
    exact M.app_lam a g w hw
  | [], _, _, _, _ :: _, _, _, _, _, hws => hws.elim
  | _ :: _, _, _, _, [], _, _, _, _, hws => hws.elim

/-- Where the codomain is not a proposition, an element of the interpretation of a `Π`-type over
a telescope applied to a value list of the telescope's length has, where it is defined, its value
in the codomain at the value list: application is defined only on the domains. -/
theorem appVals_mem_pis_inv {Γ : Ctx} {ρ : Nat → M.Val} (hΓ : KWfCtx E S U k1 Γ) :
    ∀ {Δ : List Term} {T : Term} {W m y : M.Val} {ws : List M.Val},
      KType E S U k1 Γ (pis Δ T) → ¬ KIsProp E S U k1 lv (Δ ++ Γ) T →
      M.interp E S U k1 cv lv Γ (pis Δ T) ρ = some W → m ∈ M.El W →
      ws.length = Δ.length → appVals M m ws = some y →
      ∃ W', M.interp E S U k1 cv lv (Δ ++ Γ) T (pushAll ρ ws) = some W' ∧ y ∈ M.El W'
  | [], T, W, m, y, [], _, _, hW, hm, _, hy => by
    cases hy
    exact ⟨W, hW, hm⟩
  | A :: Δ, T, W, m, y, w :: ws, hT, hnp, hW, hm, hlen, hy => by
    rw [pis_cons] at hT hW
    obtain ⟨hΔΓ, hpi⟩ := KType.pis_inv hΓ hT
    obtain ⟨D₀, ℓ₀, hpiD, -, -⟩ := hpi
    have hnp' : ¬ KIsProp E S U k1 lv (Δ ++ Γ) (pi A T) := by
      rw [KIsProp.pi_iff hE hK hS hL hΔΓ hpiD]
      exact hnp
    simp only [appVals, Option.bind_eq_some_iff] at hy
    obtain ⟨g', hg', hy⟩ := hy
    obtain ⟨W₁, hW₁, hg'W₁⟩ :=
      appVals_mem_pis_inv hΓ hT hnp' hW hm (by simpa using hlen) hg'
    simp only [interp, Option.bind_eq_some_iff] at hW₁
    obtain ⟨a, ha, hfam⟩ := hW₁
    obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.1 hfam
    unfold piV at hg'W₁
    rw [ite_eq_right hnp', M.El_piD] at hg'W₁
    obtain ⟨g, rfl, hg⟩ := hg'W₁
    have hw := M.app_lam_dom a g w y hy
    rw [M.app_lam a g w hw] at hy
    cases hy
    exact ⟨G w, fam_some hG w hw, hg w hw⟩
  | [], _, _, _, _, _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, _, _, _, _, [], _, _, _, _, hlen, _ => by simp at hlen

/-- Where the codomain is a proposition, an element of the interpretation of a `Π`-type over a
telescope, a proposition where the `Π`-type is one, is `∅`, and every instance of the codomain has
`∅`. -/
theorem mem_pis_prop {Γ : Ctx} {ρ : Nat → M.Val} (hΓ : KWfCtx E S U k1 Γ) {Δ : List Term}
    {T : Term} {W v : M.Val} (hT : KType E S U k1 Γ (pis Δ T))
    (hp : KIsProp E S U k1 lv (Δ ++ Γ) T)
    (hW : M.interp E S U k1 cv lv Γ (pis Δ T) ρ = some W) (hv : v ∈ M.El W)
    (hpW : KIsProp E S U k1 lv Γ (pis Δ T) → M.IsProp W) :
    v = M.empty ∧ ∀ vs, TeleVals M E S U k1 cv lv Γ ρ Δ vs →
      ∃ W', M.interp E S U k1 cv lv (Δ ++ Γ) T (pushAll ρ vs) = some W' ∧ M.empty ∈ M.El W' := by
  cases Δ with
  | nil =>
    have hv0 : v = M.empty := M.eq_empty_of_isProp W (hpW hp) v hv
    refine ⟨hv0, fun vs hvs ↦ ?_⟩
    cases vs with
    | nil => exact ⟨W, hW, hv0 ▸ hv⟩
    | cons _ _ => exact hvs.elim
  | cons A Δ => exact mem_pis_empty hE hK hS hL hΓ hT hp hW hv

end SModel

namespace SModel

variable {M : SModel.{u}} {E E' : Env} {U : Nat} {k1 : Bool}

/-- A telescope well formed in `E` reads alike in `E` and in an extension of it, under
valuations that agree on the constants of `E`. -/
theorem teleSame_envWeak (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1) (hS : E.rules.Stable)
    (hL : E.rules.LevelCompat) (hT : ∀ c x, E.type? c = some x → E'.type? c = some x)
    (hR : ∀ {t u}, E.rules.R t u → E'.rules.R t u) (hG : E.KGLe E' E'.rules)
    (hE' : E'.ClosedTypes) (hK' : E'.KTyped E'.rules k1) (hS' : E'.rules.Stable)
    (hL' : E'.rules.LevelCompat) (hJ' : SortJoin E' E'.rules U k1)
    {cv cv' : Name → (Nat → Nat) → M.Val}
    (hcv : ∀ c x, E.type? c = some x → cv c = cv' c) (lv : Nat → Nat) {Γ : Ctx} :
    ∀ {Θ : List Term}, KWfCtx E E.rules U k1 (Θ ++ Γ) →
      TeleSame M E E.rules U cv E' E'.rules U cv' k1 lv Γ Θ
  | [], _ => trivial
  | A :: Θ, h => by
    cases h with
    | cons hΘ hA =>
      obtain ⟨D, m, hAD, hDm, -⟩ := hA
      exact ⟨teleSame_envWeak hE hK hS hL hT hR hG hE' hK' hS' hL' hJ' hcv lv hΘ,
        fun ρ ↦ Bidir.sEnvWeak hE hK hS hL hT hR hG hE' hK' hS' hL' hJ' hcv lv hAD hΘ ρ,
        KIsProp.env_iff hT hR hG hE' hK' hS' hL' hΘ hAD hDm⟩


variable (M) in
/-- An environment of a context, under a valuation of the constants: each variable denotes an
element of the interpretation of its type, a proposition where the type is one
(`SEnvModel.EnvOf` at the valuation of a model). -/
def EnvOfC (E : Env) (U : Nat) (k1 : Bool) (cv : Name → (Nat → Nat) → M.Val) (lv : Nat → Nat)
    (Γ : Ctx) (ρ : Nat → M.Val) : Prop :=
  ∀ i A, Γ.Lookup i A → ∃ w, M.interp E E.rules U k1 cv lv Γ A ρ = some w ∧ ρ i ∈ M.El w ∧
    (KIsProp E E.rules U k1 lv Γ A → M.IsProp w)

theorem envOfC_nil (cv : Name → (Nat → Nat) → M.Val) (lv : Nat → Nat) (ρ : Nat → M.Val) :
    EnvOfC M E U k1 cv lv [] ρ :=
  fun _ _ h ↦ by cases h

section EnvOfC

variable (hE : E.ClosedTypes) (hK : E.KTyped E.rules k1) (hJ : SortJoin E E.rules U k1)
  {cv : Name → (Nat → Nat) → M.Val} (lv : Nat → Nat)
include hE hK hJ

/-- Extending an environment at a variable of a type. -/
theorem envOfC_push {Γ : Ctx} {ρ : Nat → M.Val}
    (hΓ : KWfCtx E E.rules U k1 Γ) (hρ : EnvOfC M E U k1 cv lv Γ ρ) {A D : Term} {ℓ : Level}
    (hA : Inf E E.rules U k1 Γ A D) (hD : E.rules.DefEq D (sort ℓ)) (hℓ : ℓ.WF U)
    {a v : M.Val} (ha : M.interp E E.rules U k1 cv lv Γ A ρ = some a) (hv : v ∈ M.El a)
    (hpa : KIsProp E E.rules U k1 lv Γ A → M.IsProp a) :
    EnvOfC M E U k1 cv lv (A :: Γ) (SemEnv.push ρ v) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hΓA : KWfCtx E E.rules U k1 (A :: Γ) := .cons hΓ ⟨_, _, hA, hD, hℓ⟩
  have hW : Ctx.InsertAt A Γ 0 Γ (A :: Γ) := .zero
  intro i B hB
  cases hB with
  | zero =>
    have hw := Bidir.sWeak (M := M) (cv := cv) (lv := lv) hE hK hS hL hJ hA hΓ hW hΓA
      (SemEnv.push ρ v)
    rw [SemEnv.liftEnv_one_zero_push] at hw
    refine ⟨a, by rw [lift, hw, ha], hv, fun hp ↦ hpa ?_⟩
    exact (KIsProp.weaken hE hK hS hL hW hΓ hΓA hA hD).mpr hp
  | @succ _ j B' _ hB' =>
    obtain ⟨w, hw, hjw, hpw⟩ := hρ j B' hB'
    obtain ⟨D', ℓ', hB'D, hD', -⟩ := KWfCtx.lookup hE hΓ hB'
    have hw' := Bidir.sWeak (M := M) (cv := cv) (lv := lv) hE hK hS hL hJ hB'D hΓ hW hΓA
      (SemEnv.push ρ v)
    rw [SemEnv.liftEnv_one_zero_push] at hw'
    refine ⟨w, by rw [lift, hw', hw], hjw, fun hp ↦ hpw ?_⟩
    exact (KIsProp.weaken hE hK hS hL hW hΓ hΓA hB'D hD').mpr hp

/-- Extending an environment of `Γ` by value lists of a telescope over `Γ`. -/
theorem envOfC_pushAll {Γ : Ctx} {ρ : Nat → M.Val} (hρ : EnvOfC M E U k1 cv lv Γ ρ) :
    ∀ {Δ : List Term} {vs : List M.Val}, KWfCtx E E.rules U k1 (Δ ++ Γ) →
      TeleVals M E E.rules U k1 cv lv Γ ρ Δ vs → EnvOfC M E U k1 cv lv (Δ ++ Γ) (pushAll ρ vs)
  | [], [], _, _ => hρ
  | A :: Δ, v :: vs, hΔ, ⟨hvs, W, hW, hv, hpW⟩ => by
    cases hΔ with
    | cons hΔ' hA =>
      obtain ⟨D, ℓ, hAD, hDℓ, hℓ⟩ := hA
      exact envOfC_push hE hK hJ lv hΔ' (envOfC_pushAll hρ hΔ' hvs) hAD hDℓ hℓ hW hv hpW

/-- A variable of a context denotes its entry in an environment of the context. -/
theorem interp_bvar_of_envOfC {Γ : Ctx} {ρ : Nat → M.Val} (hΓ : KWfCtx E E.rules U k1 Γ)
    (hρ : EnvOfC M E U k1 cv lv Γ ρ) {i : Nat} (hi : i < Γ.length) :
    M.interp E E.rules U k1 cv lv Γ (bvar i) ρ = some (ρ i) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hl := Ctx.Lookup.of_getElem Γ i hi
  obtain ⟨w, -, hiw, hpw⟩ := hρ i _ hl
  have hv : Inf E E.rules U k1 Γ (bvar i) (Γ[i].liftN (i + 1)) := .var hl
  have hP := KIsProof.iff_isProp hE hK hS hL hJ (lv := lv) hΓ
    (Inf.chk_self hv (Inf.valid hE hK hS hL hΓ hv))
  by_cases hp : KIsProof E E.rules U k1 lv Γ (bvar i)
  · rw [M.eq_empty_of_isProp w (hpw (hP.mp hp)) (ρ i) hiw]
    simp only [SModel.interp, SModel.ifProof, ite_eq_left hp]
  · simp only [SModel.interp, SModel.ifProof_neg hp]

/-- Variables of a context denote their entries in an environment of the context. -/
theorem interpList_map_bvar_of_envOfC {Γ : Ctx} {ρ : Nat → M.Val}
    (hΓ : KWfCtx E E.rules U k1 Γ) (hρ : EnvOfC M E U k1 cv lv Γ ρ) :
    ∀ (is : List Nat), (∀ i ∈ is, i < Γ.length) →
      interpList M E E.rules U k1 cv lv Γ ρ (is.map bvar) = some (is.map ρ)
  | [], _ => rfl
  | i :: is, h => by
    simp only [List.map_cons, SModel.interpList,
      interp_bvar_of_envOfC hE hK hJ lv hΓ hρ (h i List.mem_cons_self), Option.bind_some,
      interpList_map_bvar_of_envOfC hΓ hρ is fun j hj ↦ h j (List.mem_cons_of_mem _ hj),
      Option.map_some]

/-- The variables `varsFrom k n` denote the entries `k + n - 1, …, k` of an environment of the
context. -/
theorem interpList_varsFrom_of_envOfC {Γ : Ctx} {ρ : Nat → M.Val}
    (hΓ : KWfCtx E E.rules U k1 Γ) (hρ : EnvOfC M E U k1 cv lv Γ ρ) {k n : Nat}
    (h : k + n ≤ Γ.length) :
    interpList M E E.rules U k1 cv lv Γ ρ (varsFrom k n) =
      some ((List.range n).reverse.map fun i ↦ ρ (i + k)) := by
  have hv : varsFrom k n = ((List.range n).reverse.map fun i ↦ i + k).map bvar := by
    simp only [varsFrom, List.map_map]
    rfl
  rw [hv, interpList_map_bvar_of_envOfC hE hK hJ lv hΓ hρ _ (fun i hi ↦ by
    simp only [List.mem_map, List.mem_reverse, List.mem_range] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    omega), List.map_map]
  rfl

/-- An application spine headed by a variable that is not a proof denotes, in an environment of
its context, the variable's entry applied to the values of the arguments. -/
theorem interp_bvarApp {Γ : Ctx} {ρ : Nat → M.Val} (hΓ : KWfCtx E E.rules U k1 Γ)
    (hρ : EnvOfC M E U k1 cv lv Γ ρ) {j : Nat} (hj : j < Γ.length) {args : List Term}
    {T : Term} (hinf : Inf E E.rules U k1 Γ (mkApp (bvar j) args) T)
    (hnp : ¬ KIsProof E E.rules U k1 lv Γ (mkApp (bvar j) args)) {vals : List M.Val}
    (hvals : interpList M E E.rules U k1 cv lv Γ ρ args = some vals) :
    M.interp E E.rules U k1 cv lv Γ (mkApp (bvar j) args) ρ = appList M (ρ j) vals := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hhead : ¬ KIsProof E E.rules U k1 lv Γ (bvar j) := fun h ↦
    hnp ((KIsProof.mkApp_iff hE hK hS hL hJ hΓ hinf).mpr h)
  have hspine : ∀ i, 1 ≤ i → i ≤ args.length →
      ¬ KIsProof E E.rules U k1 lv Γ (mkApp (bvar j) (args.take i)) :=
    fun i _ _ ↦ KIsProof.not_mkApp_take hE hK hS hL hJ hΓ hinf hhead i
  rw [interp_mkApp hspine, interp_bvar_of_envOfC hE hK hJ lv hΓ hρ hj, Option.bind_some, hvals,
    Option.bind_some]

/-- An application spine headed by a variable that is a type denotes, in an environment of its
context, the variable's entry applied to the values of the arguments. -/
theorem interp_bvarApp_of_type {Γ : Ctx} {ρ : Nat → M.Val} (hΓ : KWfCtx E E.rules U k1 Γ)
    (hρ : EnvOfC M E U k1 cv lv Γ ρ) {j : Nat} (hj : j < Γ.length) {args : List Term}
    (hT : KType E E.rules U k1 Γ (mkApp (bvar j) args)) {vals : List M.Val}
    (hvals : interpList M E E.rules U k1 cv lv Γ ρ args = some vals) :
    M.interp E E.rules U k1 cv lv Γ (mkApp (bvar j) args) ρ = appList M (ρ j) vals := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨D, ℓ, hinf, hDℓ, hℓ⟩ := hT
  exact interp_bvarApp hE hK hJ lv hΓ hρ hj hinf
    (KIsProof.not_of_type hE hK hS hL hJ hΓ ⟨D, ℓ, hinf, hDℓ, hℓ⟩) hvals

end EnvOfC

end SModel

namespace SEnvModel

variable {M : SModel.{u}} {E' E : Env} {U : Nat} {k1 : Bool}

/-- Extending an environment of `Γ` by value lists of a telescope over `Γ` gives environments of
the extended context. -/
theorem envOf_pushAll (hE : E'.ClosedTypes) (hK : E'.KTyped E'.rules k1)
    (hJ : SortJoin E' E'.rules U k1) (EM : SEnvModel E' U k1 M) (lv : Nat → Nat) {Γ : Ctx}
    {ρ : Nat → M.Val} (hρ : EM.EnvOf lv Γ ρ) :
    ∀ {Δ : List Term} {vs : List M.Val}, KWfCtx E' E'.rules U k1 (Δ ++ Γ) →
      SModel.TeleVals M E' E'.rules U k1 EM.cv lv Γ ρ Δ vs →
      EM.EnvOf lv (Δ ++ Γ) (SModel.pushAll ρ vs)
  | [], [], _, _ => hρ
  | A :: Δ, v :: vs, hΔ, ⟨hvs, W, hW, hv, hpW⟩ => by
    cases hΔ with
    | cons hΔ' hA =>
      obtain ⟨D, ℓ, hAD, hDℓ, hℓ⟩ := hA
      exact EM.envOf_push lv hE hK hJ hΔ' (envOf_pushAll hE hK hJ EM lv hρ hΔ' hvs) hAD hDℓ hℓ
        hW hv hpW

/-- A variable of a context denotes its entry in an environment of the context. -/
theorem interp_bvar_of_envOf (hE : E'.ClosedTypes) (hK : E'.KTyped E'.rules k1)
    (hJ : SortJoin E' E'.rules U k1) (EM : SEnvModel E' U k1 M) (lv : Nat → Nat) {Γ : Ctx}
    {ρ : Nat → M.Val} (hΓ : KWfCtx E' E'.rules U k1 Γ) (hρ : EM.EnvOf lv Γ ρ) {i : Nat}
    (hi : i < Γ.length) : M.interp E' E'.rules U k1 EM.cv lv Γ (bvar i) ρ = some (ρ i) := by
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  have hl := Ctx.Lookup.of_getElem Γ i hi
  obtain ⟨w, -, hiw, hpw⟩ := hρ i _ hl
  have hv : Inf E' E'.rules U k1 Γ (bvar i) (Γ[i].liftN (i + 1)) := .var hl
  have hP := KIsProof.iff_isProp hE hK hS hL hJ (lv := lv) hΓ
    (Inf.chk_self hv (Inf.valid hE hK hS hL hΓ hv))
  by_cases hp : KIsProof E' E'.rules U k1 lv Γ (bvar i)
  · rw [M.eq_empty_of_isProp w (hpw (hP.mp hp)) (ρ i) hiw]
    simp only [SModel.interp, SModel.ifProof, ite_eq_left hp]
  · simp only [SModel.interp, SModel.ifProof_neg hp]

/-- Variables of a context denote their entries in an environment of the context. -/
theorem interpList_map_bvar (hE : E'.ClosedTypes) (hK : E'.KTyped E'.rules k1)
    (hJ : SortJoin E' E'.rules U k1) (EM : SEnvModel E' U k1 M) (lv : Nat → Nat) {Γ : Ctx}
    {ρ : Nat → M.Val} (hΓ : KWfCtx E' E'.rules U k1 Γ) (hρ : EM.EnvOf lv Γ ρ) :
    ∀ (is : List Nat), (∀ i ∈ is, i < Γ.length) →
      SModel.interpList M E' E'.rules U k1 EM.cv lv Γ ρ (is.map bvar) = some (is.map ρ)
  | [], _ => rfl
  | i :: is, h => by
    simp only [List.map_cons, SModel.interpList,
      interp_bvar_of_envOf hE hK hJ EM lv hΓ hρ (h i List.mem_cons_self), Option.bind_some,
      interpList_map_bvar hE hK hJ EM lv hΓ hρ is fun j hj ↦ h j (List.mem_cons_of_mem _ hj),
      Option.map_some]

/-- The variables `varsFrom k n` denote the entries `k + n - 1, …, k` of an environment of the
context. -/
theorem interpList_varsFrom (hE : E'.ClosedTypes) (hK : E'.KTyped E'.rules k1)
    (hJ : SortJoin E' E'.rules U k1) (EM : SEnvModel E' U k1 M) (lv : Nat → Nat) {Γ : Ctx}
    {ρ : Nat → M.Val} (hΓ : KWfCtx E' E'.rules U k1 Γ) (hρ : EM.EnvOf lv Γ ρ) {k n : Nat}
    (h : k + n ≤ Γ.length) :
    SModel.interpList M E' E'.rules U k1 EM.cv lv Γ ρ (varsFrom k n) =
      some ((List.range n).reverse.map fun i ↦ ρ (i + k)) := by
  have hv : varsFrom k n = ((List.range n).reverse.map fun i ↦ i + k).map bvar := by
    simp only [varsFrom, List.map_map]
    rfl
  rw [hv, interpList_map_bvar hE hK hJ EM lv hΓ hρ _ (fun i hi ↦ by
    simp only [List.mem_map, List.mem_reverse, List.mem_range] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    omega), List.map_map]
  rfl

section Valid

variable [M.Unbounded] (hW : E.WF) (h₀ : E'.AnnotatedBy E) (hK : E'.KTyped E'.rules k1)
  (hKB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf) (EM : SEnvModel E' U k1 M)
  (lv : Nat → Nat)
include hW h₀ hK hKB hI

/-- A type has, at every environment of its context, a defined value in its universe, a
proposition where the type is one. -/
theorem type_val {Γ : Ctx} {A D : Term} {ℓ : Level} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    (hA : Inf E' E'.rules U k1 Γ A D) (hD : E'.rules.DefEq D (sort ℓ)) (hℓ : ℓ.WF U)
    {ρ : Nat → M.Val} (hρ : EM.EnvOf lv Γ ρ) :
    ∃ W, M.interp E' E'.rules U k1 EM.cv lv Γ A ρ = some W ∧
      W ∈ M.El (M.sortVal (ℓ.eval lv)) ∧ (KIsProp E' E'.rules U k1 lv Γ A → M.IsProp W) := by
  have hE : E'.ClosedTypes := h₀.wf.closedTypes
  have hS : E'.rules.Stable := Env.rules_stable E'
  have hL : E'.rules.LevelCompat := Env.rules_levelCompat E'
  obtain ⟨⟨v, W', hv, hW', hvW'⟩, -⟩ := Bidir.sValid hW h₀ hK hKB hI EM lv hA hΓ ρ hρ
  obtain ⟨D₂, ℓ₂, hD₂, -, -⟩ := Inf.valid hE hK hS hL hΓ hA
  have hWs : W' = M.sortVal (ℓ.eval lv) :=
    SModel.interp_join_env hW h₀ hK hKB hI
      (fun hΓ hr ht hw ↦ SEnvModel.rules_sound hW h₀ hK hKB hI EM hΓ hr ht hw) hΓ
      (Inf.chk_self hD₂ (Inf.valid hE hK hS hL hΓ hD₂))
      (Inf.chk_self (.sort hℓ) (Inf.valid hE hK hS hL hΓ (.sort hℓ))) hD hW' rfl
  rw [hWs] at hvW'
  refine ⟨v, hv, hvW', fun hp ↦ ?_⟩
  rw [(KIsProp.iff_inf hE hK hS hL hΓ hA hD).mp hp] at hvW'
  exact M.isProp_of_mem_sort_zero v hvW'

/-- The entries of a well-formed telescope over `Γ` are defined at the value lists of the
entries outside them, at every environment of `Γ`. -/
theorem teleDefined {Γ : Ctx} {ρ : Nat → M.Val} (hρ : EM.EnvOf lv Γ ρ) :
    ∀ {Δ : List Term}, KWfCtx E' E'.rules U k1 (Δ ++ Γ) →
      SModel.TeleDefined M E' E'.rules U k1 EM.cv lv Γ ρ Δ
  | [], _ => trivial
  | A :: Δ, hΔ => by
    cases hΔ with
    | cons hΔ' hA =>
      obtain ⟨D, ℓ, hAD, hDℓ, hℓ⟩ := hA
      refine ⟨teleDefined hρ hΔ', fun vs hvs ↦ ?_⟩
      have hρ' := envOf_pushAll h₀.wf.closedTypes hK (SortJoin.env hW h₀ hK hKB hI) EM lv hρ hΔ'
        hvs
      obtain ⟨W, hW', -, hp⟩ := type_val hW h₀ hK hKB hI EM lv hΔ' hAD hDℓ hℓ hρ'
      exact ⟨W, hW', hp⟩

end Valid

end SEnvModel

end Eigenius
