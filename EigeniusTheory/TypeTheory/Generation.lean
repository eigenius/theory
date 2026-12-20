module

public import EigeniusTheory.TypeTheory.Validity

/-!
# Generation with universe bounds, and arguments typed up to definitional equality

Chapter 2, Sections 2.3 and 2.6 (`def:mltt-levels`, `def:mltt-admissible`).

The generation lemmas of `Typing` recover the premises of a rule from its conclusion; here
they also bound the universe: a `Π`-type typed at a universe is formed at a universe below it,
and a constant applied to arguments, whose declared type is a `Π`-telescope into a universe,
is typed at that universe or above. The bounds pass through `Sub` by the universe at the end
of a `Π`-telescope, which subsumption can only raise; a type that ends in a graph type
(`Term.EndsData`), as a join or a singleton does, lies below only such types, since Rules
`Join-L` and `Sing-Sub` lead into graph types, and no universe ends in one. Arguments typed
against types
definitionally equal to the entries of a telescope are typed against the entries themselves,
since each instantiated entry is a type by validity of the application to the earlier
arguments.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat}

/-! ### Folded `imax` -/

namespace Level

/-- `imax (ns (n-1)) (… (imax (ns 0) v))`: the universe of `Π Θ. T` for a telescope of `n`
entries at the levels `ns`, innermost first, over a body at `v`. -/
def imaxFold (ns : Nat → Level) : Nat → Level → Level
  | 0, v => v
  | n + 1, v => imaxFold (fun i ↦ ns (i + 1)) n (imax (ns 0) v)

theorem imaxFold_mono_base : ∀ {ns : Nat → Level} {n : Nat} {a b : Level}, a ≤ b →
    imaxFold ns n a ≤ imaxFold ns n b
  | _, 0, _, _, h => h
  | ns, n + 1, _, _, h => imaxFold_mono_base (ns := fun i ↦ ns (i + 1)) (n := n)
    (imax_le_imax (le_refl _) h)

theorem eval_imaxFold_eq_zero (ρ : Nat → Nat) : ∀ (ns : Nat → Level) (n : Nat) (v : Level),
    (imaxFold ns n v).eval ρ = 0 ↔ v.eval ρ = 0
  | _, 0, _ => Iff.rfl
  | ns, n + 1, v => by
    rw [imaxFold, eval_imaxFold_eq_zero ρ _ n]
    simp only [eval, natImax]
    split_ifs with h
    · simp [h]
    · simp [Nat.max_eq_zero_iff, h]

theorem eval_le_eval_imaxFold (ρ : Nat → Nat) : ∀ (ns : Nat → Level) (n : Nat) (v : Level),
    v.eval ρ ≠ 0 →
    (∀ i < n, (ns i).eval ρ ≤ (imaxFold ns n v).eval ρ) ∧ v.eval ρ ≤ (imaxFold ns n v).eval ρ
  | _, 0, _, _ => ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), Nat.le_refl _⟩
  | ns, n + 1, v, hv => by
    have hle₁ : (ns 0).eval ρ ≤ (imax (ns 0) v).eval ρ := by
      simp only [eval, natImax, ite_eq_right hv]; exact Nat.le_max_left _ _
    have hle₂ : v.eval ρ ≤ (imax (ns 0) v).eval ρ := by
      simp only [eval, natImax, ite_eq_right hv]; exact Nat.le_max_right _ _
    have hne : (imax (ns 0) v).eval ρ ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hv) hle₂)
    obtain ⟨ih₁, ih₂⟩ := eval_le_eval_imaxFold ρ (fun i ↦ ns (i + 1)) n (imax (ns 0) v) hne
    refine ⟨fun i hi ↦ ?_, Nat.le_trans hle₂ ih₂⟩
    cases i with
    | zero => exact Nat.le_trans hle₁ ih₂
    | succ i => exact ih₁ i (by omega)

theorem eval_imaxFold_eq (ρ : Nat → Nat) : ∀ (ns : Nat → Level) (n : Nat) (w : Level),
    w.eval ρ ≠ 0 → (∀ i < n, (ns i).eval ρ ≤ w.eval ρ) → (imaxFold ns n w).eval ρ = w.eval ρ
  | _, 0, _, _, _ => rfl
  | ns, n + 1, w, hw, hns => by
    have h0 : (imax (ns 0) w).eval ρ = w.eval ρ := by
      simp only [eval, natImax, ite_eq_right hw]
      exact Nat.max_eq_right (hns 0 (Nat.zero_lt_succ _))
    rw [imaxFold, eval_imaxFold_eq ρ _ n _ (by rw [h0]; exact hw)
      (fun i hi ↦ by rw [h0]; exact hns (i + 1) (by omega)), h0]

/-- The bound of the universe constraint on an annotated recursive argument: entries at levels
below those of the original entries, which together with a codomain at or above `w` lie below
`w`, lie below `w` together with `w` itself. -/
theorem imaxFold_le_of_le {ns ℓs : Nat → Level} {n : Nat} {v ℓ w : Level}
    (hns : ∀ i < n, ns i ≤ ℓs i) (hfold : imaxFold ℓs n v ≤ ℓ) (hℓ : ℓ ≤ w) (hw : w ≤ v) :
    imaxFold ns n w ≤ w := by
  intro ρ
  by_cases h0 : w.eval ρ = 0
  · rw [(eval_imaxFold_eq_zero ρ ns n w).mpr h0, h0]
    exact Nat.le_refl _
  · have hv : v.eval ρ ≠ 0 := by
      intro h
      have := hw ρ
      rw [h] at this
      exact h0 (Nat.le_zero.mp this)
    have hns' : ∀ i < n, (ns i).eval ρ ≤ w.eval ρ := fun i hi ↦
      calc (ns i).eval ρ ≤ (ℓs i).eval ρ := hns i hi ρ
        _ ≤ (imaxFold ℓs n v).eval ρ := (eval_le_eval_imaxFold ρ ℓs n v hv).1 i hi
        _ ≤ ℓ.eval ρ := hfold ρ
        _ ≤ w.eval ρ := hℓ ρ
    rw [eval_imaxFold_eq ρ ns n w h0 hns']
    exact Nat.le_refl _

theorem imaxFold_equiv_zero {ns : Nat → Level} {n : Nat} {w : Level} (hw : w ≈ zero) :
    imaxFold ns n w ≈ zero := fun ρ ↦ by
  rw [(eval_imaxFold_eq_zero ρ ns n w).mpr (hw ρ)]; rfl

end Level

/-! ### The universe at the end of a `Π`-telescope -/

namespace Term

/-- The universe at the end of a `Π`-telescope, read off the syntax: `some v` for
`Π Θ. Sort v`, and `none` for a term of another head. -/
def codomainSort : Term → Option Level
  | pi _ B => codomainSort B
  | sort ℓ => some ℓ
  | _ => none

@[simp] theorem codomainSort_pi (A B : Term) : codomainSort (pi A B) = codomainSort B := rfl

@[simp] theorem codomainSort_sort (ℓ : Level) : codomainSort (sort ℓ) = some ℓ := rfl

theorem codomainSort_pis : ∀ (Θ : List Term) (T : Term), codomainSort (pis Θ T) = codomainSort T
  | [], _ => rfl
  | A :: Θ, T => by rw [pis_cons, codomainSort_pis Θ]; rfl

theorem codomainSort_eq_some : ∀ {t : Term} {v : Level}, codomainSort t = some v →
    t = sort v ∨ ∃ A B, t = pi A B ∧ codomainSort B = some v
  | pi A B, _, h => Or.inr ⟨A, B, rfl, h⟩
  | sort _, _, h => Or.inl (by cases h; rfl)
  | bvar _, _, h | const _ _, _, h | lam _ _, _, h | app _ _, _, h | sigma _ _, _, h
  | pair _ _, _, h | fst _, _, h | snd _, _, h | ident _ _ _, _, h | refl _, _, h
  | jelim _ _ _ _ _, _, h | ann _ _, _, h => by simp [codomainSort] at h

theorem codomainSort_inst (a : Term) : ∀ (t : Term) (k : Nat) {v : Level},
    codomainSort t = some v → codomainSort (t.inst a k) = some v
  | pi A B, k, v, h => by
    rw [show (pi A B).inst a k = pi (A.inst a k) (B.inst a (k + 1)) from rfl, codomainSort_pi]
    exact codomainSort_inst a B (k + 1) h
  | sort _, _, _, h => h
  | bvar _, _, _, h | const _ _, _, _, h | lam _ _, _, _, h | app _ _, _, _, h
  | sigma _ _, _, _, h | pair _ _, _, _, h | fst _, _, _, h | snd _, _, _, h
  | ident _ _ _, _, _, h | refl _, _, _, h | jelim _ _ _ _ _, _, _, h | ann _ _, _, _, h
  | recEmpty _, _, _, h | recCons _ _ _, _, _, h | rvalEmpty, _, _, h
  | rvalCons _ _ _, _, _, h | proj _ _, _, _, h => by
    simp [codomainSort] at h

theorem codomainSort_instL (ls : List Level) : ∀ (t : Term) {v : Level},
    codomainSort t = some v → codomainSort (t.instL ls) = some (v.inst ls)
  | pi A B, v, h => by
    rw [show (pi A B).instL ls = pi (A.instL ls) (B.instL ls) from rfl, codomainSort_pi]
    exact codomainSort_instL ls B h
  | sort _, _, h => by cases h; rfl
  | bvar _, _, h | const _ _, _, h | lam _ _, _, h | app _ _, _, h | sigma _ _, _, h
  | pair _ _, _, h | fst _, _, h | snd _, _, h | ident _ _ _, _, h | refl _, _, h
  | jelim _ _ _ _ _, _, h | ann _ _, _, h | recEmpty _, _, h | recCons _ _ _, _, h
  | rvalEmpty, _, h | rvalCons _ _ _, _, h | proj _ _, _, h => by simp [codomainSort] at h

/-- Erasure deletes occurrences and creates none. -/
theorem Occurs.of_erase : ∀ {t : Term} {i : Nat}, Occurs i (erase t) → Occurs i t
  | bvar _, _, h => h
  | sort _, _, h => h
  | const _ _, _, h => h
  | recEmpty _, _, h => h
  | rvalEmpty, _, h => h
  | pi _ _, _, h => by
    simp only [erase, Occurs] at h ⊢
    exact h.imp Occurs.of_erase Occurs.of_erase
  | lam _ _, _, h => by
    simp only [erase, Occurs] at h ⊢
    exact h.imp Occurs.of_erase Occurs.of_erase
  | sigma _ _, _, h => by
    simp only [erase, Occurs] at h ⊢
    exact h.imp Occurs.of_erase Occurs.of_erase
  | app _ _, _, h => by
    simp only [erase, Occurs] at h ⊢
    exact h.imp Occurs.of_erase Occurs.of_erase
  | pair _ _, _, h => by
    simp only [erase, Occurs] at h ⊢
    exact h.imp Occurs.of_erase Occurs.of_erase
  | ann _ _, _, h => by
    simp only [erase, Occurs] at h ⊢
    exact Or.inl (Occurs.of_erase h)
  | fst _, _, h => by
    simp only [erase, Occurs] at h ⊢
    exact Occurs.of_erase h
  | snd _, _, h => by
    simp only [erase, Occurs] at h ⊢
    exact Occurs.of_erase h
  | refl _, _, h => by
    simp only [erase, Occurs] at h ⊢
    exact Occurs.of_erase h
  | recCons _ _ _, _, h => by
    simp only [erase, Occurs] at h ⊢
    exact h.imp Occurs.of_erase Occurs.of_erase
  | rvalCons _ _ _, _, h => by
    simp only [erase, Occurs] at h ⊢
    exact h.imp Occurs.of_erase Occurs.of_erase
  | proj _ _, _, h => by
    simp only [erase, Occurs] at h ⊢
    exact Occurs.of_erase h
  | ident _ _ _, _, h => by
    simp only [erase, Occurs] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (Occurs.of_erase h)
    · exact Or.inr (Or.inl (Occurs.of_erase h))
    · exact Or.inr (Or.inr (Occurs.of_erase h))
  | jelim _ _ _ _ _, _, h => by
    simp only [erase, Occurs] at h ⊢
    rcases h with h | h | h | h | h
    · exact Or.inl (Occurs.of_erase h)
    · exact Or.inr (Or.inl (Occurs.of_erase h))
    · exact Or.inr (Or.inr (Or.inl (Occurs.of_erase h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Occurs.of_erase h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Occurs.of_erase h))))

end Term

/-- A universe definitionally equal to a term with a universe at its end is that universe. -/
theorem RuleSet.DefEq.le_of_sort_codomainSort {ℓ : Level} {T : Term} {v : Level}
    (hT : S.DefEq (Term.sort ℓ) T) (hv : T.codomainSort = some v) : v ≤ ℓ := by
  rcases Term.codomainSort_eq_some hv with rfl | ⟨X, Y, rfl, -⟩
  · exact (RuleSet.DefEq.sort_inj hT).ge
  · exact absurd hT (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)

/-! ### Types that end in a graph type -/

/-- A `Π`-telescope ending in a constant without rules applied to arguments, read off the syntax:
the joins and singletons, and the types of the functions into them. -/
inductive Term.DataTele (S : RuleSet) : Term → Prop
  | data {c : Name} {ls : List Level} {as : List Term} :
      S.arity c = none → DataTele S (mkApp (.const c ls) as)
  | pi {A B : Term} : DataTele S B → DataTele S (.pi A B)

/-- `T` is definitionally equal to a `Π`-telescope ending in a graph type. Rules `Join-I` and
`Sing-I` reach such types, which subsumption keeps, and no universe is one. -/
def Term.EndsData (S : RuleSet) (T : Term) : Prop :=
  ∃ T', S.DefEq T T' ∧ T'.DataTele S

namespace Term

theorem DataTele.inst {a : Term} : ∀ {t : Term} {k : Nat}, t.DataTele S →
    (t.inst a k).DataTele S
  | _, k, .data (c := c) (ls := ls) (as := as) hc => by
    rw [mkApp_inst]
    exact .data hc
  | _, _, .pi h => .pi h.inst

theorem DataTele.head {t : Term} (h : t.DataTele S) :
    head? t = some .pi ∨ ∃ c, head? t = some (.const c) ∧ S.arity c = none := by
  cases h with
  | data hc => exact Or.inr ⟨_, head?_mkApp_const _ _ _, hc⟩
  | pi _ => exact Or.inl rfl

variable (hS : S.Stable) (hL : S.LevelCompat)
include hS hL

theorem EndsData.defEq {A B : Term} (h : A.EndsData S) (hAB : S.DefEq A B) : B.EndsData S :=
  let ⟨T', hT, hT'⟩ := h
  ⟨T', hAB.symm.trans hS hL hT, hT'⟩

omit hS hL in
/-- No universe ends in a graph type. -/
theorem EndsData.not_sort {ℓ : Level} : ¬ (sort ℓ).EndsData S := by
  rintro ⟨T', hT, hT'⟩
  rcases hT'.head with h | ⟨c, h, hc⟩
  · exact RuleSet.DefEq.ne_of_head_ne (hd := .sort) (hd' := .pi) rfl h nofun nofun nofun hT
  · exact RuleSet.DefEq.ne_of_head_ne (hd := .sort) (hd' := .const c) rfl h nofun nofun
      (fun _ e ↦ by cases e; exact hc) hT

omit hS hL in
theorem EndsData.pi_inv {A B : Term} (h : (pi A B).EndsData S) : B.EndsData S := by
  obtain ⟨T', hT, hT'⟩ := h
  cases hT' with
  | data hc =>
    exact absurd hT (RuleSet.DefEq.ne_of_head_ne rfl (head?_mkApp_const _ _ _) nofun nofun
      (fun _ e ↦ by cases e; exact hc))
  | pi hB => exact ⟨_, (RuleSet.DefEq.pi_inj hT).2, hB⟩

omit hS hL in
theorem EndsData.of_mkApp {B : Term} {c : Name} {ls : List Level} {as : List Term}
    (h : S.DefEq B (mkApp (const c ls) as)) (hc : S.arity c = none) : B.EndsData S :=
  ⟨_, h, .data hc⟩

omit hS hL in
theorem EndsData.mkJoin {j : Name} {l : Level} {A B : Term} (hj : S.arity j = none) :
    (mkJoin j l A B).EndsData S :=
  ⟨_, RuleSet.DefEq.refl _, by rw [mkJoin_eq_mkApp]; exact .data hj⟩

omit hS hL in
theorem EndsData.mkSing {s : Name} {l : Level} {A a : Term} (hs : S.arity s = none) :
    (mkSing s l A a).EndsData S :=
  ⟨_, RuleSet.DefEq.refl _, by rw [mkSing_eq_mkApp]; exact .data hs⟩

omit hS hL in
theorem EndsData.pi {A B : Term} (h : B.EndsData S) : (pi A B).EndsData S :=
  let ⟨_, hT, hT'⟩ := h
  ⟨_, RuleSet.DefEq.pi (RuleSet.DefEq.refl A) hT, .pi hT'⟩

omit hS hL in
theorem EndsData.inst {B a : Term} {k : Nat} (h : B.EndsData S) : (B.inst a k).EndsData S :=
  let ⟨_, hT, hT'⟩ := h
  ⟨_, RuleSet.DefEq.inst hT (RuleSet.DefEq.refl a) k, hT'.inst⟩

end Term

/-! ### Subsumption raises the universe at the end of a telescope -/

/-- The statement, by judgment shape: a type above one with a universe at the end of its
telescope has a universe at or above it there, or ends in a graph type; and a type above one that
ends in a graph type ends in one. -/
def Judgment.CodomMotive (S : RuleSet) : Judgment → Prop
  | .sub _ A B => (∀ {A' : Term} {v : Level}, S.DefEq A A' → A'.codomainSort = some v →
      (∃ B' v', S.DefEq B B' ∧ B'.codomainSort = some v' ∧ v ≤ v') ∨ B.EndsData S) ∧
      (A.EndsData S → B.EndsData S)
  | _ => True

/-- A constant without rules applied to arguments has no universe at the end of a telescope. -/
theorem RuleSet.DefEq.mkApp_const_not_codom {c : Name} {ls : List Level} {as : List Term}
    {A' : Term} {v : Level} (hc : S.arity c = none) (h : S.DefEq (Term.mkApp (.const c ls) as) A')
    (hv : A'.codomainSort = some v) : False := by
  rcases Term.codomainSort_eq_some hv with rfl | ⟨X, Y, rfl, -⟩
  · exact RuleSet.DefEq.ne_of_head_ne (hd := .const c) (hd' := .sort) (head?_mkApp_const _ _ _)
      rfl nofun (fun _ e ↦ by cases e; exact hc) nofun h
  · exact RuleSet.DefEq.ne_of_head_ne (hd := .const c) (hd' := .pi) (head?_mkApp_const _ _ _)
      rfl nofun (fun _ e ↦ by cases e; exact hc) nofun h

/-- Subsumption keeps or raises the universe at the end of a `Π`-telescope: the base cases are
`S-Conv` and `S-Cum`, and `S-Π` passes to the codomain. The rules of the class systems lead
into graph types, which every type above keeps. -/
theorem Derivable.codomMotive (hS : S.Stable) (hL : S.LevelCompat) {j : Judgment}
    (h : Derivable E S U j) : j.CodomMotive S := by
  induction h with
  | subConv hAB _ _ =>
    refine ⟨fun {A'} {v} hA hv ↦ Or.inl ⟨A', v, hAB.symm.trans hS hL hA, hv, le_refl _⟩,
      fun h ↦ h.defEq hS hL hAB⟩
  | subCum _ hmn _ _ =>
    refine ⟨fun {A'} {v} hA hv ↦ ?_, fun h ↦ absurd h Term.EndsData.not_sort⟩
    rcases Term.codomainSort_eq_some hv with rfl | ⟨X, Y, rfl, -⟩
    · exact Or.inl ⟨_, _, RuleSet.DefEq.refl _, rfl,
        le_trans (RuleSet.DefEq.sort_inj hA).ge hmn.le⟩
    · exact absurd hA (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
  | subTrans _ _ _ ih₁ _ ih₂ =>
    refine ⟨fun {A'} {v} hA hv ↦ ?_, fun h ↦ ih₂.2 (ih₁.2 h)⟩
    rcases ih₁.1 hA hv with ⟨M', v₁, hM, hM', hv₁⟩ | h
    · rcases ih₂.1 hM hM' with ⟨B', v₂, hB, hB', hv₂⟩ | h
      · exact Or.inl ⟨B', v₂, hB, hB', le_trans hv₁ hv₂⟩
      · exact Or.inr h
    · exact Or.inr (ih₂.2 h)
  | subPi _ _ _ _ ih₂ _ _ =>
    refine ⟨fun {A''} {v} hA hv ↦ ?_, fun h ↦ (ih₂.2 h.pi_inv).pi⟩
    rcases Term.codomainSort_eq_some hv with rfl | ⟨X, Y, rfl, hY⟩
    · exact absurd hA (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
    · obtain ⟨-, hBY⟩ := RuleSet.DefEq.pi_inj hA
      rcases ih₂.1 hBY hY with ⟨B'', v', hB'', hB''s, hvv'⟩ | h
      · exact Or.inl ⟨_, _, RuleSet.DefEq.pi (RuleSet.DefEq.refl _) hB'', hB''s, hvv'⟩
      · exact Or.inr h.pi
  | subClassEnt _ hC _ =>
    refine ⟨fun {A'} {v} hA hv ↦ ?_,
      fun _ ↦ Term.EndsData.of_mkApp (as := []) (RuleSet.DefEq.refl _) hC.arity_entity⟩
    exact (RuleSet.DefEq.mkApp_const_not_codom (as := []) hC.arity_class hA hv).elim
  | subClassSub _ hC _ =>
    refine ⟨fun {A'} {v} hA hv ↦ ?_,
      fun _ ↦ Term.EndsData.of_mkApp (as := []) (RuleSet.DefEq.refl _) hC.arity_right⟩
    exact (RuleSet.DefEq.mkApp_const_not_codom (as := []) hC.arity_left hA hv).elim
  | subJoinI hj _ _ _ _ _ =>
    exact ⟨fun _ _ ↦ Or.inr (Term.EndsData.mkJoin hj.arity), fun _ ↦ Term.EndsData.mkJoin hj.arity⟩
  | subJoinL hj _ _ hB hc _ _ _ _ _ _ =>
    refine ⟨fun {A'} {v} hA hv ↦ ?_, fun _ ↦ Term.EndsData.of_mkApp hB hc.arity⟩
    rw [Term.mkJoin_eq_mkApp] at hA
    exact (RuleSet.DefEq.mkApp_const_not_codom hj.arity hA hv).elim
  | subSing hs _ _ hB hc _ _ _ _ =>
    refine ⟨fun {A'} {v} hA hv ↦ ?_, fun _ ↦ Term.EndsData.of_mkApp hB hc.arity⟩
    rw [Term.mkSing_eq_mkApp] at hA
    exact (RuleSet.DefEq.mkApp_const_not_codom hs.arity hA hv).elim
  | _ => trivial

theorem Sub.codomainSort_le (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B : Term}
    (h : Sub E S U Γ A B) {A' : Term} {v : Level} (hA : S.DefEq A A')
    (hv : A'.codomainSort = some v) :
    (∃ B' v', S.DefEq B B' ∧ B'.codomainSort = some v' ∧ v ≤ v') ∨ B.EndsData S :=
  (Derivable.codomMotive hS hL h).1 hA hv

theorem Sub.endsData (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B : Term}
    (h : Sub E S U Γ A B) (hA : A.EndsData S) : B.EndsData S :=
  (Derivable.codomMotive hS hL h).2 hA

/-! ### Generation with the universe -/

/-- A `Π`-type typed at `T` is formed at `imax ℓ₁ ℓ₂`, and `T` is definitionally equal to a
term whose universe at the end is at or above it, or ends in a graph type. -/
theorem Derivable.pi_inv_le (hS : S.Stable) (hL : S.LevelCompat) {j : Judgment}
    (h : Derivable E S U j) : ∀ {Γ : Ctx} {A B T : Term}, j = .typ Γ (Term.pi A B) T →
    ∃ ℓ₁ ℓ₂, HasType E S U Γ A (Term.sort ℓ₁) ∧ HasType E S U (A :: Γ) B (Term.sort ℓ₂) ∧
      ((∃ T' v, S.DefEq T T' ∧ T'.codomainSort = some v ∧ Level.imax ℓ₁ ℓ₂ ≤ v) ∨
        T.EndsData S) := by
  induction h with
  | piF hA hB =>
    intro Γ' A' B' T' heq
    cases heq
    exact ⟨_, _, hA, hB, Or.inl ⟨_, _, RuleSet.DefEq.refl _, rfl, le_refl _⟩⟩
  | conv _ hAB _ ih _ =>
    intro Γ' A' B' T' heq
    cases heq
    obtain ⟨ℓ₁, ℓ₂, h₁, h₂, hT⟩ := ih rfl
    refine ⟨ℓ₁, ℓ₂, h₁, h₂, ?_⟩
    rcases hT with ⟨T'', v, hT, hv, hle⟩ | hd
    · exact Or.inl ⟨T'', v, hAB.symm.trans hS hL hT, hv, hle⟩
    · exact Or.inr (hd.defEq hS hL hAB)
  | sub _ hsub _ ih _ _ =>
    intro Γ' A' B' T' heq
    cases heq
    obtain ⟨ℓ₁, ℓ₂, h₁, h₂, hT⟩ := ih rfl
    refine ⟨ℓ₁, ℓ₂, h₁, h₂, ?_⟩
    rcases hT with ⟨T'', v, hT, hv, hle⟩ | hd
    · rcases Sub.codomainSort_le hS hL hsub hT hv with ⟨B'', v', hB, hB', hvv'⟩ | hd'
      · exact Or.inl ⟨B'', v', hB, hB', le_trans hle hvv'⟩
      · exact Or.inr hd'
    · exact Or.inr (Sub.endsData hS hL hsub hd)
  | singI hs _ _ ih _ =>
    intro Γ' A' B' T' heq
    cases heq
    obtain ⟨ℓ₁, ℓ₂, h₁, h₂, -⟩ := ih rfl
    exact ⟨ℓ₁, ℓ₂, h₁, h₂, Or.inr (Term.EndsData.mkSing hs.arity)⟩
  | _ => intro Γ' A' B' T' heq; cases heq

/-- Generation for `Π`-types at a universe: the universe is at or above `imax ℓ₁ ℓ₂`. -/
theorem HasType.pi_inv_le (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {A B : Term}
    {ℓ : Level} (h : HasType E S U Γ (Term.pi A B) (Term.sort ℓ)) :
    ∃ ℓ₁ ℓ₂, HasType E S U Γ A (Term.sort ℓ₁) ∧ HasType E S U (A :: Γ) B (Term.sort ℓ₂) ∧
      Level.imax ℓ₁ ℓ₂ ≤ ℓ := by
  obtain ⟨ℓ₁, ℓ₂, h₁, h₂, hT⟩ := Derivable.pi_inv_le hS hL h rfl
  rcases hT with ⟨T', v, hT, hv, hle⟩ | hd
  · exact ⟨ℓ₁, ℓ₂, h₁, h₂, le_trans hle (RuleSet.DefEq.le_of_sort_codomainSort hT hv)⟩
  · exact absurd hd Term.EndsData.not_sort

/-- Generation for a `Π`-telescope at a universe: the entries are types at levels `ns`, the
body at `v`, and the universe is at or above their folded `imax`. -/
theorem HasType.pis_inv_levels (hS : S.Stable) (hL : S.LevelCompat) :
    ∀ {Θ : List Term} {Γ : Ctx} {T : Term} {ℓ : Level},
    HasType E S U Γ (Term.pis Θ T) (Term.sort ℓ) →
    ∃ (ns : Nat → Level) (v : Level),
      (∀ (i : Nat) (hi : i < Θ.length),
        HasType E S U (Θ.drop (i + 1) ++ Γ) Θ[i] (Term.sort (ns i))) ∧
      HasType E S U (Θ ++ Γ) T (Term.sort v) ∧ Level.imaxFold ns Θ.length v ≤ ℓ
  | [], Γ, T, ℓ, h => ⟨fun _ ↦ .zero, ℓ, fun i hi ↦ by simp at hi, h, le_refl _⟩
  | A :: Θ, Γ, T, ℓ, h => by
    rw [pis_cons] at h
    obtain ⟨ns, v', hent, hpi, hle⟩ := HasType.pis_inv_levels hS hL h
    obtain ⟨ℓ₁, ℓ₂, hA, hT, hle'⟩ := HasType.pi_inv_le hS hL hpi
    refine ⟨fun i ↦ match i with | 0 => ℓ₁ | i + 1 => ns i, ℓ₂, fun i hi ↦ ?_, hT, ?_⟩
    · cases i with
      | zero => exact hA
      | succ i => exact hent i (by simpa using hi)
    · show Level.imaxFold ns Θ.length (Level.imax ℓ₁ ℓ₂) ≤ ℓ
      exact le_trans (Level.imaxFold_mono_base hle') hle

/-- `Π` over a telescope with entries at levels `ns` and body at `v` is a type at their folded
`imax` (`Π-F` iterated). -/
theorem HasType.pis_sort_at : ∀ {Θ : List Term} {Γ : Ctx} {T : Term} {v : Level}
    {ns : Nat → Level},
    (∀ (i : Nat) (hi : i < Θ.length), HasType E S U (Θ.drop (i + 1) ++ Γ) Θ[i] (Term.sort (ns i))) →
    HasType E S U (Θ ++ Γ) T (Term.sort v) →
    HasType E S U Γ (Term.pis Θ T) (Term.sort (Level.imaxFold ns Θ.length v))
  | [], _, _, _, _, _, h => h
  | A :: Θ, Γ, T, v, ns, hent, h => by
    have hA : HasType E S U (Θ ++ Γ) A (Term.sort (ns 0)) := hent 0 (by simp)
    have hpi : HasType E S U (Θ ++ Γ) (Term.pi A T) (Term.sort (Level.imax (ns 0) v)) :=
      Derivable.piF hA h
    exact HasType.pis_sort_at (Θ := Θ) (ns := fun i ↦ ns (i + 1))
      (fun i hi ↦ hent (i + 1) (by simpa using hi)) hpi

/-! ### A constant applied to arguments -/

/-- A constant typed at `T`: `T` is definitionally equal to a term whose universe at the end is
at or above that of the declared type, or ends in a graph type. -/
theorem Derivable.const_inv_codom (hS : S.Stable) (hL : S.LevelCompat) {j : Judgment}
    (h : Derivable E S U j) : ∀ {Γ : Ctx} {c : Name} {ls : List Level} {T : Term},
    j = .typ Γ (Term.const c ls) T → ∀ {n : Nat} {F : Term} {v : Level},
    E.type? c = some (n, F) → (F.instL ls).codomainSort = some v →
    (∃ T' v', S.DefEq T T' ∧ T'.codomainSort = some v' ∧ v ≤ v') ∨ T.EndsData S := by
  induction h with
  | const _ hc' _ _ =>
    intro Γ' c' ls' T' heq n F v hc hv
    cases heq
    rw [hc'] at hc
    cases hc
    exact Or.inl ⟨_, v, RuleSet.DefEq.refl _, hv, le_refl _⟩
  | conv _ hAB _ ih _ =>
    intro Γ' c' ls' T' heq n F v hc hv
    cases heq
    rcases ih rfl hc hv with ⟨T'', v', hT, hv', hle⟩ | hd
    · exact Or.inl ⟨T'', v', hAB.symm.trans hS hL hT, hv', hle⟩
    · exact Or.inr (hd.defEq hS hL hAB)
  | sub _ hsub _ ih _ _ =>
    intro Γ' c' ls' T' heq n F v hc hv
    cases heq
    rcases ih rfl hc hv with ⟨T'', v', hT, hv', hle⟩ | hd
    · rcases Sub.codomainSort_le hS hL hsub hT hv' with ⟨B'', v'', hB, hB', hvv'⟩ | hd'
      · exact Or.inl ⟨B'', v'', hB, hB', le_trans hle hvv'⟩
      · exact Or.inr hd'
    · exact Or.inr (Sub.endsData hS hL hsub hd)
  | singI hs _ _ _ _ =>
    intro Γ' c' ls' T' heq n F v hc hv
    cases heq
    exact Or.inr (Term.EndsData.mkSing hs.arity)
  | _ => intro Γ' c' ls' T' heq; cases heq

/-- An application typed at `T`, whose head's types all have a universe at their end at or
above `v` or end in a graph type: so does `T`. -/
theorem Derivable.app_inv_codom (hS : S.Stable) (hL : S.LevelCompat) {j : Judgment}
    (h : Derivable E S U j) : ∀ {Γ : Ctx} {f a T : Term}, j = .typ Γ (Term.app f a) T →
    ∀ {v : Level}, (∀ {X : Term}, HasType E S U Γ f X →
      (∃ X' v', S.DefEq X X' ∧ X'.codomainSort = some v' ∧ v ≤ v') ∨ X.EndsData S) →
    (∃ T' v', S.DefEq T T' ∧ T'.codomainSort = some v' ∧ v ≤ v') ∨ T.EndsData S := by
  induction h with
  | piE hf _ =>
    intro Γ' f' a' T' heq v hhead
    cases heq
    rcases hhead hf with ⟨X', v', hX, hX', hle⟩ | hd
    · rcases Term.codomainSort_eq_some hX' with rfl | ⟨A', B', rfl, hB'⟩
      · exact absurd hX (RuleSet.DefEq.ne_of_head_ne rfl rfl nofun nofun nofun)
      · obtain ⟨-, hB⟩ := RuleSet.DefEq.pi_inj hX
        exact Or.inl ⟨_, v', RuleSet.DefEq.inst hB (RuleSet.DefEq.refl _) 0,
          Term.codomainSort_inst _ _ _ hB', hle⟩
    · exact Or.inr hd.pi_inv.inst
  | conv _ hAB _ ih _ =>
    intro Γ' f' a' T' heq v hhead
    cases heq
    rcases ih rfl hhead with ⟨T'', v', hT, hv', hle⟩ | hd
    · exact Or.inl ⟨T'', v', hAB.symm.trans hS hL hT, hv', hle⟩
    · exact Or.inr (hd.defEq hS hL hAB)
  | sub _ hsub _ ih _ _ =>
    intro Γ' f' a' T' heq v hhead
    cases heq
    rcases ih rfl hhead with ⟨T'', v', hT, hv', hle⟩ | hd
    · rcases Sub.codomainSort_le hS hL hsub hT hv' with ⟨B'', v'', hB, hB', hvv'⟩ | hd'
      · exact Or.inl ⟨B'', v'', hB, hB', le_trans hle hvv'⟩
      · exact Or.inr hd'
    · exact Or.inr (Sub.endsData hS hL hsub hd)
  | singI hs _ _ _ _ =>
    intro Γ' f' a' T' heq v hhead
    cases heq
    exact Or.inr (Term.EndsData.mkSing hs.arity)
  | _ => intro Γ' f' a' T' heq; cases heq

/-- A constant whose declared type ends in the universe `v`, applied to arguments: its type
is definitionally equal to a term whose universe at the end is at or above `v`, or ends in a
graph type. -/
theorem HasType.const_spine_codom (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {c : Name}
    {ls : List Level} {n : Nat} {F : Term} {v : Level} (hc : E.type? c = some (n, F))
    (hv : (F.instL ls).codomainSort = some v) :
    ∀ (as : List Term) {T : Term}, HasType E S U Γ (mkApp (Term.const c ls) as) T →
    (∃ T' v', S.DefEq T T' ∧ T'.codomainSort = some v' ∧ v ≤ v') ∨ T.EndsData S := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro T h; exact Derivable.const_inv_codom hS hL h rfl hc hv
  | append_singleton as a ih =>
    intro T h
    rw [mkApp_append] at h
    have h' : HasType E S U Γ (Term.app (mkApp (Term.const c ls) as) a) T := h
    exact Derivable.app_inv_codom hS hL h' rfl (fun hX ↦ ih hX)

/-- A constant whose declared type ends in the universe `v`, applied to arguments and typed at
a universe: the universe is at or above `v`. -/
theorem HasType.const_spine_sort_le (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {c : Name}
    {ls : List Level} {n : Nat} {F : Term} {v : Level} (hc : E.type? c = some (n, F))
    (hv : (F.instL ls).codomainSort = some v) {as : List Term} {ℓ : Level}
    (h : HasType E S U Γ (mkApp (Term.const c ls) as) (Term.sort ℓ)) : v ≤ ℓ := by
  rcases HasType.const_spine_codom hS hL hc hv as h with ⟨T', v', hT, hv', hle⟩ | hd
  · exact le_trans hle (RuleSet.DefEq.le_of_sort_codomainSort hT hv')
  · exact absurd hd Term.EndsData.not_sort

/-! ### Arguments typed up to definitional equality -/

/-- Arguments typed against types definitionally equal to the instantiated entries of a
telescope, under a term of the telescope's `Π`-type, are typed against the entries: each
instantiated entry is a type by validity of the application to the earlier arguments. -/
theorem ArgsTyped.of_defEq (hE : E.ClosedTypes) (hT : E.TypedDecls S) {Γ : Ctx}
    {Θ : List Term} {R f : Term} {as : List Term} (hf : HasType E S U Γ f (Term.pis Θ R))
    (hlen : as.length ≤ Θ.length)
    (h : ∀ (i : Nat) (hi : i < as.length), ∃ A,
      S.DefEq A ((Θ[Θ.length - 1 - i]'(by omega)).instRev (as.take i)) ∧
      HasType E S U Γ as[i] A) :
    ArgsTyped E S U Γ Θ as := by
  have main : ∀ k (hk : k ≤ as.length) (i : Nat) (hi : i < k),
      HasType E S U Γ as[i] ((Θ[Θ.length - 1 - i]'(by omega)).instRev (as.take i)) := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hik | rfl
      · exact ih (by omega) i hik
      · obtain ⟨A, hA, ha⟩ := h i (by omega)
        have hpre : ArgsTyped E S U Γ (Θ.drop (Θ.length - i)) (as.take i) := by
          refine ⟨by rw [List.length_take_of_le (by omega), List.length_drop]; omega,
            fun j hj ↦ ?_⟩
          rw [List.length_take_of_le (by omega)] at hj
          have := ih (by omega) j hj
          rw [List.getElem_take, List.take_take, Nat.min_eq_left (by omega), List.getElem_drop,
            getElem_congr_idx (show Θ.length - i + ((Θ.drop (Θ.length - i)).length - 1 - j) =
              Θ.length - 1 - j by rw [List.length_drop]; omega)]
          exact this
        have hf' : HasType E S U Γ f
            (Term.pis (Θ.drop (Θ.length - i)) (Term.pis (Θ.take (Θ.length - i)) R)) := by
          rw [← pis_append, List.take_append_drop]; exact hf
        have happ := HasType.mkApp_of_argsTyped hE (as.take i)
          (by rw [List.length_take_of_le (by omega), List.length_drop]; omega) hf' hpre
        obtain ⟨m, hm⟩ : ∃ m, Θ.length - i = m + 1 := ⟨Θ.length - i - 1, by omega⟩
        rw [hm, List.take_succ_eq_append_getElem (by omega), pis_append_singleton, instRev_pi]
          at happ
        obtain ⟨ℓ, hval⟩ := happ.valid hE hT
        obtain ⟨ℓ₁, -, hdom, -⟩ := hval.pi_inv
        rw [getElem_congr_idx (show m = Θ.length - 1 - i by omega)] at hdom
        exact Derivable.conv ha hA hdom
  exact ⟨hlen, fun i hi ↦ main as.length (Nat.le_refl _) i hi⟩

end Eigenius
