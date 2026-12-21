module

public import EigeniusTheory.TypeTheory.KSorts

/-!
# Record types in K₁: projections and annotated variables

Chapter 5, Section 5.4 (Rules `Rec-E` and `Rec-Sub`), in the bidirectional system K₁ of
Chapter 2, Section 2.9.3.

Two constructions on a record type and its telescope, shared by proof agreement (`KProofs.lean`),
the validity of the stratified model (`SValidity.lean`), and the checker (`Checking`).

* The projections of a term of a record type at the labels of its fields infer the field types,
  each instantiated by the earlier projections (`Inf.proj_field`), so they instantiate the
  telescope of the record type (`Inf.proj_fields_take`).
* Over the telescope of a record type below another by Rule `Rec-Sub`, the fields of the type
  above are inhabited by the variables of the fields with their labels, each annotated by the
  field type above instantiated by the earlier ones (`SubK.recTel_annVars`). The renaming of a
  field type above along the embedding of the labels has the erasure of its instance by these
  variables, which is typed: this is narrowing along `Rec-Sub`, by substitution.
-/

@[expose] public section

namespace Eigenius

open Term

variable {E : Env} {S : RuleSet} {U : Nat} {k1 : Bool}

/-- The projection of a term of a record type at the label of a field infers the field type
instantiated by the projections at the earlier labels (Rule `Rec-E`). -/
theorem Inf.proj_field {Γ : Ctx} {r C : Term} {w : Level} {fs : List (Name × Term)}
    (hk : k1 = true) (hr : Inf E S U k1 Γ r C) (hC : S.DefEq C (mkRecTy w fs))
    (hR : Inf E S U k1 Γ (mkRecTy w fs) (Term.sort (.succ (.succ w)))) {i : Nat} {l : Name}
    {A : Term} (hi : fs[i]? = some (l, A)) :
    Inf E S U k1 Γ (proj r l) (A.instList ((fs.take i).map fun p ↦ proj r p.1)) :=
  have hrec := Inf.mkRecTy_isRecTy hR
  .infProj hk hr hC hR hrec (Term.recFieldType?_mkRecTy r w (IsRecTy.mkRecTy_iff.mp hrec) hi)

/-- The projections of a term of a record type at the labels of a prefix of the fields infer the
fields of the prefix, each instantiated by the earlier ones: they instantiate its telescope. -/
theorem Inf.proj_fields_take {Γ : Ctx} {r C : Term} {w : Level} {fs : List (Name × Term)}
    (hk : k1 = true) (hr : Inf E S U k1 Γ r C) (hC : S.DefEq C (mkRecTy w fs))
    (hR : Inf E S U k1 Γ (mkRecTy w fs) (Term.sort (.succ (.succ w)))) (i : Nat) :
    ∀ (m : Nat) (l : Name) (A e : Term), (fs.take i)[m]? = some (l, A) →
      ((fs.take i).map fun p ↦ proj r p.1)[m]? = some e →
      Inf E S U k1 Γ e (A.instList (((fs.take i).map fun p ↦ proj r p.1).take m)) := by
  intro m l A e hm he
  rw [List.getElem?_map, hm, Option.map_some, Option.some.injEq] at he
  subst he
  have hmlt : m < i := by
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hm
    rw [List.length_take] at h
    omega
  rw [List.getElem?_take_of_lt hmlt] at hm
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_of_lt hmlt)]
  exact Inf.proj_field hk hr hC hR hm

/-- Annotated variables for Rule `Rec-Sub`: over the telescope of a record type with the fields
`fs`, the fields of a record type `fs'` above it are inhabited by the variables of the fields of
`fs` with their labels, each annotated by the field type of `fs'` instantiated by the earlier
ones. The renaming of a field type of `fs'` along the embedding of the labels has the erasure
of its instance by these variables, which is typed. -/
theorem SubK.recTel_annVars (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {w' : Level} {fs fs' : List (Name × Term)}
    (hR' : Inf E S U k1 Γ (mkRecTy w' fs') (Term.sort (.succ (.succ w'))))
    (hsub : ∀ (j : Nat) (l : Name) (A' : Term), fs'[j]? = some (l, A') → l ∈ fs.map Prod.fst)
    (hf : ∀ (j : Nat) (l : Name) (A' : Term) (i : Nat) (A : Term),
      fs'[j]? = some (l, A') → fs[i]? = some (l, A) →
      SubK E S U k1 (recTel fs ++ Γ) (A.liftN (fs.length - i))
        (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j))) :
    ∀ n ≤ fs'.length, ∃ ts : List Term, ts.length = n ∧
      (∀ m (_ : m < n), ts[m]?.map Term.erase = some (bvar (fs.length - 1 -
        (((fs'.map Prod.fst)[m]?.bind fun l ↦ (fs.map Prod.fst).idxOf? l).getD 0)))) ∧
      (∀ (m : Nat) (l : Name) (A' : Term) (e : Term), fs'[m]? = some (l, A') → ts[m]? = some e →
        Inf E S U k1 (recTel fs ++ Γ) e ((A'.liftN fs.length m).instList (ts.take m))) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨[], rfl, fun _ hm ↦ absurd hm (Nat.not_lt_zero _), fun _ _ _ _ _ he ↦ by cases he⟩
  | succ n ihn =>
    intro hn
    obtain ⟨ts, hts_len, hts_er, hts_inf⟩ := ihn (Nat.le_of_succ_le hn)
    have hn_lt : n < fs'.length := hn
    let p := fs'[n]
    have hp : fs'[n]? = some p := List.getElem?_eq_getElem hn_lt
    have hmem : p.1 ∈ fs.map Prod.fst := hsub n p.1 p.2 hp
    obtain ⟨i₁, hi₁, hlt₁, hget₁⟩ := listIdxOf?_of_mem hmem
    obtain ⟨A₁, hfi₁⟩ : ∃ A₁, fs[i₁]? = some (p.1, A₁) := by
      rw [List.getElem?_map, Option.map_eq_some_iff] at hget₁
      obtain ⟨⟨l₁, A₁⟩, hfi, rfl⟩ := hget₁
      exact ⟨A₁, hfi⟩
    -- The target type `(p.2.liftN fs.length n).instList ts` is a type.
    have hAK : KType E S U k1 (recTel (fs'.take n) ++ Γ) p.2 := Inf.recTel_prefix hR' hp
    have htake_len : (fs'.take n).length = n := by
      simp [Nat.min_eq_left (Nat.le_of_lt hn_lt)]
    have hT_K : KType E S U k1 (recTel fs ++ Γ) ((p.2.liftN fs.length n).instList ts) := by
      obtain ⟨D, ℓ, hD, hDℓ⟩ := hAK
      have hDw := Bidir.weakenRecTel hE (recTel fs) (fs := fs'.take n) rfl hD
      simp only [recTel_length, htake_len] at hDw
      have hDs := Bidir.substRecTel hE (fs := Term.liftRec fs.length (fs'.take n) 0)
        (es := ts) (by rw [Term.liftRec_length, htake_len, hts_len]) rfl hDw
        (fun m l A e hm he ↦ by
          rw [Term.liftRec_getElem?, Option.map_eq_some_iff] at hm
          obtain ⟨⟨l', A'⟩, hm₁, heq⟩ := hm
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          have hmlt : m < n := by
            obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hm₁
            omega
          rw [List.getElem?_take_of_lt hmlt] at hm₁
          simpa only [Nat.zero_add] using hts_inf m l' A' e hm₁ he)
      have hDℓ' : E.TypeSort S U k1 ((D.liftN fs.length n).instList ts) ℓ := by
        have hinst : ∀ (es : List Term) (X : Term),
            E.TypeSort S U k1 X ℓ → E.TypeSort S U k1 (X.instList es) ℓ := by
          intro es
          induction es with
          | nil => intro _ hX; exact hX
          | cons e es ihes => intro X hX; exact ihes _ (hX.inst e es.length)
        exact hinst ts _ (hDℓ.liftN fs.length n)
      exact ⟨_, ℓ, hDs, hDℓ'⟩
    -- `ts` is definitionally equal pointwise to the list of the embedded variables.
    let bvars_n : List Term := (List.range n).map fun m ↦
      bvar (fs.length - 1 -
        (((fs'.map Prod.fst)[m]?.bind fun l ↦ (fs.map Prod.fst).idxOf? l).getD 0))
    have hpw_n : Pointwise S.DefEq bvars_n ts := by
      refine ⟨by simp [bvars_n, hts_len], fun m hm ↦ ?_⟩
      have hmlt : m < n := by simp [bvars_n] at hm; exact hm
      have htsm : ts[m]? = some (ts[m]'(hts_len.symm ▸ hmlt)) :=
        List.getElem?_eq_getElem (hts_len.symm ▸ hmlt)
      have her := hts_er m hmlt
      rw [htsm, Option.map_some, Option.some.injEq] at her
      simp only [bvars_n, List.getElem_map, List.getElem_range]
      exact RuleSet.DefEq.of_erase_eq (by simp [Term.erase, her])
    have hsub_lt_n : ∀ m < n, ∃ l, (fs'.map Prod.fst)[m]? = some l ∧ l ∈ fs.map Prod.fst :=
      fun m hm ↦ by
        have hlt : m < fs'.length := Nat.lt_trans hm hn_lt
        exact ⟨(fs'[m]).1, by simp [hlt], hsub m _ _ (List.getElem?_eq_getElem hlt)⟩
    have hren_n : (p.2.liftN fs.length n).instList bvars_n =
        p.2.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) n) := by
      simpa only [List.length_map] using
        Term.instList_liftN_eq_rename_embedRen (ls := fs.map Prod.fst)
          (ls' := fs'.map Prod.fst) (j := n) hsub_lt_n p.2
    have hdeq_T : S.DefEq (p.2.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) n))
        ((p.2.liftN fs.length n).instList ts) := by
      rw [← hren_n]
      exact RuleSet.DefEq.instList (RuleSet.DefEq.refl _) hpw_n
    -- The annotated variable of the field `n`.
    let T_n := (p.2.liftN fs.length n).instList ts
    let e_n := ann (bvar (fs.length - 1 - i₁)) T_n
    have hvar_n : Inf E S U k1 (recTel fs ++ Γ) (bvar (fs.length - 1 - i₁))
        (A₁.liftN (fs.length - i₁)) := Inf.recTel_var hfi₁
    have hsub_n : SubK E S U k1 (recTel fs ++ Γ) (A₁.liftN (fs.length - i₁)) T_n :=
      SubK.defEq_right hS hL (hf n p.1 p.2 i₁ A₁ hp hfi₁) hdeq_T
    have he_inf : Inf E S U k1 (recTel fs ++ Γ) e_n T_n :=
      Chk.inf_ann (hT_K.chkSub hvar_n hsub_n)
    refine ⟨ts ++ [e_n], by simp [hts_len], fun m hm ↦ ?_, fun m l A' e hm he ↦ ?_⟩
    · by_cases hlt : m < n
      · rw [List.getElem?_append_left (hts_len.symm ▸ hlt)]
        exact hts_er m hlt
      · have hmeq : m = n := by omega
        subst hmeq
        rw [List.getElem?_append_right (Nat.le_of_eq hts_len), hts_len,
          Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
        have hmapn : (fs'.map Prod.fst)[m]? = some p.1 := by
          rw [List.getElem?_map, hp]; rfl
        simp only [e_n, Term.erase, hmapn, Option.bind_some, hi₁, Option.getD_some]
    · by_cases hlt : m < n
      · rw [List.getElem?_append_left (hts_len.symm ▸ hlt)] at he
        rw [List.take_append_of_le_length (by rw [hts_len]; exact Nat.le_of_lt hlt)]
        exact hts_inf m l A' e hm he
      · have hmlt : m < n + 1 := by
          obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 he
          simp [hts_len] at h
          exact h
        have hmeq : m = n := by omega
        subst hmeq
        rw [List.getElem?_append_right (Nat.le_of_eq hts_len), hts_len,
          Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        rw [hp, Option.some.injEq] at hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
        rw [List.take_append_of_le_length (Nat.le_of_eq hts_len.symm),
          List.take_of_length_le (Nat.le_of_eq hts_len)]
        exact he_inf

end Eigenius
