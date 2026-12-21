module

public import EigeniusTheory.TypeTheory.Substitution
public import EigeniusTheory.TypeTheory.Wellformed
public import EigeniusTheory.TypeTheory.Recursor

/-!
# Level instantiation and validity

Chapter 2, Sections 2.3 and 2.7 (universe polymorphism: Rule `Const` instantiates a declaration
at levels), and the convention of `def:mltt-k0` that every type entering a derivation is a type.

Level substitution is a congruence for reduction and definitional equality, and a judgment with
`U` level parameters in scope holds, instantiated at levels well formed over `U'` parameters,
with `U'` parameters in scope (`Derivable.instL`). With it, validity holds: the type of a typed
term is a type (`HasType.valid`), over an environment whose declared types are types, which a
well-formed environment is (`Env.WF.typedDecls`).
-/

@[expose] public section

namespace Eigenius

open Term

/-! ### Level substitution and reduction -/

namespace RuleSet

variable {S : RuleSet}

/-- One-step reduction is closed under level substitution. -/
theorem Red.instL {a b : Term} (h : S.Red a b) (ls : List Level) :
    S.Red (a.instL ls) (b.instL ls) := by
  induction h with
  | beta A b a => simp only [Term.instL, instL_instN]; exact .beta _ _ _
  | fstPair a b => exact .fstPair _ _
  | sndPair a b => exact .sndPair _ _
  | annE a A => exact .annE _ _
  | jRefl _ _ _ _ _ => exact .jRefl _ _ _ _ _
  | rule hR => exact .rule (S.instL ls hR)
  | pi₁ _ ih => exact .pi₁ ih
  | pi₂ _ ih => exact .pi₂ ih
  | lam₁ _ ih => exact .lam₁ ih
  | lam₂ _ ih => exact .lam₂ ih
  | app₁ _ ih => exact .app₁ ih
  | app₂ _ ih => exact .app₂ ih
  | sigma₁ _ ih => exact .sigma₁ ih
  | sigma₂ _ ih => exact .sigma₂ ih
  | pair₁ _ ih => exact .pair₁ ih
  | pair₂ _ ih => exact .pair₂ ih
  | fst₁ _ ih => exact .fst₁ ih
  | snd₁ _ ih => exact .snd₁ ih
  | ident₁ _ ih => exact .ident₁ ih
  | ident₂ _ ih => exact .ident₂ ih
  | ident₃ _ ih => exact .ident₃ ih
  | refl₁ _ ih => exact .refl₁ ih
  | jelim₀ _ ih => exact .jelim₀ ih
  | jelim₁ _ ih => exact .jelim₁ ih
  | jelim₂ _ ih => exact .jelim₂ ih
  | jelim₃ _ ih => exact .jelim₃ ih
  | jelim₄ _ ih => exact .jelim₄ ih
  | ann₁ _ ih => exact .ann₁ ih
  | ann₂ _ ih => exact .ann₂ ih
  | projHit l _ _ => exact .projHit l _ _
  | projMiss hne _ _ => exact .projMiss hne _ _
  | recCons₁ _ ih => exact .recCons₁ ih
  | recCons₂ _ ih => exact .recCons₂ ih
  | rvalCons₁ _ ih => exact .rvalCons₁ ih
  | rvalCons₂ _ ih => exact .rvalCons₂ ih
  | proj₁ _ ih => exact .proj₁ ih

theorem RedStar.instL {a b : Term} (h : S.RedStar a b) (ls : List Level) :
    S.RedStar (a.instL ls) (b.instL ls) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.tail (Red.instL h ls)

/-- Definitional equality is closed under level substitution. -/
theorem DefEq.instL {a b : Term} (h : S.DefEq a b) (ls : List Level) :
    S.DefEq (a.instL ls) (b.instL ls) := by
  obtain ⟨a', b', ha, hb, h⟩ := h
  exact ⟨_, _, RedStar.instL ha ls, RedStar.instL hb ls, h.instL ls⟩

/-- A type whose reduct is a constant applied to arguments keeps such a reduct under level
substitution. -/
theorem DefEq.instL_mkApp_const {B : Term} {c : Name} {ls : List Level} {as : List Term}
    (h : S.DefEq B (Term.mkApp (Term.const c ls) as)) (ls' : List Level) :
    S.DefEq (B.instL ls')
      (Term.mkApp (Term.const c (ls.map (Level.inst ls'))) (as.map fun a ↦ a.instL ls')) := by
  have := DefEq.instL h ls'
  rwa [Term.mkApp_instL] at this

end RuleSet

/-! ### Level substitution and typing -/

namespace Ctx

/-- Level substitution in a context. -/
def instL (ls : List Level) (Γ : Ctx) : Ctx :=
  Γ.map (Term.instL ls)

@[simp] theorem instL_nil (ls : List Level) : instL ls [] = [] := rfl

@[simp] theorem instL_cons (ls : List Level) (A : Term) (Γ : Ctx) :
    instL ls (A :: Γ) = A.instL ls :: instL ls Γ := rfl

theorem Lookup.instL {Γ : Ctx} {i : Nat} {A : Term} (h : Γ.Lookup i A) (ls : List Level) :
    (Γ.instL ls).Lookup i (A.instL ls) := by
  induction h with
  | zero => simp only [instL_cons, instL_liftN]; exact .zero
  | succ _ ih => simp only [instL_cons, instL_liftN]; exact .succ ih

end Ctx

/-- The judgment `j` under the level substitution `ls`. -/
def Judgment.instL (ls : List Level) : Judgment → Judgment
  | .ctx Γ => .ctx (Γ.instL ls)
  | .typ Γ a A => .typ (Γ.instL ls) (a.instL ls) (A.instL ls)
  | .sub Γ A B => .sub (Γ.instL ls) (A.instL ls) (B.instL ls)

variable {E : Env} {S : RuleSet} {U : Nat}

/-- Level instantiation: a judgment with `U` level parameters in scope holds at levels well
formed over `U'` parameters, with `U'` parameters in scope. The environment is unchanged, since
its declarations carry their own parameters. -/
theorem Env.IsGraphType.instL {B : Term} (h : E.IsGraphType S B) (ls : List Level) :
    E.IsGraphType S (B.instL ls) := by
  cases h with
  | kgConst hB hc => exact .kgConst (hB.instL_mkApp_const ls) hc
  | recTy hB hR => exact .recTy (RuleSet.DefEq.instL hB ls) (hR.instL ls)

theorem Env.IsJoinTarget.instL {B : Term} (h : E.IsJoinTarget S B) (ls : List Level) :
    E.IsJoinTarget S (B.instL ls) := by
  cases h with
  | mk hB hD => exact .mk (RuleSet.DefEq.instL hB ls) (hD.instL ls)

theorem Env.TypeSort.instL {U U' : Nat} {k1 : Bool} {D : Term} {ℓ : Level}
    (h : E.TypeSort S U k1 D ℓ) {ls : List Level} (hls : ∀ l ∈ ls, l.WF U') :
    E.TypeSort S U' k1 (D.instL ls) (ℓ.inst ls) := by
  rcases h with ⟨hD, hℓ⟩ | ⟨hk, rfl, cls, hc, hD⟩
  · exact Or.inl ⟨RuleSet.DefEq.instL hD ls, Level.WF.inst hls⟩
  · exact Or.inr ⟨hk, rfl, cls, hc, RuleSet.DefEq.instL hD ls⟩

theorem recTel_instL (fs : List (Name × Term)) (ls : List Level) :
    Ctx.instL ls (Term.recTel fs) = Term.recTel (Term.instLRec ls fs) := by
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    simp only [Term.recTel, Term.instLRec, Ctx.instL, List.map_append, List.map_cons, List.map_nil]
    rw [← Ctx.instL, ih]

theorem Derivable.instL {U' : Nat} {ls : List Level} (hls : ∀ l ∈ ls, l.WF U') {j : Judgment}
    (h : Derivable E S U j) : Derivable E S U' (j.instL ls) := by
  induction h with
  | empty => exact .empty
  | ext _ ih => exact .ext ih
  | var _ hi ih => exact .var ih (hi.instL ls)
  | conv _ hAB _ ih₁ ih₂ => exact .conv ih₁ (RuleSet.DefEq.instL hAB ls) ih₂
  | sub _ _ _ ih₁ ih₂ ih₃ => exact .sub ih₁ ih₂ ih₃
  | sort _ _ ih => exact .sort ih (Level.WF.inst hls)
  | const _ hc hlen _ ih =>
    dsimp only [Judgment.instL]
    simp only [Term.instL, instL_instL]
    refine .const ih hc (by simp [hlen]) fun l hl ↦ ?_
    obtain ⟨l₀, -, rfl⟩ := List.mem_map.mp hl
    exact Level.WF.inst hls
  | piF _ _ ih₁ ih₂ => exact .piF ih₁ ih₂
  | piI _ ih => exact .piI ih
  | piE _ _ ih₁ ih₂ =>
    dsimp only [Judgment.instL]
    rw [instL_instN]
    exact .piE ih₁ ih₂
  | sigmaF _ _ ih₁ ih₂ => exact .sigmaF ih₁ ih₂
  | sigmaI _ _ _ ih₁ ih₂ ih₃ =>
    dsimp only [Judgment.instL] at ih₂
    rw [instL_instN] at ih₂
    exact .sigmaI ih₁ ih₂ ih₃
  | sigmaE₁ _ ih => exact .sigmaE₁ ih
  | sigmaE₂ _ ih =>
    dsimp only [Judgment.instL]
    rw [instL_instN]
    exact .sigmaE₂ ih
  | ann _ _ ih₁ ih₂ => exact .ann ih₁ ih₂
  | idF _ _ _ ih₁ ih₂ ih₃ => exact .idF ih₁ ih₂ ih₃
  | idI _ ih => exact .idI ih
  | idE _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    dsimp only [Judgment.instL] at ih₁
    simp only [Term.instL, instL_liftN] at ih₁
    exact .idE ih₁ ih₂ ih₃ ih₄
  | subConv hAB _ _ ih₁ ih₂ => exact .subConv (RuleSet.DefEq.instL hAB ls) ih₁ ih₂
  | subCum _ hmn _ _ ih =>
    exact .subCum ih (hmn.inst ls) (Level.WF.inst hls) (Level.WF.inst hls)
  | subTrans _ _ _ ih₁ ih₂ ih₃ => exact .subTrans ih₁ ih₂ ih₃
  | subPi hAA _ _ _ ih₁ ih₂ ih₃ => exact .subPi (RuleSet.DefEq.instL hAA ls) ih₁ ih₂ ih₃
  | subClassEnt _ hC ih => exact .subClassEnt ih hC
  | subClassSub _ hC ih => exact .subClassSub ih hC
  | singI hs _ _ ih₁ ih₂ => exact .singI hs ih₁ ih₂
  | subJoinI hj _ _ hT ih₁ ih₂ =>
    exact .subJoinI hj ih₁ ih₂
      (hT.imp (congrArg fun x : Term ↦ x.instL ls) (congrArg fun x : Term ↦ x.instL ls))
  | subJoinL hj _ _ hB _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact .subJoinL hj ih₁ ih₂ (hB.instL ls) ih₃ ih₄
  | subSing hs _ _ hB _ ih₁ ih₂ ih₃ => exact .subSing hs ih₁ ih₂ (hB.instL ls) ih₃
  | recEmptyF _ _ ih => exact .recEmptyF ih (Level.WF.inst hls)
  | recConsF _ hu _ hR hmem ih₁ ih₂ =>
    exact .recConsF ih₁ (hu.inst ls) ih₂ (hR.instL ls) (by rwa [recLabels_instL])
  | rvalEmpty _ _ ih => exact .rvalEmpty ih (Level.WF.inst hls)
  | rvalConsHit _ _ _ ih₁ ih₂ ih₃ =>
    dsimp only [Judgment.instL] at ih₂ ⊢
    rw [instL_instN] at ih₂
    exact .rvalConsHit ih₁ ih₂ ih₃
  | rvalConsExtra _ _ hu _ hR hmem ih₁ ih₂ ih₃ =>
    exact .rvalConsExtra ih₁ ih₂ (hu.inst ls) ih₃ (hR.instL ls) (by rwa [recLabels_instL])
  | @recE Γ r R A l w _ hR hf ih =>
    have hf' : recFieldType? (r.instL ls) l (R.instL ls) = some (A.instL ls) := by
      rw [recFieldType?_instL, hf]; rfl
    exact .recE ih (hR.instL ls) hf'
  | @subRec Γ w w' fs fs' _ _ hw hsub _ ih₁ ih₂ ih₃ =>
    dsimp only [Judgment.instL] at ih₁ ih₂ ⊢
    simp only [instL_mkRecTy] at ih₁ ih₂ ⊢
    refine .subRec ih₁ ih₂ (hw.inst ls) ?_ ?_
    · intro j l A' hj
      rw [instLRec_getElem?, Option.map_eq_some_iff] at hj
      obtain ⟨⟨l₀, A'₀⟩, hj₀, heq⟩ := hj
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [instLRec_labels]
      exact hsub j l₀ A'₀ hj₀
    · intro j l A' i A hj hi
      rw [instLRec_getElem?, Option.map_eq_some_iff] at hj hi
      obtain ⟨⟨l', A'₀⟩, hj₀, heq'⟩ := hj
      obtain ⟨⟨l₀, A₀⟩, hi₀, heq⟩ := hi
      simp only [Prod.mk.injEq] at heq' heq
      obtain ⟨rfl, rfl⟩ := heq'
      obtain ⟨rfl, rfl⟩ := heq
      have hih := ih₃ j l₀ A'₀ i A₀ hj₀ hi₀
      dsimp only [Judgment.instL] at hih
      rw [Ctx.instL, List.map_append] at hih
      change Derivable E S U' (.sub (Ctx.instL ls (recTel fs) ++ Ctx.instL ls Γ) _ _) at hih
      rw [recTel_instL, instL_liftN, ← rename_instL, ← instLRec_length ls fs,
        ← instLRec_labels ls fs, ← instLRec_labels ls fs'] at hih
      exact hih
  | classMem _ hc ih => exact .classMem ih hc
  | subClassSet _ hc ih => exact .subClassSet ih hc
  | subClassVar hc _ ih => exact .subClassVar hc ih
  | subRef hr _ _ hR hR' hcs hcs' hC hC' _ _ _ hanc ih₁ ih₂ ih₃ =>
    dsimp only [Judgment.instL]
    simp only [Term.instL_mkRefs]
    exact .subRef hr (Level.WF.inst hls) (Level.WF.inst hls) (hR.instL ls) (hR'.instL ls)
      hcs hcs' hC hC' ih₁ ih₂ ih₃ hanc

/-! ### Validity -/

/-- Generation for universes: the level of a typed universe is well formed in scope. -/
theorem Derivable.sort_inv {j : Judgment} (h : Derivable E S U j) :
    ∀ {Γ : Ctx} {ℓ : Level} {T : Term}, j = .typ Γ (Term.sort ℓ) T → ℓ.WF U := by
  induction h with
  | sort _ hℓ => intro Γ' ℓ' T' heq; cases heq; exact hℓ
  | conv _ _ _ ih _ => intro Γ' ℓ' T' heq; cases heq; exact ih rfl
  | sub _ _ _ ih _ _ => intro Γ' ℓ' T' heq; cases heq; exact ih rfl
  | singI _ _ _ ih _ => intro Γ' ℓ' T' heq; cases heq; exact ih rfl
  | _ => intro Γ' ℓ' T' heq; cases heq

theorem HasType.sort_inv {Γ : Ctx} {ℓ : Level} {T : Term}
    (h : HasType E S U Γ (Term.sort ℓ) T) : ℓ.WF U :=
  Derivable.sort_inv h rfl

/-- The level of the universe at which a term is typed is well formed in scope. -/
theorem HasType.valid_sort_wf {Γ : Ctx} {T : Term} {l : Level}
    (h : HasType E S U Γ T (Term.sort (.succ l))) : l.WF U :=
  (Derivable.levelWF h).2.2

/-- The type of a variable of a well-formed context is a type. -/
theorem WfCtx.lookup_type (hE : E.ClosedTypes) {Γ : Ctx} {i : Nat} {A : Term}
    (hΓ : WfCtx E S U Γ) (hi : Γ.Lookup i A) : ∃ ℓ, HasType E S U Γ A (Term.sort ℓ) := by
  induction hi with
  | zero =>
    cases hΓ with
    | ext hC => exact ⟨_, HasType.weaken₀ hE hC hC⟩
  | succ _ ih =>
    cases hΓ with
    | ext hB =>
      obtain ⟨ℓ, hA⟩ := ih (HasType.wfCtx hB)
      exact ⟨_, HasType.weaken₀ hE hA hB⟩

/-- The declared types of the environment are types, each in the empty context with the
declaration's own level parameters in scope. -/
def Env.TypedDecls (E : Env) (S : RuleSet) : Prop :=
  ∀ c n A, E.type? c = some (n, A) → ∃ ℓ, HasType E S n [] A (Term.sort ℓ)

/-- A field type read off a valid record type at a record with well-typed projections is a type. -/
theorem HasType.recFieldType?_valid (hE : E.ClosedTypes) {Γ : Ctx} {r : Term} {l : Name} :
    ∀ {fs : List (Name × Term)} {w ℓ : Level} {A : Term},
      (fs.map Prod.fst).Nodup → HasType E S U Γ (Term.mkRecTy w fs) (Term.sort ℓ) →
      (∀ k B, Term.recFieldType? r k (Term.mkRecTy w fs) = some B →
        HasType E S U Γ (Term.proj r k) B) →
      Term.recFieldType? r l (Term.mkRecTy w fs) = some A →
      ∃ u, HasType E S U Γ A (Term.sort u)
  | [], _, _, _, _, _, _, hf => by
    simp [Term.mkRecTy, Term.recFieldType?, Term.recFieldTypeAux] at hf
  | (k, B) :: fs, w, ℓ, A, hnd, hRs, hproj, hf => by
    obtain ⟨hmem, hnd'⟩ := List.nodup_cons.1 hnd
    have hR' : (Term.mkRecTy w fs).IsRecTy w := Term.IsRecTy.mkRecTy_iff.2 hnd'
    obtain ⟨u₀, w₀, hB, -, hTail, -, -⟩ := HasType.recCons_inv hRs
    rw [Term.mkRecTy, Term.recFieldType?_cons _ _ _ _ _ hR'] at hf
    split_ifs at hf with heq
    · obtain rfl := Option.some.inj hf
      exact ⟨u₀, hB⟩
    · have hk : HasType E S U Γ (Term.proj r k) B :=
        hproj k B (by simp [Term.mkRecTy, Term.recFieldType?, Term.recFieldTypeAux, Term.instList])
      have hTail' : HasType E S U Γ (Term.mkRecTy w (Term.instRec (Term.proj r k) fs 0))
          (Term.sort (.succ (.succ w₀))) := by
        simpa [Term.inst_mkRecTy, Term.inst] using hTail.subst₀ hE hk
      rw [Term.inst_mkRecTy] at hf
      refine HasType.recFieldType?_valid hE (fs := Term.instRec (Term.proj r k) fs 0)
        (by rwa [Term.instRec_labels]) hTail' (fun k' B' hk' ↦ ?_) hf
      have hmem' : k' ∈ fs.map Prod.fst := by
        have his : (Term.recFieldType? r k'
            (Term.mkRecTy w (Term.instRec (Term.proj r k) fs 0))).isSome := by
          rw [hk']; rfl
        rwa [Term.recFieldType?_isSome_iff, Term.recLabels_mkRecTy, Term.instRec_labels] at his
      have hne : k ≠ k' := fun h ↦ hmem (h ▸ hmem')
      refine hproj k' B' ?_
      rw [Term.mkRecTy, Term.recFieldType?_cons _ _ _ _ _ hR', ite_eq_right hne, Term.inst_mkRecTy]
      exact hk'
termination_by fs => fs.length
decreasing_by simp [Term.instRec_length]

/-- The statement of validity, by judgment shape: the type of a typed term is a type, and both
sides of a subsumption are types. -/
def Judgment.ValidMotive (E : Env) (S : RuleSet) (U : Nat) : Judgment → Prop
  | .typ Γ _ A => ∃ ℓ, HasType E S U Γ A (Term.sort ℓ)
  | .sub Γ A B => ∃ ℓ ℓ', HasType E S U Γ A (Term.sort ℓ) ∧ HasType E S U Γ B (Term.sort ℓ')
  | .ctx _ => True

theorem Derivable.validMotive (hE : E.ClosedTypes) (hT : E.TypedDecls S) {j : Judgment}
    (h : Derivable E S U j) : j.ValidMotive E S U := by
  induction h with
  | empty => trivial
  | ext _ _ => trivial
  | var hΓ hi _ => exact WfCtx.lookup_type hE hΓ hi
  | conv _ _ hB _ _ => exact ⟨_, hB⟩
  | sub _ _ hB _ _ _ => exact ⟨_, hB⟩
  | sort hΓ hℓ _ => exact ⟨_, .sort hΓ hℓ⟩
  | const hΓ hc hlen hls _ih =>
    rename_i Γ c ls n A
    obtain ⟨ℓ, hA⟩ := hT _ _ _ hc
    have hA' := hA.instL hls
    dsimp only [Judgment.instL, Ctx.instL, List.map] at hA'
    have hw := HasType.weakenMany hE Γ (by rwa [List.append_nil]) hA'
    rw [List.append_nil, (hE _ _ _ hc).instL.liftN_eq (Nat.zero_le _)] at hw
    exact ⟨_, hw⟩
  | piF _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁
    obtain ⟨_, h₂⟩ := ih₂
    exact ⟨_, .sort h₁.wfCtx (And.intro h₁.sort_inv h₂.sort_inv)⟩
  | piI hb ih =>
    obtain ⟨_, hB⟩ := ih
    cases HasType.wfCtx hb with
    | ext hA => exact ⟨_, .piF hA hB⟩
  | piE _ ha ih₁ _ =>
    obtain ⟨_, hPi⟩ := ih₁
    obtain ⟨_, _, _, hB⟩ := hPi.pi_inv
    exact ⟨_, hB.subst₀ hE ha⟩
  | sigmaF _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁
    obtain ⟨_, h₂⟩ := ih₂
    exact ⟨_, .sort h₁.wfCtx (And.intro h₁.sort_inv h₂.sort_inv)⟩
  | sigmaI _ _ hB ih₁ _ _ =>
    obtain ⟨_, hA⟩ := ih₁
    exact ⟨_, .sigmaF hA hB⟩
  | sigmaE₁ _ ih =>
    obtain ⟨_, hSig⟩ := ih
    obtain ⟨_, _, hA, _⟩ := hSig.sigma_inv
    exact ⟨_, hA⟩
  | sigmaE₂ hp ih =>
    obtain ⟨_, hSig⟩ := ih
    obtain ⟨_, _, _, hB⟩ := hSig.sigma_inv
    exact ⟨_, hB.subst₀ hE (.sigmaE₁ hp)⟩
  | ann hA _ _ _ => exact ⟨_, hA⟩
  | idF hA _ _ _ _ _ => exact ⟨_, .sort (HasType.wfCtx hA) trivial⟩
  | idI ha ih =>
    obtain ⟨_, hA⟩ := ih
    exact ⟨_, .idF hA ha ha⟩
  | idE hC _ hb hp _ _ _ _ =>
    have h₁ := Derivable.piE hC hb
    simp only [Term.inst, inst_lift, instVar_zero] at h₁
    exact ⟨_, Derivable.piE h₁ hp⟩
  | subConv _ hA hB _ _ => exact ⟨_, _, hA, hB⟩
  | subCum hΓ _ hm hn _ => exact ⟨_, _, .sort hΓ hm, .sort hΓ hn⟩
  | subTrans _ _ _ ih₁ _ ih₃ =>
    obtain ⟨ℓ₁, -, hA, -⟩ := ih₁
    obtain ⟨-, ℓ₂, -, hC⟩ := ih₃
    exact ⟨ℓ₁, ℓ₂, hA, hC⟩
  | subPi _ _ hP hP' _ _ _ => exact ⟨_, _, hP, hP'⟩
  | subClassEnt hΓ hC _ =>
    exact ⟨_, _, HasType.const_set hΓ hC.type?_class, HasType.const_set hΓ hC.type?_entity⟩
  | subClassSub hΓ hC _ =>
    exact ⟨_, _, HasType.const_set hΓ hC.type?_left, HasType.const_set hΓ hC.type?_right⟩
  | singI hs ha hT _ _ =>
    exact ⟨_, HasType.mkSing_sort hs (HasType.valid_sort_wf hT) hT ha⟩
  | subJoinI hj hT₁ hT₂ hT _ _ =>
    exact ⟨_, _, Term.of_eq_or (P := fun X ↦ HasType E S U _ X _) hT hT₁ hT₂,
      HasType.mkJoin_sort hj (HasType.valid_sort_wf hT₁) hT₁ hT₂⟩
  | subJoinL hj hT₁ hT₂ _ _ _ _ _ ih₃ _ =>
    obtain ⟨-, ℓ', -, hB⟩ := ih₃
    exact ⟨_, _, HasType.mkJoin_sort hj (HasType.valid_sort_wf hT₁) hT₁ hT₂, hB⟩
  | subSing hs ha hT _ _ _ _ ih₃ =>
    obtain ⟨-, ℓ', -, hB⟩ := ih₃
    exact ⟨_, _, HasType.mkSing_sort hs (HasType.valid_sort_wf hT) hT ha, hB⟩
  | recEmptyF hΓ hw _ => exact ⟨_, .sort hΓ hw⟩
  | recConsF hA _ hR _ _ _ ih₂ =>
    obtain ⟨_, h₂⟩ := ih₂
    exact ⟨_, .sort (HasType.wfCtx hA) h₂.sort_inv⟩
  | rvalEmpty hΓ hw _ => exact ⟨_, .recEmptyF hΓ hw⟩
  | rvalConsHit _ _ hR _ _ _ => exact ⟨_, hR⟩
  | rvalConsExtra _ _ _ _ _ _ _ _ ih₃ => exact ih₃
  | recE hr hR hf ih =>
    obtain ⟨ℓ, hRs⟩ := ih
    obtain ⟨fs, rfl, hnd⟩ := hR.exists_mkRecTy
    exact HasType.recFieldType?_valid hE hnd hRs (fun k B hk ↦ .recE hr hR hk) hf
  | subRec hR hR' _ _ _ _ _ _ => exact ⟨_, _, hR, hR'⟩
  | classMem hΓ hc _ => exact ⟨_, .const hΓ hc.kgCls.type? rfl (by simp)⟩
  | subClassSet hΓ hc _ =>
    exact ⟨_, _, .const hΓ hc.type? rfl (by simp), .sort hΓ trivial⟩
  | subClassVar hc hX _ =>
    exact ⟨_, _, HasType.classSet hc.kgCls hX, HasType.const_set (HasType.wfCtx hX) hc.type?_entity⟩
  | subRef hr hl hl' _ _ _ _ hC hC' hR hR' _ _ _ _ _ =>
    exact ⟨_, _, HasType.mkRefs_sort hr hl hR hC, HasType.mkRefs_sort hr hl' hR' hC'⟩

/-- Validity: the type of a typed term is a type, over an environment whose declared types are
types. -/
theorem HasType.valid (hE : E.ClosedTypes) (hT : E.TypedDecls S) {Γ : Ctx} {a A : Term}
    (h : HasType E S U Γ a A) : ∃ ℓ, HasType E S U Γ A (Term.sort ℓ) :=
  h.validMotive hE hT

/-- Both sides of a subsumption are types (`def:mltt-subsumption`): the premises of the rules
of `fig:mltt-subsumption` make every derivable subsumption relate two types. -/
theorem Sub.valid (hE : E.ClosedTypes) (hT : E.TypedDecls S) {Γ : Ctx} {A B : Term}
    (h : Sub E S U Γ A B) :
    ∃ ℓ ℓ', HasType E S U Γ A (Term.sort ℓ) ∧ HasType E S U Γ B (Term.sort ℓ') :=
  h.validMotive hE hT

/-! ### The types of the formers of joins and singletons -/

section Formers

variable {E : Env} {S : RuleSet}

/-- The type of the join is a type. -/
theorem KGDecl.joinType_typed : ∃ ℓ, HasType E S 1 [] KGDecl.joinType (Term.sort ℓ) := by
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have h₀ : HasType E S 1 [] (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) :=
    .sort .empty hl
  have h₁ : HasType E S 1 [sort (.succ (.param 0))] (sort (.succ (.param 0)))
      (sort (.succ (.succ (.param 0)))) := .sort (.ext h₀) hl
  have h₂ : HasType E S 1 [sort (.succ (.param 0)), sort (.succ (.param 0))]
      (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) := .sort (.ext h₁) hl
  exact ⟨_, .piF h₀ (.piF h₁ h₂)⟩

/-- The type of the singleton former is a type. -/
theorem KGDecl.singType_typed : ∃ ℓ, HasType E S 1 [] KGDecl.singType (Term.sort ℓ) := by
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have h₀ : HasType E S 1 [] (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) :=
    .sort .empty hl
  have hv : HasType E S 1 [sort (.succ (.param 0))] (bvar 0) (sort (.succ (.param 0))) :=
    .var (.ext h₀) .zero
  have h₂ : HasType E S 1 [bvar 0, sort (.succ (.param 0))]
      (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) := .sort (.ext hv) hl
  exact ⟨_, .piF h₀ (.piF hv h₂)⟩

/-- The type of the refinement former is a type. -/
theorem KGDecl.refType_typed : ∃ ℓ, HasType E S 1 [] KGDecl.refType (Term.sort ℓ) := by
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have h₀ : HasType E S 1 [] (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) :=
    .sort .empty hl
  have h₁ : HasType E S 1 [sort (.succ (.param 0))] (sort (.succ .zero))
      (sort (.succ (.succ .zero))) := .sort (.ext h₀) trivial
  have h₂ : HasType E S 1 [sort (.succ .zero), sort (.succ (.param 0))]
      (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) := .sort (.ext h₁) hl
  exact ⟨_, .piF h₀ (.piF h₁ h₂)⟩

/-- The type of Rule `Sing-E` is a type, by Rule `Sing-I` at the element. -/
theorem KGDecl.singEType_typed {k : KGDecl} (hs : E.KGSing S k.sing) :
    ∃ ℓ, HasType E S 1 [] k.singEType (Term.sort ℓ) := by
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  have h₀ : HasType E S 1 [] (sort (.succ (.param 0))) (sort (.succ (.succ (.param 0)))) :=
    .sort .empty hl
  have hA : HasType E S 1 [sort (.succ (.param 0))] (bvar 0) (sort (.succ (.param 0))) :=
    .var (.ext h₀) .zero
  have hΓ₂ : WfCtx E S 1 [bvar 0, sort (.succ (.param 0))] := .ext hA
  have hA₂ : HasType E S 1 [bvar 0, sort (.succ (.param 0))] (bvar 1) (sort (.succ (.param 0))) :=
    .var hΓ₂ (.succ .zero)
  have ha₂ : HasType E S 1 [bvar 0, sort (.succ (.param 0))] (bvar 0) (bvar 1) :=
    .var hΓ₂ .zero
  have hSg := HasType.mkSing_sort hs hl hA₂ ha₂
  have hΓ₃ : WfCtx E S 1 [mkSing k.sing (.param 0) (bvar 1) (bvar 0), bvar 0,
      sort (.succ (.param 0))] := .ext hSg
  have hA₃ : HasType E S 1 [mkSing k.sing (.param 0) (bvar 1) (bvar 0), bvar 0,
      sort (.succ (.param 0))] (bvar 2) (sort (.succ (.param 0))) := .var hΓ₃ (.succ (.succ .zero))
  have ha₃ : HasType E S 1 [mkSing k.sing (.param 0) (bvar 1) (bvar 0), bvar 0,
      sort (.succ (.param 0))] (bvar 1) (bvar 2) := .var hΓ₃ (.succ .zero)
  have hx₃ : HasType E S 1 [mkSing k.sing (.param 0) (bvar 1) (bvar 0), bvar 0,
      sort (.succ (.param 0))] (bvar 0) (mkSing k.sing (.param 0) (bvar 2) (bvar 1)) :=
    .var hΓ₃ .zero
  have hSg₃ := HasType.mkSing_sort hs hl hA₃ ha₃
  have hId := Derivable.idF hSg₃ hx₃ (Derivable.singI hs ha₃ hA₃)
  exact ⟨_, .piF h₀ (.piF hA (.piF hSg hId))⟩

/-- The type of Rule `Join-E` is a type, by Rule `Join-I` at the elements of the two
types. -/
theorem KGDecl.jcaseType_typed {k : KGDecl} (hj : E.KGJoin S k.join) :
    ∃ ℓ, HasType E S 1 [] k.jcaseType (Term.sort ℓ) := by
  have hl : (Level.param 0).WF 1 := Nat.zero_lt_one
  -- the universe of the types, `Sort (u+1)`, and the contexts of the binders
  let U₁ : Term := sort (.succ (.param 0))
  let PT : Term := pi (mkJoin k.join (.param 0) (bvar 1) (bvar 0)) (sort .zero)
  let J : Term := mkJoin k.join (.param 0) (bvar 2) (bvar 1)
  let H₁ : Term := pi (bvar 3) (app (bvar 2) (bvar 0))
  let H₂ : Term := pi (bvar 3) (app (bvar 3) (bvar 0))
  have h₀ : HasType E S 1 [] U₁ (sort (.succ (.succ (.param 0)))) := .sort .empty hl
  have hΓ₁ : WfCtx E S 1 [U₁] := .ext h₀
  have h₁ : HasType E S 1 [U₁] U₁ (sort (.succ (.succ (.param 0)))) := .sort hΓ₁ hl
  have hΓ₂ : WfCtx E S 1 [U₁, U₁] := .ext h₁
  -- the motive's type
  have hJ₂ : HasType E S 1 [U₁, U₁] (mkJoin k.join (.param 0) (bvar 1) (bvar 0)) U₁ :=
    HasType.mkJoin_sort hj hl (.var hΓ₂ (.succ .zero)) (.var hΓ₂ .zero)
  have hPT : HasType E S 1 [U₁, U₁] PT _ := .piF hJ₂ (.sort (.ext hJ₂) trivial)
  have hΓ₃ : WfCtx E S 1 [PT, U₁, U₁] := .ext hPT
  -- the type of the major premise
  have hJ : HasType E S 1 [PT, U₁, U₁] J U₁ :=
    HasType.mkJoin_sort hj hl (.var hΓ₃ (.succ (.succ .zero))) (.var hΓ₃ (.succ .zero))
  have hΓ₄ : WfCtx E S 1 [J, PT, U₁, U₁] := .ext hJ
  -- the minor premise of the first type
  have hT₁ : HasType E S 1 [J, PT, U₁, U₁] (bvar 3) U₁ := .var hΓ₄ (.succ (.succ (.succ .zero)))
  have hΓ₄' : WfCtx E S 1 [bvar 3, J, PT, U₁, U₁] := .ext hT₁
  have hP₄ : HasType E S 1 [bvar 3, J, PT, U₁, U₁] (bvar 2)
      (pi (mkJoin k.join (.param 0) (bvar 4) (bvar 3)) (sort .zero)) :=
    .var hΓ₄' (.succ (.succ .zero))
  have hA₄ : HasType E S 1 [bvar 3, J, PT, U₁, U₁] (bvar 4) U₁ :=
    .var hΓ₄' (.succ (.succ (.succ (.succ .zero))))
  have hB₄ : HasType E S 1 [bvar 3, J, PT, U₁, U₁] (bvar 3) U₁ :=
    .var hΓ₄' (.succ (.succ (.succ .zero)))
  have hx₄ : HasType E S 1 [bvar 3, J, PT, U₁, U₁] (bvar 0)
      (mkJoin k.join (.param 0) (bvar 4) (bvar 3)) :=
    (Derivable.var hΓ₄' .zero).sub (.subJoinI hj hA₄ hB₄ (Or.inl rfl))
      (HasType.mkJoin_sort hj hl hA₄ hB₄)
  have hH₁ : HasType E S 1 [J, PT, U₁, U₁] H₁ _ := .piF hT₁ (.piE hP₄ hx₄)
  have hΓ₅ : WfCtx E S 1 [H₁, J, PT, U₁, U₁] := .ext hH₁
  -- the minor premise of the second type
  have hT₂ : HasType E S 1 [H₁, J, PT, U₁, U₁] (bvar 3) U₁ :=
    .var hΓ₅ (.succ (.succ (.succ .zero)))
  have hΓ₅' : WfCtx E S 1 [bvar 3, H₁, J, PT, U₁, U₁] := .ext hT₂
  have hP₅ : HasType E S 1 [bvar 3, H₁, J, PT, U₁, U₁] (bvar 3)
      (pi (mkJoin k.join (.param 0) (bvar 5) (bvar 4)) (sort .zero)) :=
    .var hΓ₅' (.succ (.succ (.succ .zero)))
  have hA₅ : HasType E S 1 [bvar 3, H₁, J, PT, U₁, U₁] (bvar 5) U₁ :=
    .var hΓ₅' (.succ (.succ (.succ (.succ (.succ .zero)))))
  have hB₅ : HasType E S 1 [bvar 3, H₁, J, PT, U₁, U₁] (bvar 4) U₁ :=
    .var hΓ₅' (.succ (.succ (.succ (.succ .zero))))
  have hx₅ : HasType E S 1 [bvar 3, H₁, J, PT, U₁, U₁] (bvar 0)
      (mkJoin k.join (.param 0) (bvar 5) (bvar 4)) :=
    (Derivable.var hΓ₅' .zero).sub (.subJoinI hj hA₅ hB₅ (Or.inr rfl))
      (HasType.mkJoin_sort hj hl hA₅ hB₅)
  have hH₂ : HasType E S 1 [H₁, J, PT, U₁, U₁] H₂ _ := .piF hT₂ (.piE hP₅ hx₅)
  have hΓ₆ : WfCtx E S 1 [H₂, H₁, J, PT, U₁, U₁] := .ext hH₂
  -- the conclusion, the motive at the major premise
  have hP₆ : HasType E S 1 [H₂, H₁, J, PT, U₁, U₁] (bvar 3)
      (pi (mkJoin k.join (.param 0) (bvar 5) (bvar 4)) (sort .zero)) :=
    .var hΓ₆ (.succ (.succ (.succ .zero)))
  have ht₆ : HasType E S 1 [H₂, H₁, J, PT, U₁, U₁] (bvar 2)
      (mkJoin k.join (.param 0) (bvar 5) (bvar 4)) :=
    .var hΓ₆ (.succ (.succ .zero))
  exact ⟨_, .piF h₀ (.piF h₁ (.piF hPT (.piF hJ (.piF hH₁ (.piF hH₂ (.piE hP₆ ht₆))))))⟩

end Formers

/-- The declared types of a well-formed environment are types, over the environment itself. -/
theorem Env.WF.typedDecls {E : Env} (h : E.WF) : E.TypedDecls E.rules := by
  induction h with
  | empty => intro c n A hc; simp [Env.type?, Env.find?] at hc
  | ax _ _ hA ih =>
    intro c' n' A' hc
    rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · obtain ⟨ℓ, h⟩ := ih _ _ _ hc
      exact ⟨ℓ, h.env_weakening⟩
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx
      cases hx
      exact ⟨_, hA.env_weakening⟩
  | defn _ _ hA _ ih =>
    intro c' n' A' hc
    rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · obtain ⟨ℓ, h⟩ := ih _ _ _ hc
      exact ⟨ℓ, h.env_weakening⟩
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx
      cases hx
      exact ⟨_, hA.env_weakening⟩
  | ind hW hfresh hdist hadm ih =>
    rename_i E₀ d
    intro c' n' A' hc
    rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · obtain ⟨ℓ, h⟩ := ih _ _ _ hc
      exact ⟨ℓ, h.env_weakening⟩
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx with h₁ h₂
      · cases hx
        obtain ⟨ℓ, h⟩ := hadm.family
        exact ⟨ℓ, h.env_weakening⟩
      · cases hx
        exact IndDecl.recType_sort hW.closedTypes hfresh hdist hadm.family hadm.ctors
      · obtain ⟨k, hk, hkx⟩ := Option.map_eq_some_iff.mp hx
        cases hkx
        obtain ⟨ℓF, hF⟩ := hadm.family
        have hD : (d.withFamily E₀).type? d.name = some (d.nlevels, d.familyType) := by
          unfold Env.type? IndDecl.withFamily
          rw [Env.find?_append_singleton_new (hfresh _ (by simp [IndDecl.names]))
            (by simp [Decl.names])]
          simp [Decl.typeOf?]
        obtain ⟨ℓ, h⟩ := (hadm.ctors k (List.mem_of_find?_eq_some hk)).ctorType_sort
          (IndDecl.withFamily_closedTypes hW.closedTypes (hF.closed hW.closedTypes).1) hD
          hF.levelWF.1
        obtain ⟨ℓ', h'⟩ := HasType.pis (HasType.wfCtx h) h
        refine ⟨ℓ', h'.mono ?_ ?_ Env.withFamily_kgLe⟩
        · intro c x hcx
          rcases Env.type?_append_singleton hcx with hcx | ⟨hf, -, hx'⟩
          · exact Env.type?_append hcx
          · simp only [Decl.typeOf?] at hx'
            split_ifs at hx' with hD
            cases hx'
            subst hD
            unfold Env.type?
            rw [Env.find?_append_singleton_new hf (by simp [Decl.names, IndDecl.names])]
            simp [Decl.typeOf?]
        · intro t u hR
          rcases hR with ⟨c, ls, body, hb, hcl, ht, hu⟩ | ⟨d', hin, hcl, hdist', hι⟩
          · rcases Env.body?_append_singleton hb with hb | ⟨-, -, hb⟩
            · exact Or.inl ⟨c, ls, body, Env.body?_append hb, hcl, ht, hu⟩
            · simp [Decl.bodyOf?] at hb
          · exact Or.inr ⟨d', ⟨Env.find?_ind_of_withFamily hin.1,
              Env.find?_ind_of_withFamily hin.2.1,
              fun c hc ↦ Env.find?_ind_of_withFamily (hin.2.2 c hc)⟩, hcl, hdist', hι⟩
  | kg _ hfresh hk ih =>
    intro c' n' A' hc
    rcases Env.type?_append_singleton hc with hc | ⟨-, -, hx⟩
    · obtain ⟨ℓ, h⟩ := ih _ _ _ hc
      exact ⟨ℓ, h.env_weakening⟩
    · simp only [Decl.typeOf?] at hx
      split_ifs at hx with h₁ h₂ h₃
      · cases hx
        exact ⟨_, .sort .empty trivial⟩
      · cases hx
        exact ⟨_, .sort .empty trivial⟩
      · cases hx
        exact ⟨_, HasType.const_set .empty (Env.type?_kg_class hfresh (hk.resType c' h₃))⟩
      · cases hx
        exact KGDecl.joinType_typed
      · cases hx
        exact KGDecl.singType_typed
      · cases hx
        exact KGDecl.refType_typed
      · cases hx
        exact KGDecl.jcaseType_typed (Env.kgJoin_append hfresh hk)
      · cases hx
        exact KGDecl.singEType_typed (Env.kgSing_append hfresh hk)

/-- Validity over a well-formed environment. -/
theorem HasType.valid_of_wf (hW : E.WF) {Γ : Ctx} {a A : Term}
    (h : HasType E E.rules U Γ a A) : ∃ ℓ, HasType E E.rules U Γ A (Term.sort ℓ) :=
  h.valid hW.closedTypes hW.typedDecls

end Eigenius
