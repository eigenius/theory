module

public import EigeniusTheory.Checking.TypedReducts
public import EigeniusTheory.Checking.EnvShape
public import EigeniusTheory.TypeTheory.KRecords

/-!
# Graph types in the type checker

Chapter 6, Section 6.7 (`prop:checking-kg`).

The types of Chapter 5 that the procedure reads are constants of a class system applied to
arguments: classes and `Entity`, joins `mkJoin`, and singletons `mkSing`. A constant of a class
system has no rules over the annotated environment and over the environment it annotates
(`Env.AnnotatedBy.arity_kg`). So the reducts of such a spine are spines of the same constant
(`RuleSet.RedStar.mkApp_const_none`), the spine is a weak-head normal form in the sense of
`Rigid` (`RuleSet.Rigid.mkApp_const_none`), it is joinable with no `Π`-type
(`RuleSet.DefEq.pi_ne_mkApp_const`), and a weak-head normal form joinable with it is a spine of
the same constant with joinable arguments (`RuleSet.Whnf.eq_mkApp_const`).

The components of a join or a singleton that is a type of K₁ are typed as the rules of
Chapter 5 type them (`Inf.join_inv`, `Inf.sing_inv`): an annotation at the head of the spine
reads its type through subsumption into the `Π`-type of the head (`Inf.head_const`,
`Inf.app_strip`), and the domains of the type of the former are those of the declared type.

Record types and refinements are read the same way. The refined type of a refinement that is a
type is a type of its universe (`Inf.ref_inv`), so the type under an iterated refinement is a
type whose erasure is the refined type (`KType.unRefs`); a type that is not an annotation and
erases to a record type is a record type whose fields erase to the fields
(`KType.mkRecTy_of_erase`); and a type definitionally equal to a record type is definitionally
equal to a typed record type (`KType.recTy_of_defEq`, the typed reduct of
`lem:checking-typed-reducts` for `Rec-F`). Definitionally equal record types have equivalent
levels and the same labels (`RuleSet.DefEq.isRecTy_inj`), and the renaming of a field type along
an embedding of labels respects definitional equality (`RuleSet.DefEq.rename_embedRen`).

Narrowing along `Rec-Sub` (`KType.recTel_narrow`): for record types `fs` and `fs'` of a context,
a field type of `fs'`, renamed along the embedding of the labels, has the erasure of a type over
the telescope of `fs`, once the labels of the earlier fields of `fs'` are labels of `fs` and
their types are above the types of the fields of `fs` with the same labels. The fields of `fs'`
are instantiated by the annotated variables of the telescope
(`SubK.recTel_annVars_prefix`, the form of `SubK.recTel_annVars` for a prefix of the fields, and
`KType.recTel_inst`). It gives soundness, completeness, and termination of `A-Rec-Sub` without a
hypothesis.

A type definitionally equal to a refinement is definitionally equal to a refinement whose
refined type and class are typed as `Inf.ref_inv` types them, at an equivalent level
(`KType.ref_of_defEq`, with `Chk.recTy_of_defEq` for a type checked against a universe), the
typed reduct of `lem:checking-typed-reducts` for the refinements that `A-Ref-Sub` reads layer
by layer.
-/

@[expose] public section

namespace Eigenius

open Term

variable {U : Nat} {k1 : Bool}

/-! ### Constants without rules -/

/-- A constant of a class system of the annotated environment has no rules over the environment
it annotates. -/
theorem Env.AnnotatedBy.arity_kg {E' E : Env} (h₀ : E'.AnnotatedBy E) {c : Name} {k : KGDecl}
    (h : E'.find? c = some (.kg k)) : E.rules.arity c = none := by
  rcases Env.Annotates.find?_corr h₀.ann c with ⟨h', -⟩ | ⟨d', d, h', hd, hann⟩
  · rw [h] at h'; cases h'
  · rw [h] at h'
    cases h'
    cases hann
    exact Env.arity_kg hd

theorem List.forall₂_concat {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {a : α} {b : β},
      List.Forall₂ R l₁ l₂ → R a b → List.Forall₂ R (l₁ ++ [a]) (l₂ ++ [b])
  | _, _, _, _, .nil, h => .cons h .nil
  | _, _, _, _, .cons h₁ h₂, h => .cons h₁ (List.forall₂_concat h₂ h)

namespace RuleSet

variable {S : RuleSet}

/-- A step of a spine of a constant without rules steps an argument. -/
theorem Red.mkApp_const_none {c : Name} {ls : List Level} (hc : S.arity c = none) :
    ∀ {as : List Term} {v : Term}, S.Red (Term.mkApp (Term.const c ls) as) v →
      ∃ as', v = Term.mkApp (Term.const c ls) as' ∧ List.Forall₂ S.RedStar as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro v h
    cases h with
    | rule hR =>
      obtain ⟨c', ls', args, he, har⟩ := S.shape hR
      obtain ⟨rfl, -, rfl⟩ := mkApp_const_inj (args := []) he
      rw [hc] at har; cases har
  | append_singleton as a ih =>
    intro v h
    rw [mkApp_concat] at h
    generalize hf : Term.mkApp (Term.const c ls) as = f at h
    cases h with
    | beta => exact absurd hf mkApp_const_ne_lam
    | rule hR =>
      obtain ⟨c', ls', args, he, har⟩ := S.shape hR
      rw [← hf, ← mkApp_concat] at he
      obtain ⟨rfl, -, -⟩ := mkApp_const_inj he
      rw [hc] at har; cases har
    | app₁ h =>
      subst hf
      obtain ⟨as', rfl, has⟩ := ih h
      exact ⟨as' ++ [a], (mkApp_concat _ _ _).symm,
        Eigenius.List.forall₂_concat has .refl⟩
    | app₂ h =>
      subst hf
      exact ⟨as ++ [_], (mkApp_concat _ _ _).symm,
        Eigenius.List.forall₂_concat (List.forall₂_refl' (fun _ ↦ .refl) as) (.single h)⟩

end RuleSet

theorem List.forall₂_append_singleton_left {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {a : α} {m : List β}, List.Forall₂ R (l ++ [a]) m →
      ∃ m' b, m = m' ++ [b] ∧ List.Forall₂ R l m' ∧ R a b
  | [], _, _, .cons h .nil => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, _, .cons h₁ h₂ => by
    obtain ⟨m', b, rfl, hm', hb⟩ := List.forall₂_append_singleton_left h₂
    exact ⟨_ :: m', b, rfl, .cons h₁ hm', hb⟩

theorem List.forall₂_append_singleton_right {α β : Type} {R : α → β → Prop} {l : List α}
    {m : List β} {b : β} (h : List.Forall₂ R l (m ++ [b])) :
    ∃ l' a, l = l' ++ [a] ∧ List.Forall₂ R l' m ∧ R a b := by
  obtain ⟨l', a, rfl, h', ha⟩ := List.forall₂_append_singleton_left (R := flip R) h.flip
  exact ⟨l', a, rfl, h'.flip, ha⟩

theorem List.forall₂_trans' {α : Type} {R : α → α → Prop} (hR : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l₁ l₂ l₃ : List α}, List.Forall₂ R l₁ l₂ → List.Forall₂ R l₂ l₃ → List.Forall₂ R l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ h₂, .cons h₃ h₄ => .cons (hR _ _ _ h₁ h₃) (List.forall₂_trans' hR h₂ h₄)

namespace RuleSet

variable {S : RuleSet}

/-- The reducts of a spine of a constant without rules are spines of the constant, with reduced
arguments. -/
theorem RedStar.mkApp_const_none {c : Name} {ls : List Level} (hc : S.arity c = none)
    {as : List Term} {v : Term} (h : S.RedStar (Term.mkApp (Term.const c ls) as) v) :
    ∃ as', v = Term.mkApp (Term.const c ls) as' ∧ List.Forall₂ S.RedStar as as' := by
  induction h with
  | refl => exact ⟨as, rfl, List.forall₂_refl' (fun _ ↦ .refl) as⟩
  | tail _ hs ih =>
    obtain ⟨as', rfl, h₁⟩ := ih
    obtain ⟨as'', rfl, h₂⟩ := Red.mkApp_const_none hc hs
    exact ⟨as'', rfl, Eigenius.List.forall₂_trans' (fun _ _ _ h h' ↦ h.trans h') h₁ h₂⟩

theorem RedStar.mkApp_args {f f' : Term} (hf : S.RedStar f f') :
    ∀ {as as' : List Term}, List.Forall₂ S.RedStar as as' →
      S.RedStar (Term.mkApp f as) (Term.mkApp f' as')
  | _, _, .nil => hf
  | _, _, .cons ha has => RedStar.mkApp_args (RedStar.app hf ha) has

/-- A spine of a constant without rules is joinable with no `Π`-type. -/
theorem DefEq.pi_ne_mkApp_const {c : Name} {ls : List Level} {as : List Term} {A B : Term}
    (hc : S.arity c = none) : ¬ S.DefEq (Term.pi A B) (Term.mkApp (Term.const c ls) as) :=
  DefEq.ne_of_head_ne (hd := .pi) rfl (head?_mkApp_const c ls as) (by simp) nofun
    (fun _ h ↦ by cases h; exact hc)

end RuleSet

theorem Term.LEquiv.mkApp {f f' : Term} (hf : LEquiv f f') :
    ∀ {as as' : List Term}, List.Forall₂ LEquiv as as' →
      LEquiv (Term.mkApp f as) (Term.mkApp f' as')
  | _, _, .nil => hf
  | _, _, .cons ha has => LEquiv.mkApp (.app hf ha) has

theorem Term.LEquiv.mkApp_const_inv_right {c : Name} {ls : List Level} :
    ∀ {as : List Term} {u : Term}, LEquiv u (Term.mkApp (Term.const c ls) as) →
      ∃ ls' as', u = Term.mkApp (Term.const c ls') as' ∧ Pointwise (· ≈ ·) ls' ls ∧
        List.Forall₂ LEquiv as' as := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro u h
    cases h with
    | const _ h => exact ⟨_, [], rfl, h, .nil⟩
  | append_singleton as a ih =>
    intro u h
    rw [Term.mkApp_concat] at h
    cases h with
    | app hf ha =>
      obtain ⟨ls', as', rfl, hls, has⟩ := ih hf
      exact ⟨ls', as' ++ [_], (Term.mkApp_concat _ _ _).symm, hls,
        Eigenius.List.forall₂_concat has ha⟩

namespace RuleSet

variable {S : RuleSet}

/-- A weak-head normal form joinable with a spine of a constant without rules is a spine of the
constant, with equivalent levels and joinable arguments. -/
theorem Whnf.eq_mkApp_const (hW : S.WHShape) {c : Name} {ls : List Level}
    (hc : S.arity c = none) : ∀ {as : List Term} {w : Term}, S.Whnf w →
      S.DefEq w (Term.mkApp (Term.const c ls) as) →
      ∃ ls' as', w = Term.mkApp (Term.const c ls') as' ∧ Pointwise (· ≈ ·) ls' ls ∧
        List.Forall₂ S.DefEq as' as := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro w hw h
    obtain ⟨w', s', hww', hss', hle⟩ := h
    obtain ⟨as₁, rfl, has₁⟩ := RedStar.mkApp_const_none hc (as := []) hss'
    cases has₁
    obtain ⟨ls', as', rfl, hls, has'⟩ := LEquiv.mkApp_const_inv_right (as := []) hle
    cases has'
    obtain ⟨hf, -, he, -⟩ := Whnf.rigid hW hw _ hww'
    obtain ⟨c₀, ls₀, rfl⟩ : ∃ c₀ ls₀, w = Term.const c₀ ls₀ := by
      cases w <;> simp [formIdx] at hf ⊢
    exact ⟨ls', [], (he rfl).symm, hls, .nil⟩
  | append_singleton as a ih =>
    intro w hw h
    obtain ⟨w', s', hww', hss', hle⟩ := h
    obtain ⟨as₁, rfl, has₁⟩ := RedStar.mkApp_const_none hc hss'
    obtain ⟨sinit, sa, rfl, hinit, hsa⟩ := Eigenius.List.forall₂_append_singleton_left has₁
    obtain ⟨ls', wargs, rfl, hls, hw'⟩ := LEquiv.mkApp_const_inv_right hle
    obtain ⟨winit, wa, rfl, hwinit, hwa⟩ := Eigenius.List.forall₂_append_singleton_right hw'
    obtain ⟨hf, -, -, hcomps⟩ := Whnf.rigid hW hw _ hww'
    rw [Term.mkApp_concat] at hf hcomps
    obtain ⟨f, b, rfl⟩ : ∃ f b, w = Term.app f b := by
      cases w <;> simp [formIdx] at hf ⊢
    obtain ⟨hff, hbb⟩ : S.RedStar f (Term.mkApp (Term.const c ls') winit) ∧ S.RedStar b wa := by
      cases hcomps with
      | cons h₁ h₂ => cases h₂ with | cons h₃ _ => exact ⟨h₁, h₃⟩
    have hfw : S.Whnf f := fun u hu ↦ hw _ (.app hu)
    have hfd : S.DefEq f (Term.mkApp (Term.const c ls) as) :=
      ⟨_, _, hff, RedStar.mkApp_args .refl hinit, LEquiv.mkApp (.const c hls) hwinit⟩
    obtain ⟨ls'', finit, rfl, hls'', hfinit⟩ := ih hfw hfd
    exact ⟨ls'', finit ++ [b], (mkApp_concat _ _ _).symm, hls'',
      Eigenius.List.forall₂_concat hfinit ⟨_, _, hbb, hsa, hwa⟩⟩

end RuleSet

/-! ### The components of joins and singletons -/

section Inversion

variable {E : Env} {S : RuleSet}

/-- The constant at the head of a spine under annotations infers a type below the type of the
annotated head, when that type is a `Π`-type wherever the head is annotated. -/
theorem Inf.head_const (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {c : Name} {ls : List Level} : ∀ {t T : Term}, Inf E S U k1 Γ t T → t.erase = Term.const c ls →
      (∀ a V, t = ann a V → ∃ A B, S.DefEq T (Term.pi A B) ∧ KType E S U k1 Γ (Term.pi A B)) →
      ∃ T₀, Inf E S U k1 Γ (Term.const c ls) T₀ ∧ SubK E S U k1 Γ T₀ T := by
  intro t
  induction t with
  | const c' ls' =>
    intro T h he _
    cases he
    exact ⟨T, h, .subConv (RuleSet.DefEq.refl _)⟩
  | ann a V iha _ =>
    intro T h he hT
    simp only [erase] at he
    obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv h
    obtain ⟨A, B, hVpi, hpi⟩ := hT _ _ rfl
    cases hchk with
    | chkSub _ _ hinf hsub =>
      obtain ⟨A₁, B₁, hT₁, hpi₁, -, -⟩ := SubK.pi_inv_right hS hL hsub hVpi hpi
      obtain ⟨T₀, hc, hsub₀⟩ := iha hinf he fun _ _ _ ↦ ⟨A₁, B₁, hT₁, hpi₁⟩
      exact ⟨T₀, hc, hsub₀.trans hE hS hL hsub⟩
    | chkLam => simp [erase] at he
    | chkPair => simp [erase] at he
    | chkRefl => simp [erase] at he
    | chkSing _ _ _ hCs hs =>
      exact absurd (hVpi.symm.trans hS hL hCs)
        (RuleSet.DefEq.pi_ne_mkApp_const (as := [_, _]) hs.arity)
    | chkJoin _ _ _ hCj hj =>
      exact absurd (hVpi.symm.trans hS hL hCj)
        (RuleSet.DefEq.pi_ne_mkApp_const (as := [_, _]) hj.arity)
    | chkRvalEmpty => simp [erase] at he
    | chkRvalConsHit => simp [erase] at he
    | chkRvalConsExtra => simp [erase] at he
    | chkClassMem _ _ _ hCc hc =>
      exact absurd (hVpi.symm.trans hS hL hCc)
        (RuleSet.DefEq.pi_ne_mkApp_const (as := []) hc.kgCls.arity)
  | _ => intro T _ he; simp [erase] at he

/-- The application at the head of a term under annotations: its function infers a `Π`-type,
its argument checks against the domain, and its type lies below the type of the term, when that
type is a `Π`-type wherever the term is annotated. -/
theorem Inf.app_strip (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {f₀ a₀ : Term} :
    ∀ {t T : Term}, Inf E S U k1 Γ t T → t.erase = Term.app f₀ a₀ →
      (∀ a V, t = ann a V → ∃ A B, S.DefEq T (Term.pi A B) ∧ KType E S U k1 Γ (Term.pi A B)) →
      ∃ f a C A B, f.erase = f₀ ∧ a.erase = a₀ ∧ Inf E S U k1 Γ f C ∧
        S.DefEq C (Term.pi A B) ∧ KType E S U k1 Γ (Term.pi A B) ∧ Chk E S U k1 Γ a A ∧
        SubK E S U k1 Γ (B.inst (ann a A)) T := by
  intro t
  induction t with
  | app f a _ _ =>
    intro T h he _
    simp only [erase, app.injEq] at he
    obtain ⟨C, A, B, ℓ, hf, hCpi, hpi, ha, rfl⟩ := Inf.app_inv h
    exact ⟨f, a, C, A, B, he.1, he.2, hf, hCpi, (Inf.pi_inv hpi).2.2, ha,
      .subConv (RuleSet.DefEq.refl _)⟩
  | ann a V iha _ =>
    intro T h he hT
    simp only [erase] at he
    obtain ⟨rfl, hchk, -⟩ := Inf.ann_inv h
    obtain ⟨A, B, hVpi, hpi⟩ := hT _ _ rfl
    cases hchk with
    | chkSub _ _ hinf hsub =>
      obtain ⟨A₁, B₁, hT₁, hpi₁, -, -⟩ := SubK.pi_inv_right hS hL hsub hVpi hpi
      obtain ⟨f, a', C, A', B', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
        iha hinf he fun _ _ _ ↦ ⟨A₁, B₁, hT₁, hpi₁⟩
      exact ⟨f, a', C, A', B', h₁, h₂, h₃, h₄, h₅, h₆, h₇.trans hE hS hL hsub⟩
    | chkLam => simp [erase] at he
    | chkPair => simp [erase] at he
    | chkRefl => simp [erase] at he
    | chkSing _ _ _ hCs hs =>
      exact absurd (hVpi.symm.trans hS hL hCs)
        (RuleSet.DefEq.pi_ne_mkApp_const (as := [_, _]) hs.arity)
    | chkJoin _ _ _ hCj hj =>
      exact absurd (hVpi.symm.trans hS hL hCj)
        (RuleSet.DefEq.pi_ne_mkApp_const (as := [_, _]) hj.arity)
    | chkRvalEmpty => simp [erase] at he
    | chkRvalConsHit => simp [erase] at he
    | chkRvalConsExtra => simp [erase] at he
    | chkClassMem _ _ _ hCc hc =>
      exact absurd (hVpi.symm.trans hS hL hCc)
        (RuleSet.DefEq.pi_ne_mkApp_const (as := []) hc.kgCls.arity)
  | _ => intro T _ he; simp [erase] at he


/-- The components of a join that is a typed term and not an annotation are types of the join's
universe, and its level is well formed. -/
theorem Inf.join_inv (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {X D : Term} (hX : Inf E S U k1 Γ X D) (hna : ∀ a V, X ≠ ann a V) {j : Name} {l : Level}
    {T₁ T₂ : Term} (he : X.erase = mkJoin j l T₁ T₂) (hj : E.KGJoin S j) :
    ∃ A' B', A'.erase = T₁ ∧ B'.erase = T₂ ∧ Chk E S U k1 Γ A' (Term.sort (.succ l)) ∧
      Chk E S U k1 Γ B' (Term.sort (.succ l)) ∧ l.WF U := by
  cases X with
  | app F B' =>
    simp only [erase, mkJoin, app.injEq] at he
    obtain ⟨C, A₀, B₀, ℓ, hF, hCpi, hpi₀, hB', -⟩ := Inf.app_inv hX
    have hK₀ := (Inf.pi_inv hpi₀).2.2
    obtain ⟨G, A', C', A₁, B₁, hGe, hA'e, hG, hC'pi, hK₁, hA', hsub₁⟩ :=
      Inf.app_strip hE hS hL hF he.1 fun _ _ _ ↦ ⟨A₀, B₀, hCpi, hK₀⟩
    obtain ⟨T₀, hc, hsub₀⟩ := Inf.head_const hE hS hL hG hGe fun _ _ _ ↦ ⟨A₁, B₁, hC'pi, hK₁⟩
    obtain ⟨n, A, htype, -, hls, rfl⟩ := Inf.const_inv hc
    rw [hj.type?] at htype
    cases htype
    have hl : l.WF U := hls l (List.mem_singleton_self l)
    have hT₀ : KGDecl.joinType.instL [l] = Term.pi (Term.sort (.succ l))
        (Term.pi (Term.sort (.succ l)) (Term.sort (.succ l))) := by
      simp [KGDecl.joinType, instL, Level.inst]
    rw [hT₀] at hsub₀
    obtain ⟨A₂, B₂, hT₀pi, -, hA₂, hB₂⟩ := SubK.pi_inv_right hS hL hsub₀ hC'pi hK₁
    obtain ⟨hSA₂, hSB₂⟩ := RuleSet.DefEq.pi_inj hT₀pi
    have hsort : KType E S U k1 Γ (Term.sort (.succ l)) := KType.sort hl
    have hX₁ := SubK.subst₀ hE hB₂ (Chk.inf_ann hA')
    obtain ⟨A₄, B₄, hX₁pi, -, hA₄, -⟩ :=
      SubK.pi_inv_right hS hL (hX₁.trans hE hS hL hsub₁) hCpi hK₀
    obtain ⟨hSA₄, -⟩ := RuleSet.DefEq.pi_inj
      ((RuleSet.DefEq.inst hSB₂ (RuleSet.DefEq.refl (ann A' A₁)) 0).trans hS hL hX₁pi)
    exact ⟨A', B', hA'e, he.2,
      Chk.conv' hS hL hA' (hA₂.symm.trans hS hL hSA₂.symm) hsort,
      Chk.conv' hS hL hB' (hA₄.symm.trans hS hL hSA₄.symm) hsort, hl⟩
  | ann a V => exact absurd rfl (hna a V)
  | _ => simp [erase, mkJoin] at he

/-- The components of a singleton that is a typed term and not an annotation: a type of the
singleton's universe and an element of it, at a well-formed level. -/
theorem Inf.sing_inv (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {X D : Term} (hX : Inf E S U k1 Γ X D) (hna : ∀ a V, X ≠ ann a V) {s : Name} {l : Level}
    {T b : Term} (he : X.erase = mkSing s l T b) (hs : E.KGSing S s) :
    ∃ T' b', T'.erase = T ∧ b'.erase = b ∧ Chk E S U k1 Γ T' (Term.sort (.succ l)) ∧
      Chk E S U k1 Γ b' T' ∧ l.WF U := by
  cases X with
  | app F B' =>
    simp only [erase, mkSing, app.injEq] at he
    obtain ⟨C, A₀, B₀, ℓ, hF, hCpi, hpi₀, hB', -⟩ := Inf.app_inv hX
    have hK₀ := (Inf.pi_inv hpi₀).2.2
    obtain ⟨G, A', C', A₁, B₁, hGe, hA'e, hG, hC'pi, hK₁, hA', hsub₁⟩ :=
      Inf.app_strip hE hS hL hF he.1 fun _ _ _ ↦ ⟨A₀, B₀, hCpi, hK₀⟩
    obtain ⟨T₀, hc, hsub₀⟩ := Inf.head_const hE hS hL hG hGe fun _ _ _ ↦ ⟨A₁, B₁, hC'pi, hK₁⟩
    obtain ⟨n, A, htype, -, hls, rfl⟩ := Inf.const_inv hc
    rw [hs.type?] at htype
    cases htype
    have hl : l.WF U := hls l (List.mem_singleton_self l)
    have hT₀ : KGDecl.singType.instL [l] = Term.pi (Term.sort (.succ l))
        (Term.pi (bvar 0) (Term.sort (.succ l))) := by
      simp [KGDecl.singType, instL, Level.inst]
    rw [hT₀] at hsub₀
    obtain ⟨A₂, B₂, hT₀pi, -, hA₂, hB₂⟩ := SubK.pi_inv_right hS hL hsub₀ hC'pi hK₁
    obtain ⟨hSA₂, hSB₂⟩ := RuleSet.DefEq.pi_inj hT₀pi
    have hsort : KType E S U k1 Γ (Term.sort (.succ l)) := KType.sort hl
    have hA'S : Chk E S U k1 Γ A' (Term.sort (.succ l)) :=
      Chk.conv' hS hL hA' (hA₂.symm.trans hS hL hSA₂.symm) hsort
    have hX₁ := SubK.subst₀ hE hB₂ (Chk.inf_ann hA')
    obtain ⟨A₄, B₄, hX₁pi, -, hA₄, -⟩ :=
      SubK.pi_inv_right hS hL (hX₁.trans hE hS hL hsub₁) hCpi hK₀
    have hinst : (Term.pi (bvar 0) (Term.sort (.succ l))).inst (ann A' A₁) =
        Term.pi (ann A' A₁) (Term.sort (.succ l)) := by
      simp [inst]
    have h₄ := (RuleSet.DefEq.inst hSB₂ (RuleSet.DefEq.refl (ann A' A₁)) 0).trans hS hL hX₁pi
    rw [hinst] at h₄
    obtain ⟨hSA₄, -⟩ := RuleSet.DefEq.pi_inj h₄
    have hA₀ : S.DefEq A₀ A' := (hA₄.symm.trans hS hL hSA₄.symm).trans hS hL
      (RuleSet.DefEq.of_erase_eq rfl)
    exact ⟨A', B', hA'e, he.2, hA'S,
      Chk.conv' hS hL hB' hA₀ (Chk.ktype_of_sort hS hL hA'S (RuleSet.DefEq.refl _) hl), hl⟩
  | ann a V => exact absurd rfl (hna a V)
  | _ => simp [erase, mkSing] at he

/-- The components of a refinement that is a typed term and not an annotation: the refined type
is a type of the refinement's universe, the class is a type in `Sort 1`, and the level is well
formed. -/
theorem Inf.ref_inv (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {X D : Term} (hX : Inf E S U k1 Γ X D) (hna : ∀ a V, X ≠ ann a V) {r : Name} {l : Level}
    {T C : Term} (he : X.erase = mkRef r l T C) (hr : E.KGRef S r) :
    ∃ A' C', A'.erase = T ∧ C'.erase = C ∧ Chk E S U k1 Γ A' (Term.sort (.succ l)) ∧
      Chk E S U k1 Γ C' (Term.sort (.succ .zero)) ∧ l.WF U := by
  cases X with
  | app F B' =>
    simp only [erase, mkRef, app.injEq] at he
    obtain ⟨C₀, A₀, B₀, ℓ, hF, hCpi, hpi₀, hB', -⟩ := Inf.app_inv hX
    have hK₀ := (Inf.pi_inv hpi₀).2.2
    obtain ⟨G, A', C', A₁, B₁, hGe, hA'e, hG, hC'pi, hK₁, hA', hsub₁⟩ :=
      Inf.app_strip hE hS hL hF he.1 fun _ _ _ ↦ ⟨A₀, B₀, hCpi, hK₀⟩
    obtain ⟨T₀, hc, hsub₀⟩ := Inf.head_const hE hS hL hG hGe fun _ _ _ ↦ ⟨A₁, B₁, hC'pi, hK₁⟩
    obtain ⟨n, A, htype, -, hls, rfl⟩ := Inf.const_inv hc
    rw [hr.type?] at htype
    cases htype
    have hl : l.WF U := hls l (List.mem_singleton_self l)
    have hT₀ : KGDecl.refType.instL [l] = Term.pi (Term.sort (.succ l))
        (Term.pi (Term.sort (.succ .zero)) (Term.sort (.succ l))) := by
      simp [KGDecl.refType, instL, Level.inst]
    rw [hT₀] at hsub₀
    obtain ⟨A₂, B₂, hT₀pi, -, hA₂, hB₂⟩ := SubK.pi_inv_right hS hL hsub₀ hC'pi hK₁
    obtain ⟨hSA₂, hSB₂⟩ := RuleSet.DefEq.pi_inj hT₀pi
    have hX₁ := SubK.subst₀ hE hB₂ (Chk.inf_ann hA')
    obtain ⟨A₄, B₄, hX₁pi, -, hA₄, -⟩ :=
      SubK.pi_inv_right hS hL (hX₁.trans hE hS hL hsub₁) hCpi hK₀
    obtain ⟨hSA₄, -⟩ := RuleSet.DefEq.pi_inj
      ((RuleSet.DefEq.inst hSB₂ (RuleSet.DefEq.refl (ann A' A₁)) 0).trans hS hL hX₁pi)
    exact ⟨A', B', hA'e, he.2,
      Chk.conv' hS hL hA' (hA₂.symm.trans hS hL hSA₂.symm) (KType.sort hl),
      Chk.conv' hS hL hB' (hA₄.symm.trans hS hL hSA₄.symm) (KType.sort trivial), hl⟩
  | ann a V => exact absurd rfl (hna a V)
  | _ => simp [erase, mkRef] at he

/-- The type under the refinements of a type whose erasure is an iterated refinement: a type
whose erasure is the refined type. -/
theorem KType.unRefs (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx}
    {r : Name} (hr : E.KGRef S r) {l : Level} {R : Term} :
    ∀ {cs : List Name} {X : Term}, KType E S U k1 Γ X → X.erase = Term.mkRefs r l R cs →
      ∃ R₀, R₀.erase = R ∧ KType E S U k1 Γ R₀
  | [], X, hX, he => ⟨X, he, hX⟩
  | C :: cs, X, hX, he => by
    obtain ⟨D, -, hD, -⟩ := KType.stripAnn hS hL hX
    have he' : X.stripAnn.erase = mkRef r l (Term.mkRefs r l R cs) (Term.const C []) :=
      (erase_stripAnn X).trans he
    obtain ⟨A', -, hA'e, -, hA', -, hl⟩ :=
      Inf.ref_inv hE hS hL hD (Term.stripAnn_not_ann X) he' hr
    exact KType.unRefs hE hS hL hr (Chk.ktype_of_sort hS hL hA' (RuleSet.DefEq.refl _) hl) hA'e

/-- A type that is not an annotation and whose erasure is a record type is a record type at
the same level, with fields that erase to the fields. -/
theorem KType.mkRecTy_of_erase {Γ : Ctx} {X : Term} (hX : KType E S U k1 Γ X)
    (hna : ∀ a V, X ≠ ann a V) {w : Level} {fs : List (Name × Term)}
    (he : X.erase = mkRecTy w fs) :
    ∃ fs₀, X = mkRecTy w fs₀ ∧ fs₀.map (fun p ↦ (p.1, p.2.erase)) = fs ∧
      Inf E S U k1 Γ (mkRecTy w fs₀) (Term.sort (.succ (.succ w))) := by
  obtain ⟨D, -, hD, -⟩ := hX
  have hR : ∃ w₀, X.IsRecTy w₀ := by
    cases fs with
    | nil =>
      have h := Term.stripAnn_eq_recEmpty_of_erase he
      rw [Term.stripAnn_eq_self hna] at h
      exact ⟨w, h ▸ .empty w⟩
    | cons p fs =>
      obtain ⟨A, R, h, -, -⟩ := Term.stripAnn_eq_recCons_of_erase (l := p.1) he
      rw [Term.stripAnn_eq_self hna] at h
      subst h
      obtain ⟨_, w₀, -, -, -, -, -, -, hRt, hfresh⟩ := Inf.recCons_inv hD
      exact ⟨w₀, .cons _ _ _ hRt hfresh⟩
  obtain ⟨w₀, hR⟩ := hR
  obtain ⟨fs₀, rfl, -⟩ := hR.exists_mkRecTy
  rw [erase_mkRecTy] at he
  have e := congrArg Term.recFields? he
  simp only [Term.recFields?_mkRecTy, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  cases Inf.recTy_eq_sort hR hD
  exact ⟨fs₀, rfl, rfl, hD⟩

/-! ### Narrowing along `Rec-Sub` -/

/-- The instance of a field type of the upper record type by terms that erase to the variables
with the labels of the earlier fields, typed as `SubK.recTel_annVars` types them: it is a type
over the telescope of the lower record type, and it has the erasure of the renaming of the field
type along the embedding of the labels. -/
theorem KType.recTel_inst (hE : E.ClosedTypes) {Γ : Ctx} {w' : Level}
    {fs fs' : List (Name × Term)}
    (hR' : Inf E S U k1 Γ (mkRecTy w' fs') (Term.sort (.succ (.succ w')))) {n : Nat}
    (hsub : ∀ m < n, ∃ l, (fs'.map Prod.fst)[m]? = some l ∧ l ∈ fs.map Prod.fst)
    {ts : List Term} (hlen : ts.length = n)
    (hts_er : ∀ m (_ : m < n), ts[m]?.map Term.erase = some (bvar (fs.length - 1 -
      (((fs'.map Prod.fst)[m]?.bind fun l ↦ (fs.map Prod.fst).idxOf? l).getD 0))))
    (hts_inf : ∀ (m : Nat) (l : Name) (A' : Term) (e : Term), fs'[m]? = some (l, A') →
      ts[m]? = some e →
      Inf E S U k1 (recTel fs ++ Γ) e ((A'.liftN fs.length m).instList (ts.take m)))
    {l : Name} {A' : Term} (hp : fs'[n]? = some (l, A')) :
    KType E S U k1 (recTel fs ++ Γ) ((A'.liftN fs.length n).instList ts) ∧
      ((A'.liftN fs.length n).instList ts).erase =
        (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) n)).erase := by
  have hn_lt : n < fs'.length := (List.getElem?_eq_some_iff.1 hp).1
  have hAK : KType E S U k1 (recTel (fs'.take n) ++ Γ) A' := Inf.recTel_prefix hR' hp
  have htake_len : (fs'.take n).length = n := by
    simp [Nat.min_eq_left (Nat.le_of_lt hn_lt)]
  refine ⟨?_, ?_⟩
  · obtain ⟨D, ℓ, hD, hDℓ⟩ := hAK
    have hDw := Bidir.weakenRecTel hE (recTel fs) (fs := fs'.take n) rfl hD
    simp only [recTel_length, htake_len] at hDw
    have hDs := Bidir.substRecTel hE (fs := Term.liftRec fs.length (fs'.take n) 0)
      (es := ts) (by rw [Term.liftRec_length, htake_len, hlen]) rfl hDw
      (fun m l₁ A₁ e hm he ↦ by
        rw [Term.liftRec_getElem?, Option.map_eq_some_iff] at hm
        obtain ⟨⟨l₂, A₂⟩, hm₁, heq⟩ := hm
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hmlt : m < n := by
          obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hm₁
          omega
        rw [List.getElem?_take_of_lt hmlt] at hm₁
        simpa only [Nat.zero_add] using hts_inf m l₂ A₂ e hm₁ he)
    have hDℓ' : E.TypeSort S U k1 ((D.liftN fs.length n).instList ts) ℓ := by
      have hinst : ∀ (es : List Term) (X : Term),
          E.TypeSort S U k1 X ℓ → E.TypeSort S U k1 (X.instList es) ℓ := by
        intro es
        induction es with
        | nil => intro _ hX; exact hX
        | cons e es ihes => intro X hX; exact ihes _ (hX.inst e es.length)
      exact hinst ts _ (hDℓ.liftN fs.length n)
    exact ⟨_, ℓ, hDs, hDℓ'⟩
  · have hren : (A'.erase.liftN fs.length n).instList ((List.range n).map fun m ↦
        bvar (fs.length - 1 -
          (((fs'.map Prod.fst)[m]?.bind fun l ↦ (fs.map Prod.fst).idxOf? l).getD 0))) =
        A'.erase.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) n) := by
      simpa only [List.length_map] using
        Term.instList_liftN_eq_rename_embedRen (ls := fs.map Prod.fst)
          (ls' := fs'.map Prod.fst) (j := n) hsub A'.erase
    have hts : ts.map Term.erase = (List.range n).map fun m ↦
        bvar (fs.length - 1 -
          (((fs'.map Prod.fst)[m]?.bind fun l ↦ (fs.map Prod.fst).idxOf? l).getD 0)) := by
      apply List.ext_getElem (by simp [hlen])
      intro m h₁ _
      have hmlt : m < n := by simpa [hlen] using h₁
      have her := hts_er m hmlt
      rw [List.getElem?_eq_getElem (hlen.symm ▸ hmlt), Option.map_some, Option.some.injEq] at her
      simp only [List.getElem_map, List.getElem_range]
      exact her
    rw [erase_instList, erase_liftN, erase_rename, hts, hren]

/-- `SubK.recTel_annVars` for the first `n` fields of the upper record type, from the premises of
`Rec-Sub` for these fields alone. -/
theorem SubK.recTel_annVars_prefix (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Γ : Ctx} {w' : Level} {fs fs' : List (Name × Term)}
    (hR' : Inf E S U k1 Γ (mkRecTy w' fs') (Term.sort (.succ (.succ w')))) :
    ∀ n ≤ fs'.length,
      (∀ (m : Nat) (l : Name) (A' : Term), m < n → fs'[m]? = some (l, A') →
        l ∈ fs.map Prod.fst) →
      (∀ (m : Nat) (l : Name) (A' : Term) (i : Nat) (A : Term), m < n →
        fs'[m]? = some (l, A') → fs[i]? = some (l, A) →
        SubK E S U k1 (recTel fs ++ Γ) (A.liftN (fs.length - i))
          (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) m))) →
      ∃ ts : List Term, ts.length = n ∧
        (∀ m (_ : m < n), ts[m]?.map Term.erase = some (bvar (fs.length - 1 -
          (((fs'.map Prod.fst)[m]?.bind fun l ↦ (fs.map Prod.fst).idxOf? l).getD 0)))) ∧
        (∀ (m : Nat) (l : Name) (A' : Term) (e : Term), fs'[m]? = some (l, A') →
          ts[m]? = some e →
          Inf E S U k1 (recTel fs ++ Γ) e ((A'.liftN fs.length m).instList (ts.take m))) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _
    exact ⟨[], rfl, fun _ hm ↦ absurd hm (Nat.not_lt_zero _), fun _ _ _ _ _ he ↦ by cases he⟩
  | succ n ihn =>
    intro hn hsub hf
    obtain ⟨ts, hts_len, hts_er, hts_inf⟩ := ihn (Nat.le_of_succ_le hn)
      (fun m l A' hm ↦ hsub m l A' (Nat.lt_succ_of_lt hm))
      (fun m l A' i A hm ↦ hf m l A' i A (Nat.lt_succ_of_lt hm))
    have hn_lt : n < fs'.length := hn
    obtain ⟨⟨k, B⟩, hp⟩ : ∃ p, fs'[n]? = some p := ⟨_, List.getElem?_eq_getElem hn_lt⟩
    have hmem : k ∈ fs.map Prod.fst := hsub n k B (Nat.lt_succ_self n) hp
    obtain ⟨i₁, hi₁, hlt₁, hget₁⟩ := listIdxOf?_of_mem hmem
    obtain ⟨A₁, hfi₁⟩ : ∃ A₁, fs[i₁]? = some (k, A₁) := by
      rw [List.getElem?_map, Option.map_eq_some_iff] at hget₁
      obtain ⟨⟨l₁, A₁⟩, hfi, rfl⟩ := hget₁
      exact ⟨A₁, hfi⟩
    have hsub_lt_n : ∀ m < n, ∃ l, (fs'.map Prod.fst)[m]? = some l ∧ l ∈ fs.map Prod.fst :=
      fun m hm ↦ by
        have hlt : m < fs'.length := Nat.lt_trans hm hn_lt
        exact ⟨(fs'[m]).1, by simp [hlt],
          hsub m _ _ (Nat.lt_succ_of_lt hm) (List.getElem?_eq_getElem hlt)⟩
    obtain ⟨hT_K, hT_e⟩ := KType.recTel_inst hE hR' hsub_lt_n hts_len hts_er hts_inf hp
    have hsub_n : SubK E S U k1 (recTel fs ++ Γ) (A₁.liftN (fs.length - i₁))
        ((B.liftN fs.length n).instList ts) :=
      SubK.defEq_right hS hL (hf n k B i₁ A₁ (Nat.lt_succ_self n) hp hfi₁)
        (RuleSet.DefEq.of_erase_eq hT_e).symm
    have he_inf : Inf E S U k1 (recTel fs ++ Γ)
        (ann (bvar (fs.length - 1 - i₁)) ((B.liftN fs.length n).instList ts))
        ((B.liftN fs.length n).instList ts) :=
      Chk.inf_ann (hT_K.chkSub (Inf.recTel_var hfi₁) hsub_n)
    refine ⟨ts ++ [ann (bvar (fs.length - 1 - i₁)) ((B.liftN fs.length n).instList ts)],
      by simp [hts_len], fun m hm ↦ ?_, fun m l A' e hm he ↦ ?_⟩
    · by_cases hlt : m < n
      · rw [List.getElem?_append_left (hts_len.symm ▸ hlt)]
        exact hts_er m hlt
      · have hmeq : m = n := by omega
        subst hmeq
        rw [List.getElem?_append_right (Nat.le_of_eq hts_len), hts_len,
          Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
        have hmapn : (fs'.map Prod.fst)[m]? = some k := by
          rw [List.getElem?_map, hp]; rfl
        simp only [Term.erase, hmapn, Option.bind_some, hi₁, Option.getD_some]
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

/-- Narrowing along `Rec-Sub`, by substitution: when the fields before the `j`-th field of the
upper record type have labels of the lower record type and lie above the fields with their
labels, a type over the telescope of the lower record type has the erasure of the type of the
`j`-th field renamed along the embedding of the labels. -/
theorem KType.recTel_narrow (hE : E.ClosedTypes) (hS : S.Stable) (hL : S.LevelCompat)
    {Γ : Ctx} {w' : Level} {fs fs' : List (Name × Term)}
    (hR' : Inf E S U k1 Γ (mkRecTy w' fs') (Term.sort (.succ (.succ w')))) {j : Nat} {l : Name}
    {A' : Term} (hj : fs'[j]? = some (l, A'))
    (hsub : ∀ (m : Nat) (k : Name) (B' : Term), m < j → fs'[m]? = some (k, B') →
      k ∈ fs.map Prod.fst)
    (hf : ∀ (m : Nat) (k : Name) (B' : Term) (i : Nat) (B : Term), m < j →
      fs'[m]? = some (k, B') → fs[i]? = some (k, B) →
      SubK E S U k1 (recTel fs ++ Γ) (B.liftN (fs.length - i))
        (B'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) m))) :
    ∃ Y, KType E S U k1 (recTel fs ++ Γ) Y ∧
      Y.erase = (A'.rename (embedRen (fs.map Prod.fst) (fs'.map Prod.fst) j)).erase := by
  have hj_lt : j < fs'.length := (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨ts, hts_len, hts_er, hts_inf⟩ :=
    SubK.recTel_annVars_prefix hE hS hL hR' j (Nat.le_of_lt hj_lt) hsub hf
  have hsub_lt : ∀ m < j, ∃ l, (fs'.map Prod.fst)[m]? = some l ∧ l ∈ fs.map Prod.fst :=
    fun m hm ↦ by
      have hlt : m < fs'.length := Nat.lt_trans hm hj_lt
      exact ⟨(fs'[m]).1, by simp [hlt], hsub m _ _ hm (List.getElem?_eq_getElem hlt)⟩
  exact ⟨_, KType.recTel_inst hE hR' hsub_lt hts_len hts_er hts_inf hj⟩

end Inversion

/-! ### Typed reducts of graph types -/

/-- A step from a record type leads to a record type at the same level with the same labels. -/
theorem RuleSet.Red.recTy {S : RuleSet} {w : Level} :
    ∀ {x y : Term}, x.IsRecTy w → S.Red x y → y.IsRecTy w ∧ y.recLabels = x.recLabels
  | _, y, .empty w₀, hxy => by
    cases hxy with
    | rule hru =>
      obtain ⟨_, _, _, he, _⟩ := S.shape hru
      exact absurd he.symm (mkApp_const_ne nofun)
  | _, y, .cons l A R hR hnot, hxy => by
    cases hxy with
    | recCons₁ _ => exact ⟨.cons l _ R hR hnot, rfl⟩
    | recCons₂ h₂ =>
      obtain ⟨hR', hlab⟩ := RuleSet.Red.recTy hR h₂
      exact ⟨.cons l A _ hR' (hlab ▸ hnot), by simp [Term.recLabels, hlab]⟩
    | rule hru =>
      obtain ⟨_, _, _, he, _⟩ := S.shape hru
      exact absurd he.symm (mkApp_const_ne nofun)

/-- The reducts of a record type are record types at the same level. -/
theorem RuleSet.RedStar.recTy {S : RuleSet} {R t : Term} {w : Level} (hR : R.IsRecTy w)
    (h : S.RedStar R t) : t.IsRecTy w := by
  induction h with
  | refl => exact hR
  | tail _ hstep ih => exact (RuleSet.Red.recTy ih hstep).1

/-- A term equal to a record type up to the equivalence of levels is a record type. -/
theorem Term.LEquiv.recTy_left {x y : Term} {w : Level} (h : LEquiv x y) (hy : y.IsRecTy w) :
    ∃ w', x.IsRecTy w' := by
  induction hy generalizing x with
  | empty w => cases h with | recEmpty _ => exact ⟨_, .empty _⟩
  | cons l A R _ hnot ih =>
    cases h with
    | recCons _ _ hR =>
      obtain ⟨w', hRx⟩ := ih hR
      have hlab : ∀ {a b : Term}, LEquiv a b → a.recLabels = b.recLabels := by
        intro a b hab
        induction hab <;> simp [Term.recLabels, *]
      exact ⟨w', .cons l _ _ hRx (by rw [hlab hR]; exact hnot)⟩

/-- Refinements at equivalent levels are definitionally equal. -/
theorem RuleSet.DefEq.mkRefs_level {S : RuleSet} (r : Name) {l l' : Level} (h : l ≈ l')
    (R : Term) : ∀ cs : List Name, S.DefEq (Term.mkRefs r l R cs) (Term.mkRefs r l' R cs)
  | [] => RuleSet.DefEq.refl _
  | _ :: cs =>
    RuleSet.DefEq.app (RuleSet.DefEq.app
      (RuleSet.DefEq.const r ⟨rfl, fun i hi ↦ by
        have : i = 0 := by simpa using hi
        subst this
        exact h⟩)
      (RuleSet.DefEq.mkRefs_level r h R cs)) (RuleSet.DefEq.refl _)

/-- Refinements of definitionally equal types by the same classes are definitionally equal. -/
theorem RuleSet.DefEq.mkRefs_congr {S : RuleSet} (r : Name) (l : Level) {R R' : Term}
    (h : S.DefEq R R') : ∀ cs : List Name, S.DefEq (Term.mkRefs r l R cs) (Term.mkRefs r l R' cs)
  | [] => h
  | _ :: cs =>
    RuleSet.DefEq.app (RuleSet.DefEq.app (RuleSet.DefEq.refl _)
      (RuleSet.DefEq.mkRefs_congr r l h cs)) (RuleSet.DefEq.refl _)

theorem List.forall₂_defEq_erase {S : RuleSet} (hS : S.Stable) (hL : S.LevelCompat) :
    ∀ {l₁ l₂ l₃ : List Term}, List.Forall₂ LEquiv l₁ l₂ → List.Forall₂ S.RedStar l₃ l₂ →
      List.Forall₂ S.DefEq (l₁.map erase) l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ h₂, .cons h₃ h₄ =>
    .cons ((RuleSet.DefEq.erase _).symm.trans hS hL ⟨_, _, .refl, h₃, h₁⟩)
      (List.forall₂_defEq_erase hS hL h₂ h₄)

section Typed

variable {E' E : Env} (hW : E.WF) (h₀ : E'.AnnotatedBy E)
  (hK : E'.KTyped E'.rules k1) (hB : E'.KTypedBodies E'.rules k1) (hI : E'.KIndWf)
include hW h₀ hK hB hI

/-- A type definitionally equal to a spine of a constant without rules has a typed reduct, not an
annotation, whose erasure is a spine of the constant, with equivalent levels and joinable
arguments (`lem:checking-typed-reducts`, read with confluence). -/
theorem KType.spine_of_defEq {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term}
    (hX : KType E' E'.rules U k1 Γ X) {c : Name} {ls : List Level} {as : List Term}
    (h : E.rules.DefEq X (Term.mkApp (Term.const c ls) as)) (hc : E.rules.arity c = none) :
    ∃ X' ls' as', KType E' E'.rules U k1 Γ X' ∧ E.rules.DefEq X X' ∧
      (∀ a V, X' ≠ ann a V) ∧ X'.erase = Term.mkApp (Term.const c ls') as' ∧
      Pointwise (· ≈ ·) ls' ls ∧ List.Forall₂ E.rules.DefEq as' as := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨u, v, hu, hv, huv⟩ := (RuleSet.DefEq.erase X).symm.trans hS hL h
  obtain ⟨as₁, rfl, has₁⟩ := RuleSet.RedStar.mkApp_const_none hc hv
  obtain ⟨ls', as', rfl, hls, has'⟩ := LEquiv.mkApp_const_inv_right huv
  obtain ⟨X', hX', hXX', hXe, hna⟩ := KType.typedReduct hW h₀ hK hB hI hΓ hX hu
  refine ⟨X', ls', as'.map erase, hX', ((Env.AnnotatedBy.defEq hW h₀).mpr hXX').symm, hna, ?_,
    hls, List.forall₂_defEq_erase hS hL has' has₁⟩
  rw [hXe, erase_mkApp]
  rfl

/-- A type definitionally equal to a join is definitionally equal to a typed join whose
components are types of its universe, definitionally equal to the given ones. -/
theorem KType.join_of_defEq {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term}
    (hX : KType E' E'.rules U k1 Γ X) {j : Name} {l : Level} {T₁ T₂ : Term}
    (h : E.rules.DefEq X (mkJoin j l T₁ T₂)) (hj : E'.KGJoin E'.rules j) :
    ∃ l' A' B', E.rules.DefEq X (mkJoin j l' A' B') ∧ E.rules.DefEq A' T₁ ∧
      E.rules.DefEq B' T₂ ∧ Chk E' E'.rules U k1 Γ A' (Term.sort (.succ l')) ∧
      Chk E' E'.rules U k1 Γ B' (Term.sort (.succ l')) ∧ l'.WF U := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', ls', as', hX', hXX', hna, hXe, hls, has⟩ :=
    KType.spine_of_defEq hW h₀ hK hB hI hΓ hX (as := [T₁, T₂]) h
      (h₀.arity_kg hj.choose_spec.1)
  obtain ⟨hlen, -⟩ := hls
  match ls', hlen with
  | [l'], _ =>
    cases has with
    | cons h₁ h₂ =>
      cases h₂ with
      | cons h₃ h₄ =>
        cases h₄
        obtain ⟨D, -, hD, -⟩ := hX'
        obtain ⟨A', B', hA'e, hB'e, hA', hB', hl'⟩ :=
          Inf.join_inv h₀.wf.closedTypes (Env.rules_stable E') (Env.rules_levelCompat E') hD hna
            hXe hj
        refine ⟨l', A', B', hXX'.trans hS hL (RuleSet.DefEq.of_erase_eq ?_),
          (RuleSet.DefEq.erase A').trans hS hL (hA'e ▸ h₁),
          (RuleSet.DefEq.erase B').trans hS hL (hB'e ▸ h₃), hA', hB', hl'⟩
        rw [hXe]
        simp [mkJoin, erase, hA'e, hB'e]

/-- A type definitionally equal to a singleton is definitionally equal to a typed singleton whose
type is a type of its universe and whose element is an element of it. -/
theorem KType.sing_of_defEq {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term}
    (hX : KType E' E'.rules U k1 Γ X) {s : Name} {l : Level} {T b : Term}
    (h : E.rules.DefEq X (mkSing s l T b)) (hs : E'.KGSing E'.rules s) :
    ∃ l' T' b', E.rules.DefEq X (mkSing s l' T' b') ∧ E.rules.DefEq T' T ∧
      E.rules.DefEq b' b ∧ Chk E' E'.rules U k1 Γ T' (Term.sort (.succ l')) ∧
      Chk E' E'.rules U k1 Γ b' T' ∧ l'.WF U := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', ls', as', hX', hXX', hna, hXe, hls, has⟩ :=
    KType.spine_of_defEq hW h₀ hK hB hI hΓ hX (as := [T, b]) h
      (h₀.arity_kg hs.choose_spec.1)
  obtain ⟨hlen, -⟩ := hls
  match ls', hlen with
  | [l'], _ =>
    cases has with
    | cons h₁ h₂ =>
      cases h₂ with
      | cons h₃ h₄ =>
        cases h₄
        obtain ⟨D, -, hD, -⟩ := hX'
        obtain ⟨T', b', hT'e, hb'e, hT', hb', hl'⟩ :=
          Inf.sing_inv h₀.wf.closedTypes (Env.rules_stable E') (Env.rules_levelCompat E') hD hna
            hXe hs
        refine ⟨l', T', b', hXX'.trans hS hL (RuleSet.DefEq.of_erase_eq ?_),
          (RuleSet.DefEq.erase T').trans hS hL (hT'e ▸ h₁),
          (RuleSet.DefEq.erase b').trans hS hL (hb'e ▸ h₃), hT', hb', hl'⟩
        rw [hXe]
        simp [mkSing, erase, hT'e, hb'e]

/-- A type definitionally equal to a record type is definitionally equal to a typed record type
(`lem:checking-typed-reducts` for `Rec-F`, from `Inf.typed_recTy_of_defEq_env`). -/
theorem KType.recTy_of_defEq {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X R : Term} {w : Level}
    (hX : KType E' E'.rules U k1 Γ X) (h : E.rules.DefEq X R) (hR : R.IsRecTy w) :
    ∃ w' fs, E.rules.DefEq X (mkRecTy w' fs) ∧
      Inf E' E'.rules U k1 Γ (mkRecTy w' fs) (Term.sort (.succ (.succ w'))) := by
  obtain ⟨_, _, hXinf, _⟩ := hX
  obtain ⟨w', fs, hXR, hinf⟩ := Inf.typed_recTy_of_defEq_env hW h₀ hK hB hI hΓ hXinf
    ((Env.AnnotatedBy.defEq hW h₀).mp h) hR
  exact ⟨w', fs, (Env.AnnotatedBy.defEq hW h₀).mpr hXR, hinf⟩

/-- A term checked against a universe in K₁ and definitionally equal to a record type is
definitionally equal to a record type checked against the universe: the typed reduct keeps the
type up to definitional equality, and the record type under its annotations checks against the
universe (`Chk.stripAnn_of_sort`). -/
theorem Chk.recTy_of_defEq (hk : k1 = true) {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ)
    {X R : Term} {ℓ w : Level} (hℓ : ℓ.WF U) (hX : Chk E' E'.rules U k1 Γ X (Term.sort ℓ))
    (h : E.rules.DefEq X R) (hR : R.IsRecTy w) :
    ∃ R' w', R'.IsRecTy w' ∧ E.rules.DefEq X R' ∧ Chk E' E'.rules U k1 Γ R' (Term.sort ℓ) := by
  subst hk
  have hE := h₀.wf.closedTypes
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  have hS' : E'.rules.Stable := Env.rules_stable E'
  have hL' : E'.rules.LevelCompat := Env.rules_levelCompat E'
  obtain ⟨D, m, hD, hDm, hmℓ⟩ := hX.inf_sort_le hS' hL' (RuleSet.DefEq.refl _) hℓ
  obtain ⟨u, v, hu, hv, huv⟩ := (RuleSet.DefEq.erase X).symm.trans hS hL h
  obtain ⟨w₁, huR⟩ := Term.LEquiv.recTy_left huv (RuleSet.RedStar.recTy hR hv)
  obtain ⟨t', T', ht', he', hinf, hT'⟩ := Inf.typedReduct hW h₀ hK hB hI hΓ hD hu
  have hchk : Chk E' E'.rules U true Γ t' (Term.sort ℓ) := by
    rcases hDm.defEq_left hS' hL' hT' with ⟨hTs, hm⟩ | ⟨-, rfl, cls, hc, hTc⟩
    · exact KType.chkSub (KType.sort hℓ) hinf (.subCum hTs (RuleSet.DefEq.refl _) hmℓ hm hℓ)
    · exact KType.chkSub (KType.sort hℓ) hinf
        (.subClassSet rfl hTc (RuleSet.DefEq.refl _) hc hmℓ hℓ)
  have hs := Chk.stripAnn_of_sort hE hS' hL' hℓ hchk
  obtain ⟨fs, hfs, -⟩ := huR.erase.exists_mkRecTy
  have hse : t'.stripAnn.erase = mkRecTy w₁ fs := by
    rw [erase_stripAnn, he', hfs]
  obtain ⟨fs₀, hfs₀, -, hinf₀⟩ := KType.mkRecTy_of_erase
    (Chk.ktype_of_sort hS' hL' hs (RuleSet.DefEq.refl _) hℓ) (Term.stripAnn_not_ann t') hse
  refine ⟨t'.stripAnn, w₁, hfs₀ ▸ Inf.mkRecTy_isRecTy hinf₀, ?_, hs⟩
  exact (Env.AnnotatedBy.defEq hW h₀).mpr
    ((RedAStar.defEq_env ht').trans hS' hL' (RuleSet.DefEq.stripAnn t'))

/-- A type definitionally equal to a refinement is definitionally equal to a typed refinement at
an equivalent well-formed level: the refined type is a type of the refinement's universe and the
class is a type in `Sort 1`, definitionally equal to the given ones
(`lem:checking-typed-reducts` for `Ref-F`, one layer). -/
theorem KType.ref_of_defEq {Γ : Ctx} (hΓ : KWfCtx E' E'.rules U k1 Γ) {X : Term}
    (hX : KType E' E'.rules U k1 Γ X) {r : Name} {l : Level} {T C : Term}
    (h : E.rules.DefEq X (mkRef r l T C)) (hr : E'.KGRef E'.rules r) :
    ∃ l' T' C', l' ≈ l ∧ l'.WF U ∧ E.rules.DefEq X (mkRef r l' T' C') ∧
      E.rules.DefEq T' T ∧ E.rules.DefEq C' C ∧
      Chk E' E'.rules U k1 Γ T' (Term.sort (.succ l')) ∧
      Chk E' E'.rules U k1 Γ C' (Term.sort (.succ .zero)) := by
  have hS : E.rules.Stable := Env.rules_stable E
  have hL : E.rules.LevelCompat := Env.rules_levelCompat E
  obtain ⟨X', ls', as', hX', hXX', hna, hXe, hls, has⟩ :=
    KType.spine_of_defEq hW h₀ hK hB hI hΓ hX (as := [T, C]) h
      (h₀.arity_kg hr.choose_spec.1)
  obtain ⟨hlen, hpw⟩ := hls
  match ls', hlen, hpw with
  | [l'], _, hpw =>
    cases has with
    | cons h₁ h₂ =>
      cases h₂ with
      | cons h₃ h₄ =>
        cases h₄
        obtain ⟨D, -, hD, -⟩ := hX'
        obtain ⟨T', C', hT'e, hC'e, hT', hC', hl'⟩ :=
          Inf.ref_inv h₀.wf.closedTypes (Env.rules_stable E') (Env.rules_levelCompat E') hD hna
            hXe hr
        refine ⟨l', T', C', hpw 0 (by simp), hl',
          hXX'.trans hS hL (RuleSet.DefEq.of_erase_eq ?_),
          (RuleSet.DefEq.erase T').trans hS hL (hT'e ▸ h₁),
          (RuleSet.DefEq.erase C').trans hS hL (hC'e ▸ h₃), hT', hC'⟩
        rw [hXe]
        simp [mkRef, erase, hT'e, hC'e]

end Typed

/-! ### Record types up to definitional equality -/

/-- Definitionally equal record types have equivalent levels and the same labels. -/
theorem RuleSet.DefEq.isRecTy_inj {S : RuleSet} {R R' : Term} {w w' : Level} (hR : R.IsRecTy w)
    (hR' : R'.IsRecTy w') (h : S.DefEq R R') : w ≈ w' ∧ R.recLabels = R'.recLabels := by
  obtain ⟨fs, rfl, -⟩ := hR.exists_mkRecTy
  obtain ⟨fs', rfl, -⟩ := hR'.exists_mkRecTy
  rw [Term.recLabels_mkRecTy, Term.recLabels_mkRecTy]
  exact ⟨(RuleSet.DefEq.mkRecTy_inj h).1, (RuleSet.DefEq.mkRecTy_inj h).2.2.1⟩

/-- The renaming of a field type along an embedding of record labels respects definitional
equality: it is a lifting followed by a substitution of variables. -/
theorem RuleSet.DefEq.rename_embedRen {S : RuleSet} {ls ls' : List Name} {j : Nat}
    (hsub : ∀ m < j, ∃ l, ls'[m]? = some l ∧ l ∈ ls) {t t' : Term} (h : S.DefEq t t') :
    S.DefEq (t.rename (embedRen ls ls' j)) (t'.rename (embedRen ls ls' j)) := by
  rw [← Term.instList_liftN_eq_rename_embedRen hsub t,
    ← Term.instList_liftN_eq_rename_embedRen hsub t']
  exact RuleSet.DefEq.instList (h.liftN _ _) ⟨rfl, fun _ _ ↦ RuleSet.DefEq.refl _⟩

/-- The labels before a field of a record type whose labels all occur in another one. -/
theorem Term.labels_lt_of_sub {fs fs' : List (Name × Term)}
    (hsub : ∀ (j : Nat) (l : Name) (A' : Term), fs'[j]? = some (l, A') → l ∈ fs.map Prod.fst)
    {j : Nat} (hj : j ≤ fs'.length) :
    ∀ m < j, ∃ l, (fs'.map Prod.fst)[m]? = some l ∧ l ∈ fs.map Prod.fst := by
  intro m hm
  have hm' : m < fs'.length := by omega
  exact ⟨fs'[m].1, by simp [List.getElem?_eq_getElem hm'],
    hsub m _ fs'[m].2 (by simp [List.getElem?_eq_getElem hm'])⟩

/-- Field lists with the same labels have a field with the same label at every index. -/
theorem Term.field_of_labels_eq {fs fs' : List (Name × Term)} {j : Nat} {l : Name} {A : Term}
    (h : fs.map Prod.fst = fs'.map Prod.fst) (hj : fs[j]? = some (l, A)) :
    ∃ A', fs'[j]? = some (l, A') := by
  have h' : (fs.map Prod.fst)[j]? = (fs'.map Prod.fst)[j]? := by rw [h]
  rw [List.getElem?_map, List.getElem?_map, hj] at h'
  cases hfs : fs'[j]? with
  | none => rw [hfs] at h'; cases h'
  | some p =>
    obtain ⟨l', A'⟩ := p
    rw [hfs] at h'
    simp only [Option.map_some, Option.some.injEq] at h'
    exact ⟨A', by rw [h']⟩

/-- The labels of a list of record fields with erased types. -/
theorem Term.map_fst_eraseFields (fs : List (Name × Term)) :
    (fs.map fun p ↦ (p.1, p.2.erase)).map Prod.fst = fs.map Prod.fst := by
  rw [List.map_map]
  rfl

/-- The telescope of a list of record fields with erased types. -/
theorem Term.recTel_eraseFields : ∀ fs : List (Name × Term),
    recTel (fs.map fun p ↦ (p.1, p.2.erase)) = (recTel fs).map erase
  | [] => rfl
  | (l, A) :: fs => by
    simp only [List.map_cons, recTel_cons, List.map_append, List.map_nil,
      Term.recTel_eraseFields fs]

/-- A field of a list of record fields with erased types is the erasure of a field. -/
theorem Term.getElem?_eraseFields {fs : List (Name × Term)} {i : Nat} {l : Name} {A : Term}
    (h : (fs.map fun p ↦ (p.1, p.2.erase))[i]? = some (l, A)) :
    ∃ A₀, fs[i]? = some (l, A₀) ∧ A₀.erase = A := by
  rw [List.getElem?_map] at h
  obtain ⟨⟨l', A₀⟩, h', he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨A₀, h', rfl⟩

/-! ### Erasures of typed terms -/

/-- A term that is not an annotation and erases to a universe is the universe. -/
theorem Term.eq_sort_of_erase {X : Term} {ℓ : Level} (h : X.erase = sort ℓ)
    (hna : ∀ a V, X ≠ ann a V) : X = sort ℓ := by
  cases X <;> simp only [erase, reduceCtorEq] at h
  · exact h ▸ rfl
  · exact (hna _ _ rfl).elim

/-- A term that is not an annotation and erases to a `Π`-type is a `Π`-type. -/
theorem Term.eq_pi_of_erase {X A B : Term} (h : X.erase = pi A B) (hna : ∀ a V, X ≠ ann a V) :
    ∃ P Q, X = pi P Q ∧ P.erase = A ∧ Q.erase = B := by
  cases X <;> simp only [erase, reduceCtorEq, pi.injEq] at h
  · exact ⟨_, _, rfl, h.1, h.2⟩
  · exact (hna _ _ rfl).elim

/-- A term that is not an annotation and erases to a `Σ`-type is a `Σ`-type. -/
theorem Term.eq_sigma_of_erase {X A B : Term} (h : X.erase = sigma A B)
    (hna : ∀ a V, X ≠ ann a V) : ∃ P Q, X = sigma P Q ∧ P.erase = A ∧ Q.erase = B := by
  cases X <;> simp only [erase, reduceCtorEq, sigma.injEq] at h
  · exact ⟨_, _, rfl, h.1, h.2⟩
  · exact (hna _ _ rfl).elim

/-- A term that is not an annotation and erases to an identity type is an identity type. -/
theorem Term.eq_ident_of_erase {X A a b : Term} (h : X.erase = ident A a b)
    (hna : ∀ a V, X ≠ ann a V) :
    ∃ A' a' b', X = ident A' a' b' ∧ A'.erase = A ∧ a'.erase = a ∧ b'.erase = b := by
  cases X <;> simp only [erase, reduceCtorEq, ident.injEq] at h
  · exact ⟨_, _, _, rfl, h.1, h.2.1, h.2.2⟩
  · exact (hna _ _ rfl).elim

end Eigenius
