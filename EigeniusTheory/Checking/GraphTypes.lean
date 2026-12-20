module

public import EigeniusTheory.Checking.TypedReducts
public import EigeniusTheory.Checking.EnvShape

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
theorem Inf.head_const (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {c : Name}
    {ls : List Level} : ∀ {t T : Term}, Inf E S U k1 Γ t T → t.erase = Term.const c ls →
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
    | chkSub _ _ _ hinf hsub =>
      obtain ⟨A₁, B₁, hT₁, hpi₁, -, -⟩ := SubK.pi_inv_right hS hL hsub hVpi hpi
      obtain ⟨T₀, hc, hsub₀⟩ := iha hinf he fun _ _ _ ↦ ⟨A₁, B₁, hT₁, hpi₁⟩
      exact ⟨T₀, hc, hsub₀.trans hS hL hsub⟩
    | chkLam => simp [erase] at he
    | chkPair => simp [erase] at he
    | chkRefl => simp [erase] at he
    | chkSing _ _ _ _ hCs hs =>
      exact absurd (hVpi.symm.trans hS hL hCs)
        (RuleSet.DefEq.pi_ne_mkApp_const (as := [_, _]) hs.choose_spec.2.2.2)
    | chkJoin _ _ _ _ hCj hj =>
      exact absurd (hVpi.symm.trans hS hL hCj)
        (RuleSet.DefEq.pi_ne_mkApp_const (as := [_, _]) hj.choose_spec.2.2.2)
  | _ => intro T _ he; simp [erase] at he

/-- The application at the head of a term under annotations: its function infers a `Π`-type,
its argument checks against the domain, and its type lies below the type of the term, when that
type is a `Π`-type wherever the term is annotated. -/
theorem Inf.app_strip (hS : S.Stable) (hL : S.LevelCompat) {Γ : Ctx} {f₀ a₀ : Term} :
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
    | chkSub _ _ _ hinf hsub =>
      obtain ⟨A₁, B₁, hT₁, hpi₁, -, -⟩ := SubK.pi_inv_right hS hL hsub hVpi hpi
      obtain ⟨f, a', C, A', B', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
        iha hinf he fun _ _ _ ↦ ⟨A₁, B₁, hT₁, hpi₁⟩
      exact ⟨f, a', C, A', B', h₁, h₂, h₃, h₄, h₅, h₆, h₇.trans hS hL hsub⟩
    | chkLam => simp [erase] at he
    | chkPair => simp [erase] at he
    | chkRefl => simp [erase] at he
    | chkSing _ _ _ _ hCs hs =>
      exact absurd (hVpi.symm.trans hS hL hCs)
        (RuleSet.DefEq.pi_ne_mkApp_const (as := [_, _]) hs.choose_spec.2.2.2)
    | chkJoin _ _ _ _ hCj hj =>
      exact absurd (hVpi.symm.trans hS hL hCj)
        (RuleSet.DefEq.pi_ne_mkApp_const (as := [_, _]) hj.choose_spec.2.2.2)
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
      Inf.app_strip hS hL hF he.1 fun _ _ _ ↦ ⟨A₀, B₀, hCpi, hK₀⟩
    obtain ⟨T₀, hc, hsub₀⟩ := Inf.head_const hS hL hG hGe fun _ _ _ ↦ ⟨A₁, B₁, hC'pi, hK₁⟩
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
      SubK.pi_inv_right hS hL (hX₁.trans hS hL hsub₁) hCpi hK₀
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
      Inf.app_strip hS hL hF he.1 fun _ _ _ ↦ ⟨A₀, B₀, hCpi, hK₀⟩
    obtain ⟨T₀, hc, hsub₀⟩ := Inf.head_const hS hL hG hGe fun _ _ _ ↦ ⟨A₁, B₁, hC'pi, hK₁⟩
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
      SubK.pi_inv_right hS hL (hX₁.trans hS hL hsub₁) hCpi hK₀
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

end Inversion

/-! ### Typed reducts of graph types -/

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
        obtain ⟨D, -, hD, -, -⟩ := hX'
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
        obtain ⟨D, -, hD, -, -⟩ := hX'
        obtain ⟨T', b', hT'e, hb'e, hT', hb', hl'⟩ :=
          Inf.sing_inv h₀.wf.closedTypes (Env.rules_stable E') (Env.rules_levelCompat E') hD hna
            hXe hs
        refine ⟨l', T', b', hXX'.trans hS hL (RuleSet.DefEq.of_erase_eq ?_),
          (RuleSet.DefEq.erase T').trans hS hL (hT'e ▸ h₁),
          (RuleSet.DefEq.erase b').trans hS hL (hb'e ▸ h₃), hT', hb', hl'⟩
        rw [hXe]
        simp [mkSing, erase, hT'e, hb'e]

end Typed

end Eigenius
