module

public import EigeniusTheory.TypeTheory.DefEq

/-!
# Erasure of annotations

Chapter 2, Section 2.9.3 (the erasure `|t|` defined after the annotated reduction, before
`lem:mltt-k0-annotated`).

The erasure of a term deletes every annotation and leaves the domains of abstractions in place.
A term reduces to its erasure by Rule `Ann-→`, so a term is definitionally equal to its erasure,
and two terms with the same erasure are definitionally equal. This is what makes the
annotations inserted by the translation of `prop:mltt-k1-complete` invisible to definitional
equality.
-/

@[expose] public section

namespace Eigenius

open Term

namespace Term

/-- The erasure `|t|`: every annotation is deleted; the domains of abstractions stay. -/
def erase : Term → Term
  | ann a _ => erase a
  | pi A B => pi (erase A) (erase B)
  | lam A b => lam (erase A) (erase b)
  | app f a => app (erase f) (erase a)
  | sigma A B => sigma (erase A) (erase B)
  | pair a b => pair (erase a) (erase b)
  | fst p => fst (erase p)
  | snd p => snd (erase p)
  | ident A a b => ident (erase A) (erase a) (erase b)
  | refl a => refl (erase a)
  | jelim x C d b p => jelim (erase x) (erase C) (erase d) (erase b) (erase p)
  | recCons l A R => recCons l (erase A) (erase R)
  | rvalCons l a r => rvalCons l (erase a) (erase r)
  | proj r l => proj (erase r) l
  | t => t

@[simp] theorem erase_ann (a A : Term) : erase (ann a A) = erase a := rfl

/-- Erasure is idempotent. -/
theorem erase_erase : ∀ t : Term, erase (erase t) = erase t
  | .bvar _ | .sort _ | .const _ _ | .recEmpty _ | .rvalEmpty => rfl
  | .ann a _ => erase_erase a
  | .pi A B => by simp only [erase, erase_erase A, erase_erase B]
  | .lam A b => by simp only [erase, erase_erase A, erase_erase b]
  | .app f a => by simp only [erase, erase_erase f, erase_erase a]
  | .sigma A B => by simp only [erase, erase_erase A, erase_erase B]
  | .pair a b => by simp only [erase, erase_erase a, erase_erase b]
  | .fst p => by simp only [erase, erase_erase p]
  | .snd p => by simp only [erase, erase_erase p]
  | .ident A a b => by simp only [erase, erase_erase A, erase_erase a, erase_erase b]
  | .refl a => by simp only [erase, erase_erase a]
  | .jelim x C d b p => by
    simp only [erase, erase_erase x, erase_erase C, erase_erase d, erase_erase b,
      erase_erase p]
  | .recCons _ A R => by simp only [erase, erase_erase A, erase_erase R]
  | .rvalCons _ a r => by simp only [erase, erase_erase a, erase_erase r]
  | .proj r _ => by simp only [erase, erase_erase r]

/-- Erasure commutes with lifting. -/
theorem erase_liftN (n : Nat) : ∀ (t : Term) (k : Nat), (liftN n t k).erase = liftN n t.erase k
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .recEmpty _, _ | .rvalEmpty, _ => rfl
  | .ann a A, k => by simp only [liftN, erase, erase_liftN n a k]
  | .pi A B, k => by simp only [liftN, erase, erase_liftN n A k, erase_liftN n B (k + 1)]
  | .lam A b, k => by simp only [liftN, erase, erase_liftN n A k, erase_liftN n b (k + 1)]
  | .app f a, k => by simp only [liftN, erase, erase_liftN n f k, erase_liftN n a k]
  | .sigma A B, k => by simp only [liftN, erase, erase_liftN n A k, erase_liftN n B (k + 1)]
  | .pair a b, k => by simp only [liftN, erase, erase_liftN n a k, erase_liftN n b k]
  | .fst p, k => by simp only [liftN, erase, erase_liftN n p k]
  | .snd p, k => by simp only [liftN, erase, erase_liftN n p k]
  | .ident A a b, k => by
    simp only [liftN, erase, erase_liftN n A k, erase_liftN n a k, erase_liftN n b k]
  | .refl a, k => by simp only [liftN, erase, erase_liftN n a k]
  | .jelim x C d b p, k => by
    simp only [liftN, erase, erase_liftN n x k, erase_liftN n C k, erase_liftN n d k,
      erase_liftN n b k, erase_liftN n p k]
  | .recCons _ A R, k => by simp only [liftN, erase, erase_liftN n A k, erase_liftN n R (k + 1)]
  | .rvalCons _ a r, k => by simp only [liftN, erase, erase_liftN n a k, erase_liftN n r k]
  | .proj r _, k => by simp only [liftN, erase, erase_liftN n r k]

theorem erase_instVar (i : Nat) (a : Term) (k : Nat) :
    (instVar i a k).erase = instVar i a.erase k := by
  unfold instVar
  split
  · rfl
  · split
    · exact erase_liftN k a 0
    · rfl

/-- Erasure commutes with substitution. -/
theorem erase_inst (a : Term) : ∀ (t : Term) (k : Nat), (t.inst a k).erase = t.erase.inst a.erase k
  | .bvar i, k => erase_instVar i a k
  | .sort _, _ | .const _ _, _ | .recEmpty _, _ | .rvalEmpty, _ => rfl
  | .ann b A, k => by simp only [inst, erase, erase_inst a b k]
  | .pi A B, k => by simp only [inst, erase, erase_inst a A k, erase_inst a B (k + 1)]
  | .lam A b, k => by simp only [inst, erase, erase_inst a A k, erase_inst a b (k + 1)]
  | .app f b, k => by simp only [inst, erase, erase_inst a f k, erase_inst a b k]
  | .sigma A B, k => by simp only [inst, erase, erase_inst a A k, erase_inst a B (k + 1)]
  | .pair b c, k => by simp only [inst, erase, erase_inst a b k, erase_inst a c k]
  | .fst p, k => by simp only [inst, erase, erase_inst a p k]
  | .snd p, k => by simp only [inst, erase, erase_inst a p k]
  | .ident A b c, k => by
    simp only [inst, erase, erase_inst a A k, erase_inst a b k, erase_inst a c k]
  | .refl b, k => by simp only [inst, erase, erase_inst a b k]
  | .jelim x C d b p, k => by
    simp only [inst, erase, erase_inst a x k, erase_inst a C k, erase_inst a d k,
      erase_inst a b k, erase_inst a p k]
  | .recCons _ A R, k => by simp only [inst, erase, erase_inst a A k, erase_inst a R (k + 1)]
  | .rvalCons _ b r, k => by simp only [inst, erase, erase_inst a b k, erase_inst a r k]
  | .proj r _, k => by simp only [inst, erase, erase_inst a r k]

/-- Erasure commutes with level substitution. -/
theorem erase_instL (ls : List Level) : ∀ t : Term, (t.instL ls).erase = t.erase.instL ls
  | .bvar _ | .sort _ | .const _ _ | .recEmpty _ | .rvalEmpty => rfl
  | .ann a A => by simp only [instL, erase, erase_instL ls a]
  | .pi A B => by simp only [instL, erase, erase_instL ls A, erase_instL ls B]
  | .lam A b => by simp only [instL, erase, erase_instL ls A, erase_instL ls b]
  | .app f a => by simp only [instL, erase, erase_instL ls f, erase_instL ls a]
  | .sigma A B => by simp only [instL, erase, erase_instL ls A, erase_instL ls B]
  | .pair a b => by simp only [instL, erase, erase_instL ls a, erase_instL ls b]
  | .fst p => by simp only [instL, erase, erase_instL ls p]
  | .snd p => by simp only [instL, erase, erase_instL ls p]
  | .ident A a b => by
    simp only [instL, erase, erase_instL ls A, erase_instL ls a, erase_instL ls b]
  | .refl a => by simp only [instL, erase, erase_instL ls a]
  | .jelim x C d b p => by
    simp only [instL, erase, erase_instL ls x, erase_instL ls C, erase_instL ls d,
      erase_instL ls b, erase_instL ls p]
  | .recCons _ A R => by simp only [instL, erase, erase_instL ls A, erase_instL ls R]
  | .rvalCons _ a r => by simp only [instL, erase, erase_instL ls a, erase_instL ls r]
  | .proj r _ => by simp only [instL, erase, erase_instL ls r]

/-- Erasure commutes with renaming. -/
theorem erase_rename : ∀ (t : Term) (ξ : Nat → Nat), (t.rename ξ).erase = t.erase.rename ξ
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .recEmpty _, _ | .rvalEmpty, _ => rfl
  | .ann a _, ξ => erase_rename a ξ
  | .pi A B, ξ => by simp only [rename, erase, erase_rename A ξ, erase_rename B (upR ξ)]
  | .lam A b, ξ => by simp only [rename, erase, erase_rename A ξ, erase_rename b (upR ξ)]
  | .app f a, ξ => by simp only [rename, erase, erase_rename f ξ, erase_rename a ξ]
  | .sigma A B, ξ => by simp only [rename, erase, erase_rename A ξ, erase_rename B (upR ξ)]
  | .pair a b, ξ => by simp only [rename, erase, erase_rename a ξ, erase_rename b ξ]
  | .fst p, ξ => by simp only [rename, erase, erase_rename p ξ]
  | .snd p, ξ => by simp only [rename, erase, erase_rename p ξ]
  | .ident A a b, ξ => by
    simp only [rename, erase, erase_rename A ξ, erase_rename a ξ, erase_rename b ξ]
  | .refl a, ξ => by simp only [rename, erase, erase_rename a ξ]
  | .jelim x C d b p, ξ => by
    simp only [rename, erase, erase_rename x ξ, erase_rename C ξ, erase_rename d ξ,
      erase_rename b ξ, erase_rename p ξ]
  | .recCons _ A R, ξ => by simp only [rename, erase, erase_rename A ξ, erase_rename R (upR ξ)]
  | .rvalCons _ a r, ξ => by simp only [rename, erase, erase_rename a ξ, erase_rename r ξ]
  | .proj r _, ξ => by simp only [rename, erase, erase_rename r ξ]

theorem erase_instList (t : Term) : ∀ (es : List Term),
    (t.instList es).erase = t.erase.instList (es.map erase)
  | [] => rfl
  | e :: es => by
    simp only [List.map_cons, instList, List.length_map, erase_instList, erase_inst]

theorem IsRecTy.recLabels_erase {R : Term} {w : Level} (h : IsRecTy R w) :
    R.erase.recLabels = R.recLabels := by
  induction h with
  | empty _ => rfl
  | cons _ _ _ _ _ ih => simp only [erase, recLabels, ih]

theorem IsRecTy.erase {R : Term} {w : Level} (h : IsRecTy R w) : IsRecTy R.erase w := by
  induction h with
  | empty _ => exact .empty _
  | cons l _ _ hR hmem ih => exact .cons l _ _ ih (by rwa [hR.recLabels_erase])

theorem erase_mkRecTy (w : Level) : ∀ (fs : List (Name × Term)),
    (mkRecTy w fs).erase = mkRecTy w (fs.map fun p ↦ (p.1, p.2.erase))
  | [] => rfl
  | (_, _) :: fs => by simp only [mkRecTy, List.map_cons, Term.erase, erase_mkRecTy w fs]

theorem recFieldTypeAux_erase (r : Term) (l : Name) {R : Term} {w : Level} (h : IsRecTy R w) :
    ∀ (es : List Term),
      recFieldTypeAux r.erase l (es.map erase) R.erase =
        (recFieldTypeAux r l es R).map erase := by
  induction h with
  | empty _ => intro _; rfl
  | cons k A R _ _ ih =>
    intro es
    simp only [Term.erase, recFieldTypeAux]
    split_ifs with heq
    · simp only [Option.map_some, erase_instList]
    · simpa [List.map_append, Term.erase] using ih (es ++ [proj r k])

theorem recFieldType?_erase (r : Term) (l : Name) {R : Term} {w : Level} (h : IsRecTy R w) :
    recFieldType? r.erase l R.erase = (recFieldType? r l R).map erase :=
  recFieldTypeAux_erase r l h []

/-! ### Outermost annotations -/

/-- The term without its outermost annotations: `((a : A) : A')` is read as `a`. The
translation of `prop:mltt-k1-complete` names the reduct of a type by this term, whose head is the
head of the erasure. -/
def stripAnn : Term → Term
  | ann a _ => stripAnn a
  | t => t

@[simp] theorem stripAnn_ann (a A : Term) : stripAnn (ann a A) = stripAnn a := rfl

theorem erase_stripAnn : ∀ t : Term, (stripAnn t).erase = t.erase
  | .ann a _ => erase_stripAnn a
  | .bvar _ | .sort _ | .const _ _ | .pi _ _ | .lam _ _ | .app _ _ | .sigma _ _ | .pair _ _
  | .fst _ | .snd _ | .ident _ _ _ | .refl _ | .jelim _ _ _ _ _ | .recEmpty _ | .recCons _ _ _
  | .rvalEmpty | .rvalCons _ _ _ | .proj _ _ => rfl

/-- A term whose erasure is a `Π`-type is, without its outermost annotations, a `Π`-type whose
components erase to the components. -/
theorem stripAnn_eq_pi_of_erase : ∀ {t X Y : Term}, t.erase = pi X Y →
    ∃ A B, t.stripAnn = pi A B ∧ A.erase = X ∧ B.erase = Y
  | .ann a _, X, Y, h => stripAnn_eq_pi_of_erase (t := a) h
  | .pi A B, X, Y, h => by
    simp only [erase, pi.injEq] at h
    exact ⟨A, B, rfl, h.1, h.2⟩
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .lam _ _, _, _, h
  | .app _ _, _, _, h | .sigma _ _, _, _, h | .pair _ _, _, _, h | .fst _, _, _, h
  | .snd _, _, _, h | .ident _ _ _, _, _, h | .refl _, _, _, h | .jelim _ _ _ _ _, _, _, h
  | .recEmpty _, _, _, h | .recCons _ _ _, _, _, h | .rvalEmpty, _, _, h
  | .rvalCons _ _ _, _, _, h | .proj _ _, _, _, h => by
    simp [erase] at h

theorem stripAnn_eq_sigma_of_erase : ∀ {t X Y : Term}, t.erase = sigma X Y →
    ∃ A B, t.stripAnn = sigma A B ∧ A.erase = X ∧ B.erase = Y
  | .ann a _, X, Y, h => stripAnn_eq_sigma_of_erase (t := a) h
  | .sigma A B, X, Y, h => by
    simp only [erase, sigma.injEq] at h
    exact ⟨A, B, rfl, h.1, h.2⟩
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .lam _ _, _, _, h
  | .app _ _, _, _, h | .pi _ _, _, _, h | .pair _ _, _, _, h | .fst _, _, _, h
  | .snd _, _, _, h | .ident _ _ _, _, _, h | .refl _, _, _, h | .jelim _ _ _ _ _, _, _, h
  | .recEmpty _, _, _, h | .recCons _ _ _, _, _, h | .rvalEmpty, _, _, h
  | .rvalCons _ _ _, _, _, h | .proj _ _, _, _, h => by
    simp [erase] at h

theorem stripAnn_eq_ident_of_erase : ∀ {t X x y : Term}, t.erase = ident X x y →
    ∃ A a b, t.stripAnn = ident A a b ∧ A.erase = X ∧ a.erase = x ∧ b.erase = y
  | .ann a _, X, x, y, h => stripAnn_eq_ident_of_erase (t := a) h
  | .ident A a b, X, x, y, h => by
    simp only [erase, ident.injEq] at h
    exact ⟨A, a, b, rfl, h.1, h.2.1, h.2.2⟩
  | .bvar _, _, _, _, h | .sort _, _, _, _, h | .const _ _, _, _, _, h | .lam _ _, _, _, _, h
  | .app _ _, _, _, _, h | .pi _ _, _, _, _, h | .pair _ _, _, _, _, h | .fst _, _, _, _, h
  | .snd _, _, _, _, h | .sigma _ _, _, _, _, h | .refl _, _, _, _, h
  | .jelim _ _ _ _ _, _, _, _, h | .recEmpty _, _, _, _, h | .recCons _ _ _, _, _, _, h
  | .rvalEmpty, _, _, _, h | .rvalCons _ _ _, _, _, _, h | .proj _ _, _, _, _, h => by
    simp [erase] at h

theorem stripAnn_eq_sort_of_erase : ∀ {t : Term} {ℓ : Level}, t.erase = sort ℓ →
    t.stripAnn = sort ℓ
  | .ann a _, ℓ, h => stripAnn_eq_sort_of_erase (t := a) h
  | .sort _, _, h => h
  | .bvar _, _, h | .const _ _, _, h | .pi _ _, _, h | .lam _ _, _, h | .app _ _, _, h
  | .sigma _ _, _, h | .pair _ _, _, h | .fst _, _, h | .snd _, _, h | .ident _ _ _, _, h
  | .refl _, _, h | .jelim _ _ _ _ _, _, h | .recEmpty _, _, h | .recCons _ _ _, _, h
  | .rvalEmpty, _, h | .rvalCons _ _ _, _, h | .proj _ _, _, h => by
    simp [erase] at h

end Term

namespace RuleSet

open Relation

variable {S : RuleSet}

/-- A term reduces to its erasure, by `Ann-→` at every annotation. -/
theorem RedStar.erase : ∀ t : Term, S.RedStar t t.erase
  | .bvar _ | .sort _ | .const _ _ | .recEmpty _ | .rvalEmpty => ReflTransGen.refl
  | .ann a _ => (RedStar.ann (RedStar.erase a) ReflTransGen.refl).tail (Red.annE _ _)
  | .pi A B => RedStar.pi (RedStar.erase A) (RedStar.erase B)
  | .lam A b => RedStar.lam (RedStar.erase A) (RedStar.erase b)
  | .app f a => RedStar.app (RedStar.erase f) (RedStar.erase a)
  | .sigma A B => RedStar.sigma (RedStar.erase A) (RedStar.erase B)
  | .pair a b => RedStar.pair (RedStar.erase a) (RedStar.erase b)
  | .fst p => RedStar.fst (RedStar.erase p)
  | .snd p => RedStar.snd (RedStar.erase p)
  | .ident A a b => RedStar.ident (RedStar.erase A) (RedStar.erase a) (RedStar.erase b)
  | .refl a => RedStar.refl' (RedStar.erase a)
  | .jelim x C d b p =>
    RedStar.jelim (RedStar.erase x) (RedStar.erase C) (RedStar.erase d) (RedStar.erase b)
      (RedStar.erase p)
  | .recCons _ A R => RedStar.recCons (RedStar.erase A) (RedStar.erase R)
  | .rvalCons _ a r => RedStar.rvalCons (RedStar.erase a) (RedStar.erase r)
  | .proj r _ => RedStar.proj (RedStar.erase r)

/-- A term is definitionally equal to its erasure. -/
theorem DefEq.erase (t : Term) : S.DefEq t t.erase :=
  DefEq.of_redStar (RedStar.erase t)

/-- Two terms with the same erasure are definitionally equal. -/
theorem DefEq.of_erase_eq {a b : Term} (h : a.erase = b.erase) : S.DefEq a b :=
  ⟨a.erase, b.erase, RedStar.erase a, RedStar.erase b, h ▸ LEquiv.refl _⟩

/-- A term reduces to the term without its outermost annotations. -/
theorem RedStar.stripAnn : ∀ t : Term, S.RedStar t t.stripAnn
  | .ann a A => (ReflTransGen.single (Red.annE a A)).trans (RedStar.stripAnn a)
  | .bvar _ | .sort _ | .const _ _ | .pi _ _ | .lam _ _ | .app _ _ | .sigma _ _ | .pair _ _
  | .fst _ | .snd _ | .ident _ _ _ | .refl _ | .jelim _ _ _ _ _ | .recEmpty _ | .recCons _ _ _
  | .rvalEmpty | .rvalCons _ _ _ | .proj _ _ => ReflTransGen.refl

theorem DefEq.stripAnn (t : Term) : S.DefEq t t.stripAnn :=
  DefEq.of_redStar (RedStar.stripAnn t)

end RuleSet

end Eigenius
