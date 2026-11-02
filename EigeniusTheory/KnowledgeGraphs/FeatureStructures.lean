module

public import Mathlib.Order.Basic
public import Mathlib.Data.Option.Basic

/-!
# Typed feature structures: appropriateness and requirement inheritance

Chapter 5, Section 5.3 (`def:kg-tfs` (1)–(3), `lem:kg-tfs-inheritance`).

A type hierarchy with an appropriateness specification and feature introduction induces, for
each type `t`, the record type `R_t = ⟨f : Approp(f, t) | Approp(f, t) defined⟩`, and
`s ⊑_fs t` (`s` more general) gives `R_t ⊑ R_s` by width, through feature introduction, and by
depth, through upward closure. Feature structures themselves, total well-typedness, subsumption,
and unification (`def:kg-tfs` (4)–(7), `prop:kg-tfs-membership`, `conj:kg-tfs-unification`) are
not formalized.
-/

@[expose] public section

namespace Eigenius.KG

/-- A type hierarchy with appropriateness and feature introduction (`def:kg-tfs` (1)–(3)): the
order has the more general type on the left; `Approp(f, t)` is defined exactly above `Intro(f)`;
and appropriateness is upward closed. Bounded completeness is not required here. -/
structure TFSSignature (Feat Typ : Type) [PartialOrder Typ] where
  /-- The partial appropriateness function. -/
  approp : Feat → Typ → Option Typ
  /-- The most general type at which a feature is appropriate. -/
  intro : Feat → Typ
  /-- `Approp(f, t)` is defined iff `Intro(f) ⊑ t`. -/
  approp_isSome_iff : ∀ f t, (approp f t).isSome ↔ intro f ≤ t
  /-- Upward closure: `Approp(f, s) ⊑ Approp(f, t)` for `s ⊑ t`. -/
  upward : ∀ f s t u v, approp f s = some u → approp f t = some v → s ≤ t → u ≤ v

namespace TFSSignature

variable {Feat Typ : Type} [PartialOrder Typ] (Sg : TFSSignature Feat Typ)

/-- The labels of the induced record type `R_t`: the features appropriate at `t`. -/
def labels (t : Typ) : Set Feat :=
  {f | (Sg.approp f t).isSome}

/-- Lemma `lem:kg-tfs-inheritance`, width: `s ⊑ t` gives `labels(R_s) ⊆ labels(R_t)`, since
`Intro(f) ⊑ s ⊑ t`. -/
theorem labels_mono {s t : Typ} (h : s ≤ t) : Sg.labels s ⊆ Sg.labels t := by
  intro f hf
  have := (Sg.approp_isSome_iff f s).mp hf
  exact (Sg.approp_isSome_iff f t).mpr (this.trans h)

/-- Lemma `lem:kg-tfs-inheritance`, depth: at a shared feature the field type of `R_t` is a
subtype of that of `R_s`, by upward closure. -/
theorem field_le {s t : Typ} (h : s ≤ t) {f : Feat} {u v : Typ} (hs : Sg.approp f s = some u)
    (ht : Sg.approp f t = some v) : u ≤ v :=
  Sg.upward f s t u v hs ht h

/-- Lemma `lem:kg-tfs-inheritance`: the premises of Rec-Sub for `R_t ⊑ R_s`, the labels of `R_s`
among those of `R_t` and each shared field type of `R_t` below that of `R_s`. -/
theorem recSub_of_le {s t : Typ} (h : s ≤ t) :
    Sg.labels s ⊆ Sg.labels t ∧
      ∀ f ∈ Sg.labels s, ∀ u v, Sg.approp f s = some u → Sg.approp f t = some v → u ≤ v :=
  ⟨Sg.labels_mono h, fun _ _ _ _ hs ht ↦ Sg.field_le h hs ht⟩

end TFSSignature

end Eigenius.KG
