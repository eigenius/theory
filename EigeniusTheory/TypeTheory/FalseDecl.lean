module

public import EigeniusTheory.TypeTheory.Inductive

/-!
# The declaration of `False`

Chapter 2, Section 2.6 (`def:mltt-inductive`, `def:mltt-recursor`).

`False` is the proposition with no constructors. Its recursor eliminates into every universe,
which the elimination restriction allows, since a declaration with no constructors is a
subsingleton. The environments of `prop:mltt-negative` and `prop:mltt-pi-large-elim` declare it
beside others, and the environment that declares it alone has a model (`SFalse`).
-/

@[expose] public section

namespace Eigenius

/-- The proposition `False`, with no constructors. -/
def falseDecl : IndDecl where
  name := "False"
  recName := "recFalse"
  nlevels := 0
  params := []
  indices := []
  level := .zero
  largeElim := true
  ctors := []

end Eigenius
