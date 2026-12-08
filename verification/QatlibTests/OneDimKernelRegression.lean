module

public import Qatlib.Foundations.MatrixAlgebra.OneDimKernel
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix Qatlib.Foundations.MatrixAlgebra.OneDimKernel

example {R r : Type*} [CommRing R] [Fintype r]
    (A B : Matrix r r R) (u v : Matrix r Unit R) (a b : R)
    (hA : Aᵀ = A) (hB : Bᵀ = B) :
    k1Block A u a * k1Block B v b = k1Block B v b * k1Block A u a ↔
      A * B + u * vᵀ = B * A + v * uᵀ ∧
      A * v + b • u = B * u + a • v :=
  k1Block_commute_iff A B u v a b hA hB

run_cmd do
  for axiomName in ← Lean.collectAxioms ``k1Block_commute_iff do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError "unexpected axiom {axiomName} in the one-dimensional-kernel criterion"
