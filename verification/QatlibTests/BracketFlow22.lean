module

public import Qatlib.Papers.BracketFlow22.MainResults.FlowGenerator
public import Qatlib.Papers.BracketFlow22.MainResults.PauliWitness

/-!
# Ordinary consumer for the source-defined generator and concrete matrices
-/

public section

open scoped Matrix
open Qatlib.Papers.BracketFlow22.MainResults

namespace QatlibTests.BracketFlow22

/-- The ordinary imports connect both displayed expressions to the exact Hermitian-input witness. -/
theorem source_display_values :
    witnessV.IsHermitian ∧ witnessH.IsHermitian ∧
      flowRhs witnessV witnessH = (4 : ℂ) • witnessV ∧
      printedRhs witnessV witnessH = (4 * Complex.I) • witnessV ∧
      printedRhs witnessV witnessH ≠ flowRhs witnessV witnessH :=
  ⟨witness_hermitian.1, witness_hermitian.2, witness_double_commutator, witness_printed_rhs,
    witness_display_mismatch⟩

/-- The same witness has a Hermitian generator whose actual Heisenberg derivative is the
page-2 expression. -/
theorem source_generator_correct :
    (flowGenerator witnessV witnessH).IsHermitian ∧
      Complex.I • Qatlib.Foundations.MatrixAlgebra.NestedComm.comm
        (flowGenerator witnessV witnessH) witnessH = (4 : ℂ) • witnessV := by
  exact ⟨flow_generator_hermitian _ _ witness_hermitian.1 witness_hermitian.2,
    (heisenberg_eq_flow_rhs _ _).trans witness_double_commutator⟩

end QatlibTests.BracketFlow22
