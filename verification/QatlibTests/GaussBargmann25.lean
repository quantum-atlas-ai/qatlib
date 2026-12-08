module

public import Qatlib.Papers.GaussBargmann25.MainResults.DeterminantBranch

/-!
# Gaussian Bargmann determinant branch regression

These consumers check the actual complex Lebesgue integral and the two printed
zero-displacement expressions at different numbers of product modes.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open Qatlib.Papers.GaussBargmann25.MainResults

namespace QatlibTests.GaussBargmann25

/-- The admissible nine-coordinate Gaussian has the opposite sign from the printed formula. -/
theorem gaussian_integral_sign :
    (∫ x : Fin 9 → ℝ, gaussianDiagonal 9 x) = -printedGaussianMass 9 ∧
      (∫ x : Fin 9 → ℝ, gaussianDiagonal 9 x) ≠ printedGaussianMass 9 :=
  ⟨gaussian_nine_signed_integral, gaussian_nine_refutes_printed_integral⟩

/-- The printed one-mode and twelve-mode results fail the tensor consistency test. -/
theorem printed_tensor_inconsistency :
    printedTwelveModeTrace ≠ printedOneModeTrace ^ (12 : ℕ) :=
  eq17_disagrees_with_tensor_product

end QatlibTests.GaussBargmann25
