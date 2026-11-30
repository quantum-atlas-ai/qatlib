/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixContour.ContourCalc.ContourModel
public import Qatlib.Papers.CrouzeixLS26.Perturbation.FinitePerturbation
public import Qatlib.Concepts.NonNormalSpec.NumericalRange.BanachGaussDefs
public import Qatlib.Concepts.BlockEncoding.LCU

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.ContourCompatibility
open Qatlib.Concepts.MatrixContour.ContourCalc

/-- The lowered finite polynomial is exactly the historical model for all
coefficient arrays and all real parameters. -/
theorem finite_polynomial_unchanged {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (K : ℕ) (c : Fin (K + 1) → E) (t : ℝ) :
    Qatlib.Foundations.OpCalculus.ContourCalc.finiteVectorPolynomial K c t =
      Qatlib.Concepts.NonNormalSpec.NumericalRange.finiteVectorPolynomial K c t := rfl

/-- Swapped Mathlib block diagonals agree entrywise with the historical SELECT,
without any unitarity or invertibility assumption on the selected matrices. -/
theorem label_blocks_unchanged {I L : Type*} [DecidableEq L]
    (U : L → Matrix I I ℂ) :
    labelBlockDiagonal U = Qatlib.Concepts.BlockEncoding.LCU.select U := rfl

/-- The actual resolvent remains the Moore–Penrose pseudoinverse even at
singular shifts; the migration does not replace it by a zero fallback. -/
theorem matrix_resolvent_unchanged {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (z : ℂ) :
    matrixResolvent A z = Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse
      (z • 1 - A) := rfl

/-- The Papers consumer retains the complete finite-dimensional Lemma 1 type. -/
theorem consume_finite_paper_bound
    {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [FiniteDimensional ℂ H]
    (T : H →L[ℂ] H) (Q : K →L[ℂ] K) (V : H →L[ℂ] K)
    (hQ : ‖Q‖ ≤ 1) (hV : ∀ y, ‖V y‖ = ‖y‖)
    (C : ℝ) (hE : ∀ n, ‖Qatlib.Foundations.OpCalculus.PerturbTwo.complexPerturbation T Q V n‖ ≤ C)
    (hcomm : ∀ n, Commute (Qatlib.Foundations.OpCalculus.PerturbTwo.complexPerturbation T Q V n) T) :
    ‖T‖ ≤ 2 := by
  exact Qatlib.Papers.CrouzeixLS26.Perturbation.finite_complex_perturbation_bound T Q V hQ hV C hE hcomm

end QatlibTests.ContourCompatibility
