/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
public import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.RationalDataSize
public import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.RationalSqrtSeries
public import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.RationalPiEnclosure
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for Exact Rational Arithmetic Helpers

Checks exact finite-precision arithmetic helpers: the decidable positive-semidefinite test on rational matrices agrees with the real criterion, rational size bounds compose under multiplication, the square-root series encloses its target at the stated rate, and the computed rational enclosure of pi is valid.
-/
set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.FiniteArithmeticRegression
open Matrix
example : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD 2 !![(1:ℚ),1;1,1] = true := by
  apply (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD_iff _ _).mpr
  convert Matrix.posSemidef_conjTranspose_mul_self (A := !![(1:ℝ),1;0,0]) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix, Matrix.mul_apply, Fin.sum_univ_two]
example : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD 2 !![(0:ℚ),1;1,0] = false := by decide
example : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD 2 !![(1:ℚ),0;1,1] = false := by decide
example : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD 0 (fun i => Fin.elim0 i) = true := by decide
example (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) :
    Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD n M = true ↔ (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix M).PosSemidef :=
  Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD_iff n M
example : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound 3 ((3:ℚ)/4 * (1/2)) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul (b:=2) (c:=1) (x:=(3:ℚ)/4) (y:=(1:ℚ)/2)
    (by norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound]) (by norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound])
example (L : ℕ) : 0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial L (1/2)-Real.sqrt (1-1/2) ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial L (1/2)-Real.sqrt (1-1/2) ≤ (1/2:ℝ)^(L+1) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial_error L (by norm_num) le_rfl (by norm_num)
example (bits : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalPiEnclosure.piInitialIterationQ bits =
    some (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalPiEnclosure.piCandidateQ bits) := Qatlib.Concepts.FinitePrecision.ComputableInput.RationalPiEnclosure.pi_initial_iteration_returns bits
example (bits : ℕ) (hb : 1≤bits) :
    (3 : ℝ)<((Qatlib.Concepts.FinitePrecision.ComputableInput.RationalPiEnclosure.piCandidateQ bits).1 : ℝ) ∧
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.RationalPiEnclosure.piCandidateQ bits).1 : ℝ)≤Real.pi ∧
    Real.pi≤((Qatlib.Concepts.FinitePrecision.ComputableInput.RationalPiEnclosure.piCandidateQ bits).2 : ℝ) ∧
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.RationalPiEnclosure.piCandidateQ bits).2 : ℝ)<4 :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.RationalPiEnclosure.pi_candidate_valid bits hb

end QatlibTests.FiniteArithmeticRegression
