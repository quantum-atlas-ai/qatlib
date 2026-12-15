/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Optimization.Semidefinite.SdpObjective.ObjectiveSearch.SdpObjective
import Mathlib.Tactic.NormNum

/-!
# Rational value approximation for the Choi semidefinite program

[Watrous2013], §4, asks for a value approximation and accounts for the binary
size of the rational data. The rational solver returns a feasible Choi dual
point. Reading its score gives a scalar approximation, and the length of the
separation trace is bounded in terms of the binary widths of the two rational
search parameters. Arithmetic bit costs of the ellipsoid updates are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.BddNormSDP12.MainResults

open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Concepts.SdpObjective.ObjectiveSearch
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.PureStateMath

/-- The scalar rational score read from the actual Choi objective search. -/
def choiUpperValue {D E : ℕ} (J : Matrix (Fin E × Fin D) (Fin E × Fin D) GaussianRational)
    (ε : ℚ) : ℚ :=
  diamondRationalScore (solve J ε).best

/-- The binary width of the absolute numerator in the reduced rational representation. -/
def numeratorWidth (q : ℚ) : ℕ :=
  q.num.natAbs.log2 + 1

/-- The natural ceiling is bounded by the absolute numerator because the
reduced denominator is a positive integer. -/
private theorem ceil_le_abs_num (q : ℚ) : ⌈q⌉₊ ≤ q.num.natAbs := by
  apply Nat.ceil_le.mpr
  have hd : 1 ≤ (q.den : ℚ) := by exact_mod_cast Nat.succ_le_of_lt q.den_pos
  have hdpos : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  calc
    q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
    _ ≤ (q.num.natAbs : ℚ) / (q.den : ℚ) := by
      apply div_le_div_of_nonneg_right _ hdpos.le
      have hnum : (q.num : ℚ) ≤ ((q.num.natAbs : ℤ) : ℚ) :=
        Int.cast_le.mpr Int.le_natAbs
      simpa only [Int.cast_natCast] using hnum
    _ ≤ (q.num.natAbs : ℚ) := by
      apply (div_le_iff₀ hdpos).2
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hd

/-- Counting dyadic search steps uses at most the binary numerator width of
the rational step parameter. -/
private theorem dyadic_precision_le_numerator_width (q : ℚ) :
    dyadicPrecision ⌈q⌉₊ ≤ numeratorWidth q := by
  unfold dyadicPrecision numeratorWidth
  by_cases h : ⌈q⌉₊ = 0
  · simp [h]
  have hp : ⌈q⌉₊ < 2 ^ (q.num.natAbs.log2 + 1) :=
    (ceil_le_abs_num q).trans_lt Nat.lt_log2_self
  exact Nat.succ_le_of_lt ((Nat.log2_lt h).2 hp)

/-- The actual output approximates the optimal value from above. The same
trace has a separation-call bound quadratic in the coordinate count and
bilinear in the widths of the objective and geometric search parameters. -/
theorem choi_value_and_separation_bound {D E : ℕ} (hD : 0 < D)
    (T : Operator D →ₗ[ℂ] Operator E)
    (J : Matrix (Fin E × Fin D) (Fin E × Fin D) GaussianRational)
    (hJ : gaussianRationalMatrix J = MatrixMap.choi_matrix T) (ε : ℚ) (hε : 0 < ε) :
    let n := diamondDyadicWordCount D E
    let bObj := numeratorWidth (4 * ((initial J).upper + 1) / ε)
    let bRad := numeratorWidth
      (diamondCoordinateOuterRadius J (ε / 8) / diamondCoordinateInnerRadius J (ε / 8))
    (∃ α : ℝ, finiteDiamondNorm T = ENNReal.ofReal α ∧
      IsLUB (diamondProgram T).primalValues α ∧ IsGLB (diamondProgram T).dualValues α ∧
      α ≤ (choiUpperValue J ε : ℝ) ∧ (choiUpperValue J ε : ℝ) ≤ α + (ε : ℝ)) ∧
    calls (solve J ε) ≤ bObj * (2 * (n + 1) * (2 * n * bRad + 1)) := by
  obtain ⟨α, hvalue, hprimal, hdual, _, hlower, hupper, hlength, hcalls⟩ :=
    Qatlib.Concepts.SdpObjective.ObjectiveSearch.g1 D E hD T J hJ ε hε
  dsimp only
  constructor
  · exact ⟨α, hvalue, hprimal, hdual,
      by simpa only [choiUpperValue, diamondRationalScore_cast T] using hlower,
      by simpa only [choiUpperValue, diamondRationalScore_cast T] using hupper⟩
  apply hcalls.trans
  unfold rationalEllipsoidSearchBudget
  rw [hlength]
  exact Nat.mul_le_mul (dyadic_precision_le_numerator_width _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (dyadic_precision_le_numerator_width _)) 1))

end Qatlib.Papers.BddNormSDP12.MainResults
