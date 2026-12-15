/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Functions.OpCalculus.ContourCalc.PolygonWindingEdges
public import Qatlib.Foundations.Operator.Functions.OpCalculus.ContourCalc.RationalMomentCertificate

@[expose] public section

/-!
# Closed straight-edge winding and finite panel quadrature

The normalized integral along a finite collection of closed directed edges is
its signed branch-ray crossing count. The hypotheses certify endpoints and
crossings after one common rotation about the pole. A separate Banach estimate
combines positive rational quadrature certificates on reference panels using
arbitrary scalar panel factors, including complex tangent factors.
-/

noncomputable section

namespace Qatlib.Foundations.OpCalculus.ContourCalc

open MeasureTheory Qatlib.Foundations.OpCalculus.ContourCalc
open Qatlib.Foundations.OpCalculus.ContourCalc.PolygonWinding
open scoped BigOperators

/-- The sum of the exact line integrals of the scalar resolvent, divided by
`2πi`. The successor permutation supplies a closed collection of edges. -/
def straightEdgeWinding {J : Type*} [Fintype J] (v : J → ℂ) (next : Equiv.Perm J)
    (z : ℂ) : ℂ :=
  (∑ j, ∫ t in (0 : ℝ)..1, (v (next j) - v j) / (edgePath (v j) (v (next j)) t - z)) /
    (2 * (Real.pi : ℂ) * Complex.I)

/-- When no vertex lies on the rotated real axis and no crossing passes through the
pole, the normalized line integral equals the signed count of negative-ray crossings. -/
theorem straight_edge_winding_eq_crossings {J : Type*} [Fintype J]
    (v : J → ℂ) (next : Equiv.Perm J) (z rotation : ℂ) (hr : rotation ≠ 0)
    (hvertex : ∀ j, ((v j - z) * rotation).im ≠ 0)
    (hsafe : ∀ j, ((v j - z) * rotation).im * ((v (next j) - z) * rotation).im < 0 →
      crossingReal ((v j - z) * rotation) ((v (next j) - z) * rotation) ≠ 0) :
    straightEdgeWinding v next z =
      ((∑ j, crossingSign ((v j - z) * rotation) ((v (next j) - z) * rotation) : ℤ) : ℂ) := by
  let u : J → ℂ := fun j => (v j - z) * rotation
  have hedge (j : J) :
      (∫ t in (0 : ℝ)..1, (v (next j) - v j) / (edgePath (v j) (v (next j)) t - z)) =
        Complex.log (u (next j)) - Complex.log (u j) +
          (2 * (Real.pi : ℂ) * Complex.I) * (crossingSign (u j) (u (next j)) : ℂ) := by
    rw [← edge_integral_crossing (u j) (u (next j)) (hvertex j) (hvertex (next j)) (hsafe j)]
    apply intervalIntegral.integral_congr
    intro t _
    have hp : edgePath (u j) (u (next j)) t = (edgePath (v j) (v (next j)) t - z) * rotation := by
      unfold u edgePath
      ring
    have hd : u (next j) - u j = (v (next j) - v j) * rotation := by
      unfold u
      ring
    dsimp only
    rw [hp, hd, mul_div_mul_right _ _ hr]
  have hπ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  unfold straightEdgeWinding
  simp_rw [hedge]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp next (fun j => Complex.log (u j)), sub_self, zero_add,
    ← Finset.mul_sum, ← Int.cast_sum, mul_div_cancel_left₀ _ hπ]

/-- Positive rational certificates on finitely many panels bound the error in a
Banach-valued contour sum. The approximation error, coefficient budget and moment
tolerance are uniform across the panels, which may have different nodes and degrees.
Complex panel factors allow the actual oriented tangent to be included. -/
theorem certified_panel_sum_error {J E : Type*} [Fintype J] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (Q D : J → ℕ)
    (node weight : ∀ j, Fin (Q j) → ℚ) (c : ∀ j, Fin (D j + 1) → E)
    (f : J → ℝ → E) (scale : J → ℂ) (ε C : ℝ) (η : ℚ)
    (hcert : ∀ j, rationalPositiveMomentCheck (Q j) (D j) (node j) (weight j) η = true)
    (hf : ∀ j, IntervalIntegrable (f j) volume (-1) 1)
    (hc : ∀ j, ∑ k, ‖c j k‖ ≤ C)
    (happrox : ∀ j t, t ∈ Set.Icc (-1 : ℝ) 1 → ‖f j t - finiteVectorPolynomial (D j) (c j) t‖ ≤ ε) :
    ‖(∑ j, scale j • (∫ t in (-1 : ℝ)..1, f j t)) -
      ∑ j, scale j • ∑ q, (weight j q : ℝ) • f j (node j q : ℝ)‖ ≤
      ∑ j, ‖scale j‖ * ((2 + ∑ q, (weight j q : ℝ)) * ε + C * (η : ℝ)) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_left
    (rational_positive_rule_error (Q j) (D j) (node j) (weight j) η (hcert j)
      (c j) (f j) ε C (hf j) (hc j) (happrox j)) (norm_nonneg _)

end Qatlib.Foundations.OpCalculus.ContourCalc
