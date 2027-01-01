/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.DensityEvolution
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.NoisyTrajectory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A dyadic precision for choosing local gates from approximate input data
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowPulse

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence colors)
open Qatlib.Papers.QImagTime19.MainResults.LayerGrowth (width)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone
open Qatlib.Papers.QImagTime19.MainResults.ReadoutStep (factor factor_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeKernel (mass mass_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)

variable {N d m n k r w s b L : ℕ} {C v ε τ : ℝ}
  {p : Fin N ↪ (Fin d → ℤ)} {ψ : State (Bits N)}

/-- Exponent in the trace-norm tolerance for the gate optimizer. -/
def bits (x : ℝ) : ℕ := ⌈(3 + 2*x) / Real.log 2⌉₊

theorem precision (x : ℝ) :
    2 * Real.sqrt (Real.exp 1 * (1 / 2 ^ bits x)) ≤ Real.exp (-x) := by
  have hn : (3 + 2*x) ≤ (bits x : ℝ) * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num))).mp (Nat.le_ceil _)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp 1 * Real.sqrt (Real.exp 1 * (1 / 2 ^ bits x)) :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = Real.exp (1 + (1 - bits x * Real.log 2) / 2) := by
      rw [Real.exp_add]
      congr 1
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← Real.exp_nat_mul,
        show (↑(2:ℕ) : ℝ) * ((1 - bits x * Real.log 2) / 2) = 1 - bits x * Real.log 2 by push_cast; ring,
        Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- Allocate part of the spatial decay to the error in a reconstructed input. -/
theorem step_budget (hC : 0 < C) (hv : 4*C ≤ v) :
    2 * Real.sqrt 2 * Real.exp (-v / (2*C)) +
      2 * Real.sqrt (Real.exp 1 * (1 / 2 ^ bits (v / (4*C)))) ≤
      2 * Real.sqrt 2 * Real.exp (-v / (2*(2*C))) := by
  let x := v / (4*C)
  have hx : 1 ≤ x := (le_div_iff₀ (by positivity : (0:ℝ) < 4*C)).mpr (by simpa)
  have hf : 2 * Real.exp (-v / (2*C)) ≤ Real.exp (-x) := by
    have hh : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    unfold x
    exact le_of_eq (congrArg Real.exp (by ring))
  have hg : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have he := mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg 2)
  have hh := mul_le_mul_of_nonneg_right hg (Real.exp_pos (-x)).le
  rw [show -v / (2*(2*C)) = -x by unfold x; ring]
  linarith [precision x]

/-- Increasing the correlation length retains the original clustering bound. -/
theorem doubled (hC : 0 < C) (hc : Clustering p C ψ) : Clustering p (2*C) ψ := by
  intro S T hST u hu hgap A hA ha B hb
  refine (hc S T hST u hu hgap A hA ha B hb).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  rw [div_le_div_iff₀ hC (by positivity)]
  nlinarith

end Qatlib.Papers.QImagTime19.MainResults.WindowPulse
