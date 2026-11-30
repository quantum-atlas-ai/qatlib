/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Qatlib.Papers.DiracLatGas13.MainResults.PauliRotation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Stream–collide evolution for a Dirac Fourier mode

[YepezCovariant2011], Equations (4a), (17)–(19), and the small-cell limit (9)
([arXiv:1106.0739v1](https://arxiv.org/abs/1106.0739v1)).
We work with one momentum mode along the z axis in natural units, on the
nonnegative cosine branch of the collision angle. The exact step can use
independent spatial and temporal cells. Its local generator is recovered
in Frobenius norm when both cells shrink together. This result is local in
time and does not assert convergence of the multi-step spatial lattice.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Qatlib.Papers.YepezCovariant

open Filter
open Qatlib.Papers.DiracLatGas13.MainResults (sigmaX sigmaZ)

noncomputable local instance (priority := high) :
    TopologicalSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
  let metric : MetricSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.frobeniusNormedAddCommGroup.toMetricSpace
  metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- The nonnegative cosine of the collision half-angle, whose sine is the mass step. -/
noncomputable def collisionCosine (massStep : ℝ) : ℝ :=
  Real.sqrt (1 - massStep ^ 2)

/-- The stream operation from Eq. (4a), at angle equal to cell length times momentum. -/
noncomputable def streamMode (angle : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp ((angle : ℂ) * Complex.I), 0;
     0, Complex.exp ((-angle : ℝ) * Complex.I)]

/-- The collision operation from Eq. (18b), using the branch valid for |massStep| ≤ 1. -/
noncomputable def collideMode (angle massStep : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  collisionCosine massStep • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    massStep • (Complex.I • (sigmaX * streamMode angle))

/-- The reduced form of the stream–collide step, Eq. (19c). -/
noncomputable def modeStep (momentum mass spaceCell timeCell : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let c := collisionCosine (mass * timeCell)
  let angle := spaceCell * momentum
  (c * Real.cos angle) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (c * Real.sin angle) • (Complex.I • sigmaZ) -
    (mass * timeCell) • (Complex.I • sigmaX)

/-- The Dirac time generator i p σ_z - i m σ_x in natural units, from Eqs. (7)–(9). -/
noncomputable def diracGenerator (momentum mass : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  momentum • (Complex.I • sigmaZ) - mass • (Complex.I • sigmaX)

/-- The opposite chiral phases cancel when the stream is applied on both sides of σ_x. -/
theorem stream_sandwich_flip (angle : ℝ) :
    streamMode angle * sigmaX * streamMode angle = sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [streamMode, sigmaX, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]

/-- Separating the real cosine and imaginary sine in Eq. (4a) gives the Pauli form. -/
theorem stream_mode_eq_pauli (angle : ℝ) :
    streamMode angle =
      Real.cos angle • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Real.sin angle • (Complex.I • sigmaZ) := by
  simp only [streamMode, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaZ, Matrix.one_fin_two, Complex.real_smul, smul_eq_mul]

/-- The product in Eqs. (19a)–(19c) simplifies exactly, for independent cell sizes. -/
theorem stream_collide_eq_mode_step (momentum mass spaceCell timeCell : ℝ) :
    streamMode (spaceCell * momentum) * collideMode (spaceCell * momentum) (mass * timeCell) =
      modeStep momentum mass spaceCell timeCell := by
  simp only [collideMode, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
    stream_sandwich_flip, modeStep]
  rw [stream_mode_eq_pauli]
  rw [smul_add, smul_smul, smul_smul]

/-- On the real collision branch, the squared Pauli coefficients sum to one. -/
theorem mode_step_coefficients_norm (angle massStep : ℝ) (h : |massStep| ≤ 1) :
    (collisionCosine massStep * Real.cos angle) ^ 2 +
      (collisionCosine massStep * Real.sin angle) ^ 2 + massStep ^ 2 = 1 := by
  have hmass : massStep ^ 2 ≤ 1 := by
    simpa using (sq_le_sq.mpr (by simpa using h : |massStep| ≤ |(1 : ℝ)|))
  have hcos : collisionCosine massStep ^ 2 = 1 - massStep ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hmass)
  rw [mul_pow, mul_pow, ← mul_add, add_comm (Real.cos angle ^ 2),
    Real.sin_sq_add_cos_sq, mul_one, hcos]
  ring

/-- Under the grid matching equations (17a) and (17b), the finite step has the
Dirac coefficients of Eq. (19d). The equations are hypotheses on the grid. -/
theorem stream_collide_on_grid (momentum mass energy spaceCell timeCell : ℝ)
    (hSin : collisionCosine (mass * timeCell) * Real.sin (spaceCell * momentum) =
      momentum * timeCell)
    (hCos : collisionCosine (mass * timeCell) * Real.cos (spaceCell * momentum) =
      Real.sqrt (1 - (energy * timeCell) ^ 2)) :
    streamMode (spaceCell * momentum) * collideMode (spaceCell * momentum) (mass * timeCell) =
      Real.sqrt (1 - (energy * timeCell) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        timeCell • diracGenerator momentum mass := by
  rw [stream_collide_eq_mode_step]
  simp only [modeStep, hSin, hCos, diracGenerator, smul_sub, smul_smul]
  rw [mul_comm timeCell momentum, mul_comm timeCell mass, add_sub_assoc]

/-- With the spatial cell equal to the time step, the fixed-momentum step has the
Dirac generator as its derivative at zero in the Frobenius norm. -/
theorem mode_step_has_dirac_derivative (momentum mass : ℝ) :
    HasDerivAt (fun t : ℝ => modeStep momentum mass t t) (diracGenerator momentum mass) 0 := by
  have hp : HasDerivAt (fun t : ℝ => t * momentum) momentum 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const momentum
  have hm : HasDerivAt (fun t : ℝ => mass * t) mass 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul mass
  have hrad : HasDerivAt (fun t : ℝ => 1 - (mass * t) ^ 2) 0 0 := by
    simpa using (hm.pow 2).const_sub (1 : ℝ)
  have hscale : HasDerivAt (fun t : ℝ => collisionCosine (mass * t)) 0 0 := by
    have h := Real.hasDerivAt_sqrt (show (1 - (mass * 0) ^ 2 : ℝ) ≠ 0 by norm_num)
    simpa [collisionCosine, Function.comp_def] using h.comp 0 hrad
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (t * momentum)) 0 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (0 * momentum)).comp 0 hp
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (t * momentum)) momentum 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (0 * momentum)).comp 0 hp
  have hr :=
    (((hscale.mul hcos).smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).add
      ((hscale.mul hsin).smul_const (Complex.I • sigmaZ))).sub
      (hm.smul_const (Complex.I • sigmaX))
  simpa [collisionCosine, modeStep, diracGenerator, Pi.add_def, Pi.sub_def] using hr

/-- For positive shrinking cells of equal size, the normalized one-step error
relative to the Dirac first-order evolution tends to zero in Frobenius norm. -/
theorem stream_collide_dirac_limit (momentum mass : ℝ) :
    Tendsto
      (fun t : ℝ => ‖t⁻¹ •
        (streamMode (t * momentum) * collideMode (t * momentum) (mass * t) - 1) -
          diracGenerator momentum mass‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hstep : modeStep momentum mass 0 0 = 1 := by
    simp [modeStep, collisionCosine]
  have h := (mode_step_has_dirac_derivative momentum mass).tendsto_slope_zero_right
  have hnorm := (h.sub_const (diracGenerator momentum mass)).norm
  simpa only [zero_add, hstep, sub_self, norm_zero, stream_collide_eq_mode_step] using hnorm

end Qatlib.Papers.YepezCovariant
