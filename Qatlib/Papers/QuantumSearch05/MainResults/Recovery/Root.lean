/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Registers
public import Qatlib.Papers.QuantumSearch05.MainResults.StepAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The sixth root and normalized ancilla of Figure 2

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement

/-- The positive output phase, matching the convention of the fixed-point step. -/
theorem phase_exp :
    piThird = Complex.exp (((Real.pi/3:ℝ):ℂ)*Complex.I) := by
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_pi_div_three,Real.sin_pi_div_three]
  unfold piThird LCUFixedPoint.omega
  apply Complex.ext <;> simp

/-- The phase used along the ancilla register is the conjugate of the output phase. -/
theorem negative_exp :
    star piThird = Complex.exp (-(((Real.pi/3:ℝ):ℂ)*Complex.I)) := by
  rw [phase_exp,RCLike.star_def]
  simp only [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]

/-- The root closes exactly at six increments. -/
theorem phase_six : piThird^6 = 1 := by
  have h := piThird_sub_sq
  have hh : piThird^2-piThird+1 = 0 := by
    linear_combination h
  have ht : piThird^3 = -1 := by
    linear_combination (piThird+1)*hh
  rw [show 6 = 3*2 from rfl,pow_mul,ht]
  norm_num

/-- A single inverse factor cancels the output phase. -/
theorem phase_cancel : piThird*star piThird = 1 := by
  rw [mul_comm]
  exact LCUFixedPoint.omega_star_mul

/-- Normalized six-level Fourier state with the negative sign of Figure 2. -/
def clock (b : Fin 6) : ℂ := ((Real.sqrt 6:ℝ):ℂ)⁻¹*(star piThird)^b.val

/-- Every ancilla basis value has probability one sixth. -/
theorem clock_weight (b : Fin 6) : ‖clock b‖^2 = 1/6 := by
  have hu : ‖piThird‖^2=1 := LCUFixedPoint.omega_norm_sq
  rw [clock,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),norm_pow,norm_star,mul_pow,inv_pow,
    Real.sq_sqrt (by norm_num),← pow_mul,mul_comm b.val,pow_mul,hu,one_pow]
  ring

/-- Preparation is normalized on the six-state physical register. -/
theorem clock_unit : ∑ b, ‖clock b‖^2 = 1 := by
  simp only [clock_weight,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

/-- Phase kickback includes the cyclic wrap from five back to zero. -/
theorem clock_back (b : Fin 6) : clock (b-1) = piThird*clock b := by
  have h : star piThird^6 = 1 := by rw [← star_pow,phase_six,star_one]
  unfold clock
  by_cases hb : b=0
  · subst b
    have hh : (star piThird)^5 = piThird := by
      calc
        _ = (piThird*star piThird)*(star piThird)^5 := by rw [phase_cancel,one_mul]
        _ = piThird*(star piThird)^6 := by ring
        _ = piThird := by rw [h,mul_one]
    rw [show ((0:Fin 6)-1).val = 5 by decide,hh,Fin.val_zero,pow_zero]
    ring
  have hk : (b-1).val+1=b.val := by
    revert hb
    fin_cases b <;> decide
  conv_rhs => rw [← hk,pow_succ]
  rw [show ∀ a t : ℂ, piThird*(a*(t*star piThird)) =
    a*t*(piThird*star piThird) from fun a t => by ring,phase_cancel,mul_one]

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
