/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.OracleIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integrated phase cancellation at separated energies

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k : V} {n m : ℕ}
variable {H A B : Matrix V V ℂ} {x y z s w u v : EuclideanSpace ℂ V}
variable {a b c d t r p q T C K L M R ε δ η σ Δ : ℝ}
open intervalIntegral


/-- Time derivative of the exponential at a single real energy. -/
theorem phase_derivative (a t : ℝ) :
    HasDerivAt (phase a) ((-Complex.I*(a:ℂ))*phase a t) t := by
  have he := ((HasDerivAt.const_mul (-Complex.I) (hasDerivAt_id' t).ofReal_comp).mul_const (a:ℂ)).cexp
  unfold phase
  convert he using 1
  push_cast
  ring

/-- Continuity of each frequency contribution. -/
theorem phase_continuous (a : ℝ) : Continuous (phase a) :=
  continuous_iff_continuousAt.mpr fun t => (phase_derivative a t).continuousAt

/-- Multiplying two phases with the second conjugated gives the
phase of their energy difference. -/
theorem phase_difference (a b t : ℝ) :
    phase a t * (starRingEnd ℂ) (phase b t) = phase (a-b) t := by
  unfold phase
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  rw [map_mul,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal,
    Complex.ofReal_sub]
  ring

/-- An antiderivative estimate that stays uniform as the time grows. -/
theorem integrated_phase (a T : ℝ) :
    |a| * ‖∫ r in (0:ℝ)..T, phase a r‖ ≤ 2 := by
  have hf : Continuous (fun r => (-Complex.I*(a:ℂ))*phase a r) :=
    continuous_const.mul (phase_continuous a)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := phase a) (f' := fun r => (-Complex.I*(a:ℂ))*phase a r)
    (a := 0) (b := T) (fun r _ => phase_derivative a r) (hf.intervalIntegrable 0 T)
  rw [intervalIntegral.integral_const_mul] at he
  have hx := congrArg norm he
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs] at hx
  rw [hx]
  exact (norm_sub_le _ _).trans (by rw [phase_norm,phase_norm]; norm_num)

/-- For close levels use T, and for separated levels use 2/σ. -/
theorem return_kernel (a b : ℝ) (ht : 0 ≤ T) (hs : 0 < σ) :
    ‖∫ r in (0:ℝ)..T, phase (a-b) r‖ ≤ (if |a-b| ≤ σ then T else 0) + 2/σ := by
  split
  · have hu := intervalIntegral.norm_integral_le_integral_norm (f := phase (a-b))
      (μ := volume) ht
    simp only [phase_norm,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at hu
    exact hu.trans (le_add_of_nonneg_right (by positivity))
  rename_i he
  rw [zero_add,le_div_iff₀ hs,mul_comm]
  exact (mul_le_mul_of_nonneg_right (le_of_not_ge he) (norm_nonneg _)).trans
    (integrated_phase _ _)

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
