/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.StepArea
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.IntegralComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An unconditional discretization bound in the induced operator norm

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {T t a b δ : ℝ}
variable {H G U V : ℝ → Matrix I I ℂ}


namespace Comparison

namespace Grid

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.LchsSimulation.TimeOrdered (orderedEvolution_constant_hamiltonian)
open Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Topology
variable {A B : Matrix I I ℂ} {r j : ℕ}

open Theorem1

/-- The staircase samples at a future or present time. -/
theorem nonneg (T : ℝ) (hr : 0 < r) (t : ℝ) : 0 ≤ excess T r t := by
  rw [excess,sub_nonneg,le_div_iff₀ (by positivity : 0 < (r:ℝ))]
  rw [mul_comm,mul_div_assoc]
  exact Nat.le_ceil _

/-- Exact operator-norm error at each time. -/
theorem error (A B : Matrix I I ℂ) (T : ℝ) (hr : 0 < r) (t : ℝ) :
    ‖adiabaticPath A B T t - ceilingGridPath A B T r t‖ = excess T r t * ‖A - B‖ := by
  have he : adiabaticPath A B T t - ceilingGridPath A B T r t =
      excess T r t • (A - B) := by
    rw [adiabaticPath,ceilingGridPath,add_sub_add_comm,← sub_smul,← sub_smul,
      smul_sub,excess,sub_sub_sub_cancel_left,← neg_sub (t/T),neg_smul,neg_smul,sub_neg_eq_add]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (nonneg T hr t)]

/-- The solution is the exponential product even in the presence of grid jumps. -/
theorem endpoint (ha : A.IsHermitian) (hb : B.IsHermitian) (ht : 0 < T) (hr : 0 < r)
    (hv : Solves (ceilingGridPath A B T r) V T) :
    V T = word A B T r r := by
  obtain ⟨h,he⟩ := Grid.solves ha hb ht hr
  exact (unique ht.le hv h (Eventually.of_forall fun _ _ => rfl)).trans he

/-- Summing the triangular profiles gives a factor of one half compared with
charging the maximal discrepancy for each whole slice. -/
theorem sampled (ha : A.IsHermitian) (hb : B.IsHermitian) (ht : 0 < T) (hr : 0 < r) :
    ‖run (adiabaticPath A B T) T - word A B T r r‖ ≤ T * ‖A-B‖ / (2*r) := by
  obtain ⟨h,he⟩ := Grid.solves ha hb ht hr
  have hd := integral ht.le (affine ha hb T) h ((integrable ht r 0 T).mul_const ‖A-B‖)
    (Eventually.of_forall fun t _ => (error A B T hr t).le)
  rwa [he,intervalIntegral.integral_mul_const,area ht hr,div_mul_eq_mul_div] at hd

end Grid

end Comparison

end Qatlib.Papers.AdiabPower02.MainResults.Physical
