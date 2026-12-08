module

import Qatlib.Concepts.Annealing.TunnelingObservableBound
import Mathlib.Tactic.NormNum

namespace QatlibTests.TunnelingObservableBound

open Qatlib.Concepts.Annealing.TunnelingObservableBound

private def flip : Bool ≃ Bool := Equiv.swap false true

private def energy (x : Bool) : ℝ := if x then 3 else 1

example :
    matrixCommutator (transverseStep flip 2) (diagonalPotential energy) false true = 4 := by
  rw [transverse_commutator_entry]
  norm_num [flip, energy]

example :
    matrixCommutator (transverseStep flip 2) (diagonalPotential energy) true false = -4 := by
  rw [transverse_commutator_entry]
  norm_num [flip, energy]

example : variance (ContinuousLinearMap.id ℂ ℂ) (1 : ℂ) = 0 := by
  norm_num [variance, fluctuation, expectation, inner_self_eq_norm_sq_to_K]

example (A : ℂ →L[ℂ] ℂ) (symmetric : A.toLinearMap.IsSymmetric) :
    |deriv (fun _ : ℝ => expectation A (1 : ℂ)) 0| ≤
      2 * ‖fluctuation (0 : ℂ →L[ℂ] ℂ) 1‖ * ‖fluctuation A 1‖ := by
  have zeroSymmetric : (0 : ℂ →L[ℂ] ℂ).toLinearMap.IsSymmetric := by
    intro u v
    simp
  exact real_time_expectation_bound 0 A zeroSymmetric symmetric (fun _ => (1 : ℂ)) 0
    (by simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ))

end QatlibTests.TunnelingObservableBound
