/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Modes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The periodic nearest-neighbor Laplacian

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


/-- Degree minus both cyclic neighbors, including both orientations at side length two. -/
def periodicLap (n d : ℕ) : Matrix (V n d) (V n d) ℂ :=
  .of fun x y => ∑ i : Fin d, ((if x = y then 2 else 0) -
    (if x + step n i = y then 1 else 0) - (if x - step n i = y then 1 else 0))

theorem periodicLap_apply (ψ : V n d → ℂ) (x : V n d) :
    (periodicLap n d *ᵥ ψ) x =
      ∑ i, (2 * ψ x - ψ (x + step n i) - ψ (x - step n i)) := by
  simp only [periodicLap,mulVec,dotProduct,of_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [sub_mul,sum_sub_distrib,ite_mul]

theorem periodicLap_uniform (n d : ℕ) [NeZero n] :
    periodicLap n d *ᵥ Uniform (V n d) = 0 := by
  funext x
  rw [periodicLap_apply,Pi.zero_apply]
  refine sum_eq_zero fun i _ => ?_
  unfold Uniform
  ring

/-- The nearest-neighbor eigenvalues in the unscaled Hamiltonian. -/
def energy (m : V n d) := dispersion (waveVector n m)

/-- The tensor character with momentum m is an eigenvector of the actual stencil. -/
theorem periodicLap_mode (m : V n d) :
    periodicLap n d *ᵥ mode m = (energy m : ℂ) • mode m := by
  funext x
  rw [periodicLap_apply,Pi.smul_apply,smul_eq_mul,energy,mode_apply,
    mul_left_comm (dispersion _ : ℂ),← wave_laplacian,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mode_apply]
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
