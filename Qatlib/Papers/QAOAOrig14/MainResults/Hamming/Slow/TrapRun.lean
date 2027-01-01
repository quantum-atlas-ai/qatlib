/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapTracking
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.ShortRun
public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightDynamics
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Return to the original QAOA comparison on all computational basis strings
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Adiabatic

/-- Both papers start in precisely the same uniform superposition. -/
theorem initial_eq (n : ℕ) : Adiabatic.uniform (Fin n) = WeightSector.uniform n := by
  apply WithLp.ofLp_injective
  funext z
  change plus (Fin n) z = (√((1/2:ℝ)^n):ℂ)
  rw [plus,Fintype.card_fin,← Complex.ofReal_inv,← Complex.ofReal_pow]
  apply congrArg Complex.ofReal
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [pow_right_comm,inv_pow,sq_sqrt (by norm_num),sq_sqrt (by positivity),one_div]

private theorem mixer_eq (n : ℕ) :
    Complex.ofRealHom.mapMatrix (WeightSector.transverse n) = mixer (Fin n) := by
  ext i j
  simp only [RingHom.mapMatrix_apply,WeightSector.transverse,Matrix.map_apply,
    Matrix.of_apply,map_sum,apply_ite Complex.ofRealHom,map_one,map_zero,mixer,Matrix.sum_apply,bitX]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : j = Function.update i x (!i x)
  · simp [Annealing.flip,toggle,h]
  · simp [Annealing.flip,toggle,h,Ne.symm h]

private theorem driver_eq (n : ℕ) :
    op (mixer (Fin n)) = lift (WeightSector.transverse n) := by
  rw [lift,mixer_eq]

/-- The two representations of the transverse path use exactly
the same incident-pair coefficient, with no change of time scale. -/
theorem start_eq (n : ℕ) : start n =
    lift ((Nat.choose (n-1) 2:ℝ) • WeightSector.driver n) := by
  have h₁ : lift (1 : Matrix (Annealing.Bits n) (Annealing.Bits n) ℝ) = 1 := by
    simp [lift]
  rw [start,driver_eq,lift_scale,WeightSector.driver,lift_sub,lift_scale,lift_scale,h₁]
  unfold coefficient
  push_cast
  module

/-- Agreement on the exact finite cubic, including lower-order terms. -/
theorem finish_eq (n : ℕ) : finish n =
    lift (WeightSector.diagonalCost n (cost13 3 n)) := by
  have he : Complex.ofRealHom.mapMatrix (WeightSector.diagonalCost n (cost13 3 n)) =
      driver (cost (n := n)) := by
    ext i j
    by_cases h : i=j <;> simp [WeightSector.diagonalCost,driver,cost,h]
  rw [lift,he]
  rfl

/-- Equality of the full bit-space paths of the two implementations. -/
theorem path_eq (n : ℕ) : path n =
    WeightSector.large n (cost13 3 n) (Nat.choose (n-1) 2) := by
  funext s
  rw [path,line,start_eq,finish_eq,WeightSector.large,WeightSector.full,lift_add,
    lift_scale,lift_scale _ s,lift_scale _ (1-s),lift_scale]

/-- The exact evolution used by the original QAOA comparison is the
isometric expansion of the trajectory bounded by the right-well proof. -/
theorem run_eq (n : ℕ) (T s : ℝ) : run n T s = WeightSector.embed n (evolved n T s) := by
  rw [run,path_eq,initial_eq]
  exact WeightSector.cubic_evolution n 3 T s

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
