/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearIsolation
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical affine path and its spectral input

The time is the physical duration of the unit interval in s.
Only the field strength and the positive block count are inputs.
Both the derivative and the gap estimate are proved here for the
actual matrix of Eq. (32).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open LinearEvolution Matrix Real Set
open scoped Matrix.Norms.L2Operator
variable {n m : ℕ} {d : ℝ}

/-- The lower gap used for the execution estimate. -/
def certified (n : ℕ) (d : ℝ) := min 1 d/(384*√(n:ℝ))

/-- Constant slope of the actual reduced Hamiltonian in normalized time. -/
def slope (n : ℕ) (d : ℝ) := lift (spikeHP n)-d • lift (unitDriver n)

/-- The two forms of the interpolation agree exactly after
complexification of the actual matrix. -/
theorem affine (n : ℕ) (d s : ℝ) :
    d • lift (unitDriver n)+s • slope n d = lift (spikeField n d s) := by
  have h : spikeField n d s = d • unitDriver n+s • (spikeHP n-d • unitDriver n) := by
    ext i j
    simp only [spikeField,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  rw [h,lift_add,lift_scale,lift_scale,lift_sub,lift_scale,slope]

/-- Actual affine spectral data for n = 4m and a positive field.
The input spectral estimate is supplied by the matrix argument. -/
def path (hm : 0 < m) (hd : 0 < d) : Data (EuclideanSpace ℂ (Fin (4*m+1))) where
  A := d • lift (unitDriver (4*m))
  B := slope (4*m) d
  g := certified (4*m) d
  self := fun s => by rw [affine]; exact lift_self (spikeField_isHermitian _ _ _)
  isolated := by
    intro s hs
    rw [affine]
    apply isolate (spikeField_isHermitian _ _ _) (by rw [Fintype.card_fin]; omega)
    · unfold certified
      positivity
    · exact gap_lower hm hd hs

/-- The path used by the evolution is exactly the one whose
ordered eigenvalues were bounded. -/
theorem path_eq (hm : 0 < m) (hd : 0 < d) (s : ℝ) :
    (path hm hd).H s = lift (spikeField (4*m) d s) := affine _ _ _

/-- Operator norm of the physical velocity with respect to s.
This estimate has no assumption on the derivative of the gap. -/
theorem slope_bound (n : ℕ) (hd : 0 < d) :
    ‖slope n d‖ ≤ (1+d)*n := by
  have hi := norm_bound (unitDriver_isHermitian n) (Nat.cast_nonneg n) driver_range
  have hf := norm_bound (spikeHP_isHermitian n) (Nat.cast_nonneg n) problem_range
  unfold slope
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  linarith only [hf,mul_le_mul_of_nonneg_left hi hd.le]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
