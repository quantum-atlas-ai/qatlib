/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Residual
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Interpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exponentially small ordered gap in section three

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ}


namespace Caterpillar

/-- The variational bound (10)–(13), with the normalization of the odd vector. -/
theorem normalized_bound (k : ℕ) :
    separation (graph k) cost ≤ 2*(eta k)⁻¹*wave (apex : Tree k)*wave (beam false (Fin.last k)) := by
  have h := gap_form (descent k).connected (zero_energy k) wave_pos (ortho k)
  rw [numerator,zero_mul,sub_zero] at h
  have hp : 0 < eta k := lt_of_lt_of_le (by norm_num) (eta_lower k)
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [wave,wave,Fin.val_last]
  convert h using 1
  · rfl
  · field_simp

/-- The relaxation in (14) is strict because η exceeds one. -/
theorem exponential (k : ℕ) :
    0 < separation (graph k) cost ∧
      separation (graph k) cost < 2*(2/3)^(2*(k+2)-1) := by
  refine ⟨gap_pos (descent k).connected _,(normalized_bound k).trans_lt ?_⟩
  rw [wave,wave,Fin.val_last,show 2*(k+2)-1 = k+2+(k+1) by omega,pow_add _ (k+2) (k+1),← mul_assoc 2 ((2/3:ℝ)^(k+2))]
  have h : 1 < eta k := lt_of_lt_of_le (by norm_num) (eta_lower k)
  have h' : (eta k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
  have h'' : 2*(eta k)⁻¹ < 2 := by linarith
  apply mul_lt_mul_of_pos_right _ (by positivity)
  exact mul_lt_mul_of_pos_right h'' (by positivity)

/-- The exponent is linear in the actual number of vertices. -/
theorem in_size (k : ℕ) :
    separation (graph k) cost < 2*(2/3)^((Fintype.card (Tree k)-2)/3) := by
  rw [size,show (6*(k+2)-1-2)/3 = 2*(k+2)-1 by omega]
  exact (exponential k).2

/-- Already the midpoint of the adiabatic path exhibits the same exponential obstruction. -/
theorem midpoint (k : ℕ) :
    pathGap (graph k) cost (1/2) < (2/3)^(2*(k+2)-1) := by
  have hs : rescaled (cost : Tree k → ℝ) (1/2) = cost := by
    funext i
    norm_num [rescaled]
  rw [rescaled_gap _ _ (by norm_num : (1:ℝ)/2 < 1),hs]
  linarith [(exponential k).2]

end Caterpillar

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
