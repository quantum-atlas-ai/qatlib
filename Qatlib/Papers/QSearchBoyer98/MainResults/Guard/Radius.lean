/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Exact
public import Qatlib.Papers.QSearchBoyer98.MainResults.Sec5CountingAccuracy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# When the simplified second-pass error radius is valid
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Guard

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive


/-- The simplified radius obtained by substituting the true count. -/
def radiusAt (c : ℝ) (t : ℕ) := 2*pi/c + pi^2/(c^2*t)

/-- Strict amplitude control for any query precision and either peak. -/
theorem strict (hN : 0 < N) (ht : t ≤ N) {z : Fin P}
    (hz : z ∈ close P (phase N t)) :
    |sqrt (estimate N z) - sqrt t| < tolerance N P := by
  obtain ⟨a,h,he⟩ := (Finset.mem_filter.mp hz).2
  rw [← exact_root hN ht,← observed N z he,abs_sub_comm]
  exact (lipschitz _ _ _).trans_lt (mul_lt_mul_of_pos_left h (by positivity))

/-- Error transfer using a positive lower bound on the actual register
size. The hidden count is required only in this hypothesis. -/
theorem precise (hN : 0 < N) (ht : 0 < t) (hn : t ≤ N)
    {c : ℝ} (hc : 0 < c) (hP : c * sqrt t * sqrt N ≤ P)
    {w : Fin P} (hw : w ∈ close P (phase N t)) :
    |estimate N w - t| < radiusAt c t := by
  have hp : (0:ℝ) < P := lt_of_lt_of_le (by positivity) hP
  have hq : 0 < pi / (c*sqrt t) := by positivity
  have hl : tolerance N P ≤ pi/(c*sqrt t) := by
    unfold tolerance
    field_simp
    linarith only [hP]
  have ha := (strict hN hn hw).trans_le hl
  have he : sqrt (estimate N w) + sqrt t ≤ 2*sqrt t + pi/(c*sqrt t) := by
    linarith only [(abs_lt.mp ha).2]
  have hi : estimate N w - t =
      (sqrt (estimate N w) - sqrt t) * (sqrt (estimate N w) + sqrt t) := by
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (nonnegative N w),Real.sq_sqrt (by positivity)]
  rw [hi,abs_mul,abs_of_nonneg (by positivity : 0 ≤ sqrt (estimate N w) + sqrt t)]
  refine (mul_lt_mul_of_pos_right ha (by positivity : 0 < sqrt (estimate N w) + sqrt t)).trans_le ?_
  refine (mul_le_mul_of_nonneg_left he hq.le).trans_eq ?_
  rw [radiusAt,mul_add,← sq,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  congr 1
  field_simp

/-- Without changing the paper's register rule, the simplified radius is
valid whenever the first estimate is at least the true count. -/
theorem from_above (hN : 0 < N) (ht : 0 < t) (hn : t ≤ N)
    {c : ℝ} (hc : 0 < c) (z : Fin (first N c)) (hu : t ≤ estimate N z)
    {w : Fin (nextSize N c z)} (hw : w ∈ close (nextSize N c z) (phase N t)) :
    |estimate N w - t| < radiusAt c t := by
  refine precise hN ht hn hc ?_ hw
  refine le_trans ?_ (covers (c * sqrt (estimate N z * N)))
  rw [Real.sqrt_mul (nonnegative N z),← mul_assoc]
  gcongr

end Qatlib.Papers.QSearchBoyer98.MainResults.Guard
