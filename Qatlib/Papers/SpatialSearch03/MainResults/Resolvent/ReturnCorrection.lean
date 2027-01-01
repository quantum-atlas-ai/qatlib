/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReturnUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A telescoping correction from the error in the moment recurrence

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- Explicit finite bound for the variance tail. Only the two latest
return probabilities are needed. The last term is zero for the unweighted
series and bounds the remaining unweighted tail for the weighted series. -/
def returnCorrection (d w k : ℕ) : ℝ :=
  (2*(k:ℝ)+1)*(w*((k:ℝ)+1)+1)*(returnMoment d (k-1)-returnMoment d k) +
    (2+w*(4*(k:ℝ)+5))*returnMoment d k +
    4*w/((d:ℝ)-2)*((2*(k:ℝ)+1)*returnMoment d k)

/-- Subtracting the variance bound gives a candidate lower estimate. -/
def returnLower (d w k : ℕ) :=
  returnUpper d w k - ((d:ℝ)-1)/4 * returnCorrection d w k

/-- Every term in the correction is nonnegative above dimension two. -/
theorem returnCorrection_nonneg (hd : 2 < d) (w k : ℕ) : 0 ≤ returnCorrection d w k := by
  have : NeZero d := ⟨by omega⟩
  have hx : 0 < (d:ℝ)-2 := sub_pos.mpr (by exact_mod_cast hd)
  have hy := returnMoment_nonneg d k
  have hz := sub_nonneg.mpr (returnMoment_antitone d (Nat.sub_le k 1))
  unfold returnCorrection
  positivity

/-- The correction telescopes to the desired multiple of the second
difference, plus a nonnegative multiple of the recurrence deficit. -/
theorem returnCorrection_step (hd : 2 < d) (w k : ℕ) :
    returnCorrection d w k - returnCorrection d w (k+1) =
      (2*(k:ℝ)+1)*(w*((k:ℝ)+1)+1)*
        (returnMoment d (k-1)-2*returnMoment d k+returnMoment d (k+1))
      + 4*w/((d:ℝ)-2)*returnGap d k := by
  have hx : 0 < (d:ℝ)-2 := sub_pos.mpr (by exact_mod_cast hd)
  unfold returnCorrection returnGap
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

/-- After the first step, increasing the truncation index improves the
lower estimate for either of the two return series. -/
theorem returnLower_step (hd : 2 < d) {w k : ℕ} (hw : w = 0 ∨ w = 2) (hk : 0 < k) :
    returnLower d w k ≤ returnLower d w (k+1) := by
  have : NeZero d := ⟨by omega⟩
  have hx : 0 < (d:ℝ)-2 := sub_pos.mpr (by exact_mod_cast hd)
  have hy : 0 ≤ (d:ℝ)-1 := by linarith
  have he := returnCorrection_step (k:=k) hd w
  have ht := mul_le_mul_of_nonneg_left (returnGap_upper d hk)
    (by positivity : 0 ≤ (w:ℝ)*(k+1)+1)
  have ha := mul_nonneg (by positivity : 0 ≤ ((d:ℝ)-1)/4 * (4*w/((d:ℝ)-2)))
    (returnGap_nonneg d k)
  unfold returnLower
  linarith only [ht,ha,returnUpper_step d k hw,congrArg (fun x => ((d:ℝ)-1)/4*x) he]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
