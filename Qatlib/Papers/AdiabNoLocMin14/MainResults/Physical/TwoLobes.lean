/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Downhill
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The unnormalized amplitudes and their two boundary recurrences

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

/-- Amplitudes in equation (9). The outermost B₀ and B₁ have equal amplitudes. -/
def wave : Tree k → ℝ
  | .inl none => (2/3)^(k+2)
  | .inl (some _) => (1/8)*(2/3)^(k+2)
  | .inr (_,none) => 2/3
  | .inr (_,some (i,none)) => (2/3)^(i.val+1)
  | .inr (_,some (i,some _)) => ratio i*(2/3)^(i.val+1)

/-- Every coordinate of the vector is strictly positive. -/
theorem wave_pos (x : Tree k) : 0 < wave x := by
  induction x using sites with
  | center | inner | ends | spine => rw [wave]; positivity
  | leaves s i b =>
    rw [wave]
    have hr : 0 < ratio i := lt_trans (by norm_num) (ratio_range i).1
    positivity

/-- Inward recurrence includes the common central site. -/
theorem inward_wave (s : Bool) (i : Fin (k+1)) :
    wave (inward s i) = 2/3*wave (beam s i) := by
  rw [wave,inward]
  split
  · rw [wave]
    dsimp only
    rw [pow_succ _ (i.val+1),mul_comm]
  · have h : i.val = k := by omega
    rw [wave,h,pow_succ _ (k+1),mul_comm]

/-- The exceptional value at B₀ changes the outward recurrence only at B₁. -/
theorem prev_wave (s : Bool) (i : Fin (k+1)) :
    wave (prev s i) = (if i.val = 0 then 1 else 3/2)*wave (beam s i) := by
  rw [wave,prev]
  split
  · rename_i h
    rw [wave,ite_eq_right h.ne']
    dsimp only
    rw [Nat.sub_add_cancel h,pow_succ _ i.val]
    ring
  · have h : i.val = 0 := by omega
    rw [wave,h]
    norm_num

/-- The coefficients 11/12 and 2/3 give precisely the two required neighbor sums. -/
theorem balance (i : Fin (k+1)) :
    (4:ℝ)+valley k (i.val+1) =
      (if i.val = 0 then 1 else 3/2)+2/3+2*ratio i := by
  unfold valley ratio
  push_cast
  split <;> field_simp <;> ring

/-- Neighbor sums along the two noncentral spine segments. -/
theorem beam_eq (s : Bool) (i : Fin (k+1)) :
    ((graph k).degree (beam s i)+cost (beam s i))*wave (beam s i) =
      ∑ y ∈ (graph k).neighborFinset (beam s i), wave y := by
  rw [degree_beam,cost,sum_beam,prev_wave,inward_wave]
  norm_num only [Nat.cast_ofNat]
  rw [balance]
  simp only [wave]
  ring

/-- The central row uses two copies of the same last amplitude. -/
theorem apex_eq (k : ℕ) :
    ((graph k).degree apex+cost (k := k) apex)*wave (k := k) apex =
      ∑ y ∈ (graph k).neighborFinset apex, wave y := by
  rw [degree_apex,cost,valley_base,sum_apex]
  simp only [wave,Fin.val_last,Nat.cast_ofNat]
  rw [pow_succ _ (k+1)]
  ring

end Caterpillar

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
