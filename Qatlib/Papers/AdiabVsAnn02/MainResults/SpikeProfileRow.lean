/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeShapeRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Checking every row around the spike

On the two sides of the spike the inward and outward rates are
interchanged. At zero weight the missing neighbor has zero rate.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

variable {R x m : ℝ}

private def test (R x : ℝ) := shape R |x|

private theorem left (hR : 64 ≤ R) (hr : R^2=4*m)
    (hx : x ≤ -1) (hl : -m ≤ x) :
    (1-40/R)*test R x ≤
      (3*m-x)/4*(test R x-test R (x+1))+
        3*(m+x)/4*(test R x-test R (x-1)) := by
  have hm : 0 ≤ m := by linarith [sq_nonneg R]
  have h := shape_step hR (by linarith : 0 ≤ -x) (by linarith : 0 ≤ (3*m-x)/4)
    (by linarith : 0 ≤ 3*(m+x)/4) (by ring) (by linarith)
  rw [test,test,test,abs_of_nonpos (by linarith : x ≤ 0),
    abs_of_nonpos (by linarith : x+1 ≤ 0),abs_of_nonpos (by linarith : x-1 ≤ 0),
    show -(x+1) = -x-1 by ring,show -(x-1) = -x+1 by ring]
  exact h

private theorem right (hR : 64 ≤ R) (hr : R^2=4*m)
    (hx : 1 ≤ x) (hu : x ≤ 3*m) :
    (1-40/R)*test R x ≤
      (3*m-x)/4*(test R x-test R (x+1))+
        3*(m+x)/4*(test R x-test R (x-1)) := by
  have hm : 0 ≤ m := by linarith
  have h := shape_step hR (by linarith : 0 ≤ x) (by linarith : 0 ≤ 3*(m+x)/4)
    (by linarith : 0 ≤ (3*m-x)/4) (by ring) (by linarith)
  rw [test,test,test,abs_of_nonneg (by linarith : 0 ≤ x),
    abs_of_nonneg (by linarith : 0 ≤ x+1),abs_of_nonneg (by linarith : 0 ≤ x-1)]
  exact h.trans_eq (add_comm _ _)

/-- A positive comparison at absolute distance from the spike. -/
def candidate (k : ℕ) (R : ℝ) (w : ℕ) := shape R |(w:ℝ)-k|

private theorem generator_eq (k w : ℕ) (R : ℝ) :
    let y := (w:ℝ)-k
    generator (4*k) (1/4) (candidate k R) w =
      (3*k-y)/4*(test R y-test R (y+1))+
        3*(k+y)/4*(test R y-test R (y-1)) := by
  intro y
  have hu : candidate k R (w+1) = test R (y+1) := by
    rw [candidate,test,Nat.cast_succ,show (w:ℝ)+1-k=y+1 by unfold y; ring]
  rw [generator,hu,Nat.cast_mul,Nat.cast_ofNat,show candidate k R w=test R y from rfl]
  by_cases hw : w=0
  · unfold y
    rw [hw,Nat.cast_zero]
    ring
  have hl : candidate k R (w-1) = test R (y-1) := by
    rw [candidate,test,Nat.cast_sub (by omega : 1 ≤ w),Nat.cast_one,
      show (w:ℝ)-1-k=y-1 by unfold y; ring]
  rw [hl]
  unfold y
  ring

/-- The full transformed comparison, including the spike term
divided by the one-bit energy at resonance. -/
theorem candidate_row {k w : ℕ} (hk : 0 < k) (hw : w ≤ 4*k) (hR : 64 ≤ R)
    (hr : R^2=4*k) :
    (1-40/R)*candidate k R w ≤ generator (4*k) (1/4) (candidate k R) w +
      (if w=k then 3*(k:ℝ)/2 else 0)*candidate k R w := by
  rw [generator_eq,show candidate k R w=test R ((w:ℝ)-k) from rfl]
  rcases lt_trichotomy w k with h|h|h
  · have hu : (w:ℝ)+1 ≤ k := by exact_mod_cast h
    rw [ite_eq_right h.ne,zero_mul,add_zero]
    exact left hR hr (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) w])
  · subst w
    have hc := shape_center hR (by exact_mod_cast hk : (1:ℝ) ≤ k)
    simp only [sub_self,zero_add,zero_sub,test,abs_zero,abs_neg,abs_one,ite_true]
    linarith only [hc]
  · have hu : (k:ℝ)+1 ≤ w := by exact_mod_cast h
    have hv : (w:ℝ) ≤ 4*k := by exact_mod_cast hw
    rw [ite_eq_right h.ne',zero_mul,add_zero]
    exact right hR hr (by linarith) (by linarith)

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
