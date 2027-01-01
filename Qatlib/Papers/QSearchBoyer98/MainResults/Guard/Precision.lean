/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Guard.Radius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A conservative register choice retaining the simplified error guarantee
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Guard

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive


variable (N : ℕ) (c : ℝ)

/-- Add one first-pass amplitude bin to the observed square root. This
quantity requires no access to t. -/
def upper (z : Fin (first N c)) := sqrt (estimate N z) + tolerance N (first N c)

/-- A corrected variant for users who need the simplified radius itself.
Only the second-register precision differs from the source procedure. -/
def second (z : Fin (first N c)) := dyadic (c * upper N c z * sqrt N)

theorem possible (z : Fin (first N c)) : 2 ≤ second N c z := two_le _

/-- Exact charge for this branch, in controlled marking calls. -/
def cost (z : Fin (first N c)) :=
  (first N c - 1) + (second N c z - 1)

/-- The bracket contains the true count amplitude on the good event. -/
theorem bracket (hN : 0 < N) (hn : t ≤ N)
    {z : Fin (first N c)} (hz : z ∈ close (first N c) (phase N t)) :
    sqrt t ≤ upper N c z ∧ upper N c z ≤ sqrt t + 2*tolerance N (first N c) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (accuracy hN hn hz)
  unfold upper
  constructor <;> linarith

/-- This precision suffices for the sharper radius on every good first
label, even an underestimate. -/
theorem guarded (hN : 0 < N) (ht : 0 < t) (hn : t ≤ N) (hc : 0 < c)
    {z : Fin (first N c)} (hz : z ∈ close (first N c) (phase N t))
    {w : Fin (second N c z)} (hw : w ∈ close (second N c z) (phase N t)) :
    |estimate N w - t| < radiusAt c t := by
  refine precise hN ht hn hc (le_trans ?_ (covers (c * upper N c z * sqrt N))) hw
  have h := (bracket N c hN hn hz).1
  gcongr

/-- Jointly good first labels keep the same order of cost as the original
choice, including the dyadic rounding of both precisions. -/
theorem charged (hN : 0 < N) (ht : 0 < t) (hn : t ≤ N) (hc : 14 ≤ c)
    {z : Fin (first N c)} (hz : z ∈ close (first N c) (phase N t)) :
    (cost N c z:ℝ) < 5*c*sqrt N*sqrt t := by
  have hp : 0 < c := by linarith
  have hs : 1 ≤ sqrt t := Real.one_le_sqrt.mpr (by exact_mod_cast ht)
  have ht' : 1 ≤ sqrt N := hs.trans (Real.sqrt_le_sqrt (by exact_mod_cast hn))
  have he : 2 ≤ c*sqrt N := by nlinarith only [ht',hc]
  have hu : upper N c z ≤ 3/2 * sqrt t := by
    linarith only [(bracket N c hN hn hz).2,hs,first_bound N c hc,small.2.1]
  have hv : c * upper N c z * sqrt N ≤ c*(3/2 * sqrt t)*sqrt N := by gcongr
  have hy : 2 ≤ c*(3/2 * sqrt t)*sqrt N := by
    linarith only [he,mul_le_mul_of_nonneg_left hs (show 0 ≤ c*sqrt N by positivity)]
  have hi := dyadic_lt he
  have hj := round_up hy hv
  have hm : (cost N c z:ℝ) ≤ (first N c:ℝ) + (second N c z:ℝ) := by
    exact_mod_cast Nat.add_le_add (Nat.sub_le _ 1) (Nat.sub_le _ 1)
  refine hm.trans_lt ?_
  unfold first second
  linarith only [hi,hj,mul_le_mul_of_nonneg_left hs (show 0 ≤ c*sqrt N by positivity)]

end Qatlib.Papers.QSearchBoyer98.MainResults.Guard
