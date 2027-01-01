/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.MixedLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The cost scale for one fixed height and decreasing precision
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- One fixed multiplier takes account of the measured
height and the normalization of the superposition. -/
def dilation (y : ℝ) := 2*max 1 (y*‖raw‖)

/-- Upper control of the height-time ratio for any requested
precision exceeding the next channel threshold. -/
theorem mixed_ratio (hy : 0 ≤ y) (he : tolerance (n+1) < ε) :
    y*clock/ε ≤ 16*cap*(dilation y*resolution n)^6 := by
  have ht := tolerance_pos (n+1)
  have hc := zero_lt_one.trans_le cap_one
  have hs := zero_lt_one.trans_le (resolution_ge n)
  have hr := zero_lt_one.trans_le raw_norm
  have hi : resolution (n+1) ≤ 2*resolution n := by
    simp [resolution]
    linarith
  let z := max 1 (y*‖raw‖)
  have hb : 1 ≤ z := le_max_left _ _
  have hz : y*‖raw‖ ≤ z^6 := (le_max_right _ _).trans
    (le_self_pow₀ hb (by decide : 6 ≠ 0))
  calc
    _ ≤ y / tolerance (n+1) := div_le_div₀ hy
      (mul_le_of_le_one_right hy clock_range.2) ht he.le
    _ = 16*(y*‖raw‖)*resolution (n+1)^6 := by rw [tolerance_formula,one_div,div_inv_eq_mul]; ring
    _ ≤ 16*(cap*z^6)*(2*resolution n)^6 := by
      have : y*‖raw‖ ≤ cap*z^6 :=
        hz.trans (le_mul_of_one_le_left (by positivity) cap_one)
      gcongr
      exact zero_le_one.trans (resolution_ge _)
    _ = _ := by change _ = 16*cap*(2*z*resolution n)^6; ring

/-- The upper bound is cubic in the channel parameter, for all
precisions in the band and any one fixed positive order. -/
theorem mixed_charge (hp : 0 < p) (hy : 0 ≤ y) (he : tolerance (n+1) < ε)
    (hr : 1 ≤ y*clock/ε) :
    charge p y ε ≤ (coefficientCost p * dilation y^3)*resolution n^3 := by
  have hs : 1 ≤ dilation y * resolution n :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left _ _)) (resolution_ge n)
  exact (charge_upper hp hs hy ((tolerance_pos _).trans he) hr
    (mixed_ratio hy he)).trans_eq (by ring)

/-- At sufficiently high accuracy the ratio and the claimed
charge exceed any fixed threshold. This holds uniformly in
every positive integer order. -/
theorem mixed_grows (hy : 0 < y) (hM : 1 ≤ M) :
    ∃ η > 0, ∀ ε : ℝ, 0 < ε → ε ≤ η →
      M ≤ y*clock/ε ∧ ∀ p : ℕ, 0 < p → M ≤ charge p y ε := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (Trajectory.factor_obstruction (2*M))
  have ht : 0 < clock := by linarith [clock_range.1]
  have hm := zero_lt_one.trans_le hM
  have ha := hm.trans_le (le_max_left M A)
  refine ⟨y*clock/max M A,by positivity,fun ε he h => ?_⟩
  have hl : max M A ≤ y*clock/ε := (le_div_iff₀ he).mpr
    (by rw [mul_comm]; exact (le_div_iff₀ ha).mp h)
  refine ⟨(le_max_left _ _).trans hl,fun p hp => ?_⟩
  have hi := hA _ ((le_max_right _ _).trans hl) p hp
  have hc : 2*M ≤ Trajectory.orderFactor p (y*clock/ε) :=
    (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _))).trans hi.le
  rw [charge_formula p hy.le he]
  exact (le_of_eq (show M = 1/2*(2*M) by ring)).trans
    (mul_le_mul (two_prefactor hp).1 hc (by positivity) (by linarith [(two_prefactor hp).1]))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
