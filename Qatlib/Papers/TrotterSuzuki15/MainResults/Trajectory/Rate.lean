/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The original piecewise source series and its finite-dimensional growth
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- The two branches of f_j from the statement of Eq. (4). -/
def factor (N j : ℕ) : ℝ := if j < N then 2 else 6*N/j

/-- Per-bracket majorant at the physical segment duration d. -/
def rate (N : ℕ) (d : ℝ) (b : ℕ → ℝ) (j : ℕ) :=
  (factor N j * N * d)^j * b j

/-- The normalized defect tail starts at bracket order q. -/
def series (q N : ℕ) (d : ℝ) (b : ℕ → ℝ) :=
  ∑' i : ℕ, rate N d b (q+i)

/-- Exact left hand side of Eq. (4), indexed by offset from q=2p. -/
def budget (q N r : ℕ) (t : ℝ) (b : ℕ → ℝ) :=
  2*(N:ℝ)^2 * ∑' i : ℕ,
    (factor N (q+i) * N / r)^(q+i) * t^(q+i+1) * b (q+i)

/-- Each branch gives a nonnegative coefficient. -/
theorem factor_nn (N j : ℕ) : 0 ≤ factor N j := by
  unfold factor
  split <;> positivity

/-- The piecewise factor never exceeds six. -/
theorem factor_le (N j : ℕ) : factor N j ≤ 6 := by
  unfold factor
  split
  · norm_num
  next h =>
    rcases j.eq_zero_or_pos with rfl|hj
    · simp
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_not_gt h) (by norm_num)

/-- A single rational expression controls both branches for j positive. -/
theorem factor_fraction (N : ℕ) {j : ℕ} (hj : 0 < j) : factor N j ≤ 6*N/j := by
  unfold factor
  split
  next h =>
    rw [le_div_iff₀ (by positivity)]
    have h' : (j : ℝ) < N := by exact_mod_cast h
    linarith [(Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
  exact le_rfl

/-- Both branches dominate the normalized factorial from the prefix
expansion. This comparison bypasses the floor in the source estimate. -/
theorem weight_le_factor {N j : ℕ} (hN : 0 < N) :
    weight 1 j ≤ (factor N j)^j := by
  unfold factor
  split
  · rw [weight,one_pow]
    refine (div_le_self (by norm_num) ?_).trans (one_le_pow₀ (by norm_num))
    exact_mod_cast Nat.factorial_pos j
  next h =>
    have hj : 0 < j := by omega
    refine (weight_one_le hj).trans (pow_le_pow_left₀ (by positivity) ?_ j)
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The series has nonnegative terms for nonnegative durations and
measurements. -/
theorem rate_nn (N : ℕ) {d : ℝ} {b : ℕ → ℝ} (hd : 0 ≤ d) (hb : ∀ j, 0 ≤ b j)
    (j : ℕ) : 0 ≤ rate N d b j := by
  have hf := factor_nn N j
  exact mul_nonneg (by positivity) (hb j)

/-- Pulling the duration out of every term recovers the printed
powers t^(j+1) and r^(-j) exactly. -/
theorem budget_eq (q N r : ℕ) (t : ℝ) (b : ℕ → ℝ) :
    budget q N r t b = 2*(N:ℝ)^2 * (series q N (t/r) b * t) := by
  unfold budget series
  rw [← tsum_mul_right]
  congr 1
  refine tsum_congr fun i => ?_
  rw [rate,pow_succ t,show factor N (q+i)*N*(t/r) = factor N (q+i)*N/r*t by ring,mul_pow]
  ring

/-- A functional majorant for the true finite-dimensional input profile,
used only to establish absolute convergence of Eq. (4). -/
theorem beta_growth (hs : List (Matrix I I ℂ)) (v : Space I) (t : ℝ)
    (hskew : ∀ X ∈ hs, Xᴴ = -X) (j : ℕ) :
    beta hs v t j ≤ (2*suzukiMass hs)^j * (suzukiMass hs * ‖v‖) := by
  have hm := general_trotter_mass_nonneg hs
  refine Profile.beta_le (b := fun n => (2*suzukiMass hs)^n * (suzukiMass hs * ‖v‖))
    ?_ j (by positivity)
  intro s _ B hb w hw
  have ho : ‖orbit hs.sum v s‖ ≤ ‖v‖ := contract v
    (general_trotter_exp_unitary _ _ (SourceMainTheorem.source_sum_antiHermitian hs hskew))
  dsimp only
  rw [← mul_assoc]
  refine (norm_state _ _).trans (mul_le_mul ?_ ho (norm_nonneg _) (by positivity))
  exact (nested_bound w B fun X hx => letter_le_mass hs (hw X hx)).trans
    (mul_le_mul_of_nonneg_left (letter_le_mass hs hb) (by positivity))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
