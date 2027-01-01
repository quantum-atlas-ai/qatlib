/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Charge
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.PrintedOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The valid large-scale regime and the integer segment charge
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}
open SourceTermCount
variable {p r : ℕ} {s y M L : ℝ}

/-- No small-expression or rounding regime is involved. Both
the time-height ratio and the (5) charge become arbitrarily
large, uniformly in positive integer order. -/
theorem grows (hM : 1 ≤ M) :
    ∀ᶠ s : ℝ in atTop, ∀ hs : 1 ≤ s, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, Accuracy s ε →
      let y := height (initial (valid hs).1 (valid hs).2) n
      M ≤ y ∧ M ≤ y*clock/ε ∧ ∀ p : ℕ, 0 < p → M ≤ charge p y ε := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (Trajectory.factor_obstruction (2*M))
  have ht : Tendsto (fun s : ℝ => speed/2*s) atTop atTop :=
    by
      rw [show (fun s : ℝ => speed/2*s) = fun s : ℝ => s*(speed/2) by funext; ring]
      exact (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop).atTop_mul_const (by have := speed_pos; positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (max M A))] with s hu hs n hn ε he
  dsimp only
  let y := height (initial (valid hs).1 (valid hs).2) n
  obtain ⟨h₁,h₂⟩ := height_scale hs hn
  obtain ⟨hy,hr,_⟩ := ratio hs he h₁ h₂
  have hl : M ≤ y := (le_max_left _ _).trans (hu.trans hy)
  refine ⟨hl,hl.trans hr,fun p hp => ?_⟩
  have hi := hA (y*clock/ε) ((le_max_right _ _).trans (hu.trans (hy.trans hr))) p hp
  have hm := zero_lt_one.trans_le hM
  have hc : 2*M ≤ Trajectory.orderFactor p (y*clock/ε) :=
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _))).trans hi.le
  rw [charge_formula p (hm.le.trans hl) (he.pos hs)]
  exact (le_of_eq (show M = 1/2*(2*M) by ring)).trans
    (mul_le_mul (two_prefactor hp).1 hc (by positivity) (by linarith [(two_prefactor hp).1]))

/-- The quartic physical lower bound strictly exceeds any
fixed affine function of a cubic upper bound at large scale. -/
theorem quartic (A : ℝ) (hL : 0 ≤ L) :
    ∀ᶠ s : ℝ in atTop, (A*s^3+L)*spacing s < 1/8 := by
  filter_upwards [eventually_ge_atTop 1,eventually_gt_atTop (8*(A+L))] with s hs h
  have hp := zero_lt_one.trans_le hs
  rw [spacing,← div_eq_mul_one_div,div_lt_iff₀ (by positivity)]
  have hh := mul_lt_mul_of_pos_right h (by positivity : 0 < s^3)
  have hl : L ≤ L*s^3 := le_mul_of_one_le_right hL (one_le_pow₀ hs)
  linarith only [hh,hl]

/-- The integer count prescribed in (14) lies between ten times
(5) and that amount plus a single uncompressed block. -/
theorem rounded (hp : 0 < p) (hy : 0 ≤ y) (he : 0 < ε) :
    let r := sourceSegments p 2 (Trajectory.rowMax rows) y clock ε
    10*charge p y ε ≤ ((r*size p:ℕ):ℝ) ∧
      ((r*size p:ℕ):ℝ) ≤ 10*charge p y ε + (size p:ℝ) := by
  have hb : 0 ≤ Trajectory.rowMax rows := by rw [beta]; norm_num
  have ht : 0 ≤ clock := by linarith [clock_range.1]
  have hN : (size p:ℝ) = sourceMacroCount 2 p := by
    unfold size sourceMacroCount
    push_cast
    ring
  dsimp only
  rw [Nat.cast_mul,hN]
  exact ⟨Trajectory.Fock.count_lower hp (by norm_num) hb,
    Trajectory.cost_rounded hp (by norm_num) hb hy ht he⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
