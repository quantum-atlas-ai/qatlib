/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Growth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Order selection and subpower overhead without a uniform local constant
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Order
variable {c : ℕ → ℝ} {a b X Y : ℝ}


/-- For every positive exponent, the normalized minimum is
eventually below that power. The threshold may depend on the
constants but works for all Y≥1 at once. -/
theorem subpower (hc : ∀ k, 0 < c k) (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 1 ≤ Y → (minimum c X Y:ℝ) < Y*X^a := by
  obtain ⟨k,hk⟩ := small_rate ha
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (sub_pos.mpr hk)).eventually (eventually_gt_atTop (scale c k))]
    with X hx hl
  intro Y hy
  have hX := zero_lt_one.trans_le hx
  have hY := zero_lt_one.trans_le hy
  have hs : scale c k * X^rate k < X^a := by
    change scale c k < X^(a-rate k) at hl
    rwa [Real.rpow_sub hX,lt_div_iff₀ (by positivity)] at hl
  refine lt_of_le_of_lt (Nat.cast_le.mpr (minimal c X Y k)) ?_
  refine lt_of_le_of_lt (cost_bound (hc k) hx hy).2 ?_
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left hs hY

/-- A minimizer below a specified order would pay at least
the corresponding power of the scale X. -/
theorem short_index (hc : ∀ k, 0 < c k) (hx : 1 ≤ X) (hy : 1 ≤ Y)
    (h : winner c X Y ≤ k) : Y*X^rate k ≤ (minimum c X Y:ℝ) := by
  have hX := zero_lt_one.trans_le hx
  have hY := zero_lt_one.trans_le hy
  refine le_trans ?_ (cost_bound (hc (winner c X Y)) hx hy).1
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (rate_anti h)) hY.le

/-- The minimizing order necessarily diverges with X. This
holds without monotonicity or a growth assumption on c. -/
theorem diverging (hc : ∀ k, 0 < c k) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 1 ≤ Y → k < winner c X Y := by
  filter_upwards [eventually_ge_atTop 1,subpower hc (rate_pos k)] with X hx he
  exact fun Y hy => lt_of_not_ge fun h => (he Y hy).not_ge (short_index hc hx hy h)

/-- The normalized count also grows without bound, since the
full charge of the winning block has to be paid. -/
theorem unbounded_overhead (hc : ∀ k, 0 < c k) (b : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 1 ≤ Y → b*Y < (minimum c X Y:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop 1,diverging hc k] with X hx he
  intro Y hy
  have hY := zero_lt_one.trans_le hy
  let j := winner c X Y
  have hj : k < 4*5^j := by
    have hh : k < j := he Y hy
    have hs : j < 5^j := Nat.lt_pow_self (by decide)
    omega
  have hp : b < (4:ℝ)*5^j := hk.trans (by exact_mod_cast hj)
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hp hY) ?_
  refine le_trans ?_ (cost_bound (hc j) hx hy).1
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right hY.le (Real.one_le_rpow hx (rate_pos j).le)) (by positivity)

end Order

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
