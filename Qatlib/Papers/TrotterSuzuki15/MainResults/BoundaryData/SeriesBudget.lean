/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.LocalSeries
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A simultaneous convergence and accumulated-error check for the scalar series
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


namespace Obstruction
open Population
variable {α β D E η δ : ℝ} {r : ℕ}


variable {c : ℝ}

/-- One multiplier enforcing both the convergence ratio and
the first-term error condition. It depends on the prescribed
order and the scalar series constant. -/
def calibration (k : ℕ) (c : ℝ) :=
  1 + (2*prefactor k c)^(2*(k+1)) + prefactor k c^(2*(k+1)+1)

/-- The order factor in the displayed geometric ratio is
at least one. -/
theorem prefactor_ge (k : ℕ) (hc : 1 < c) : 1 ≤ prefactor k c := by
  refine one_le_mul_of_one_le_of_one_le hc.le (one_le_pow₀ ?_)
  rw [sourceMacroCount]
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

/-- The calibration controls the two required powers. -/
theorem calibrated (k : ℕ) (hc : 1 < c) :
    0 < calibration k c ∧ (2*prefactor k c)^(2*(k+1)) ≤ calibration k c ∧
      prefactor k c^(2*(k+1)+1) ≤ calibration k c := by
  have hp := zero_lt_one.trans_le (prefactor_ge k hc)
  unfold calibration
  exact ⟨by positivity,by linarith [pow_pos hp (2*(k+1)+1)],
    le_add_of_nonneg_left (by positivity)⟩

/-- At the calibrated demand the ratio is at most one half.
This is an actual convergence check for the unnumbered series. -/
theorem small_quotient (hc : 1 < c) (hn : 1 ≤ n) (he : 0 < ε) (ht : ε ≤ t) (hr : 0 < r)
    (hd : demand q k (calibration k c) (width n) t ε ≤ (r:ℝ)) :
    quotient q k n c (t/r) ≤ 1/2 := by
  let W := width n
  let C := calibration k c
  let a := 2*(C+1)*t*W^(2*q)/ε
  have hw : 1 ≤ W := width_ge (by exact_mod_cast hn)
  have hw₀ := zero_lt_one.trans_le hw
  have ht₀ := he.trans_le ht
  have hC : 0 < C := (calibrated k hc).1
  have hca : C ≤ a := by
    unfold a
    rw [le_div_iff₀ he]
    exact (mul_le_mul (by linarith : C ≤ 2*(C+1)) ht he.le (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw))
  have h₀ := hC.trans_le hca
  have h₁ := zero_lt_one.trans_le (prefactor_ge k hc)
  have hb : 2*prefactor k c ≤ orderRoot k a := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by unfold orderRoot;positivity)
      (show 2*(k+1) ≠ 0 by positivity),root_power _ h₀.le]
    exact (calibrated k hc).2.1.trans hca
  have hu : (t/r)*W^(q-2)*orderRoot k a ≤ 1 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact hd
  have hh := (mul_le_mul_of_nonneg_left hb (show 0 ≤ (t/r)*W^(q-2) by positivity)).trans hu
  change prefactor k c*(t/r)*W^(q-2) ≤ 1/2
  linarith only [hh]

/-- The scalar geometric series satisfies the paper's r-fold
budget at this subdivision. -/
theorem scalar_budget (hq : 2 ≤ q) (hc : 1 < c) (hn : 1 ≤ n)
    (he : 0 < ε) (ht : ε ≤ t) (hr : 0 < r)
    (hd : demand q k (calibration k c) (width n) t ε ≤ (r:ℝ)) :
    Summable (series q k n c (t/r)) ∧
      initialTerm q k n c (t/r) ≤ majorant q k n c (t/r) ∧
      (r:ℝ)*majorant q k n c (t/r) ≤ ε := by
  have hw := width_ge (a := n) (by exact_mod_cast hn)
  have hw₀ := zero_lt_one.trans_le hw
  have ht₀ := he.trans_le ht
  obtain ⟨hs,hl,hb⟩ := series_bounds hq (zero_lt_one.trans hc) (by positivity)
    (small_quotient hc hn he ht hr hd)
  have h₁ := product_charge (calibrated k hc).1 hw ht₀.le he hr hd
  rw [← budget_identity hr] at h₁
  have h₂ : (r:ℝ)*initialTerm q k n c (t/r) ≤ ε/2 := by
    refine le_trans ?_ h₁
    rw [initialTerm]
    gcongr
    exact (calibrated k hc).2.2
  exact ⟨hs,hl,by linarith only [h₂,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) r)]⟩

end Obstruction

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
