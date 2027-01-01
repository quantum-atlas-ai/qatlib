/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Printed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching cutoff exponents of the optimizing schedule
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


/-- Leading cutoff exponent after optimization. -/
def base (q : ℕ) := (q:ℝ)/4-1/2

/-- At fixed positive time, both physical scales diverge as
the integral cutoff increases for q>2. -/
theorem scales (hq : 2 < q) (ht : 0 < t) (he : 0 < ε) :
    Tendsto (fun m => ratio q m t ε) atTop atTop ∧
    Tendsto (fun m => duration q m t) atTop atTop := by
  have h : (2:ℝ) < q := by exact_mod_cast hq
  simp only [ratio_eq,duration_eq hq.le]
  constructor
  · have hi := (tendsto_rpow_atTop (show 0 < (q:ℝ)/2 by linarith)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def,div_eq_mul_inv] using
      (hi.const_mul_atTop ht).atTop_mul_const (inv_pos.mpr he)
  exact ((tendsto_rpow_atTop (show 0 < (q:ℝ)/4-1/2 by linarith)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop ht

/-- Any exponent strictly above the limiting cutoff exponent
dominates some fixed order's exact exponent. -/
theorem exists_competitor (q : ℕ) (ha : base q < a) :
    ∃ k : ℕ, Anharmonic.exponent q k < a := by
  obtain ⟨k,hk⟩ := small_rate (div_pos (sub_pos.mpr ha) (show 0 < (q:ℝ)+1 by positivity))
  rw [lt_div_iff₀ (by positivity)] at hk
  have he : Anharmonic.exponent q k = base q + rate k*((q:ℝ)/2) := by
    unfold Anharmonic.exponent base rate
    field_simp
    ring
  refine ⟨k,?_⟩
  rw [he]
  nlinarith [rate_pos k, Nat.cast_nonneg (α := ℝ) q]

/-- The optimized count is little-o of every larger cutoff
power, without a bound uniform in order on the local constants. -/
theorem cutoff_upper (hc : ∀ k, 0 < c k) (hq : 2 < q)
    (ht : 0 < t) (he : 0 < ε) (ha : base q < a) :
    Tendsto (fun m : ℕ => ((schedule c q m t ε).length:ℝ)/(m:ℝ)^a) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := exists_competitor q ha
  have hh := (leading_limit k hq.le (hc k) ht.le he).mul (Anharmonic.decay (sub_pos.mpr hk))
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · exact Eventually.of_forall fun m => by positivity
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [Real.rpow_neg hm₀.le,← div_eq_mul_inv,
    Real.rpow_sub hm₀]
  have h := Nat.cast_le (α := ℝ) |>.mpr (schedule_minimal c q m t ε k)
  field_simp
  exact h

/-- Matching divergence at the limiting exponent and
divergence of the selected integer order. -/
theorem cutoff_lower (hc : ∀ k, 0 < c k) (hq : 2 < q)
    (ht : 0 < t) (he : 0 < ε) :
    Tendsto (fun m : ℕ => chosen c q m t ε) atTop atTop ∧
    Tendsto (fun m : ℕ => ((schedule c q m t ε).length:ℝ)/(m:ℝ)^base q) atTop atTop := by
  obtain ⟨hx,hy⟩ := scales hq ht he
  obtain ⟨hk,hb,_⟩ := physical_limits hc hx (hy.eventually (eventually_ge_atTop 1))
  refine ⟨hk,?_⟩
  apply (hb.atTop_mul_const ht).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [duration_eq hq.le,base]
  field_simp

end Order

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
