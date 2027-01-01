/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.PhysicalOrder
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variable-order subpower law for the minimizing physical schedule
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


/-- Along any parameter family with X tending to infinity
and Y eventually at least one, the integer minimizing order
goes to infinity. -/
theorem winner_limit {ι : Type*} {l : Filter ι} {F G : ι → ℝ}
    (hc : ∀ k, 0 < c k) (hf : Tendsto F l atTop) (hg : ∀ᶠ i in l, 1 ≤ G i) :
    Tendsto (fun i => winner c (F i) (G i)) l atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [hf.eventually (diverging hc k),hg] with i hh hi
  exact (hh _ hi).le

/-- The normalized overhead diverges, including the integer
cost of at least one complete block at the chosen order. -/
theorem overhead_limit {ι : Type*} {l : Filter ι} {F G : ι → ℝ}
    (hc : ∀ k, 0 < c k) (hf : Tendsto F l atTop) (hg : ∀ᶠ i in l, 1 ≤ G i) :
    Tendsto (fun i => (minimum c (F i) (G i):ℝ)/G i) l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hf.eventually (unbounded_overhead hc b),hg] with i hh hi
  exact (le_div_iff₀ (zero_lt_one.trans_le hi)).mpr (hh _ hi).le

/-- The entire overhead grows more slowly than every positive
power of X. The selected orders may vary with all parameters. -/
theorem subpower_limit {ι : Type*} {l : Filter ι} {F G : ι → ℝ}
    (hc : ∀ k, 0 < c k) (hf : Tendsto F l atTop) (hg : ∀ᶠ i in l, 1 ≤ G i)
    (ha : 0 < a) :
    Tendsto (fun i => (minimum c (F i) (G i):ℝ)/(G i*(F i)^a)) l (𝓝 0) := by
  have hh : Tendsto (fun i => (F i)^(-(a/2))) l (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < a/2)).comp hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [hf.eventually (eventually_gt_atTop 0),hg] with i hi hj
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (zero_le_one.trans hj)
      (Real.rpow_nonneg hi.le _))
  filter_upwards [hf.eventually (eventually_gt_atTop 0),hg,
    hf.eventually (subpower hc (half_pos ha))] with i hi hj he
  have hb := zero_lt_one.trans_le hj
  rw [div_le_iff₀ (by positivity),mul_left_comm,← Real.rpow_add hi,
    show -(a/2)+a = a/2 by ring]
  exact (he _ hj).le

/-- Variable-order comparison for the actual pulse lists, with
cutoff, physical time and requested precision all allowed to vary. -/
theorem physical_limits {ι : Type*} {l : Filter ι} {M : ι → ℕ} {T E : ι → ℝ}
    (hc : ∀ k, 0 < c k)
    (hx : Tendsto (fun i => ratio q (M i) (T i) (E i)) l atTop)
    (hy : ∀ᶠ i in l, 1 ≤ duration q (M i) (T i)) :
    Tendsto (fun i => chosen c q (M i) (T i) (E i)) l atTop ∧
    Tendsto (fun i => ((schedule c q (M i) (T i) (E i)).length:ℝ)/
      duration q (M i) (T i)) l atTop ∧
    ∀ a : ℝ, 0 < a → Tendsto (fun i => ((schedule c q (M i) (T i) (E i)).length:ℝ)/
      (duration q (M i) (T i)*ratio q (M i) (T i) (E i)^a)) l (𝓝 0) := by
  simp only [schedule_length]
  exact ⟨winner_limit hc hx hy,overhead_limit hc hx hy,fun _ => subpower_limit hc hx hy⟩

end Order

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
