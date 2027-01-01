/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.HeightMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An attained maximum for both height conventions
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

/-- Generator measurements on the actual trajectory. Count
two selects the active terms and count three selects the entire
basis. The same theorem will work for both choices. -/
def measurements (u : Test δ) (count : ℕ) : Set ℝ :=
  ⋃ i ∈ {i : Fin 3 | i.val < count}, (fun s => ‖basis δ i (orbit u s)‖) '' Icc 0 clock

/-- The literal maximum height along the whole time interval. -/
def height (u : Test δ) (count : ℕ) := sSup (measurements u count)

/-- The set of measurements is compact for either range of indices. -/
theorem measures_compact (u : Test δ) (n : ℕ) : IsCompact (measurements u n) := by
  apply (Set.toFinite _).isCompact_biUnion
  intro i _
  exact isCompact_Icc.image (measured_continuous u i)

/-- The first active direction is measured at time zero. -/
theorem origin_in (u : Test δ) (hn : 0 < n) : ‖diff u.val‖ ∈ measurements u n := by
  refine mem_iUnion₂.mpr ⟨0,hn,0,⟨le_rfl,by linarith [clock_range.1]⟩,?_⟩
  dsimp only
  rw [orbit_zero]
  rfl

/-- The maximum is attained by an actual generator at an actual
time, including under the active-only reading. -/
theorem height_greatest (u : Test δ) (hn : 0 < n) :
    IsGreatest (measurements u n) (height u n) := by
  have hc := measures_compact u n
  exact ⟨hc.sSup_mem ⟨_,origin_in u hn⟩,fun _ hx => le_csSup hc.bddAbove hx⟩

/-- Height is at least the measured initial derivative cost. -/
theorem height_min (hd : 0 < δ) (hb : δ ≤ 1) (hn : 0 < n) :
    speed/(2*δ) ≤ height (initial hd hb) n :=
  (derivative_cost hd hb).1.trans ((height_greatest _ hn).2 (origin_in _ hn))

/-- The total field on each input has norm at most two because
both peaks lie inside the interval [−2,2]. -/
theorem field_bound (hd : 0 < δ) (hb : δ ≤ 1) :
    ‖(fieldOp δ (initial hd hb)).val‖ ≤ 2 := by
  rw [← mul_one (2:ℝ),← initial_norm hd hb]
  refine Packet.dominated (by norm_num) fun x => ?_
  change ‖(x:ℂ)*Complex.I*(initial hd hb).val x‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  by_cases hx : (initial hd hb).val x = 0
  · rw [hx,norm_zero,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (initial_window hd hb x hx) (norm_nonneg _)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
