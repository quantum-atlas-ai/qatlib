/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Heights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-sided estimates of the measured generator height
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

/-- The derivative along the entire exact orbit is bounded by
the initial derivative plus one at the fixed observation time. -/
theorem along_bound (hd : 0 < δ) (hb : δ ≤ 1) {s : ℝ} (hs : s ∈ Icc 0 clock) :
    ‖diff (initial hd hb).val + ((s:ℂ)*Complex.I) • (initial hd hb).val‖ ≤
      2*speed/δ + 1 := by
  refine (norm_add_le _ _).trans (add_le_add (derivative_cost hd hb).2 ?_)
  rw [norm_smul,initial_norm,mul_one,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_of_nonneg hs.1]
  exact hs.2.trans clock_range.2

/-- The entire finite Lie basis obeys the same upper bound at
all times, including both active directions. -/
theorem along_all (hd : 0 < δ) (hb : δ ≤ 1) {s : ℝ} (hs : s ∈ Icc 0 clock) (i : Fin 3) :
    ‖basis δ i (orbit (initial hd hb) s)‖ ≤ 2*speed/δ + 3 := by
  have hh := along_bound hd hb hs
  fin_cases i
  · change ‖forward δ _‖ ≤ _
    rw [forward_norm]
    linarith
  · change ‖backward δ _‖ ≤ _
    rw [backward_norm]
    exact (norm_sub_le _ _).trans (by linarith [field_bound hd hb])
  change ‖central δ _‖ ≤ _
  rw [central_norm,initial_norm]
  have hp : 0 < 2*speed/δ := by have := speed_pos; positivity
  linarith

/-- A universal upper coefficient independent of the gauge,
precision, and formula order. -/
def cap := 2*speed+3

/-- Positivity of the scale in the height upper bound. -/
theorem cap_one : 1 ≤ cap := by unfold cap; linarith [speed_pos]

/-- Matching lower and upper height orders under either
reading of the maximum in (5). -/
theorem scales (hd : 0 < δ) (hb : δ ≤ 1) (hn : 0 < n) :
    speed/(2*δ) ≤ height (initial hd hb) n ∧ height (initial hd hb) n ≤ cap/δ := by
  refine ⟨height_min hd hb hn,?_⟩
  obtain ⟨i,_,s,hs,he⟩ := mem_iUnion₂.mp (height_greatest (initial hd hb) hn).1
  rw [← he]
  refine (along_all hd hb hs i).trans ?_
  rw [le_div_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']
  unfold cap
  linarith

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
