/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform separation even after allowing an arbitrary global phase
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge
open MeasureTheory
open scoped ContDiff



/-- Rotating the exact two-region output by any scalar c leaves
two imaginary components on the real packets. A real translation
contributes no imaginary part. -/
theorem relative_im (c : ℂ) (s x : ℝ) :
    ((c • total.act (Real.pi/2) (input + remote) - translation s (input + remote)) x).im =
      c.re * (input x).re + c.im * (remote x).re := by
  simp only [sub_eval,complex_eval,map_add,target_value,remote_silent.trivial.2,add_eval,
    translation_eval,Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.add_im,
    Complex.add_re,Complex.I_re,Complex.I_im,input_real,remote_real]
  ring

/-- Multiplying a real unit packet by a real scalar costs its
absolute value in Hilbert norm. A pointwise lower bound on an
imaginary component therefore controls the overall distance. -/
theorem imaginary_bound (v z : Packet) (a : ℝ) (hv : ‖v‖ = 1) (hr : ∀ x, (v x).im = 0)
    (he : ∀ x, v x ≠ 0 → (z x).im = a * (v x).re) : |a| ≤ ‖z‖ := by
  have h : ‖a • v‖ ≤ ‖z‖ := by
    apply Packet.mono
    intro x
    rw [real_eval]
    by_cases hx : v x = 0
    · simp [hx]
    have hh := Complex.abs_im_le_norm (z x)
    rw [he x hx] at hh
    have hc : ((a:ℂ) * v x) = ((a*(v x).re : ℝ):ℂ) := by
      apply Complex.ext <;> simp [hr]
    rw [hc,Complex.norm_real,Real.norm_eq_abs]
    exact hh
  simpa only [norm_smul,hv,mul_one,Real.norm_eq_abs] using h

/-- Before normalization the target is at least one half away
from all translations even after adjusting the global phase. -/
theorem relative_lower (c : ℂ) (hc : ‖c‖ = 1) (s : ℝ) :
    1/2 ≤ ‖c • total.act (Real.pi/2) (input + remote) - translation s (input + remote)‖ := by
  let z := c • total.act (Real.pi/2) (input + remote) - translation s (input + remote)
  have hre : |c.re| ≤ ‖z‖ := by
    refine imaginary_bound input z c.re input_norm input_real ?_
    intro x hx
    have hr := (disjoint x).resolve_left hx
    simp only [z,relative_im,hr,Complex.zero_re,mul_zero,add_zero]
  have him : |c.im| ≤ ‖z‖ := by
    refine imaginary_bound remote z c.im remote_norm remote_real ?_
    intro x hx
    have hr := (disjoint x).resolve_right hx
    simp only [z,relative_im,hr,Complex.zero_re,mul_zero,zero_add]
  have hsum : 1 ≤ |c.re| + |c.im| := by
    simpa only [Complex.re_add_im,Complex.norm_real,Real.norm_eq_abs,
      norm_mul,Complex.norm_I,mul_one,hc] using norm_add_le (c.re : ℂ) ((c.im : ℂ)*Complex.I)
  change 1/2 ≤ ‖z‖
  linarith

/-- A quarter-unit separation holds after normalizing the initial
packet. It is uniform in translations and global phase. -/
theorem mixed_far (c : ℂ) (hc : ‖c‖ = 1) (s : ℝ) :
    1/4 ≤ ‖c • total.act (Real.pi/2) mixed - translation s mixed‖ := by
  let a := ‖input + remote‖⁻¹
  have hp : 0 < ‖input + remote‖ := lt_of_lt_of_le zero_lt_one sum_norm.1
  have ha : 1/2 ≤ a := by
    unfold a
    rw [le_inv_comm₀ (by norm_num) hp]
    exact sum_norm.2.trans (by norm_num)
  have hs : translation s mixed = a • translation s (input+remote) :=
    drift.real_smul s a _
  rw [hs,mixed,total.real_smul,smul_comm c,← smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact le_trans (by norm_num : (1:ℝ)/4 ≤ 1/2*(1/2))
    (mul_le_mul ha (relative_lower c hc s) (by norm_num) (by positivity))

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
