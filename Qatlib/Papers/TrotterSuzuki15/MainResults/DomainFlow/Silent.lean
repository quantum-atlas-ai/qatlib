/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Commutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A stationary reference packet for a relative-phase obstruction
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



/-- A packet supported where the exact potential vanishes. -/
def silent (v : Packet) := ∀ x ∈ tsupport v, deriv angle x = 0

/-- A second real copy translated away from the gauge support. -/
def remote : Packet := translation 1 input

/-- The translated copy retains its unit norm. -/
theorem remote_norm : ‖remote‖ = 1 := by rw [remote,LinearIsometryEquiv.norm_map,input_norm]

/-- The remote copy is real valued. -/
theorem remote_real (x : ℝ) : (remote x).im = 0 := input_real _

/-- The derivative of the gauge angle vanishes off its support. -/
theorem angle_zero {x : ℝ} (hx : 1/100 < |x|) : deriv angle x = 0 := by
  have ha : angle =ᶠ[𝓝 x] fun _ => 0 := by
    have ho : {y : ℝ | 1/100 < |y|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hx
    filter_upwards [ho] with y hy
    have hh : mask.rOut ≤ dist y 0 := by
      rw [Real.dist_eq,sub_zero]
      exact (show 1/100 < |y| from hy).le
    rw [angle,mask.zero_of_le_dist hh,mul_zero]
  rw [ha.deriv_eq]
  exact (hasDerivAt_const _ _).deriv

/-- The remote copy is supported where the exact potential is zero. -/
theorem remote_silent : silent remote := by
  have hc : IsClosed {x | deriv angle x = 0} :=
    isClosed_eq (show ContDiff ℝ ∞ (deriv angle) from angle_smooth.deriv').continuous continuous_const
  apply closure_minimal _ hc
  intro x hx
  have hu : |x+1| ≤ 1/300 := by
    have hh := Metric.mem_closedBall.mp (input_inside
      (subset_tsupport _ (show input (x+1) ≠ 0 from hx)))
    simpa only [Real.dist_eq,sub_zero] using hh
  apply angle_zero
  linarith [le_abs_self (x+1),neg_le_abs x]

/-- The real packets have disjoint support. -/
theorem disjoint (x : ℝ) : input x = 0 ∨ remote x = 0 := by
  by_cases hx : input x = 0
  · exact Or.inl hx
  right
  by_contra he
  exact one_ne_zero ((input_inside.unit hx).symm.trans
    (remote_silent x (subset_tsupport _ he)))

/-- The remote subspace is invariant under the spatial derivative. -/
theorem silent.diff_mem {v : Packet} (h : silent v) : silent (diff v) :=
  fun x hx => h x (tsupport_deriv_subset hx)

/-- Both exact generator and exact evolution act trivially on the
remote packets, in infinitesimal and finite time respectively. -/
theorem silent.trivial {v : Packet} (h : silent v) :
    total.gen v = 0 ∧ ∀ t, total.act t v = v := by
  constructor
  · ext x
    change ((deriv angle x : ℝ) : ℂ) * Complex.I * v x = 0
    by_cases hx : v x = 0
    · simp [hx]
    simp [h x (subset_tsupport _ hx)]
  intro t
  ext x
  change Complex.exp (((t*deriv angle x : ℝ):ℂ)*Complex.I)*v x = v x
  by_cases hx : v x = 0
  · simp [hx]
  simp [h x (subset_tsupport _ hx)]

/-- On the second packet the two generators act with opposite signs. -/
theorem silent.action {v : Packet} (h : silent v) (g : Flow Packet) (hg : g ∈ pair) :
    ∃ a : ℂ, g.gen v = a • diff v ∧ silent (g.gen v) := by
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · exact ⟨1,by rw [one_smul]; rfl,h.diff_mem⟩
  have he : back.gen v = -diff v := by
    change total.gen v - diff v = _
    rw [h.trivial.1,zero_sub]
  refine ⟨-1,by rw [he,neg_one_smul],?_⟩
  rw [he]
  exact fun x hx => h.diff_mem x (by
    change x ∈ tsupport (-(⇑(diff v) : ℝ → ℂ)) at hx
    simpa only [tsupport_neg] using hx)

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
