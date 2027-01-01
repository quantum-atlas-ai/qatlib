/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PlanarMismatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Corrected first-order term in dimension two

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

/-- Finite remainder in (42), indexed by k = n−1 as in planarProfile. -/
def planarOffset (k : ℕ) := latSum1 (k+1) 2 - planarRate * planarLog (k+1)

/-- At the energy (112) the argument of G in (113) must be doubled. Only the
existence of the additive limit in (42) is needed here, not its rate of decay. -/
theorem planar_profile_limit {A : ℝ} (hA : Tendsto planarOffset atTop (𝓝 A))
    (a : ℝ) {x : ℝ} (hx : x < 0) :
    Tendsto (planarProfile (A+a) x) atTop (𝓝 (limitResponse 2 (2*x) - a)) := by
  let b := A+a
  have hr := (planarRatio_limit b).comp (tendsto_add_atTop_nat 1)
  have ht := hr.mul (((printed_correction b hx).add hA).sub (tendsto_const_nhds (x:=b)))
  rw [one_mul,show limitResponse 2 (2*x) + A - b = limitResponse 2 (2*x) - a by
    unfold b;ring] at ht
  refine ht.congr' ?_
  filter_upwards [((planarCoupling_limit b).comp (tendsto_add_atTop_nat 1)).eventually
    (eventually_gt_atTop 0)] with k hk
  have hp : 0 < planarCoupling b (k+1) := hk
  have he : planarRate * planarLog (k+1) = planarCoupling b (k+1) - b := by
    unfold planarCoupling;ring
  simp only [Function.comp_apply,planarProfile,planarRatio,planarOffset,he]
  change _ = (planarCoupling b (k+1) - b) *
    (secular (planarCoupling b (k+1)) (k+1) 2 (printedEnergy x (k+1)) - 1)
  field_simp
  ring

/-- Equivalently, halving the printed energy restores the proposed argument. -/
theorem half_energy_limit {A : ℝ} (hA : Tendsto planarOffset atTop (𝓝 A))
    (a : ℝ) {x : ℝ} (hx : x < 0) :
    Tendsto (planarProfile (A+a) (x/2)) atTop (𝓝 (limitResponse 2 x - a)) := by
  simpa only [show 2*(x/2) = x by ring] using
    planar_profile_limit hA a (by linarith : x/2 < 0)

/-- In the units of (112), the limiting negative root is half the root
of the unmodified function. This is an identity about the two conventions. -/
theorem planar_root_halved (a : ℝ) :
    ∃! x : ℝ, x < 0 ∧ limitResponse 2 (2*x) = a := by
  obtain ⟨x,hx,hu⟩ := negative_response_root (by decide : 2 ≤ (2:ℕ)) (by decide) a
  refine ⟨x/2,⟨by linarith [hx.1],by rw [show 2*(x/2) = x by ring,hx.2]⟩,?_⟩
  intro y hy
  have h := hu (2*y) ⟨by linarith [hy.1],hy.2⟩
  linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
