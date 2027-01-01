/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FoldedRows
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PlanarSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The additive constant and the O(1/N) remainder in (42)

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

/-- The constant A in the planar first moment. It is fixed by the physical
dispersion and has no dependence on the search detuning. -/
def planarAdditive := 1/12 + planarBaseConstant + windingConstant

theorem planarAdditive_formula :
    planarAdditive = 1/12 + sliceIntegral + eulerMascheroniConstant / (2*π) +
      ∑' k : ℕ, (π*k)⁻¹ * (exp (2*(π*k))-1)⁻¹ := by
  rw [planarAdditive,planarBaseConstant,planarRate,windingConstant]
  simp only [limitWinding,windingFactor]
  ring

/-- The full estimate (42) for N = n², with a bound independent of n. -/
theorem planar_first_order :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ [NeZero n],
      |latSum1 n 2 - Real.log ((n:ℝ)^2)/(4*π) - planarAdditive| ≤ C / (n:ℝ)^2 := by
  obtain ⟨C,hc,h⟩ := planarBase_error
  have hw := windingError_nonneg
  refine ⟨1/12 + C + windingError,by positivity,?_⟩
  intro n inst
  have hb := abs_le.mp (h n)
  have hu := abs_le.mp (planarWinding_error n)
  have hi : latSum1 n 2 = (1-((n:ℝ)^2)⁻¹)/12 + planarBase n + planarWinding n :=
    planar_rows n
  rw [hi,planarAdditive,abs_le,add_div,add_div]
  rw [planarRate,← div_eq_inv_mul,planarLog] at hb
  have hp : 0 ≤ ((n:ℝ)^2)⁻¹ := by positivity
  rw [div_eq_mul_inv (1/12 : ℝ)]
  constructor <;> linarith [hb.1,hb.2,hu.1,hu.2]

/-- The constant used in the corrected planar expansion is now unconditional. -/
theorem planarOffset_limit : Tendsto planarOffset atTop (𝓝 planarAdditive) := by
  obtain ⟨C,_,h⟩ := planar_first_order
  have ha : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hu := (ha.const_div_atTop C).comp (tendsto_add_atTop_nat 1)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hu.eventually (Iio_mem_nhds he)] with k hk
  rw [Real.dist_eq,planarOffset,planarRate,← div_eq_inv_mul,planarLog]
  exact (h (k+1)).trans_lt hk

/-- The profile in (113), with the argument corrected at the printed energy. -/
theorem planar_profile_corrected (a : ℝ) {x : ℝ} (hx : x < 0) :
    Tendsto (planarProfile (planarAdditive+a) x) atTop
      (𝓝 (limitResponse 2 (2*x) - a)) :=
  planar_profile_limit planarOffset_limit a hx

/-- The negative solution in (105) gives the planar energy with coefficient
π in the corrected scaling, at precisely the rate in (111). -/
theorem planar_root_corrected (a : ℝ) {x : ℝ} (hx : x < 0) (ha : limitResponse 2 x = a) :
    Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)^2 *
      branchEnergy (k+1) 2 (planarCoupling (planarAdditive+a) (k+1)) / planarLog (k+1))
      atTop (𝓝 (π*x)) :=
  planar_ground_limit planarOffset_limit a hx ha

/-- Equation (114) and the unit-charge version of (115), with every
spectral and first-moment assumption discharged. -/
theorem planar_amplitude_repaired (a : ℝ) {x : ℝ} (hx : x < 0) (ha : limitResponse 2 x = a) :
    ∀ᶠ k : ℕ in atTop, ∀ w : V (k+1) 2, ∀ t : ℝ,
      let g := planarCoupling (planarAdditive+a) (k+1)
      let C := 4*π * |x| * planarLog (k+1)
      ‖signal g w t‖ * ((k+1:ℕ):ℝ) ≤ C ∧
      (0 ≤ t → ((k+1:ℕ):ℝ)^2 / C ≤ (1+t) / success g w t) :=
  planar_signal_and_cost planarOffset_limit a hx ha

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
