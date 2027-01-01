/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LowWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The energy parameter in equation (112) converges to twice the printed argument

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

/-- The coupling of (111) with b = A + a. -/
def planarCoupling (b : ℝ) (n : ℕ) := planarRate * planarLog n + b

/-- The physical energy in (112). -/
def printedEnergy (x : ℝ) (n : ℕ) := 2 * π * planarLog n / (n:ℝ)^2 * x

/-- The ratio of the leading coupling to the actual one. -/
def planarRatio (b : ℝ) (n : ℕ) := planarRate * planarLog n / planarCoupling b n

theorem planarCoupling_limit (b : ℝ) : Tendsto (planarCoupling b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (planarLog_limit.const_mul_atTop planarRate_pos)

theorem planarRatio_limit (b : ℝ) : Tendsto (planarRatio b) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((planarCoupling_limit b).const_div_atTop b)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [(planarCoupling_limit b).eventually (eventually_gt_atTop 0)] with n hn
  change 1 - b / planarCoupling b n = planarRate * planarLog n / planarCoupling b n
  rw [one_sub_div hn.ne',planarCoupling,add_sub_cancel_right]

theorem printedEnergy_eq {b : ℝ} (hg : 0 < planarCoupling b n) (x : ℝ) :
    printedEnergy x n =
      scaledLevel n (planarCoupling b n) (2*x * planarRatio b n) := by
  unfold printedEnergy scaledLevel planarRatio planarRate
  have hp := Real.pi_pos
  rw [← mul_div_assoc,← mul_div_assoc]
  field_simp

theorem printedResponse_limit (b : ℝ) {x : ℝ} (hx : x < 0) :
    Tendsto (fun n => finiteResponse n 2 (2*x * planarRatio b n))
      atTop (𝓝 (limitResponse 2 (2*x))) := by
  refine finiteResponse_limit (by decide) (by linarith) ?_
  simpa only [mul_one] using (planarRatio_limit b).const_mul (2*x)

/-- The exact first correction to γF at the energy (112), after subtracting
the actual finite-lattice first moment, is G₂(2x). We use n = k+1 so that
the side length is positive in every term of the sequence. -/
theorem printed_correction (b : ℝ) {x : ℝ} (hx : x < 0) :
    Tendsto (fun k : ℕ => planarCoupling b (k+1) *
      secular (planarCoupling b (k+1)) (k+1) 2 (printedEnergy x (k+1)) -
      latSum1 (k+1) 2) atTop (𝓝 (limitResponse 2 (2*x))) := by
  have ht := (printedResponse_limit b hx).comp (tendsto_add_atTop_nat 1)
  refine ht.congr' ?_
  have hg := ((planarCoupling_limit b).comp (tendsto_add_atTop_nat 1)).eventually
    (eventually_gt_atTop 0)
  have hu := ((planarRatio_limit b).comp (tendsto_add_atTop_nat 1)).eventually
    (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))
  filter_upwards [hg,hu] with k hk hk'
  have hp : 0 < planarCoupling b (k+1) := hk
  have hq : 0 < planarRatio b (k+1) := hk'
  have hz := mul_neg_of_neg_of_pos (by linarith : 2*x < 0) hq
  simp only [Function.comp_apply]
  rw [finiteResponse_exact (k+1) 2 hp hz,div_self (by positivity),one_mul,
    printedEnergy_eq hp x]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
