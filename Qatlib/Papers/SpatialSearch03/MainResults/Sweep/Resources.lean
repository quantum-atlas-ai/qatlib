/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Guarantee
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.MomentBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Volume-independent rate and resource constants

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open ThetaSums

/-- The second-moment width is bounded by the sum of positive inverse
energies. This controls the largest coupling on the sweep segment. -/
theorem width_le_sum (n d : ℕ) [NeZero n] :
    width n d ≤ (n:ℝ)^d * latSum1 n d := by
  rw [← mean_sum]
  have hp : ∀ m ∈ rest n d, 0 ≤ (energy m)⁻¹ :=
    fun _ hm => (inv_pos.mpr (rest_pos hm)).le
  apply le_of_sq_le_sq _ (sum_nonneg hp)
  rw [width_sq]
  exact sum_sq_le_sq_sum_of_nonneg hp

/-- Upper bound for all rates in dimensions three and above, independent
of the length of a lattice side. -/
def rateCap (d : ℕ) (B L : ℝ) : ℝ :=
  (L+1)*((3^(d+1)+1)/16)+B

/-- The chosen initial coupling lies between the requested large value
and a fixed constant, uniformly in the marked location and volume. -/
theorem initial_rate {B L Y : ℝ} (hd : 3 ≤ d) (hl : 0 < L) (hY : Y^2 = L*width n d) :
    B ≤ coupling n d Y + B ∧ coupling n d Y + B ≤ rateCap d B L := by
  have : NeZero d := ⟨by omega⟩
  have hg : 0 ≤ coupling n d Y := mul_nonneg (sq_nonneg _) (depth_pos n d Y).le
  have h : Y^2/(n:ℝ)^d ≤ L*latSum1 n d := by
    rw [div_le_iff₀ (volume_pos n d),hY]
    calc
      _ ≤ L*((n:ℝ)^d * latSum1 n d) := mul_le_mul_of_nonneg_left (width_le_sum n d) hl.le
      _ = _ := by ring
  refine ⟨le_add_of_nonneg_left hg,?_⟩
  unfold rateCap
  linarith [coupling_ceiling n d Y,mul_le_mul_of_nonneg_left
    (latSum1_le (NeZero.pos n) hd) (by positivity : 0 ≤ L+1)]

/-- Volume-independent prefactor multiplying the unnormalized
second-moment width, with both stages of the schedule included. -/
def timeCap (d : ℕ) (δ L K : ℝ) := δ*(8*d) + K*(8*d+2*L : ℝ)

/-- Total time of both segments. The factor of one in the coordinate
speed is absorbed by the volume lower bound on the width. -/
theorem time_control {δ L K Y : ℝ} (hn : 1 < n) (hd : 0 < d)
    (hδ : 0 < δ) (hk : 0 < K) (hY : Y^2 = L*width n d) :
    δ*Real.sqrt ((n:ℝ)^d) + K*(1+Y)*Y ≤ timeCap d δ L K * width n d := by
  have hf := width_floor hn hd
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn.le
  have h1 : 1 ≤ Real.sqrt ((n:ℝ)^d) := by
    exact Real.le_sqrt_of_sq_le (by rw [one_pow];exact one_le_pow₀ hn')
  have h2 : (1+Y)*Y ≤ (8*d+2*L : ℝ)*width n d := by
    nlinarith [sq_nonneg (Y-1)]
  unfold timeCap
  linarith [mul_le_mul_of_nonneg_left hf hδ.le,mul_le_mul_of_nonneg_left h2 hk.le]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
