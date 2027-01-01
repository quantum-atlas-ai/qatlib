/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.MonotoneEnergy
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Boxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# How marked probability forces loss of the uniform Fourier mode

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

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state inner_smul_left_state inner_conj_state inner_sub_state
    inner_mulVec_adjoint spectral_weights_sum)

/-- Absolute value of one momentum coordinate of a physical state. -/
def mag (v : QState (V n d)) (m : V n d) := ‖Inner (mode m) v‖

/-- Total probability outside the uniform mode. -/
def excitation (v : QState (V n d)) := ∑ m ∈ rest n d, mag v m ^ 2

/-- Total absolute amplitude outside the uniform mode. -/
def modeSum (v : QState (V n d)) := ∑ m ∈ rest n d, mag v m

/-- Parseval in the normalized lattice basis. -/
theorem mag_parseval {v : QState (V n d)} (hv : Normalized v) :
    ∑ m, mag v m ^ 2 = 1 :=
  spectral_weights_sum (modes n d) _ (modes_unitary n d) hv

/-- The two complementary momentum probabilities sum to one. -/
theorem mag_split {v : QState (V n d)} (hv : Normalized v) :
    mag v 0 ^ 2 + excitation v = 1 := by
  rw [excitation,rest,add_sum_erase _ (fun i => mag v i ^ 2) (mem_univ 0),mag_parseval hv]

/-- Uniform bound on the magnitude of each momentum coefficient. -/
theorem mag_le {v : QState (V n d)} (hv : Normalized v) (m : V n d) : mag v m ≤ 1 := by
  have h : mag v m ^ 2 ≤ 1 := by
    rw [← mag_parseval hv]
    exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ m)
  nlinarith

/-- The uniform register has its entire mass in the zero mode. -/
theorem mag_uniform (n d : ℕ) [NeZero n] : mag (Uniform (V n d)) 0 = 1 := by
  rw [mag,← mode_zero,mode_orthogonal,ite_eq_left rfl,norm_one]

/-- A pointwise bound in the original position basis. -/
theorem mark_magnitude (w : V n d) {v : QState (V n d)} (hv : Normalized v) :
    ‖v w‖ * Real.sqrt ((n:ℝ)^d) ≤ 1 + modeSum v := by
  have h := parseval_pair (modes_unitary n d) (Ket w) v
  rw [marked_inner] at h
  have hs := scale_pos n d
  rw [h]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hs.le).trans ?_
  rw [sum_mul]
  have hu : ∀ m ∈ (univ : Finset (V n d)),
      ‖conj (Inner (mode m) (Ket w)) * Inner (mode m) v‖ * Real.sqrt ((n:ℝ)^d) =
        mag v m := by
    intro m _
    rw [norm_mul,Complex.norm_conj,← inner_conj_state (Ket w),norm_star,marked_inner,
      mode_norm,mul_comm _ ‖_‖,mul_assoc,inv_mul_cancel₀ hs.ne',mul_one,mag]
  change (∑ m, ‖conj (Inner (mode m) (Ket w)) * Inner (mode m) v‖ *
    Real.sqrt ((n:ℝ)^d)) ≤ _
  rw [sum_congr rfl hu,← add_sum_erase _ _ (mem_univ 0)]
  exact add_le_add (mag_le hv 0) (le_refl _)

/-- Squared bound with the zero-mode contribution isolated. -/
theorem mark_probability (w : V n d) {v : QState (V n d)} (hv : Normalized v) :
    ‖v w‖^2 * (n:ℝ)^d ≤ 2 + 2 * modeSum v ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity) (mark_magnitude w hv) 2
  rw [mul_pow,Real.sq_sqrt (volume_pos n d).le] at h
  nlinarith [sq_nonneg (1-modeSum v)]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
