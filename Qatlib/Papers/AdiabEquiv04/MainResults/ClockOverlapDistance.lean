/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.ComputationDefs
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Euclidean distance from ground-state overlap

[AharonovEtAl2007Adiabatic], Lemma 3.19, printed pp. 19–20,
turns a bound on the squared overlap into Euclidean distance between
phase-aligned normalized states.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped InnerProductSpace
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Up to global phase, the squared Euclidean distance between normalized
vectors is at most twice their squared-overlap deficit. -/
theorem overlap_phase_distance_sq {ι : Type} [Fintype ι] (u v : Vector ι)
    (hu : IsNormalized u) (hv : IsNormalized v) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧
      l2Dist u (z • v) ^ 2 ≤ 2 * (1 - Complex.normSq (innerVec u v)) := by
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 u
  let y : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hNorm (w : Vector ι) :
      ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ = Real.sqrt (normSq w) := by
    simp [EuclideanSpace.norm_eq, normSq, Complex.normSq_eq_norm_sq]
  have hx : ‖x‖ = 1 := by rw [hNorm u, show normSq u = 1 from hu, Real.sqrt_one]
  have hy : ‖y‖ = 1 := by rw [hNorm v, show normSq v = 1 from hv, Real.sqrt_one]
  let a := innerVec u v
  have hi : ⟪x, y⟫_ℂ = a := by
    simp only [x, y, EuclideanSpace.inner_toLp_toLp, a, innerVec, dotProduct_comm]
  have ha : ‖a‖ ≤ 1 := by
    have hb := norm_inner_le_norm (𝕜 := ℂ) x y
    rwa [hi, hx, hy, mul_one] at hb
  obtain ⟨z, hz, hza⟩ := Complex.exists_norm_eq_mul_self a
  have hd : l2Dist u (z • v) = ‖x - z • y‖ := by
    change l2Dist u (z • v) = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι) - z • WithLp.toLp 2 v‖
    rw [← WithLp.toLp_smul, ← WithLp.toLp_sub]
    exact (hNorm _).symm
  refine ⟨z, by rw [Complex.normSq_eq_norm_sq, hz, one_pow], ?_⟩
  have hs : ‖a‖ ^ 2 ≤ ‖a‖ := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left ha (norm_nonneg a)
  rw [hd, norm_sub_sq (𝕜 := ℂ), hx, norm_smul, hz, hy, mul_one, inner_smul_right, hi, ← hza,
    Complex.normSq_eq_norm_sq]
  change (1 : ℝ) ^ 2 - 2 * ‖a‖ + 1 ^ 2 ≤ 2 * (1 - ‖a‖ ^ 2)
  linarith

end Qatlib.Papers.AdiabEquiv04.MainResults
