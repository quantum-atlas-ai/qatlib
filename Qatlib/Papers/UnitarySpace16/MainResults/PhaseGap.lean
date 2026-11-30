/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The one-bit phase test for minimum eigenvalue

The zero-outcome probability on an eigenstate of phase `θ ∈ [0, π]` is
`(1 + cos θ) / 2`. The threshold estimate below is the numerical gap in
[UnitarySpace16], Lemma 20, equation (8). The error allowance is in probability
and applies independently to each side of the test. Eigenbasis coordinates give
the ideal probability for arbitrary superpositions. Hamiltonian simulation is separate.

See [Fefferman and Lin, arXiv:1604.01384v2](https://arxiv.org/abs/1604.01384v2).
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.UnitarySpace16.MainResults

/-- The probability of outcome zero, expressed in an orthonormal eigenbasis
whose eigenphases are given by `θ`. -/
@[expose] noncomputable def phaseTestAcceptance {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  ∑ i, ‖ψ i‖ ^ 2 * ((1 + Real.cos (θ i)) / 2)

/-- A low eigenphase supplies a unit eigenbasis witness for the ideal one-bit test.
If all eigenphases are high, the test is sound on every unit Euclidean superposition. -/
theorem phase_test_spectral_thresholds {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (hθ₀ : ∀ i, 0 ≤ θ i) (hθπ : ∀ i, θ i ≤ Real.pi)
    {a b : ℝ} (ha : a ≤ Real.pi) (hb : 0 ≤ b) :
    ((∃ i, θ i ≤ a) → ∃ ψ : EuclideanSpace ℂ ι,
      ‖ψ‖ = 1 ∧ (1 + Real.cos a) / 2 ≤ phaseTestAcceptance θ ψ) ∧
    ((∀ i, b ≤ θ i) → ∀ ψ : EuclideanSpace ℂ ι,
      ‖ψ‖ = 1 → phaseTestAcceptance θ ψ ≤ (1 + Real.cos b) / 2) := by
  classical
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨EuclideanSpace.single i 1, by simp, ?_⟩
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (hθ₀ i) ha hi
    have heval : phaseTestAcceptance θ (EuclideanSpace.single i 1) =
        (1 + Real.cos (θ i)) / 2 := by
      unfold phaseTestAcceptance
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        have hz : (EuclideanSpace.single i (1 : ℂ)) j = 0 := PiLp.single_eq_of_ne _ hj _
        have hnorm : ‖(EuclideanSpace.single i (1 : ℂ)) j‖ ^ 2 = 0 := by
          rw [hz]
          simp
        rw [hnorm, zero_mul]
      · simp
    rw [heval]
    linarith
  · intro h ψ hψ
    have hmass : ∑ i, ‖ψ i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    calc
      phaseTestAcceptance θ ψ ≤ ∑ i, ‖ψ i‖ ^ 2 * ((1 + Real.cos b) / 2) := by
        apply Finset.sum_le_sum
        intro i _
        have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hb (hθπ i) (h i)
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = (1 + Real.cos b) / 2 := by rw [← Finset.sum_mul, hmass, one_mul]

/-- A one-bit phase test loses at most twice its probability error from a uniform
quadratic lower bound on the gap. The angles include the evolution time, and
the bound holds for every pair of angles between zero and π. -/
theorem phase_test_gap {a b ε p q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hp : (1 + Real.cos a) / 2 - ε ≤ p) (hq : q ≤ (1 + Real.cos b) / 2 + ε) :
    (1 / Real.pi ^ 2) * (b - a) ^ 2 - 2 * ε ≤ p - q := by
  have hv : (b - a) / Real.pi ≤ Real.sin ((b - a) / 2) := by
    convert Real.mul_le_sin (x := (b - a) / 2) (by linarith) (by linarith) using 1
    ring
  have hn : 0 ≤ (b - a) / Real.pi := div_nonneg (sub_nonneg.mpr hab) Real.pi_pos.le
  -- On `[0, π]` the sine of the larger half-angle dominates the sine of the smaller one.
  -- Reflect `(b + a) / 2` at `π / 2` when it leaves the monotonicity interval of sine.
  have hleft : -(Real.pi / 2) ≤ (b - a) / 2 := by linarith [Real.pi_pos.le]
  have hright : (b - a) / 2 ≤ Real.pi / 2 := by linarith
  have hsin : Real.sin ((b - a) / 2) ≤ Real.sin ((b + a) / 2) := by
    by_cases hmid : (b + a) / 2 ≤ Real.pi / 2
    · exact Real.strictMonoOn_sin.monotoneOn (Set.mem_Icc.mpr ⟨hleft, hright⟩)
        (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos.le], hmid⟩) (by linarith)
    · have hreflect : Real.sin ((b + a) / 2) = Real.sin (Real.pi - (b + a) / 2) := by
        rw [Real.sin_pi_sub]
      rw [hreflect]
      exact Real.strictMonoOn_sin.monotoneOn (Set.mem_Icc.mpr ⟨hleft, hright⟩)
        (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos.le], by linarith⟩) (by linarith)
  have hs : (b - a) / Real.pi ≤ Real.sin ((b + a) / 2) := hv.trans hsin
  have hprod := mul_le_mul hs hv hn (hn.trans hs)
  have hcos : Real.cos a - Real.cos b =
      2 * Real.sin ((b + a) / 2) * Real.sin ((b - a) / 2) := by
    rw [Real.cos_sub_cos, show (a + b) / 2 = (b + a) / 2 by ring,
      show (a - b) / 2 = -((b - a) / 2) by ring, Real.sin_neg]
    ring
  have hsq : ((b - a) / Real.pi) * ((b - a) / Real.pi) =
      (1 / Real.pi ^ 2) * (b - a) ^ 2 := by ring
  rw [hsq] at hprod
  linarith

end Qatlib.Papers.UnitarySpace16.MainResults
