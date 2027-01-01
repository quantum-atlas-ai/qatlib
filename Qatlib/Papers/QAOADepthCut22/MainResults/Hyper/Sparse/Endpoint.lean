/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.GaugeLaw
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.LiteralLaw
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Endpoint separation by a union bound over vertex flips

At zero shared intensity all positive-mass slices have no common clauses.
Gauge invariance at every such slice replaces any independently supplied
endpoint estimate for signed tuples.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped ENNReal

variable {n : ℕ} {a b : ℝ}

/-- The independent Poisson model has a low-overlap endpoint unless
one of at most n+1 prescribed gauge changes violates the coupled gap. -/
theorem endpoint_bound (ha : 0 < a) (hn : 0 < n) (hs : 2 ≤ (b-a)*n)
    (k m : ℕ) (θ : ℝ) :
    mixture k (V := Fin n) (fun f g => ¬separated a θ f g) 0 m ≤
      ENNReal.ofReal ((n:ℝ)+1) * mixture k (V := Fin n) (fun f g => ¬avoids a b θ f g) 0 m := by
  unfold mixture
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  cases i with
  | zero =>
    refine (mul_le_mul_of_nonneg_left (independent_bound ha hn hs k j l θ)
      (mul_nonneg (mul_nonneg (poisson_nonneg _ _) (poisson_nonneg _ _))
        (poisson_nonneg _ _))).trans_eq ?_
    ring
  | succ i =>
    rw [show poisson 0 (i+1) = 0 by simp [poisson]]
    simp

/-- It suffices to supply a bound on the failed interval test at
zero shared intensity. -/
theorem endpoint_of_gap (ha : 0 < a) (hn : 0 < n) (hs : 2 ≤ (b-a)*n)
    (k m : ℕ) (θ ε : ℝ)
    (h : literalLaw k (V := Fin n) (fun f g => ¬avoids a b θ f g) 0 m ≤
      ENNReal.ofReal ε) :
    mixture k (V := Fin n) (fun f g => ¬separated a θ f g) 0 m ≤
      ENNReal.ofReal (((n:ℝ)+1) * ε) := by
  rw [literal_law] at h
  rw [ENNReal.ofReal_mul (by positivity)]
  exact (endpoint_bound ha hn hs k m θ).trans (mul_le_mul_of_nonneg_left h bot_le)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
