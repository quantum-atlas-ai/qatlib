/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Mode
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Slices
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Conditioning the original sparse Poisson law on exact counts

At a grid point the three Poisson means are nonnegative integers. The
joint probability splits as a nonnegative countable mixture over the
three independent counts and the corresponding signed tuple slices.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open ProbabilityTheory Real
open scoped ENNReal NNReal

/-- The elementary mass formula used here agrees with the standard
Poisson probability measure, including rate zero. -/
theorem poisson_eq (n j : ℕ) :
    poissonMeasure (n : ℝ≥0) {j} = ENNReal.ofReal (poisson n j) := by
  rw [poissonMeasure_singleton]
  simp [poisson]

variable {V : Type} [Fintype V] {k r s N : ℕ} {B : Test V}

/-- Probability of the classical event B when the common and private
signed clause counts have means r, s and s, respectively. -/
def mixture (k : ℕ) (B : Test V) (r s : ℕ) : ℝ≥0∞ :=
  ∑' i, ∑' j, ∑' l,
    ENNReal.ofReal (poisson r i * poisson s j * poisson s l * slice k B i j l)

/-- A fixed-count event is a subevent of the original mixture. -/
theorem at_mean (k : ℕ) (B : Test V) (r s : ℕ) :
    ENNReal.ofReal (poisson r r * poisson s s * poisson s s * slice k B r s s) ≤
      mixture k B r s := by
  unfold mixture
  refine le_trans ?_ (ENNReal.le_tsum r)
  refine le_trans ?_ (ENNReal.le_tsum s)
  refine le_trans ?_ (ENNReal.le_tsum s)
  exact le_rfl

/-- A common upper bound on the cost of one count conditioning. -/
def penalty (N : ℕ) := exp 1 * ((N:ℝ)+1)

/-- Uniform estimate for every count up to N. -/
theorem price_mode (h : r ≤ N) : 1 ≤ penalty N * poisson r r :=
  (mode r).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr h) _) (exp_pos _).le)
    (poisson_nonneg _ _))

/-- The polynomial conditioning loss leaves exponential failure bounds
small for each fixed grid. -/
theorem conditioned {ε : ℝ} (he : 0 ≤ ε) (hr : r ≤ N) (hs : s ≤ N)
    (h : mixture k B r s ≤ ENNReal.ofReal ε) :
    slice k B r s s ≤ penalty N ^ 3 * ε := by
  have hm := (ENNReal.ofReal_le_ofReal_iff he).mp ((at_mean k B r s).trans h)
  have hi : 1 ≤ (penalty N * poisson r r) * (penalty N * poisson s s) *
      (penalty N * poisson s s) := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (price_mode hr) (price_mode hs)) (price_mode hs)
  have hn : 0 ≤ penalty N := by unfold penalty;positivity
  refine (le_mul_of_one_le_left (slice_nonneg k B r s s) hi).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm (pow_nonneg hn 3))
  ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
