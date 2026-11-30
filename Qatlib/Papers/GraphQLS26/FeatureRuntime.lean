/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feature readout and runtime comparisons for graph linear systems

[ShettyEtAl2026], Definition II.4 and Appendices S.1, S.3 and S.6,
separate normalized solution-state preparation, feature extraction and
the classical baseline. We prove the squared-overlap reconstruction bound
and the precise threshold between the simplified runtime profiles.

[Paper](https://arxiv.org/pdf/2509.00913v4)
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace Qatlib.Papers.GraphQLS26

/-- A finite linear solve with a normalized real state and its reconstruction scale. -/
structure NormalizedSolve {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ) where
  solution : ι → ℝ
  solves : A *ᵥ solution = b
  state : ι → ℝ
  unitState : (∑ i, state i ^ 2) = 1
  scale : ℝ
  scale_pos : 0 < scale
  reconstruct : ∀ i, solution i = scale * state i

/-- A zero-outcome probability of the SWAP readout gives the squared overlap as `2p - 1`. -/
def swapReadout (p : ℝ) : ℝ := 2 * p - 1

/-- A probability estimate with error at most `ε` yields a scaled squared-feature error.
The ideal SWAP probability and the accuracy of the estimate are explicit inputs. -/
theorem squared_feature_error {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (solve : NormalizedSolve A b) (probe : ι → ℝ) (p reported ε : ℝ)
    (hideal : p = (1 + (probe ⬝ᵥ solve.state) ^ 2) / 2)
    (hreport : |reported - p| ≤ ε) :
    |solve.scale ^ 2 * swapReadout reported - (probe ⬝ᵥ solve.solution) ^ 2| ≤
      solve.scale ^ 2 * (2 * ε) := by
  have hdot : probe ⬝ᵥ solve.solution = solve.scale * (probe ⬝ᵥ solve.state) := by
    simp only [dotProduct, solve.reconstruct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  calc
    _ = |solve.scale ^ 2 * (2 * (reported - p))| := by
      rw [hdot, hideal]
      congr 1
      unfold swapReadout
      ring
    _ = solve.scale ^ 2 * (2 * |reported - p|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg solve.scale),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hreport (by norm_num)) (sq_nonneg _)

/-- Unit current enters at the source and leaves at the sink in Appendix S.3. -/
def currentVector {ι : Type*} [DecidableEq ι] (source sink : ι) (i : ι) : ℝ :=
  (if i = source then 1 else 0) - (if i = sink then 1 else 0)

/-- The electrical network's solution feature is the voltage difference for unit current. -/
theorem unit_current_overlap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (source sink : ι)
    (solve : NormalizedSolve (G.lapMatrix ℝ) (currentVector source sink)) :
    currentVector source sink ⬝ᵥ solve.solution =
      solve.solution source - solve.solution sink := by
  simp [currentVector, dotProduct, sub_mul, ite_mul, Finset.sum_sub_distrib]

/-- The classical benchmark profile after the paper substitutes `1/ε = log N`. -/
noncomputable def classicalProfile (n sparsity κ logLogN : ℝ) : ℝ :=
  n * logLogN * (sparsity * Real.sqrt κ)

/-- The HHL solver-only profile at the same precision used in Definition II.4. -/
def hhlProfile (logN sparsity κ : ℝ) : ℝ := logN ^ 2 * sparsity ^ 2 * κ ^ 3

/-- The HHL-to-CLS comparison has the exact sparsity and condition-number threshold.
Here `logN` and `logLogN` are supplied values for the paper's logarithms. -/
theorem hhl_threshold (n logN logLogN sparsity κ : ℝ)
    (hlog : 0 < logN) (hs : 0 < sparsity) (hκ : 0 < κ) :
    1 < classicalProfile n sparsity κ logLogN / hhlProfile logN sparsity κ ↔
      sparsity * κ ^ 2 * Real.sqrt κ < n * logLogN / logN ^ 2 := by
  have hQ : 0 < hhlProfile logN sparsity κ := by unfold hhlProfile; positivity
  have hcancel : 0 < sparsity * Real.sqrt κ := mul_pos hs (Real.sqrt_pos.2 hκ)
  have hfactor : hhlProfile logN sparsity κ =
      (sparsity * κ ^ 2 * Real.sqrt κ * logN ^ 2) * (sparsity * Real.sqrt κ) := by
    symm
    calc
      _ = logN ^ 2 * sparsity ^ 2 * κ ^ 2 * (Real.sqrt κ) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hκ.le]; unfold hhlProfile; ring
  rw [one_lt_div hQ, lt_div_iff₀ (pow_pos hlog 2), hfactor, classicalProfile]
  exact mul_lt_mul_iff_of_pos_right hcancel

/-- Runtime when every readout shot includes a fresh input state and solve. -/
def readoutTime (shots : ℕ) (inputCost solveCost featureCost : ℝ) : ℝ :=
  shots * (inputCost + solveCost + featureCost)

/-- An end-to-end speed comparison against a supplied baseline for the same feature and error.
After accounting for the repeated solve, the available margin limits preparation and readout. -/
theorem end_to_end_advantage_iff (shots : ℕ) (inputCost solveCost featureCost baseline : ℝ)
    (hshots : 0 < shots) (htime : 0 < readoutTime shots inputCost solveCost featureCost) :
    1 < baseline / readoutTime shots inputCost solveCost featureCost ↔
      inputCost + featureCost < baseline / shots - solveCost := by
  have hcopies : (0 : ℝ) < (shots : ℝ) := by exact_mod_cast hshots
  rw [one_lt_div htime, lt_sub_iff_add_lt, lt_div_iff₀ hcopies, readoutTime]
  rw [mul_comm (shots : ℝ)]
  rw [add_right_comm inputCost featureCost solveCost]

end Qatlib.Papers.GraphQLS26
