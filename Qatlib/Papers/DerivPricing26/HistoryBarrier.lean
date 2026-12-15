/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Qatlib.Foundations.Information.States.MixedFidelity.TraceNormRankBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# History states and barrier payoffs

[HermanEtAl2026DerivPricing], Lemma 8.1 of the
[arXiv v1 preprint](https://arxiv.org/abs/2602.03725v1) compares a process that keeps its
first uniform draw with one that draws independently at every step. Two binary monitoring
steps suffice. We use the square-root encoding (`α = 1` in Definition 8.1) in a complex
Euclidean space and compare its rank-one density matrices in trace distance. The processes
are finite, with deterministic initial state and a barrier on the nonzero state.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.DerivPricing26.HistoryBarrier

/-- The two fair draws and the deterministic initial state define a three-time binary path.
If `resample` is false, both monitoring times use the first draw. -/
def binaryPath (resample : Bool) (draw : Fin 2 × Fin 2) (t : Fin 3) : Fin 2 :=
  if t = 0 then 0 else if t = 1 then draw.1 else if resample then draw.2 else draw.1

/-- The time marginal under the uniform law on the four pairs of draws. -/
noncomputable def binaryMarginal (resample : Bool) (t : Fin 3) (x : Fin 2) : ℝ :=
  (∑ draw : Fin 2 × Fin 2, if binaryPath resample draw t = x then (1 : ℝ) else 0) / 4

/-- The square-root marginal amplitudes with uniform weight on the three time labels. -/
noncomputable def binaryHistory (resample : Bool) : EuclideanSpace ℂ (Fin 3 × Fin 2) :=
  WithLp.toLp 2 fun tx => (Real.sqrt (binaryMarginal resample tx.1 tx.2 / 3) : ℂ)

/-- The pure density matrix of the history vector in the time-state basis. -/
noncomputable def binaryHistoryDensity (resample : Bool) : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
  Matrix.vecMulVec (binaryHistory resample).ofLp (star (binaryHistory resample).ofLp)

/-- The expected unit payoff for visiting state `1` at either monitoring time. -/
noncomputable def binaryBarrierPrice (resample : Bool) : ℝ :=
  (∑ draw : Fin 2 × Fin 2,
    if binaryPath resample draw 1 = 1 ∨ binaryPath resample draw 2 = 1 then (1 : ℝ) else 0) / 4

/-- Holding the first draw and resampling have the same marginals, with an initial point
mass and a fair binary law at each subsequent time. -/
private theorem binaryMarginal_eq (resample : Bool) (t : Fin 3) (x : Fin 2) :
    binaryMarginal resample t x = if t = 0 then if x = 0 then 1 else 0 else 1 / 2 := by
  cases resample <;> fin_cases t <;> fin_cases x <;>
    simp only [binaryMarginal, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num [binaryPath]

/-- The uniform time superposition of square-root marginals has Euclidean norm one. -/
private theorem binaryHistory_norm (resample : Bool) : ‖binaryHistory resample‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), EuclideanSpace.norm_sq_eq]
  have hcoord (tx : Fin 3 × Fin 2) :
      ‖binaryHistory resample tx‖ ^ 2 = binaryMarginal resample tx.1 tx.2 / 3 := by
    change ‖(Real.sqrt (binaryMarginal resample tx.1 tx.2 / 3) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt]
    unfold binaryMarginal
    exact div_nonneg (div_nonneg
      (Finset.sum_nonneg fun draw _ => by split <;> norm_num) (by norm_num)) (by norm_num)
  simp_rw [hcoord, binaryMarginal_eq]
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, Fin.sum_univ_two]

/-- The two unit history states have zero trace distance, while the independent draws
price the unit barrier at `3/4` and the held draw prices it at `1/2`. -/
theorem binary_history_barrier_gap :
    (∀ resample, ‖binaryHistory resample‖ = 1) ∧
    binaryHistory true = binaryHistory false ∧
    (binaryHistoryDensity true - binaryHistoryDensity false).traceNorm / 2 = 0 ∧
    binaryBarrierPrice true = 3 / 4 ∧ binaryBarrierPrice false = 1 / 2 := by
  have h : binaryHistory true = binaryHistory false := by
    simp only [binaryHistory, binaryMarginal_eq]
  refine ⟨binaryHistory_norm, h, ?_, ?_, ?_⟩
  · simp [binaryHistoryDensity, h, Matrix.traceNorm_zero]
  all_goals
    simp only [binaryBarrierPrice, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [binaryPath]

/-- Every price estimator given just the history density errs by at least `1/8`
on one of the two processes, with the same constant for all estimators. -/
theorem binary_history_pricing_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ estimate : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ → ℝ,
      c ≤ max |estimate (binaryHistoryDensity false) - binaryBarrierPrice false|
        |estimate (binaryHistoryDensity true) - binaryBarrierPrice true| := by
  obtain ⟨_, _, hdist, htrue, hfalse⟩ := binary_history_barrier_gap
  have heq : binaryHistoryDensity true = binaryHistoryDensity false :=
    sub_eq_zero.mp ((Matrix.traceNorm_zero_iff _).mp (by linarith))
  refine ⟨1 / 8, by norm_num, fun estimate => ?_⟩
  rw [heq, htrue, hfalse]
  have h₁ := (abs_le.mp (le_max_left
    |estimate (binaryHistoryDensity false) - 1 / 2|
    |estimate (binaryHistoryDensity false) - 3 / 4|)).2
  have h₂ := (abs_le.mp (le_max_right
    |estimate (binaryHistoryDensity false) - 1 / 2|
    |estimate (binaryHistoryDensity false) - 3 / 4|)).1
  linarith

end Qatlib.Papers.DerivPricing26.HistoryBarrier
