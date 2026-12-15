/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Variational.VariationalOpt.OptimizerModel.FiniteFeedback
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Stability of replay at frozen angles

For a circuit family with a uniform Euclidean-to-operator Lipschitz bound on its admissible
angle domain, changing the returned angles perturbs the replayed state in the trace norm.
The hypothesis concerns the compiled circuit family and can be applied to a stage in which
earlier angles are held fixed. It gives a conditional robustness bound after training. The
optimizer need not find a global minimum, and the bound does not count circuit synthesis work.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Concepts.VariationalOpt.OptimizerModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Replay of a matrix circuit on an input by multiplication with the circuit and its adjoint. -/
noncomputable def replayState {A : Type*} (circuit : A → Matrix ι ι ℂ) (returned : A)
    (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  replay circuit returned * ρ * (replay circuit returned)ᴴ

/-- Replacing one contractive circuit by another changes the output by at most twice the
operator-norm error times the trace norm of the common input. -/
theorem conjugation_trace_norm_sub_le (U V ρ : Matrix ι ι ℂ)
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    (U * ρ * Uᴴ - V * ρ * Vᴴ).traceNorm ≤ 2 * ‖U - V‖ * ρ.traceNorm := by
  have hsplit : U * ρ * Uᴴ - V * ρ * Vᴴ =
      (U - V) * ρ * Uᴴ + V * ρ * (U - V)ᴴ := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub,
      sub_add_sub_cancel]
  have hU' : ‖Uᴴ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose] using hU
  have hleft : (((U - V) * ρ) * Uᴴ).traceNorm ≤ ‖U - V‖ * ρ.traceNorm := calc
    _ ≤ ((U - V) * ρ).traceNorm * ‖Uᴴ‖ := Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
    _ ≤ ((U - V) * ρ).traceNorm * 1 :=
      mul_le_mul_of_nonneg_left hU' (Matrix.traceNorm_nonneg _)
    _ ≤ _ := by simpa only [mul_one] using Matrix.traceNorm_mul_le_opNorm_traceNorm (U - V) ρ
  have hright : ((V * ρ) * (U - V)ᴴ).traceNorm ≤ ‖U - V‖ * ρ.traceNorm := calc
    _ ≤ (V * ρ).traceNorm * ‖(U - V)ᴴ‖ := Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
    _ ≤ (‖V‖ * ρ.traceNorm) * ‖(U - V)ᴴ‖ :=
      mul_le_mul_of_nonneg_right (Matrix.traceNorm_mul_le_opNorm_traceNorm V ρ) (norm_nonneg _)
    _ ≤ (1 * ρ.traceNorm) * ‖(U - V)ᴴ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV (Matrix.traceNorm_nonneg _))
        (norm_nonneg _)
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose, one_mul, mul_comm]
  rw [hsplit]
  calc
    _ ≤ _ := Matrix.traceNorm_add_le _ _
    _ ≤ _ := add_le_add hleft hright
    _ = _ := by rw [two_mul, add_mul]

/-- A single Lipschitz constant for the circuit on the admissible angle domain gives a
uniform trace-norm stability bound for any two choices of returned angles. -/
theorem replay_trace_norm_sub_le {κ : Type*} [Fintype κ] (domain : Set (Angles κ))
    (circuit : Angles κ → Matrix ι ι ℂ) (K : NNReal)
    (hunitary : ∀ θ ∈ domain, circuit θ ∈ Matrix.unitaryGroup ι ℂ)
    (hLip : LipschitzOnWith K circuit domain) (ρ : Matrix ι ι ℂ) :
    ∀ θ ∈ domain, ∀ φ ∈ domain,
      (replayState circuit θ ρ - replayState circuit φ ρ).traceNorm ≤
        2 * (K : ℝ) * dist θ φ * ρ.traceNorm := by
  intro θ hθ φ hφ
  have hnorm (a : Angles κ) (ha : a ∈ domain) : ‖circuit a‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial (Matrix ι ι ℂ) with h | h
    · simp [Subsingleton.elim (circuit a) 0]
    · exact (CStarRing.norm_of_mem_unitary (hunitary a ha)).le
  have hdist : ‖circuit θ - circuit φ‖ ≤ (K : ℝ) * dist θ φ := by
    simpa only [dist_eq_norm (circuit θ) (circuit φ)] using hLip.dist_le_mul θ hθ φ hφ
  unfold replayState replay
  calc
    _ ≤ 2 * ‖circuit θ - circuit φ‖ * ρ.traceNorm :=
      conjugation_trace_norm_sub_le _ _ ρ (hnorm θ hθ) (hnorm φ hφ)
    _ ≤ 2 * ((K : ℝ) * dist θ φ) * ρ.traceNorm :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (by norm_num))
        (Matrix.traceNorm_nonneg ρ)
    _ = _ := by simp only [mul_assoc]

end Qatlib.Concepts.VariationalOpt.OptimizerModel
