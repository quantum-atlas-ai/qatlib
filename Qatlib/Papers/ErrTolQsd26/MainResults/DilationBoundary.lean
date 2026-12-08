/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Compression and forward images of effects

An isometry preserves idempotence under forward conjugation. Ordinary POVM effects need
not be idempotent. A one-dimensional POVM with two half-identity effects verifies this
boundary and admits the correctly oriented compression from two coordinate projections.
-/

namespace Qatlib.Papers.ErrTolQsd26.MainResults

open Matrix
open scoped BigOperators ComplexOrder

set_option autoImplicit false
set_option warningAsError true

/-- An isometry with an idempotent forward image has an idempotent source effect. -/
theorem idempotent_of_forward_image {D E : ℕ} (V : Matrix (Fin E) (Fin D) ℂ)
    (hV : Vᴴ * V = 1) (A : Matrix (Fin D) (Fin D) ℂ)
    (hA : (V * A * Vᴴ) * (V * A * Vᴴ) = V * A * Vᴴ) : A * A = A := by
  have expand :
      (V * A * Vᴴ) * (V * A * Vᴴ) = V * (A * A) * Vᴴ := by
    calc
      _ = V * A * (Vᴴ * V) * A * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one, Matrix.mul_assoc V A A]
  have pullback (B : Matrix (Fin D) (Fin D) ℂ) :
      Vᴴ * (V * B * Vᴴ) * V = B := by
    calc
      _ = (Vᴴ * V) * B * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = B := by simp [hV]
  rw [expand] at hA
  have h := congrArg (fun B : Matrix (Fin E) (Fin E) ℂ => Vᴴ * B * V) hA
  simpa only [pullback] using h

/-- Either outcome of a fair classical coin on the one-dimensional carrier. -/
noncomputable def halfEffect : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.diagonal (fun _ => 1 / 2)

/-- Two half effects form a physical POVM with two effects of rank one. -/
theorem half_effect_rank_and_complete :
    halfEffect.PosSemidef ∧ halfEffect.rank = 1 ∧
      (∑ _ : Fin 2, halfEffect) = 1 := by
  refine ⟨Matrix.PosSemidef.diagonal (fun _ => ?_), ?_, ?_⟩
  · exact RCLike.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  · rw [halfEffect, Matrix.rank_diagonal]
    simp
  · rw [Fin.sum_univ_two]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [halfEffect, Matrix.one_apply]

/-- The half effect fails the equation for an idempotent operator. -/
theorem half_effect_not_idempotent : halfEffect * halfEffect ≠ halfEffect := by
  intro h
  have hentry := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℂ => A 0 0) h
  norm_num [halfEffect, Matrix.diagonal_mul_diagonal] at hentry

/-- The printed forward conjugation is impossible for the rank-one half effect. -/
theorem forward_dilation_counterexample (V : Matrix (Fin 2) (Fin 1) ℂ)
    (hV : Vᴴ * V = 1) (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P * P = P) :
    V * halfEffect * Vᴴ ≠ P := by
  intro h
  apply half_effect_not_idempotent
  apply idempotent_of_forward_image V hV
  simpa only [h] using hP

/-- Embed the unit vector as the equally weighted superposition of the two readout coordinates. -/
noncomputable def halfEmbedding : Matrix (Fin 2) (Fin 1) ℂ :=
  fun _ _ => (Real.sqrt (1 / 2) : ℝ)

/-- A rank-one coordinate effect for the fair two-outcome embedding. -/
noncomputable def halfReadout (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun j => if j = k then 1 else 0)

private theorem real_half_square :
    ((Real.sqrt (1 / 2) : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private theorem half_square_normalized :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  simpa only [one_div, Real.sqrt_inv, Complex.ofReal_inv, Complex.ofReal_ofNat] using
    real_half_square

/-- The fair embedding is an isometry and pulls each coordinate effect back to the half effect. -/
theorem half_embedding_compression :
    halfEmbeddingᴴ * halfEmbedding = 1 ∧
      ∀ k, halfEmbeddingᴴ * (halfReadout k * halfEmbedding) = halfEffect := by
  constructor
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, halfEmbedding,
      half_square_normalized, Matrix.one_apply]
  · intro k
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j
    all_goals
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, halfEmbedding,
        halfReadout, halfEffect, half_square_normalized]

end Qatlib.Papers.ErrTolQsd26.MainResults
