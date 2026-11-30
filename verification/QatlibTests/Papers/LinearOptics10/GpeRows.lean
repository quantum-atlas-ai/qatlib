/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.GpeContract
public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.PermanentMean
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! # Concrete source-norm and positive-dimension contract checks

The actual source supremum has identity norm one in dimension two.
The old solver premise is inconsistent already in dimension one, not
merely at an empty-dimensional boundary. No complexity theorem is proved
by applying false elimination to those premises.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix
namespace QatlibTests.Papers.LinearOptics10.GpeRows
open Qatlib.Papers.LinearOptics10.StockmeyerSrc
open Qatlib.Foundations.PureStateMath.LinearChange.MatrixNorm
open GpeContract RyserBound PermanentMean

/-- The original source supremum assigns the genuine two-dimensional identity norm exactly one. -/
theorem identityNorm : matOpNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [asNorm]
  simp

/-- The complete permanent bound specializes to a sharp identity-matrix equality. -/
theorem identityBound : ‖Matrix.permanent (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ =
    matOpNorm (1 : Matrix (Fin 2) (Fin 2) ℂ)^2 := by
  rw [identityNorm]
  norm_num

/-- The actual all-one matrix has spectral norm two, distinguishing it from the entrywise norm. -/
theorem onesNorm : matOpNorm (Matrix.of (fun _ _ : Fin 2 => (1 : ℂ))) = 2 := by
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ => 1)
  have he : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.of (fun _ _ : Fin 2 => (1 : ℂ))) =
      InnerProductSpace.rankOne ℂ u u := by
    ext x i
    change WithLp.ofLp (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.of (fun _ _ : Fin 2 => (1 : ℂ))) x) i = _
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [InnerProductSpace.rankOne_apply, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.mulVec, dotProduct, u]
  rw [asNorm, he, InnerProductSpace.norm_rankOne]
  have hu : ‖u‖ = Real.sqrt 2 := by
    dsimp [u]
    rw [vectorNorm]
    norm_num [Fin.sum_univ_two]
  rw [hu, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The two-mode all-one matrix with the all-positive signs has actual Ryser value four. -/
theorem onesEstimator : rysSum (fun _ _ : Fin 2 => (1 : ℂ)) (fun _ => 1) = 4 := by
  norm_num [rysSum, Fin.prod_univ_two, Fin.sum_univ_two]

/-- Changing one sign makes the same actual row-product estimator zero. -/
theorem signsEstimator : rysSum (fun _ _ : Fin 2 => (1 : ℂ)) ![1,-1] = 0 := by
  norm_num [rysSum, Fin.prod_univ_two, Fin.sum_univ_two]

/-- Actual Gaussian solver premises are inconsistent in positive dimension for every exact solver. -/
theorem exactPremises (δ : ℕ → ℝ) (solve : (n : ℕ) → (Fin n → Fin n → ℂ) → ℂ) :
    ¬(Advantage δ ∧ PermSolver solve δ) := by
  rintro ⟨hδ, hs⟩
  exact permImpossible δ solve hδ hs

/-- The same positive-dimension diagnostic holds for every accuracy polynomial and squared solver. -/
theorem squarePremises (δ : ℕ → ℝ) (p : ℕ → ℝ → ℕ)
    (solve : (n : ℕ) → (Fin n → Fin n → ℂ) → ℝ) :
    ¬(Advantage δ ∧ SqSolver solve δ p) := by
  rintro ⟨hδ, hs⟩
  exact sqImpossible δ p solve hδ hs

end QatlibTests.Papers.LinearOptics10.GpeRows
