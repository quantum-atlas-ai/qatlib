/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuadHamilton24.MainResults.QuadHamiltonModel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix trigonometric propagator for undamped oscillators

[Krovi2024], Lemma 8 computes the flow of the unit-mass, undamped oscillator.
An invertible square root of the stiffness matrix gives a complex block diagonalization
of the generator. The formula applies to any such square root, including the positive
square root of positive definite stiffness. The evolution here is exact and continuous in time.

Source: [arXiv:2404.07303v1](https://arxiv.org/abs/2404.07303v1).
-/

namespace Qatlib.Papers.QuadHamilton24

open Matrix NormedSpace Qatlib.Papers.QuadHamilton24.MainResults
open scoped Matrix Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponential on a pair of diagonal blocks acts on each block separately. -/
private theorem exp_fromBlocks_diagonal (X Y : Matrix ι ι ℂ) :
    exp (fromBlocks X 0 0 Y) = fromBlocks (exp X) 0 0 (exp Y) := by
  let f : Matrix ι ι ℂ × Matrix ι ι ℂ →+* Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    { toFun := fun p => fromBlocks p.1 0 0 p.2
      map_one' := fromBlocks_one
      map_mul' := fun p q => by simp [fromBlocks_multiply]
      map_zero' := fromBlocks_zero
      map_add' := fun p q => by simp [fromBlocks_add] }
  have hf : Continuous f :=
    continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd
  have hball : (X, Y) ∈ Metric.eball 0
      (expSeries ℂ (Matrix ι ι ℂ × Matrix ι ι ℂ)).radius := by
    rw [expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have h := (map_exp_of_mem_ball f hf (X, Y) hball).symm
  change exp (fromBlocks X 0 0 Y) = fromBlocks (exp (X, Y)).1 0 0 (exp (X, Y)).2 at h
  have h₁ : (exp (X, Y)).1 = exp X :=
    map_exp_of_mem_ball (RingHom.fst (Matrix ι ι ℂ) (Matrix ι ι ℂ)) continuous_fst (X, Y) hball
  have h₂ : (exp (X, Y)).2 = exp Y :=
    map_exp_of_mem_ball (RingHom.snd (Matrix ι ι ℂ) (Matrix ι ι ℂ)) continuous_snd (X, Y) hball
  simpa only [h₁, h₂] using h

/-- The matrix cosine at `S t`, expressed as the even combination of complex exponentials. -/
@[expose] public noncomputable def oscillatorCos (S : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (exp (Complex.I • (t • S)) + exp ((-Complex.I) • (t • S)))

/-- The matrix sine at `S t`, expressed as the odd combination of complex exponentials. -/
@[expose] public noncomputable def oscillatorSin (S : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (-Complex.I / 2) • (exp (Complex.I • (t • S)) - exp ((-Complex.I) • (t • S)))

/-- Equation (4.110) of [Krovi2024], Lemma 8, for any invertible square root `S` of
the stiffness `V`. The off-diagonal blocks are `S⁻¹ sin(S t)` and `-S sin(S t)`. -/
public theorem oscillator_exp_eq (V S : Matrix ι ι ℂ) (hS : IsUnit S.det)
    (hV : S * S = V) (t : ℝ) :
    exp (t • ((Jblock : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) * Qblock V)) =
      fromBlocks (oscillatorCos S t) (S⁻¹ * oscillatorSin S t)
        (-(S * oscillatorSin S t)) (oscillatorCos S t) := by
  let A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks 0 1 (-V) 0
  let P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks S⁻¹ S⁻¹ (Complex.I • 1) ((-Complex.I) • 1)
  let Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    fromBlocks ((1 / 2 : ℂ) • S) ((-Complex.I / 2) • 1)
      ((1 / 2 : ℂ) • S) ((Complex.I / 2) • 1)
  let X := Complex.I • (t • S)
  let Y := (-Complex.I) • (t • S)
  let D := fromBlocks X 0 0 Y
  have hPQ : P * Q = 1 := by
    dsimp only [P, Q]
    rw [← fromBlocks_one, fromBlocks_multiply, fromBlocks_inj]
    simp only [mul_smul_comm, smul_mul_assoc, Matrix.nonsing_inv_mul _ hS, mul_one, one_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals match_scalars
    all_goals ring_nf
    all_goals norm_num [Complex.I_sq]
  have hP : IsUnit P := IsUnit.of_mul_eq_one Q hPQ
  have hQ : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  have hSQ : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS
  have hAP : (t • A) * P = P * D := by
    dsimp only [A, P, D, X, Y]
    rw [fromBlocks_smul, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    simp [← hV, mul_assoc, hSQ, Matrix.nonsing_inv_mul _ hS,
      smul_comm (t : ℝ) (Complex.I : ℂ), smul_smul, Complex.I_mul_I]
  have hconj : t • A = P * D * P⁻¹ := by
    rw [← hAP, mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP), mul_one]
  have hJQ : (Jblock : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) * Qblock V = A := by
    simp [Jblock, Qblock, A, fromBlocks_multiply]
  have hComm : Commute S (exp X + exp Y) :=
    (((Commute.refl S).smul_right t).smul_right Complex.I).exp_right.add_right
      (((Commute.refl S).smul_right t).smul_right (-Complex.I)).exp_right
  have hC : Commute S (oscillatorCos S t) := hComm.smul_right (1 / 2 : ℂ)
  have hSin : Commute S (oscillatorSin S t) := by
    exact ((((Commute.refl S).smul_right t).smul_right Complex.I).exp_right.sub_right
      (((Commute.refl S).smul_right t).smul_right (-Complex.I)).exp_right).smul_right _
  rw [hJQ, hconj, Matrix.exp_conj P D hP, hQ]
  dsimp only [D, P, Q]
  rw [exp_fromBlocks_diagonal, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
  simp only [mul_zero, add_zero, zero_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = S⁻¹ * oscillatorCos S t * S := by simp [oscillatorCos, X, Y, mul_add, add_mul]
      _ = oscillatorCos S t := by
        rw [mul_assoc, ← hC.eq, ← mul_assoc, Matrix.nonsing_inv_mul _ hS, one_mul]
  · simp only [oscillatorSin, X, Y, mul_smul_comm, mul_sub]
    module
  · rw [hSin.eq]
    simp only [oscillatorSin, X, Y, smul_mul_assoc, sub_mul, smul_smul]
    module
  · simp only [oscillatorCos, X, Y, smul_add, smul_smul]
    match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

end Qatlib.Papers.QuadHamilton24
