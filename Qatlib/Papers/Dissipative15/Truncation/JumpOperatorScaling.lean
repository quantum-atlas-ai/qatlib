/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Dissipative15.Truncation
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Lindblad jump operator scaling

[DiCandiaEtAl2015], Equation (13). Real scaling of a jump operator
scales its dissipator by the square. The bit-flip example refutes
linear scaling of the operator itself.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.Dissipative15.Truncation

open Matrix Qatlib.Papers.Dissipative15.Truncation

variable {I : Type} [Fintype I]

/-- Rescaling a jump operator by a real factor rescales its dissipator by the square. -/
theorem lindblad_term_real_scale (c : ℝ) (L X : Matrix I I ℂ) :
    lindbladTerm ((c : ℂ) • L) X = ((c : ℂ) ^ 2) • lindbladTerm L X := by
  simp only [lindbladTerm, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul, pow_two]
  module

/-- The linear rate rescaling printed after Equation (13) fails for a twice-scaled
two-level bit flip and the initial projector onto the first basis state. -/
theorem lindblad_linear_rate_counterexample :
    let L : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    (lindbladTerm ((2 : ℂ) • L) ρ) 1 1 = 4 ∧
      (((2 : ℂ) • lindbladTerm L ρ) 1 1) = 2 ∧
      lindbladTerm ((2 : ℂ) • L) ρ ≠ (2 : ℂ) • lindbladTerm L ρ := by
  dsimp only
  have h : (lindbladTerm ((2 : ℂ) • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ))
        (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = 4 := by
    norm_num [lindbladTerm, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    rw [show (starRingEnd ℂ) (2 : ℂ) = 2 from star_ofNat 2]
    norm_num
  have k : (((2 : ℂ) • lindbladTerm (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
        (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) 1 1) = 2 := by
    norm_num [lindbladTerm, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  refine ⟨h,k,?_⟩
  intro e
  have v := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) e
  change _ = _ at v
  rw [h,k] at v
  have u : (4 : ℤ) = 2 := by exact_mod_cast v
  exact (by decide : (4 : ℤ) ≠ 2) u

end Qatlib.Papers.Dissipative15.Truncation
