/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitExport.GridSemantics
public import Qatlib.Concepts.LchsSimulation.StaticLchs.StaticNoncommutingLCHS

@[expose] public section

/-! Compose actual selector probabilities, provider errors and truncation/discretization bounds. -/

namespace Qatlib.Concepts.CircuitExport

open Matrix Qatlib.Foundations.PureStateMath Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.QspSimulation.Achievability
open scoped Matrix.Norms.L2Operator ComplexOrder Classical

/-- Physical zero-selector block of the exported open grid after instantiating the branches. -/
noncomputable def gridBlock (k n : Nat) (eps : Rat) (inputs : Bindings (gridSlots n)) : Operator 1 :=
  fun r c => (gridProgram k n eps).matrix inputs (zeroLocals (selectorWidth n eps) r)
    (zeroLocals (selectorWidth n eps) c)

/-- Actual coefficient carried by a branch after restoring the exported normalization. -/
noncomputable def gridCoefficient (k n : Nat) (eps : Rat) (count : Nat) : ℂ :=
  (gridScale k n : ℂ) * ((count : ℂ) / (2 : ℂ) ^ selectorWidth n eps)

private theorem scaled_grid (k n : Nat) (eps : Rat) (inputs : Bindings (gridSlots n))
    (counts : Fin n → Nat) (checked : GridDispatch k n eps counts) :
    (gridScale k n : ℂ) • gridBlock k n eps inputs =
      ∑ j : Fin n, gridCoefficient k n eps (counts j) • gridOperator inputs j := by
  ext r c
  simp only [Matrix.smul_apply, gridBlock, grid_kernel_block k n eps inputs counts checked,
    Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, gridCoefficient, mul_assoc]

/-- Continuum error for any checked grid and individual provider error witnesses.
The three terms respectively account for branch approximation, selector rounding, and quadrature. -/
theorem grid_continuum_error (k n : Nat) (hk : 0 < k) (hn : 0 < n) (eps : Rat)
    (L H : Operator 1) (time : ℝ) (pos : L.PosSemidef) (herm : H.IsHermitian) (ht : 0 ≤ time)
    (inputs : Bindings (gridSlots n)) (counts : Fin n → Nat) (dispatch : GridDispatch k n eps counts)
    (errors : Fin n → ℝ)
    (providers : ∀ j, ‖gridOperator inputs j -
      hamiltonianEvolution (H + staticLchsGrid k n j • L) time‖ ≤ errors j) :
    ‖(gridScale k n : ℂ) • gridBlock k n eps inputs - staticNonunitaryEvolution L H time‖ ≤
      (∑ j : Fin n, (‖gridCoefficient k n eps (counts j)‖ * errors j +
        ‖gridCoefficient k n eps (counts j) - staticLchsCoeff k n j‖)) +
      (2 / (Real.pi * k) + (2 * (k : ℝ) / n) * (2 / Real.pi + time * ‖L‖)) := by
  rw [scaled_grid k n eps inputs counts dispatch]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (staticLchsQuadrature L H time k n) _).trans
  apply add_le_add _ (static_noncommuting_lchs_quadrature_error _ L H time k n pos herm ht hk hn)
  unfold staticLchsQuadrature
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  let actual := gridCoefficient k n eps (counts j)
  let desired := staticLchsCoeff k n j
  let U := gridOperator inputs j
  let V := hamiltonianEvolution (H + staticLchsGrid k n j • L) time
  have contract : ‖V‖ ≤ 1 := l2_norm_unitary_le_one (hamiltonianEvolution_unitary
    (herm.add (pos.isHermitian.smul (R := ℝ) (IsSelfAdjoint.all _))) time)
  change ‖actual • U - desired • V‖ ≤ ‖actual‖ * errors j + ‖actual - desired‖
  rw [show actual • U - desired • V = actual • (U-V) + (actual-desired) • V by
    rw [smul_sub, sub_smul]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (providers j) (norm_nonneg _))
    (mul_le_of_le_one_right (norm_nonneg _) contract)

end Qatlib.Concepts.CircuitExport
