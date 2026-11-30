/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.FormHelpers.NearIdentityFormComparison

@[expose] public section


/-!
# Near-Identity Form Comparison Regression

Examples consume the near-identity comparison bound: with entrywise perturbations of size at most eps and budget N d eps at most one sixth, the quadratic-form quotient is at most three halves, and the concrete plus-minus one-twelfth perturbation attains the exact ratio thirteen elevenths.
-/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Foundations.PureStateMath
namespace QatlibTests.DouGibbsImplementationRegression
open Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation
open scoped BigOperators
noncomputable section

example {N d : ℕ} (EG EM : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ)
    (eps : ℝ) (heps : 0 ≤ eps) (hG : ∀ i j, ‖EG i j‖ ≤ eps)
    (hM : ∀ i j, ‖EM i j‖ ≤ eps) (hbudget : (N : ℝ)*d*eps ≤ 1/6)
    (v : Fin N × Fin d → ℂ) (hv : Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm (1+EM) v ≠ 0) :
    (Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm (1+EG) v/Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm (1+EM) v).re ≤ 3/2 :=
  Qatlib.Concepts.QuantumGibbs.FormAlgebra.NearIdentityFormComparison.quotient_bound EG EM eps heps hG hM hbudget v hv

private def perturb (r : ℝ) : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := fun _ _ => r
private def v : Fin 1 × Fin 1 → ℂ := fun _ => 1

example : (Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm (1+perturb (1/12)) v / Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm (1+perturb (-1/12)) v).re = 13/11 := by
  norm_num [Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm, perturb, v, Fintype.sum_prod_type, Fin.sum_univ_one, Matrix.one_apply]

example : (Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm (1+perturb (1/12)) v / Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm (1+perturb (-1/12)) v).re ≤ 3/2 := by
  apply Qatlib.Concepts.QuantumGibbs.FormAlgebra.NearIdentityFormComparison.quotient_bound _ _ (1/12) (by norm_num)
  · intro i j; norm_num [perturb]
  · intro i j; norm_num [perturb]
  · norm_num
  · norm_num [Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm, perturb, v, Fintype.sum_prod_type, Fin.sum_univ_one, Matrix.one_apply]

end
end QatlibTests.DouGibbsImplementationRegression
