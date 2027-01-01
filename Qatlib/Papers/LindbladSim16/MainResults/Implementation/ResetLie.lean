/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetPrice
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.LieStrang.CommutatorProductFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Product formula on the original joint index set

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Reset
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.ReferenceError.RefTraceError
variable {δ : ℝ}
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {D E : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang


namespace ResetExample

/-- A relabeling of the joint basis with its multiplicative and adjoint structure. -/
def enumerate (D E : ℕ) : Joint D E ≃⋆ₐ[ℂ] Operator (D*E) where
  __ := Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv
  map_smul' := fun _ _ => rfl
  map_star' := fun A => (Matrix.conjTranspose_reindex finProdFinEquiv finProdFinEquiv A).symm

/-- Relabeling commutes with the full matrix exponential. -/
theorem evolution_flatten (H : Joint D E) (t : ℝ) :
    enumerate D E (HamiltonianEvolution H t) = HamiltonianEvolution (enumerate D E H) t := by
  let +nondep : NormedAlgebra ℚ (Joint D E) := .restrictScalars ℚ ℂ _
  rw [HamiltonianEvolution,HamiltonianEvolution,NormedSpace.map_exp _
    (StarAlgEquiv.isometry (enumerate D E)).continuous,map_smul]

/-- The order in Appendix A is the diagonal factor on the left. -/
theorem lie {A B : Joint D E} (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    ‖HamiltonianEvolution (A+B) t - HamiltonianEvolution A t * HamiltonianEvolution B t‖ ≤
      t^2/2 * ‖A * B - B * A‖ := by
  have ha' : (enumerate D E A).IsHermitian := ha.reindex _
  have hb' : (enumerate D E B).IsHermitian := hb.reindex _
  have h := product_formula_lie_two_term (D*E) _ _ t hb' ha'
  rw [norm_sub_rev,←StarAlgEquiv.norm_map (enumerate D E) (A*B-B*A),
    ←StarAlgEquiv.norm_map (enumerate D E)
      (HamiltonianEvolution A t * HamiltonianEvolution B t - _),
    map_sub,map_mul,evolution_flatten,evolution_flatten,evolution_flatten,map_add,
    add_comm (enumerate D E A),map_sub,map_mul,map_mul]
  exact h

/-- Diagonal pinching preserves Hermiticity. -/
theorem main_hermitian {H : Joint D E} (hh : H.IsHermitian) :
    (mainPart H).IsHermitian := by
  ext i j
  by_cases h : i.2 = j.2
  · simp only [Matrix.conjTranspose_apply,mainPart,Matrix.of_apply,ite_eq_left h,
      ite_eq_left h.symm]
    exact congrFun (congrFun hh.eq i) j
  · simp [mainPart,h,Ne.symm h]

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
