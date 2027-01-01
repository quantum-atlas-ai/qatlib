/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Corrections.Drift
public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Padding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two operator norms in Equation (38) and the next comparison

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Foundations.PureStateMath.QubitPauli
variable {D m : ℕ} {δ : ℝ}


namespace ShortStep

/-- The norm on the left of (38), including every Kraus operator. -/
def actual (S : Spec D m) (t : ℝ) : ℝ :=
  ‖(∑ j, (S.kraus t j)ᴴ * S.kraus t j) - 1‖

/-- The printed norm on the right of (38). -/
def displayed (S : Spec D m) (t : ℝ) : ℝ :=
  ‖((t : ℂ)^2/4) • gram S.jump ^ 2 + (t : ℂ)^2 • S.ham ^ 2‖

/-- The proposed majorant on the next line, (39). -/
def next (S : Spec D m) (t : ℝ) : ℝ := t^2 * ‖(gram S.jump + S.ham)^2‖

/-- The exact norm, with its commutator term still present in the Gram matrix. -/
theorem actual_scale (S : Spec D m) (ht : 0 ≤ δ) :
    actual S δ = δ^2 * ‖S.driftᴴ * S.drift‖ := by
  rw [actual,S.step_gram ht,add_sub_cancel_left,norm_smul,norm_pow,Complex.norm_of_nonneg ht]

/-- Factor the time dependence on the right of (38) without changing either summand. -/
theorem displayed_scale (S : Spec D m) (ht : 0 ≤ δ) :
    displayed S δ = δ^2 * ‖S.ham ^ 2 + (1/4 : ℂ) • gram S.jump ^ 2‖ := by
  have h : ((δ : ℂ)^2/4) • gram S.jump ^ 2 + (δ : ℂ)^2 • S.ham ^ 2 =
      (δ : ℂ)^2 • (S.ham ^ 2 + (1/4 : ℂ) • gram S.jump ^ 2) := by
    rw [smul_add,smul_smul,mul_one_div,add_comm]
  rw [displayed,h,norm_smul,norm_pow,Complex.norm_of_nonneg ht]

/-- In the commuting case the omitted cross term vanishes. -/
theorem commuting (S : Spec D m) (ht : 0 ≤ δ)
    (h : Commute (gram S.jump) S.ham) : actual S δ = displayed S δ := by
  rw [actual_scale S ht,displayed_scale S ht,S.drift_gram,h.eq,sub_self,smul_zero,add_zero]

/-- The final estimate (41) still holds for arbitrary inputs. -/
theorem final_bound (S : Spec D m) (ht : 0 ≤ δ) :
    actual S δ ≤ (δ * S.size)^2 := by
  rw [actual_scale S ht,Matrix.l2_opNorm_conjTranspose_mul_self,mul_pow,← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) S.drift_le 2) (sq_nonneg _)

end ShortStep

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
