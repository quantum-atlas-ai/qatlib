/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.InteractionTerms

@[expose] public section

/-!
# The commutator sum for Theorem 6

The scaling is evaluated at the collision time, before rounding and
charging every label in the repeated pass. Each pair is counted once.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.TrotterFormula.LieStrang

variable {D L : ℕ}

/-- The unscaled cost of the system terms, one copy of each pair. -/
def systemCost (H : Fin L → Operator D) :=
  ∑ i : Fin L, ∑ j : Fin L, if i < j then ‖pfComm (H i) (H j)‖ else 0

/-- System terms paired with the interaction. -/
def couplingCost (H : Fin L → Operator D) (V : Operator D) :=
  ∑ j, ‖pfComm (Thermal.interaction V) (system (H j))‖

/-- Bath term paired with the interaction. -/
def bathCost (V : Operator D) (ω : ℝ) :=
  ‖pfComm (Thermal.interaction V) (environment D ω)‖

theorem share_cost (m : ℕ) (H : Fin L → Operator D) :
    commCost (fun j => (m : ℂ)⁻¹ • system (H j)) = (m : ℝ)⁻¹ ^ 2 * systemCost H := by
  unfold systemCost commCost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  split
  · rw [comm_scale, norm_inv, Complex.norm_natCast, comm_system, sq]
  · rw [mul_zero]

private theorem no_cross (m : ℕ) (H : Operator D) (ω : ℝ) :
    pfComm (environment D ω) ((m : ℂ)⁻¹ • system H) = 0 := by
  have h := free_commute H ω
  unfold pfComm at *
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, h, smul_zero]

theorem family_cost (m : ℕ) (H : Fin L → Operator D) (V : Operator D) (ω τ : ℝ) :
    commCost (family m H V ω τ) =
      (Real.sqrt τ)⁻¹ * (bathCost V ω + (m : ℝ)⁻¹ * couplingCost H V) +
      (m : ℝ)⁻¹ ^ 2 * systemCost H := by
  have h (A : Thermal.Joint D) :
      ‖pfComm ((Real.sqrt τ : ℂ)⁻¹ • Thermal.interaction V) A‖ =
        (Real.sqrt τ)⁻¹ * ‖pfComm (Thermal.interaction V) A‖ := by
    have he := comm_scale (Thermal.interaction V) A (Real.sqrt τ : ℂ)⁻¹ 1
    simpa only [one_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg τ), norm_one, mul_one] using he
  rw [family, comm_cons, comm_cons, share_cost, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, no_cross, norm_zero, Finset.sum_const_zero, zero_add]
  rw [h, mul_add, bathCost, couplingCost, ← mul_assoc, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [comm_scale, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg τ), norm_inv, Complex.norm_natCast]

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
