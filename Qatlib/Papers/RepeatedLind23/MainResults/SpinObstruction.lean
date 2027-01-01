/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SpinPulse

@[expose] public section

/-!
# Thermal witnesses for the leading orders of Appendix A

The free double commutator is zero for all inputs, but the error against
the matched semigroup is positive of order at least `τ²`. Fixed coupling
also gives a genuine order-`τ` mismatch on the same instance.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Appendix

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

private theorem sin_lower {τ : ℝ} (ht : 0 ≤ τ) :
    τ - τ ^ 2 / 3 ≤ Real.sin (Real.sqrt τ) ^ 2 := by
  set x := Real.sqrt τ
  have hx := Real.sqrt_nonneg τ
  have he := Real.sq_sqrt ht
  have hc : x ^ 2 - x ^ 4 / 3 ≤ Real.sin x ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hx) hx,
      sq_nonneg (Real.sin x - x)]
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, show x ^ 2 = τ from he] at hc
  exact hc

private theorem exp_lower {τ : ℝ} (hs : τ ≤ 1) :
    (1 - τ) ^ 2 ≤ Real.exp (-2*τ) := by
  rw [show -2*τ = -τ + -τ by ring, Real.exp_add, ← sq]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-τ)]) _

private theorem witness (a b : ℝ) :
    a - b ≤ ((a : ℂ) • CoherentBath.lowering - (b : ℂ) • CoherentBath.lowering).traceNorm := by
  rw [← sub_smul, ← Complex.ofReal_sub, Matrix.traceNorm_smul, Complex.norm_real,
    Real.norm_eq_abs, CoherentBath.lowering_norm, mul_one]
  exact le_abs_self _

private theorem angle_eq (τ : ℝ) : τ * (Real.sqrt τ)⁻¹ = Real.sqrt τ := by
  rw [← div_eq_mul_inv, Real.div_sqrt]

private theorem hh (g : ℝ) : (Thermal.joint 0 pauliZ 0 g).IsHermitian :=
  Thermal.joint_hermitian Matrix.isHermitian_zero _ _ _

/-- Eq. (A8) cannot be bounded by the free double bracket alone, even for
the maximally mixed bath. -/
theorem free_zero_obstruction {τ : ℝ} (ht : 0 < τ) (hs : τ ≤ 1) :
    Thermal.free (0 : Operator 2) 0 = 0 ∧
    τ ^ 2 / 3 ≤ correspondenceError (m := 1) CoherentBath.generator
      (fun _ => Thermal.limiting 0 pauliZ 0 τ) (fun _ => hot) τ 1 := by
  have h := Collision.test_le CoherentBath.generator
    (H := fun _ : Fin 1 => Thermal.limiting 0 pauliZ 0 τ) (fun _ => hh _)
    (B := fun _ => hot) (fun _ => hot_density) ht.le 1 CoherentBath.lowering_norm.le
  refine ⟨zero_free,le_trans ?_ h⟩
  simp only [CoherentBath.flow_lowering, riComposite, riPass, Function.iterate_one,
    Nat.cast_one, div_one, List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil,
    Thermal.limiting, pulse_lowering, angle_eq]
  refine le_trans ?_ (witness _ _)
  linarith [sin_lower ht.le, exp_lower hs]

/-- Eq. (A19) can have a first-order contribution at fixed coupling. -/
theorem fixed_coupling_lower {τ : ℝ} (ht : 0 < τ) (hs : τ ≤ 3 / 8) :
    τ ≤ distance hot τ (Thermal.limiting 0 pauliZ 0 τ) (Thermal.joint 0 pauliZ 0 1) := by
  unfold Thermal.limiting
  refine le_trans ?_ (test_distance hot_density τ (hh _) (hh _) CoherentBath.lowering_norm.le)
  rw [← Matrix.traceNorm_neg, neg_sub, pulse_lowering, pulse_lowering, angle_eq, mul_one]
  refine le_trans ?_ (witness _ _)
  nlinarith [sin_lower ht.le, Real.sin_sq_le_sq (x := τ)]

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
