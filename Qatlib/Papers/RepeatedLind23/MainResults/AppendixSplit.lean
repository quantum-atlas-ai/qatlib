/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ProductInteraction

@[expose] public section

/-!
# The induced-norm decomposition and the coupling mismatch

The limiting and general Hamiltonians may vary independently. The second
estimate keeps the diagnostic absolute difference from Eq. (A10).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Appendix

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder

variable {D : ℕ}

/-- The discrepancy of two one-bath maps at the same interaction time. -/
def distance (B : Operator 2) (τ : ℝ) (H J : Joint D) :=
  inducedOneNorm (fun X => riStepFromHamiltonian H B τ X - riStepFromHamiltonian J B τ X)

theorem test_distance {B : Operator 2} (hb : IsDensityOperator B) (τ : ℝ)
    {H J : Joint D} (hh : H.IsHermitian) (hj : J.IsHermitian)
    {X : Operator D} (hx : X.traceNorm ≤ 1) :
    (riStepFromHamiltonian H B τ X - riStepFromHamiltonian J B τ X).traceNorm ≤
      distance B τ H J := by
  unfold distance
  refine le_induced (f := fun Y =>
    riStepFromHamiltonian H B τ Y - riStepFromHamiltonian J B τ Y) (c := 2) ?_ hx
  intro Y hy
  refine (triangle _ _).trans ?_
  linarith [step_le hh hb τ Y, step_le hj hb τ Y]

/-- Eq. (A1), taking `H` as the limiting Hamiltonian and `J` as the general one. -/
theorem split (G : GKSL D) {B : Operator 2} (hb : IsDensityOperator B)
    {τ : ℝ} (ht : 0 ≤ τ) {H J : Joint D} (hh : H.IsHermitian) (hj : J.IsHermitian) :
    correspondenceError (m := 1) G (fun _ => J) (fun _ => B) τ 1 ≤
      correspondenceError (m := 1) G (fun _ => H) (fun _ => B) τ 1 + distance B τ H J := by
  unfold correspondenceError
  refine induced_le ?_
  intro X hx
  have hu := Collision.test_le G (H := fun _ : Fin 1 => H) (fun _ => hh)
    (B := fun _ => B) (fun _ => hb) ht 1 hx
  have hv := test_distance hb τ hh hj hx
  unfold correspondenceError at hu
  simp only [riComposite, riPass, Function.iterate_one, Nat.cast_one, div_one,
    List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hu ⊢
  rw [show lindbladSemigroup G τ X - riStepFromHamiltonian J B τ X =
      (lindbladSemigroup G τ X - riStepFromHamiltonian H B τ X) +
      (riStepFromHamiltonian H B τ X - riStepFromHamiltonian J B τ X) by abel]
  exact (Matrix.traceNorm_add_le _ _).trans (add_le_add hu hv)

theorem truncated_difference (H V X : Operator D) (ω p g : ℝ) {τ : ℝ} (ht : 0 < τ) :
    secondStep (limiting H V ω τ) (state p) τ X -
    secondStep (joint H V ω g) (state p) τ X =
    ((τ - τ ^ 2 * g ^ 2 : ℝ) : ℂ) • noise V p X := by
  rw [second_limiting H V X ω p ht, second_general, Thermal.generator]
  push_cast
  module

/-- A finite replacement of the series comparison in Eqs. (A9)–(A12).
The mixed commutators vanish for the stated thermal data. -/
theorem mismatch_bound {H : Operator D} (hh : H.IsHermitian) (V : Operator D)
    (ω p g : ℝ) (hb : IsDensityOperator (state p)) {τ : ℝ} (ht : 0 < τ) :
    distance (state p) τ (limiting H V ω τ) (joint H V ω g) ≤
      tail H V ω (Real.sqrt τ)⁻¹ τ + tail H V ω g τ +
      |τ - τ ^ 2 * g ^ 2| * (2 * ‖interaction V‖ ^ 2) := by
  unfold distance
  refine induced_le ?_
  intro X hx
  let A := limiting H V ω τ
  let C := joint H V ω g
  let f (K : Joint D) := riStepFromHamiltonian K (state p) τ X
  let t (K : Joint D) := secondStep K (state p) τ X
  change (f A - f C).traceNorm ≤ _
  rw [show f A - f C = ((f A - t A) - (f C - t C)) + (t A - t C) by abel]
  have h (a : ℝ) := (truncation hh V X ω p a hb ht.le).trans
    (mul_le_of_le_one_right (tail_nonneg _ _ _ _ ht.le) hx)
  refine (Matrix.traceNorm_add_le _ _).trans (add_le_add
    ((triangle _ _).trans (add_le_add (h _) (h _))) ?_)
  unfold t A C
  rw [truncated_difference _ _ _ _ _ _ ht, Matrix.traceNorm_smul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((noise_le V X hb).trans (mul_le_of_le_one_right (by positivity) hx)) (abs_nonneg _)

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
