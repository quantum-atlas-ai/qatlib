/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionContraction
public import Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets

@[expose] public section

/-!
# Trace-norm estimates for the second-order map

A two-term bound suffices for finiteness of the supremum. No contractivity
assumption is made for the truncated evolution.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Collision

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D E : ℕ}

omit [DecidableEq ι] in
theorem triangle (X Y : Matrix ι ι ℂ) :
    (X - Y).traceNorm ≤ X.traceNorm + Y.traceNorm := by
  rw [sub_eq_add_neg]
  exact (Matrix.traceNorm_add_le X (-Y)).trans (by rw [Matrix.traceNorm_neg])

theorem bracket_le (H X : Matrix ι ι ℂ) :
    (RIBudgets.commutator H X).traceNorm ≤ 2 * ‖H‖ * X.traceNorm := by
  refine (triangle _ _).trans ?_
  linarith [Matrix.traceNorm_mul_le_opNorm_traceNorm H X,
    Matrix.traceNorm_mul_le_traceNorm_opNorm X H]

/-- Upper bound for the induced norm from a pointwise bound on the unit ball. -/
theorem induced_le {f : Operator D → Operator D} {c : ℝ}
    (h : ∀ X, X.traceNorm ≤ 1 → (f X).traceNorm ≤ c) :
    inducedOneNorm f ≤ c := by
  refine csSup_le ⟨(f 0).traceNorm, 0, Matrix.traceNorm_zero.le.trans zero_le_one, rfl⟩ ?_
  rintro _ ⟨X,hX,rfl⟩
  exact h X hX

/-- A uniform pointwise bound justifies testing the supremum at a matrix. -/
theorem le_induced {f : Operator D → Operator D} {c : ℝ}
    (h : ∀ X, X.traceNorm ≤ 1 → (f X).traceNorm ≤ c)
    {X : Operator D} (hX : X.traceNorm ≤ 1) :
    (f X).traceNorm ≤ inducedOneNorm f := by
  unfold inducedOneNorm
  refine le_csSup ?_ ⟨X,hX,rfl⟩
  refine ⟨c, ?_⟩
  rintro _ ⟨Y,hY,rfl⟩
  exact h Y hY

theorem iterate_le {f : Operator D → Operator D} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ X, (f X).traceNorm ≤ c * X.traceNorm) (n : ℕ) (X : Operator D) :
    (f^[n] X).traceNorm ≤ c ^ n * X.traceNorm := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (h _).trans (mul_le_mul_of_nonneg_left ih hc)

theorem second_bounded
    (H : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    {B : Operator E} (hB : IsDensityOperator B) (τ : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ X, (secondStep H B τ X).traceNorm ≤ c * X.traceNorm := by
  let a := ‖Complex.I * (τ : ℂ)‖
  let b := ‖(τ : ℂ) ^ 2 / 2‖
  let k := 2 * ‖H‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨1 + a * k + b * k ^ 2, by positivity, ?_⟩
  intro X
  let Y := X ⊗ₖ B
  let Z := RIBudgets.commutator H Y
  have h1 : Z.traceNorm ≤ k * X.traceNorm :=
    (bracket_le H Y).trans (mul_le_mul_of_nonneg_left (append_le hB X) hk)
  have h2 := (bracket_le H Z).trans (mul_le_mul_of_nonneg_left h1 hk)
  unfold secondStep
  refine (triangle _ _).trans ((add_le_add_left (triangle _ _) _).trans ?_)
  rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((discard_le _).trans h1) ha)) (mul_le_mul_of_nonneg_left
      ((discard_le _).trans h2) hb)).trans ?_
  unfold k
  exact le_of_eq (by ring)

theorem second_test_le (G : GKSL D) (H : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    {B : Operator E} (hB : IsDensityOperator B) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    {X : Operator D} (hX : X.traceNorm ≤ 1) :
    (lindbladSemigroup G t X -
      secondComposite (m := 1) (fun _ => H) (fun _ => B) t n X).traceNorm ≤
    secondError (m := 1) G (fun _ => H) (fun _ => B) t n := by
  obtain ⟨c,hc,hf⟩ := second_bounded H hB (t / n)
  unfold secondError inducedOneNorm
  refine le_csSup ?_ ⟨X,hX,rfl⟩
  refine ⟨1 + c ^ n, ?_⟩
  rintro _ ⟨Y,hY,rfl⟩
  change (lindbladSemigroup G t Y -
      secondComposite (m := 1) (fun _ => H) (fun _ => B) t n Y).traceNorm ≤ 1 + c ^ n
  refine (triangle _ _).trans (add_le_add ((flow_le G ht Y).trans hY) ?_)
  unfold secondComposite secondPass
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
  exact (iterate_le hc hf n Y).trans (mul_le_of_le_one_right (by positivity) hY)

end Qatlib.Papers.RepeatedLind23.MainResults.Collision
