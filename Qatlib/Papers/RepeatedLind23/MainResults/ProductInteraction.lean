/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.BathTrace
public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalSingle

@[expose] public section

/-!
# Reduced double commutators in Eqs. (A14)–(A18)

The partial trace acts on the joint operator before taking its norm. The
eigenvalue factor multiplies the system double commutator throughout.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Appendix

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder

variable {D : ℕ}

/-- The factorization behind Eq. (A14), on arbitrary test operators. -/
theorem product_action (S X : Operator D) (B Y : Operator 2) :
    (commutator (S ⊗ₖ B) (commutator (S ⊗ₖ B) (X ⊗ₖ Y))).traceRight =
      (B ^ 2 * Y).trace • commutator S (commutator S X) := by
  have h₁ : (B * Y * B).trace = (B * B * Y).trace := Matrix.trace_mul_cycle _ _ _
  have h₂ : (Y * B * B).trace = (B * B * Y).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [RIBudgets.commutator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_assoc, Matrix.traceRight_sub, Thermal.discard, h₁, h₂, sq, smul_sub]

theorem square_psd {B : Operator 2} (hb : B.IsHermitian) : (B ^ 2).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self B
  rwa [hb.eq, ← sq] at h

/-- The ordered eigenvalue comparison and the operator-norm bound on the same
matrix. The state normalization is required only on the bath factor. -/
theorem product_bound (S X : Operator D) {B Y : Operator 2} (hb : B.IsHermitian)
    (hy : IsDensityOperator Y) :
    let a := (square_psd hb).isHermitian
    let b := hy.1.isHermitian
    let w := low a * low b + high a * high b
    let Z := commutator S (commutator S X)
    (commutator (S ⊗ₖ B) (commutator (S ⊗ₖ B) (X ⊗ₖ Y))).traceRight.traceNorm =
        ‖(B ^ 2 * Y).trace‖ * Z.traceNorm ∧
    ‖(B ^ 2 * Y).trace‖ * Z.traceNorm ≤ w * Z.traceNorm ∧
    w * Z.traceNorm ≤ ‖B ^ 2‖ * Z.traceNorm ∧
    ‖B ^ 2‖ * Z.traceNorm ≤ 4 * ‖B ^ 2‖ * ‖S‖ ^ 2 * X.traceNorm := by
  obtain ⟨h₁,h₂⟩ := ordered_density_bound (square_psd hb) hy
  refine ⟨?_,mul_le_mul_of_nonneg_right h₁ (Matrix.traceNorm_nonneg _),
    mul_le_mul_of_nonneg_right h₂ (Matrix.traceNorm_nonneg _),?_⟩
  · rw [product_action, Matrix.traceNorm_smul]
  · have hc := (bracket_le S _).trans
      (mul_le_mul_of_nonneg_left (bracket_le S X) (by positivity))
    refine (mul_le_mul_of_nonneg_left hc (norm_nonneg (B^2))).trans ?_
    exact le_of_eq (by ring)

/-- Eq. (A18) in the induced norm used by the rest of the paper. -/
theorem product_induced (S : Operator D) {B Y : Operator 2} (hb : B.IsHermitian)
    (hy : IsDensityOperator Y) :
    inducedOneNorm (fun X : Operator D =>
      (commutator (S ⊗ₖ B) (commutator (S ⊗ₖ B) (X ⊗ₖ Y))).traceRight) ≤
    4 * ‖B ^ 2‖ * ‖S‖ ^ 2 := by
  refine induced_le ?_
  intro X hX
  obtain ⟨he,h₁,h₂,h₃⟩ := product_bound S X hb hy
  exact he.le.trans (h₁.trans (h₂.trans (h₃.trans (mul_le_of_le_one_right (by positivity) hX))))

/-- Eq. (A11) on the full joint trace-norm ball. The absolute value allows either
sign of the coupling. -/
theorem hamiltonian_bound (H V : Operator D) (ω g : ℝ) (X : Joint D) :
    (commutator (joint H V ω g) X).traceNorm ≤ 2 * ‖joint H V ω g‖ * X.traceNorm ∧
    2 * ‖joint H V ω g‖ ≤ 2 * (‖H‖ + ‖energy ω‖ + |g| * ‖interaction V‖) := by
  refine ⟨bracket_le _ _,mul_le_mul_of_nonneg_left ?_ (by norm_num)⟩
  unfold joint
  refine (norm_add_le _ _).trans (add_le_add (free_norm _ _) ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
