/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SmallSpinStep

@[expose] public section

/-!
# Accumulating the cubic estimate through actual collisions

The exact channel contracts the trace norm, while the scalar surrogate
has modulus at most one. This bounds the error made in propagating the
single matrix unit used as a trace-norm test.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.SmallSpin

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath (lowering lowering_norm)
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)

private theorem linearity (g τ : ℝ) (X : Operator 2) (z : ℂ) :
    riStepFromHamiltonian (pulse g τ) bath τ (X - z • lowering) =
    riStepFromHamiltonian (pulse g τ) bath τ X -
      z • riStepFromHamiltonian (pulse g τ) bath τ lowering := by
  have h : (X - z • lowering) ⊗ₖ bath = X ⊗ₖ bath - z • (lowering ⊗ₖ bath) := by
    ext i j
    simp [sub_mul,mul_assoc]
  simp only [riStepFromHamiltonian,riStepMap,h,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.traceRight_sub,Matrix.traceRight_smul]

theorem accumulated {g τ : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (ht : 0 < τ) (hs : τ ≤ 1) (n : ℕ) :
    ((riStepFromHamiltonian (pulse g τ) bath τ)^[n] lowering -
      scalar g τ ^ n • lowering).traceNorm ≤ n * (11 * g^4 * τ^2) := by
  let R := riStepFromHamiltonian (pulse g τ) bath τ
  let s := scalar g τ
  have hu : ‖s‖ ≤ 1 := scalar_bound hg hg' ht hs
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ,Nat.cast_succ,add_mul,one_mul]
    change (R _ - (s^n*s) • lowering).traceNorm ≤ _
    have h (X : Operator 2) : R X - (s^n*s) • lowering =
        R (X - s^n • lowering) + s^n • (R lowering - s • lowering) := by
      rw [show R (X - s^n • lowering) = R X - s^n • R lowering from linearity _ _ _ _]
      rw [smul_sub,smul_smul,sub_add_sub_cancel]
    rw [h]
    refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (step_le (pulse_hermitian g τ) density τ _).trans ih
    · rw [Matrix.traceNorm_smul,norm_pow]
      exact (mul_le_of_le_one_left (Matrix.traceNorm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hu)).trans (local_error hg ht hs)

/-- The actual induced trace error at total time 1/16. -/
def error (g : ℝ) (n : ℕ) :=
  correspondenceError (m := 1) (model g) (fun _ => pulse g (1/16/n))
    (fun _ => bath) (1/16) n

theorem lower {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) {n : ℕ} (hn : 0 < n) :
    (g^3 / 12 - 11 * g^4) * ((1/16 : ℝ)^2 / n) ≤ error g n := by
  let τ := (1/16 : ℝ)/n
  have ht : 0 < τ := by unfold τ; positivity
  have hs : τ ≤ 1 := by
    unfold τ
    rw [div_le_one (by positivity)]
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have h := test_le (model g) (H := fun _ : Fin 1 => pulse g τ)
    (fun _ => pulse_hermitian g τ) (B := fun _ => bath) (fun _ => density)
    (t := 1/16) (by norm_num) n lowering_norm.le
  have hc : n * τ^2 * g^3 / 12 ≤
      (lindbladSemigroup (model g) (1/16) lowering - scalar g τ ^ n • lowering).traceNorm := by
    rw [CoherentBath.flow_eigen (eigen g),← sub_smul,Matrix.traceNorm_smul,lowering_norm,mul_one]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    have hh : ((1/16 : ℝ) : ℂ) * ((-g^2/2 : ℝ) : ℂ) = ((1/16 * (-g^2/2) : ℝ) : ℂ) :=
      (Complex.ofReal_mul _ _).symm
    rw [hh, ← Complex.ofReal_exp, Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
    exact (scalar_drift hg hg' ht hs n (by unfold τ; field_simp; exact le_rfl)).trans
      (le_abs_self _)
  rw [← sub_add_sub_cancel _ (riComposite (m := 1) (fun _ => pulse g τ)
    (fun _ => bath) (1/16) n lowering) _] at hc
  have hu : (riComposite (m := 1) (fun _ => pulse g τ) (fun _ => bath) (1/16) n lowering -
      scalar g τ ^ n • lowering).traceNorm ≤ n * (11*g^4*τ^2) := by
    unfold riComposite riPass
    simp only [List.ofFn_succ,List.ofFn_zero,List.foldl_cons,List.foldl_nil]
    exact accumulated hg hg' ht hs n
  have hk := hc.trans ((Matrix.traceNorm_add_le _ _).trans (add_le_add h hu))
  change _ ≤ error g n + _ at hk
  unfold τ at hk
  field_simp at hk ⊢
  linarith only [hk]

end Qatlib.Papers.RepeatedLind23.MainResults.SmallSpin
