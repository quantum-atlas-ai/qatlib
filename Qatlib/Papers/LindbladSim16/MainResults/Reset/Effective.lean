/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Reset.Channels

@[expose] public section

/-!
# A normalized effective Hamiltonian

The diagonal block has norm at most one. Adding a real multiple of
the identity makes the norm exactly one without changing any
commutator. The choice is independent of the time and input state.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Reset

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults
open Qatlib.Papers.RepeatedLind23.MainResults.Collision

variable {D E : ℕ}

open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.TrotterFormula.GeneralOrder

/-- Normalize a Hermitian contraction by changing the energy origin. -/
theorem normalize [NeZero D] {A : Operator D} (hA : A.IsHermitian) (hn : ‖A‖ ≤ 1) :
    ∃ c : ℝ, (A + (c:ℂ) • (1 : Operator D)).IsHermitian ∧
      ‖A + (c:ℂ) • (1 : Operator D)‖ = 1 := by
  let f (c : ℝ) := ‖A + (c:ℂ) • (1 : Operator D)‖
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 ≤ 1 := by simpa [f] using hn
  have h₂ : 1 ≤ f 2 := by
    have ht := norm_sub_norm_le (((2:ℝ):ℂ) • (1 : Operator D)) (-A)
    rw [norm_neg,sub_neg_eq_add,add_comm,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<2),norm_one,mul_one] at ht
    unfold f
    linarith
  obtain ⟨c,_,hc⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2) hf.continuousOn
    (show (1:ℝ) ∈ Set.Icc (f 0) (f 2) from ⟨h₀,h₂⟩)
  refine ⟨c,hA.add ?_,hc⟩
  exact Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])

/-- A scalar energy shift does not change the derivative of the evolution. -/
theorem invariant (A : Operator D) (c u : ℝ) (X : Operator D) :
    pfComm (exponent (A + (c:ℂ) • (1 : Operator D)) u) X =
    pfComm (exponent A u) X := by
  simp only [pfComm,exponent,smul_add,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  abel

/-- Resetting the joint register has the same linear term as
evolving only the diagonal block. -/
theorem stage_error (b : Fin E) {H : Joint D E} (hH : H.IsHermitian) (hn : ‖H‖ ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) (X : Operator D) :
    (stage b H u X - (X + pfComm (exponent (block b H) u) X)).traceNorm ≤
      2*u^2 * X.traceNorm := by
  have h := (discard_le _).trans (linear_error hH hn hu (X ⊗ₖ blank b))
  rw [Matrix.traceRight_sub,← joint_exp hH,Matrix.traceRight_add,discard_blank,discard_bracket] at h
  exact h.trans (mul_le_mul_of_nonneg_left (append_le (blank_density b) X) (by positivity))

/-- Lemma 4, with an explicit constant and a single normalized generator
working for every nonnegative duration and every matrix. -/
theorem local_hamiltonian [NeZero D] (b : Fin E) {H : Joint D E}
    (hH : H.IsHermitian) (hn : ‖H‖ ≤ 1) :
    ∃ G : Operator D, G.IsHermitian ∧ ‖G‖ = 1 ∧
      ∀ u : ℝ, 0 ≤ u → ∀ X : Operator D,
        (stage b H u X - closed G u X).traceNorm ≤ 4*u^2 * X.traceNorm := by
  obtain ⟨c,hG,hg⟩ := normalize (block_hermitian b hH) ((norm_block b H).trans hn)
  refine ⟨_,hG,hg,fun u hu X => ?_⟩
  let T := X + pfComm (exponent (block b H) u) X
  have ha := stage_error b hH hn hu X
  have hb := linear_error hG hg.le hu X
  rw [invariant,← closed_eq hG] at hb
  rw [← sub_sub_sub_cancel_right (stage b H u X) (closed _ u X) T]
  exact (triangle _ _).trans ((add_le_add ha hb).trans_eq (by ring))

end Qatlib.Papers.LindbladSim16.MainResults.Reset
