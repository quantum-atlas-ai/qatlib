/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PrecondQLS20.MainResults.Lemma11.SourceLemma11
import Qatlib.Papers.QLinearODE17.TaylorAnalysis.StateDistV1

/-!
# Single-shot preconditioned solution readout

[TongAnWiebeLin2021], §3.2 and Corollary 14 of [arXiv v2](https://arxiv.org/abs/2008.13295v2).
Starting from an approximate inverse block encoding, the Euclidean error of the normalized
postselected solution and the squared norm of the success branch satisfy the paper's bounds.
The inverse construction and amplitude amplification are separate steps.
-/

public section

namespace Qatlib.Papers.PrecondQLS20

open Matrix
open Qatlib.Papers.PrecondQLS20.MainResults
open Qatlib.Concepts.Execution.WorkspaceCP

/-- With a unit right-hand side and inverse-encoding error at most `ξ ε / 2`, the success
branch is nonzero, its normalized vector is within Euclidean distance `ε` of the solution,
and its Born probability is at least `(ξ (1 - ε/2) / α)²`. Here `ξ` is the norm of
the unnormalized exact solution and `α` is the block-encoding scale. -/
theorem postselected_solution_error_and_probability {n m : ℕ}
    (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hAB : IsUnit (A + B).det)
    (b : EuclideanSpace ℂ (Fin (2 ^ n))) (hb : ‖b‖ = 1)
    {α δ ε : ℝ} (E : QubitBlockEncoding n m (A + B)⁻¹ α δ)
    (hε : ε < 2) (hδ : δ ≤ ‖act (A + B)⁻¹ b‖ * ε / 2) :
    let y := act (A + B)⁻¹ b
    let w := act (compress E.L E.U E.R) b
    0 < ‖w‖ ∧
      ‖‖y‖⁻¹ • y - ‖w‖⁻¹ • w‖ ≤ ε ∧
      (‖y‖ * (1 - ε / 2) / α) ^ 2 ≤ ‖w‖ ^ 2 := by
  dsimp only
  set y := act (A + B)⁻¹ b with hydef
  set w := act (compress E.L E.U E.R) b
  have hy : 0 < ‖y‖ := by
    refine norm_pos_iff.mpr fun hzero => ?_
    have heq : act (A + B) y = b := by
      rw [hydef, ← act_mul, mul_nonsing_inv _ hAB, act_one]
    rw [hzero] at heq
    have hz : b = 0 := by simpa [act] using heq.symm
    simp [hz] at hb
  have hscale : act (α • compress E.L E.U E.R) b = α • w := by
    simp only [act, clm, w, ← Complex.coe_smul, map_smul, _root_.smul_apply]
  have herr : ‖y - α • w‖ ≤ δ := by
    rw [← hscale, hydef, ← act_sub]
    simpa only [hb, mul_one] using
      (norm_act_le ((A + B)⁻¹ - α • compress E.L E.U E.R) b).trans
        (mul_le_mul_of_nonneg_right E.encoding.error_le (norm_nonneg b))
  have hnorm : ‖α • w‖ = α * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos E.pos]
  have hmass : ‖y‖ * (1 - ε / 2) / α ≤ ‖w‖ := by
    have h := (norm_sub_norm_le y (α • w)).trans herr
    rw [hnorm] at h
    apply (div_le_iff₀ E.pos).2
    linarith
  have hmin : 0 < ‖y‖ * (1 - ε / 2) / α :=
    div_pos (mul_pos hy (by linarith)) E.pos
  have hw := hmin.trans_le hmass
  have hn := Qatlib.Papers.QLinearODE17.TaylorAnalysis.normalized_sub_normalized_le
    (ψ := y) (φ := α • w) hy le_rfl herr
  have hnormalize : ‖α • w‖⁻¹ • (α • w) = ‖w‖⁻¹ • w := by
    rw [hnorm, smul_smul, _root_.mul_inv_rev]
    congr 1
    rw [mul_assoc, inv_mul_cancel₀ E.pos.ne', mul_one]
  rw [hnormalize] at hn
  refine ⟨hw, hn.trans ?_, pow_le_pow_left₀ hmin.le hmass 2⟩
  apply (div_le_iff₀ hy).2
  linarith

end Qatlib.Papers.PrecondQLS20
