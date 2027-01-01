/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Frame
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Line

@[expose] public section

/-!
# Energy control through a possible closing gap

Energy is stationary under the instantaneous generator. In the moving
frame only the derivative of the Hamiltonian contributes to the drift.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral Evolution

variable {H : ℝ → (E →L[ℂ] E)}

variable {A B : E →L[ℂ] E}

omit [CompleteSpace E] in
/-- The rescaled straight line has constant velocity. -/
theorem line_derivative (A B : E →L[ℂ] E) (s : ℝ) :
    HasDerivAt (line A B) (B-A) s := by
  have h := (((hasDerivAt_id' s).const_sub 1).smul_const A).add
    ((hasDerivAt_id' s).smul_const B)
  simpa only [line,neg_smul,one_smul,neg_add_eq_sub] using! h

omit [CompleteSpace E] in
/-- The distance to the endpoint is exactly proportional to the remaining time. -/
theorem tail_norm (A B : E →L[ℂ] E) {a : ℝ} (ha : a ≤ 1) :
    ‖B - line A B a‖ = ‖B-A‖ * (1-a) := by
  have he : B - line A B a = (1-a) • (B-A) := by
    simp only [line,smul_sub,sub_smul,one_smul]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha),mul_comm]

/-- Conjugating an observable gives its expectation on the evolved ket. -/
theorem conjugate_energy (V A : E →L[ℂ] E) (x : E) :
    energy (star V * A * V) x = energy A (V x) := by
  exact congrArg Complex.re (ContinuousLinearMap.adjoint_inner_left V x (A (V x)))

/-- No gap is needed to bound the change of mean energy over the last
part of an adiabatic path, uniformly over all physical runtimes. -/
theorem tail_change (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (τ : ℝ) {a : ℝ} (ht : a ≤ 1) {x : E} (hx : ‖x‖ = 1) :
    |energy B (U (line A B) τ 1 x) -
      energy (line A B a) (U (line A B) τ a x)| ≤ ‖B-A‖ * (1-a) := by
  have hc := (smooth_line A B).continuous
  have hm := frame_bound hc (line_self ha hb) τ ht (F := line A B) (G := fun _ => B-A)
    (C := ‖B-A‖) (by
      intro t _
      rw [generator,smul_mul_assoc,mul_smul_comm,sub_self,zero_add]
      exact line_derivative _ _ _) (fun _ _ => le_rfl)
  rw [(endpoints A B).2] at hm
  rw [← conjugate_energy,← conjugate_energy (U _ τ a)]
  exact (energy_change _ _ hx).trans hm

/-- The loss in energy at the final time is bounded by the loss at a
cutoff time plus twice the remaining path length. -/
theorem tail_loss [FiniteDimensional ℂ E] [Nontrivial E] (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (τ : ℝ) {a : ℝ} (ht : a ≤ 1) {x : E} (hx : ‖x‖ = 1) :
    peak B - energy B (U (line A B) τ 1 x) ≤
      peak (line A B a) - energy (line A B a) (U (line A B) τ a x) +
      2 * ‖B-A‖ * (1-a) := by
  have hp := peak_change B (line A B a)
  rw [tail_norm A B ht] at hp
  linarith [(abs_le.mp hp).2,(abs_le.mp (tail_change ha hb τ ht hx)).1]

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
