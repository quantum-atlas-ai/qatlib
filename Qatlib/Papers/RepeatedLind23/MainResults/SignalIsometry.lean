/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalCircuit
public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionContraction

@[expose] public section

/-!
# Tracing out the workspace of a clean approximation

The estimates below apply to arbitrary input operators, including the
non-Hermitian ones in the induced trace norm.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.RawChannelWord.CptpWordBound

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

omit [DecidableEq H] in
theorem sandwich {K L : Matrix H I ℂ} (hk : IsIsometry K) (hl : IsIsometry L)
    (X : Matrix I I ℂ) : (K * X * Lᴴ).traceNorm = X.traceNorm := by
  rw [Matrix.traceNorm_isometry_right (u := L) (by convert! (show L.Isometry from hl) using 1),
    Matrix.traceNorm_isometry_left (u := K) (by convert! (show K.Isometry from hk) using 1)]

/-- A bound on the clean columns controls the entire output operator. -/
theorem lift_error {K L : Matrix H I ℂ} (hk : IsIsometry K) (hl : IsIsometry L)
    {η : ℝ} (he : ‖K - L‖ ≤ η) (X : Matrix I I ℂ) :
    (K * X * Kᴴ - L * X * Lᴴ).traceNorm ≤ 2 * η * X.traceNorm := by
  let D := (K - L) * Lᴴ
  have hd : D * L = K - L := by
    unfold D
    rw [Matrix.mul_assoc, show Lᴴ * L = 1 from hl, Matrix.mul_one]
  have hb : ‖D‖ ≤ η := calc
    _ ≤ ‖K - L‖ * ‖Lᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖K - L‖ := mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact IsIsometry.norm_le_one hl)
    _ ≤ η := he
  have h : K * X * Kᴴ - L * X * Lᴴ =
      D * (L * X * Kᴴ) + L * X * Lᴴ * Dᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (L * X) Lᴴ Dᴴ,
      ← Matrix.conjTranspose_mul, hd, Matrix.conjTranspose_sub, Matrix.sub_mul,
      Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [h]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  refine (add_le_add (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _)
    (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _)).trans ?_
  rw [sandwich hl hk, sandwich hl hl, Matrix.l2_opNorm_conjTranspose]
  have hX := Matrix.traceNorm_nonneg X
  nlinarith only [mul_le_mul_of_nonneg_right hb hX]

theorem trace_left (X : Matrix (H × I) (H × I) ℂ) :
    X.traceLeft.traceNorm ≤ X.traceNorm := by
  let C : CPTPMap (H × I) I := CPTPMap.traceLeft
  exact cp_tp_raw_contraction C.map C.cp C.TP X

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
