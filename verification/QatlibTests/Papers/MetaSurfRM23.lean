/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.MetaSurfRM23.PhotonLoss
public import Qatlib.Papers.MetaSurfRM23.PurityWeight
public import Qatlib.Papers.MetaSurfRM23.PurityWeight.FrameChannel
public import Qatlib.Papers.MetaSurfRM23.ReadoutNoise

/-! # Consumers of the metasurface readout and purity results -/

@[expose] public noncomputable section
namespace QatlibTests.MetaSurfRM23

open Qatlib.Papers.MetaSurfRM23

set_option autoImplicit false

/-- Apply the certified inverse to a detected fixed-setting law with positive port survival. -/
theorem use_loss_recovery : PhotonLoss.LossRecovery := PhotonLoss.loss_recovery

/-- Apply the calibrated two-port inverse in the order stated in Eq. (10). -/
theorem use_readout_inverse : ReadoutNoise.ReadoutInverse := ReadoutNoise.readout_inverse

/-- The two readout orders differ for quarter-rate flip and damping on the first port. -/
theorem consume_order_difference :
    ReadoutNoise.damp (1 / 4) (ReadoutNoise.basisFlip (1 / 4) (1, 0)) =
      (13 / 16, 3 / 16) ∧
    ReadoutNoise.basisFlip (1 / 4) (ReadoutNoise.damp (1 / 4) (1, 0)) =
      (3 / 4, 1 / 4) :=
  ReadoutNoise.order_counterexample

/-- The printed score is negative on any actual setting for the maximally mixed qubit. -/
theorem consume_purity_boundary (a : Fin 3) :
    PurityWeight.settingScore (fun j => (-2 : ℝ) ^ j) (PurityWeight.joint a) = -(1 / 9) ∧
    PurityWeight.settingScore (fun j => (-2 : ℝ) ^ j)
      (fun b => 3 * PurityWeight.joint a b) = -1 :=
  PurityWeight.no_norm_fix a

/-- The coefficient from the actual Pauli effects restores the source channel value on the mixed input. -/
theorem consume_frame_normalization :
    (2 : ℂ) • PurityWeight.FrameChannel.printedFrame PurityWeight.FrameChannel.mixedInput =
      (1 / 3 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + PurityWeight.FrameChannel.mixedInput) :=
  PurityWeight.FrameChannel.source_normalization

/-- Consume the normalized six-port identity for arbitrary qubit input matrices. -/
theorem consume_six_port_frame : PurityWeight.FrameChannel.NormalizedSixPortFrame :=
  PurityWeight.FrameChannel.normalized_six_port

end QatlibTests.MetaSurfRM23
