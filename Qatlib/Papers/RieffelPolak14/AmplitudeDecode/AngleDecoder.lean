/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.States.UnbiasedBases.ThreeBasis.FixedGateSynthesis
import Mathlib.Tactic

/-!
# Recovering a success probability from its angle

[RieffelPolak2014], printed p. 199, §9.5. The amplitude-estimation angle
decodes to a Born probability by squaring its sine. The displayed square
root of the sine overestimates every strictly interior probability.
-/

@[expose] public section

namespace Qatlib.Papers.RieffelPolak14

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.FixedGateSynthesis

/-- Marking the second basis vector after the one-qubit Y rotation gives
the sin² decoder at every real angle. -/
theorem rotation_born_decoder (θ : ℝ) :
    MeasureProb (ApplyGate (rotY θ) (Ket (fun _ => false))) {fun _ => true} = Real.sin θ ^ 2 := by
  rw [MeasureProb, Finset.sum_singleton, BornProb, applyGate_eq_mulVec_ket, rotY_10,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The printed square-root decoder is strictly larger than the probability
of the implemented rotation at all interior angles. -/
theorem printed_decoder_excess {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi / 2) :
    MeasureProb (ApplyGate (rotY θ) (Ket (fun _ => false))) {fun _ => true} <
      Real.sqrt (Real.sin θ) := by
  rw [rotation_born_decoder]
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hlt : Real.sin θ < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hπ.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hπ
  have hsq : Real.sin θ ^ 2 < Real.sin θ := by nlinarith [mul_pos hs (sub_pos.mpr hlt)]
  exact hsq.trans_le (Real.le_sqrt_of_sq_le hsq.le)

end Qatlib.Papers.RieffelPolak14
