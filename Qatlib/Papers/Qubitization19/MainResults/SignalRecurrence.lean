/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Basic.Complex.Basic
import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.ResetDiscard.ObliviousAmplitudeAmplification
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # The qubitization corner conditions and the signal recurrence

In [LowChuang2019], Lemma 8, Eq. (17), let `V = S * U` in the setting
of Eq. (16). The signal projection `P` identifies the compressed operator
with its extension by zero on the orthogonal complement. The two corners
are equivalent to preserving the signal compression and satisfying the
degree-two recurrence for the reflected iterate on the range of `P`.
The identity corner for `V²` lifts to pointwise fixation of that range.

[Fixed preprint, §4](https://arxiv.org/pdf/1610.06546v3#page=10)
-/

namespace Qatlib.Papers.Qubitization19.MainResults

open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The two corner conditions of Lemma 8 are equivalent to preservation of the signal
compression and the degree-two recurrence of the reflected iterate on the signal subspace. -/
theorem qubitization_corners_iff_signal_recurrence (P V H : Matrix I I ℂ)
    (hP : P * P = P) (hPstar : Pᴴ = P) (hV : Vᴴ * V = 1) :
    let W := (P + P - 1) * V
    (P * V * P = H ∧ P * (V * V) * P = P) ↔
      (P * W * P = H ∧ W * W * P = W * H + W * H - P) := by
  let R := P + P - 1
  let W := R * V
  change (P * V * P = H ∧ P * (V * V) * P = P) ↔
    (P * W * P = H ∧ W * W * P = W * H + W * H - P)
  have hRP : R * P = P := by
    calc
      R * P = P * P + P * P - P := by dsimp [R]; noncomm_ring
      _ = P := by rw [hP]; abel
  have hPR : P * R = P := by
    calc
      P * R = P * P + P * P - P := by dsimp [R]; noncomm_ring
      _ = P := by rw [hP]; abel
  have hRR : R * R = 1 := by
    calc
      R * R = (P * P - P) + (P * P - P) + (P * P - P) + (P * P - P) + 1 := by
        dsimp [R]
        noncomm_ring
      _ = 1 := by simp [hP]
  have hcorner : P * W * P = P * V * P := by
    rw [show W = R * V from rfl, ← mul_assoc P R V, hPR]
  have hdouble : W * W * P = W * (P * V * P) + W * (P * V * P) - R * ((V * V) * P) := by
    dsimp [W, R]
    noncomm_ring
  constructor
  · rintro ⟨hH, hVV⟩
    have hVVunit : (V * V)ᴴ * (V * V) = 1 := by
      rw [Matrix.conjTranspose_mul]
      calc
        (Vᴴ * Vᴴ) * (V * V) = Vᴴ * (Vᴴ * V) * V := by noncomm_ring
        _ = 1 := by rw [hV, mul_one, hV]
    have hfixed := Qatlib.Concepts.CoherentSim.ResetDiscard.unitary_preserves_projector_of_compressed_isometry
      P (V * V) ⟨hP, hPstar⟩ (Matrix.mem_unitaryGroup_iff'.mpr hVVunit)
      (by rw [hVV, hPstar, hP])
    rw [hVV] at hfixed
    refine ⟨hcorner.trans hH, ?_⟩
    rw [hdouble, hH, hfixed, hRP]
  · rintro ⟨hH, hW⟩
    have hsignal := hcorner.symm.trans hH
    refine ⟨hsignal, ?_⟩
    rw [hsignal] at hdouble
    have hs := hdouble.symm.trans hW
    have hRfixed : R * ((V * V) * P) = P := by
      calc
        _ = W * H + W * H - (W * H + W * H - R * ((V * V) * P)) := by abel
        _ = _ := by rw [hs]; abel
    have hfixed : (V * V) * P = P := by
      calc
        _ = R * (R * ((V * V) * P)) := by rw [← mul_assoc, hRR, one_mul]
        _ = P := by rw [hRfixed, hRP]
    rw [mul_assoc, hfixed, hP]

end Qatlib.Papers.Qubitization19.MainResults
