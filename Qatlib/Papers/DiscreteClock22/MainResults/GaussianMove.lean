/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockGaussian
public import Qatlib.Papers.DiscreteClock22.MainResults.ClockTransport
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Transport of the normalized cyclic Gaussian

The clock state of [DiscreteClock22], Eq. (47) is normalized by its
finite squared mass. Translating its amplitudes changes only its center.
The Fourier transport bound can therefore compare the actual finite
evolution directly with the Gaussian centered at the target grid point.
-/

set_option autoImplicit false

open Qatlib.Concepts.QuditTeleport.TeleportCore
open scoped BigOperators

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N]

/-- The normalized Gaussian clock state centered on a cyclic grid point. -/
noncomputable def gaussState (δ σ : ℝ) (c j : ZMod N) : ℂ :=
  (Real.sqrt ((gaussMass δ σ c)⁻¹) * gaussAmp δ σ c j : ℝ)

/-- The clock Gaussian has unit squared norm even when it wraps around the grid. -/
theorem gauss_state_norm (δ σ : ℝ) (c : ZMod N) :
    (∑ j, Complex.normSq (gaussState δ σ c j)) = 1 := by
  have hmass : 0 < gaussMass δ σ c := by
    unfold gaussMass
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨c, Finset.mem_univ _, by
      simp [gaussAmp]⟩
  simp only [gaussState, Complex.normSq_ofReal, ← pow_two, mul_pow,
    Real.sq_sqrt (inv_nonneg.mpr hmass.le)]
  rw [← Finset.mul_sum Finset.univ (fun j => gaussAmp δ σ c j ^ 2) (gaussMass δ σ c)⁻¹]
  change (gaussMass δ σ c)⁻¹ * gaussMass δ σ c = 1
  exact inv_mul_cancel₀ hmass.ne'

/-- Translating the normalized Gaussian by `m` grid cells shifts its center by `m`. -/
theorem gauss_state_shift (δ σ : ℝ) (c : ZMod N) (m : ℤ) (j : ZMod N) :
    gaussState δ σ c (j - (m : ZMod N)) = gaussState δ σ (c + (m : ZMod N)) j := by
  have h : j - (m : ZMod N) - c = j - (c + (m : ZMod N)) := by abel
  simp only [gaussState, gauss_shift, gaussAmp, h]

/-- The squared error of moving the Gaussian clock is controlled by the
sixth Fourier moment of the normalized input state. -/
theorem gauss_move (δ σ : ℝ) (c : ZMod N) (m : ℤ) (hδ : δ ≠ 0) :
    (∑ j, Complex.normSq
      (clockEvolve δ ((m : ℝ) * δ) (gaussState δ σ c) j -
        gaussState δ σ (c + (m : ZMod N)) j)) ≤
      ∑ k, (|(m : ℝ)| * |clockAngle k| ^ 3 / 6) ^ 2 *
        Complex.normSq (zmodQFT (gaussState δ σ c) k) := by
  simpa only [gauss_state_shift] using transport_error (gaussState δ σ c) m δ hδ

end Qatlib.Papers.DiscreteClock22.MainResults
