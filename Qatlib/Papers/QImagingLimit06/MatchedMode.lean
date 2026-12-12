/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.QImagingLimit06.MainResults.Homodyne

/-! # Single-mode squeezing and a common detection window

[DelaubertEtAl2008], Figs. 1–2 and Eqs. (14), (23)–(27). In a real finite mode
basis, changing the quadrature variance of one normalized mode is a rank-one
correction to vacuum noise. Choosing the intensity detection mode or the local
oscillator's matched field mode isolates that variance.
-/

@[expose] public section

namespace Qatlib.Papers.QImagingLimit06.MatchedMode

open Qatlib.Papers.QImagingLimit06.MainResults

variable {ι : Type*} [Fintype ι]

/-- Quadrature noise of detection mode d when only the normalized mode u is squeezed,
in units in which each vacuum quadrature has variance one. -/
noncomputable def quadratureNoise (u d : ι → ℝ) (variance : ℝ) : ℝ :=
  (∑ i, d i ^ 2) + (variance - 1) * (∑ i, u i * d i) ^ 2

/-- The matched component sees exactly the squeezed variance. Every normalized
orthogonal component still sees vacuum noise. -/
theorem single_squeezed_mode (u d : ι → ℝ) (variance : ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (hd : ∑ i, d i ^ 2 = 1) (hud : ∑ i, u i * d i = 0) :
    quadratureNoise u u variance = variance ∧ quadratureNoise u d variance = 1 := by
  have huu : ∑ i, u i * u i = 1 := by simpa [pow_two] using hu
  simp [quadratureNoise, hu, hd, huu, hud]

/-- Eq. (14): a coherent mean field of N photons and squeezing only in the
normalized intensity noise mode give detected noise power N times the squeezed variance. -/
theorem intensity_noise_power (u : ι → ℝ) (N sigma : ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    N * quadratureNoise u u (sigma ^ 2) = N * sigma ^ 2 := by
  have huu : ∑ i, u i * u i = 1 := by simpa [pow_two] using hu
  simp [quadratureNoise, hu, huu]

/-- Photon budget of a constant mean flux during the shared integration interval. -/
def photonCount (flux duration : ℝ) : ℝ := flux * duration

/-- A brighter oscillator contributes more photons in the same window. Under the
matched homodyne model its flux cancels from the squeezed signal-to-noise ratio. -/
theorem matched_window_budget {signal oscillator duration sigma p b : ℝ}
    (hs : 0 < signal) (hlo : signal < oscillator) (ht : 0 < duration)
    (hb : 0 < b) (hσ : 0 < sigma) :
    photonCount signal duration < photonCount oscillator duration ∧
      homodyneSignal (photonCount signal duration) (photonCount oscillator duration) p b ^ 2 /
        homodyneSqueezedNoise (photonCount oscillator duration) sigma =
        4 * (signal * duration) * p ^ 2 / (b ^ 2 * sigma ^ 2) := by
  exact ⟨mul_lt_mul_of_pos_right hlo ht,
    squeezed_homodyne_snr (mul_pos hs ht) (mul_pos (hs.trans hlo) ht) hb hσ⟩

end Qatlib.Papers.QImagingLimit06.MatchedMode
