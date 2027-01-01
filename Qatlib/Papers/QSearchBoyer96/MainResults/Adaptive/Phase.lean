/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Lift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A strict period event with uniform success including both endpoints
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout

/-- The true normalized phase, used for analysis but never to set a register. -/
def phase (N t : ℕ) := Real.arcsin (sqrt ((t:ℝ) / N)) / pi

/-- The true phase reproduces the normalized amplitude at all counts. -/
theorem phase_sin (hN : 0 < N) (ht : t ≤ N) :
    Real.sin (pi * phase N t) = sqrt ((t:ℝ)/N) := by
  have hu : (t:ℝ) / N ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ht)
  rw [phase,show pi * (Real.arcsin (sqrt ((t:ℝ)/N)) / pi) = Real.arcsin (sqrt ((t:ℝ)/N)) by field_simp]
  exact Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((t:ℝ)/N)])
    (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hu)

/-- In the interior each label receives the mean of its two reflected
phase-kernel masses. This includes both possible first data outcomes. -/
theorem mixture (hN : 0 < N) (S : Finset (Fin N)) (hP : 2 ≤ P)
    (hz : 0 < S.card) (he : S.card < N) (z : Fin P) :
    (law hN S hP).prob z =
      (‖qpeKernel P (phase N S.card) z‖^2 + ‖qpeKernel P (-phase N S.card) z‖^2)/2 := by
  have ht := he.le
  have hp := prepared_qft_mark_mass N hN S
  have ha : 0 < (S.card:ℝ)/N := by positivity
  have hb : (S.card:ℝ)/N < 1 := (div_lt_one (by positivity)).mpr
    (by exact_mod_cast he)
  let θ := Real.arcsin (sqrt ((S.card:ℝ)/N))
  have hl : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr ha)
  have hu : θ < pi/2 := Real.arcsin_lt_pi_div_two.mpr
    (by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha.le hb)
  have hs : Real.sin θ = sqrt ((S.card:ℝ)/N) := by
    have h := phase_sin hN ht
    change Real.sin (pi * (θ/pi)) = _ at h
    rwa [show pi * (θ/pi) = θ by field_simp] at h
  rw [show (S.card:ℝ)/N = Real.sin θ ^ 2 by rw [hs,Real.sq_sqrt ha.le]] at hp
  rw [law,prepared_ae_two_phase_distribution P hP _ _ _ (qftMatrix_unitary hN) θ hl hu hp,
    neg_div]
  rfl

/-- Mass of lifted labels for a single counting call. The cases t = 0
and t = N use the actual eigenstate laws. -/
theorem close_mass (hN : 0 < N) (S : Finset (Fin N)) (hP : 2 ≤ P) :
    8/pi^2 ≤ ∑ z ∈ close P (phase N S.card), (law hN S hP).prob z := by
  have ht : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hp := prepared_qft_mark_mass N hN S
  by_cases hz : S.card = 0
  · unfold law
    rw [hz,Nat.cast_zero,zero_div] at hp
    simp_rw [aeLaw_zero_mass P hP _ _ _ (qftMatrix_unitary hN) hp]
    simpa only [phase,hz,Nat.cast_zero,zero_div,Real.sqrt_zero,Real.arcsin_zero] using
      kernel_pos hP 0
  by_cases he : S.card = N
  · unfold law
    rw [he,div_self (by positivity)] at hp
    simp_rw [aeLaw_one_mass P hP _ _ _ (qftMatrix_unitary hN) hp]
    rw [phase,he,div_self (by positivity),Real.sqrt_one,Real.arcsin_one,
      show pi/2/pi = 1/2 by field_simp]
    exact kernel_pos hP _
  simp_rw [mixture hN S hP (Nat.pos_of_ne_zero hz) (lt_of_le_of_ne ht he)]
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  exact le_trans (le_of_eq (by ring : (8/pi^2:ℝ) = (8/pi^2+8/pi^2)/2))
    (div_le_div_of_nonneg_right (add_le_add (kernel_pos hP _) (kernel_neg hP _)) (by norm_num))

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
