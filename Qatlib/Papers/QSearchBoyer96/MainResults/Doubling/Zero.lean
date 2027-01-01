/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Signal
public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Positive
import Qatlib.Concepts.Linear.Spectrum.SpectralFilter.PhaseReadout.CountedPhaseReflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Quadratic suppression of nonzero labels at early doubling stages
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout

/-- A lower bound allowing either of the two signs of the phase. -/
theorem sine_lower (x : ℝ) : (1 - x^2/3) * x^2 ≤ Real.sin x ^ 2 := by
  suffices h : ∀ z : ℝ, 0 ≤ z → (1 - z^2/3) * z^2 ≤ Real.sin z ^ 2 by
    rcases le_total 0 x with he|he
    · exact h x he
    simpa only [neg_sq,Real.sin_neg] using h (-x) (neg_nonneg.mpr he)
  intro z hz
  linarith only [mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hz) hz,
    sq_nonneg (Real.sin z - z)]

/-- The constant Fourier label has almost all the mass when P times
the phase is small. The bound applies independently to each peak. -/
theorem kernel_zero (hP : 0 < P) {x : ℝ} (hx : x ≠ 0) :
    1 - (pi * ((P:ℝ)*x))^2/3 ≤ ‖qpeKernel P x ⟨0,hP⟩‖^2 := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hn : (P:ℝ)*x ≠ 0 := mul_ne_zero hp.ne' hx
  refine le_trans ?_ (qpeKernel_neighbour_lower P x ⟨0,hP⟩ hP 0 0 (P*x) (P*x)
    (by simp) (by simp [hp.ne']) hn)
  rw [← mul_pow, le_div_iff₀ (sq_pos_of_ne_zero (mul_ne_zero Real.pi_ne_zero hn))]
  exact sine_lower _

/-- Jordan's inequality makes the bound quadratic in the scaled signal,
which changes geometrically between the early grids. -/
theorem phase_control (hN : 0 < N) (ht : t ≤ N) (P : ℕ) :
    (pi * ((P:ℝ) * phase N t))^2/3 ≤ signal N t P ^ 2 := by
  have hr : pi * phase N t = Real.arcsin (sqrt ((t:ℝ) / N)) := by
    rw [phase];field_simp
  have hl : 0 ≤ pi * phase N t := by rw [hr];exact Real.arcsin_nonneg.mpr (by positivity)
  have hh : pi * phase N t ≤ pi/2 := by rw [hr];exact Real.arcsin_le_pi_div_two _
  have ha := Real.mul_le_sin hl hh
  rw [phase_sin hN ht,Real.sqrt_div (by positivity)] at ha
  have hu : pi * ((P:ℝ) * phase N t) ≤ (pi/2) * signal N t P := by
    have hi := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (pi/2) * (P:ℝ))
    rw [signal]
    convert hi using 1
    · field_simp
    · ring
  have hp : pi^2 ≤ 12 := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
  have he := pow_le_pow_left₀
    (by rw [← mul_assoc,mul_comm pi,mul_assoc];positivity) hu 2
  linarith only [he,mul_le_mul_of_nonneg_right hp (sq_nonneg (signal N t P))]

/-- A uniform lower bound on the mass of the zero label. In particular,
when no solutions exist this label has probability one. -/
theorem no_signal (hN : 0 < N) (S : Finset (Fin N)) (hP : 2 ≤ P) :
    1 - signal N S.card P ^ 2 ≤ (law hN S hP).prob ⟨0,by omega⟩ := by
  have ht : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hp : 0 < P := by omega
  by_cases hz : S.card = 0
  · have ha := prepared_qft_mark_mass N hN S
    rw [hz,Nat.cast_zero,zero_div] at ha
    rw [signal_sq,hz,law,aeLaw_zero_mass P hP _ _ _ (qftMatrix_unitary hN) ha,
      qpeKernel_zero_distance P hp 0 (by norm_num [phaseDistance])]
    simp [Ket]
  by_cases he : S.card = N
  · refine le_trans ?_ ((law hN S hP).nonneg _)
    rw [signal_sq,he,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
    have hu : (2:ℝ) ≤ P := by exact_mod_cast hP
    nlinarith
  have hx : phase N S.card ≠ 0 := by
    have ha : 0 < (S.card:ℝ)/N := by positivity
    exact (div_pos (Real.arcsin_pos.mpr (Real.sqrt_pos.mpr ha)) Real.pi_pos).ne'
  rw [mixture hN S hP (Nat.pos_of_ne_zero hz) (lt_of_le_of_ne ht he)]
  have hm := kernel_zero hp (neg_ne_zero.mpr hx)
  rw [mul_neg,mul_neg,neg_sq] at hm
  linarith only [hm,kernel_zero hp hx,phase_control hN ht P]

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
