/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Precision.GridGap
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Records
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A concrete rough count near one
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Precision

open scoped Classical
open Real (sqrt pi)

open Real (sin)
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open AmplitudeReadoutRefined BHMTTh17

variable {M : ℕ}


theorem root_size : sqrt (1024:ℝ) = 32 := by
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

theorem rough_size : exactCountM₀ 1024 = 1408 := by
  unfold exactCountM₀
  rw [Nat.cast_ofNat,root_size,Nat.ceil_eq_iff (by decide)]
  norm_num
  constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]

/-- Either of the two labels nearest the two eigenphases. -/
def hit (z : Fin M) := index z = 14

theorem near_one {z : Fin 1408} (h : hit z) :
    0.9985 ≤ estimate 1024 z ∧ estimate 1024 z ≤ 1 := by
  obtain ⟨hx,hy,he⟩ := index_angle (by decide : 0 < 1408) z
  unfold hit at h
  rw [he,h]
  norm_num
  have ha : 0.031237 ≤ pi * 14 / 1408 := by linarith only [Real.pi_gt_d6]
  have hb : pi * 14 / 1408 ≤ 1/32 := by linarith only [Real.pi_lt_d6]
  have hc : 0.03123 ≤ sin (pi * 14 / 1408) := by
    have hu : pi * 14 / 1408 ≤ pi / 2 := by linarith only [Real.pi_pos]
    have hd := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(pi/2) ≤ 0.031237) hu ha
    linarith only [hd,Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.031237)]
  have hd := (Real.sin_le (by positivity : 0 ≤ pi*14/1408)).trans hb
  constructor <;> nlinarith only [hc,hd]

theorem rough_interval (t : ℝ) (hl : 0.9985 ≤ t) (hu : t ≤ 1) :
    1357 < 30 * exactCountRough 1024 t ∧ 30 * exactCountRough 1024 t ≤ 1358 := by
  unfold exactCountRough
  rw [Nat.cast_ofNat]
  have hh := Real.sq_sqrt (by apply mul_nonneg <;> linarith : 0 ≤ (t+1)*(1024-t+1))
  have hx : 1.9985 * 1024 ≤ (t+1)*(1024-t+1) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hy : (t+1)*(1024-t+1) ≤ 2*1024.0015 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have hp := Real.sqrt_nonneg ((t+1)*(1024-t+1))
  constructor <;> nlinarith only [hh,hx,hy,hp]

theorem proposal_hit (r : Rough 1024) (h : hit r.1 ∧ hit r.2) : rough 1024 r = 1358 := by
  have hh {z : Fin (exactCountM₀ 1024)} (hz : hit z) :
      1357 < 30 * exactCountRough 1024 (estimate 1024 z) ∧
      30 * exactCountRough 1024 (estimate 1024 z) ≤ 1358 := by
    have gen {M : ℕ} (hM : M = 1408) (k : Fin M) (hk : hit k) :
        0.9985 ≤ estimate 1024 k ∧ estimate 1024 k ≤ 1 := by
      subst M
      exact near_one hk
    exact rough_interval _ (gen rough_size z hz).1 (gen rough_size z hz).2
  rw [rough,exactCountGrid,Nat.ceil_eq_iff (by decide)]
  rcases le_total (exactCountRough 1024 (estimate 1024 r.1))
      (exactCountRough 1024 (estimate 1024 r.2)) with h₁|h₂
  · rw [min_eq_left h₁]
    norm_num
    exact hh h.1
  · rw [min_eq_right h₂]
    norm_num
    exact hh h.2

end Qatlib.Papers.AmpEstBrass00.MainResults.Precision
