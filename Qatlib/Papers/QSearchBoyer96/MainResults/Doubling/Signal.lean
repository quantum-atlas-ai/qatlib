/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A common scale for early exits and late stopping probabilities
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

/-- The unknown amplitude times the current register size. Used to analyse
the algorithm and never supplied as an input to its stopping rule. -/
def signal (N t P : ℕ) : ℝ := P * (sqrt t / sqrt N)

theorem signal_nonneg (N t P : ℕ) : 0 ≤ signal N t P := by
  unfold signal
  positivity

theorem signal_sq (N t P : ℕ) :
    signal N t P ^ 2 = (P:ℝ)^2/N * t := by
  rw [signal,mul_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  ring

theorem observed_nonneg (z : Fin P) : 0 ≤ observed z := by
  unfold observed
  positivity

theorem observed_sq (hN : 0 < N) (z : Fin P) :
    observed z ^ 2 = (P:ℝ)^2/N * estimate N z := by
  have h : 0 ≤ aeEstimate P z := by unfold aeEstimate;positivity
  rw [observed,mul_pow,Real.sq_sqrt h,estimate]
  field_simp

/-- The high-confidence physical window simplifies after scaling. -/
theorem scaled (hN : 0 < N) (hP : 0 < P) {z : Fin P} (hz : z ∈ good N t P k) :
    |observed z ^ 2 - signal N t P ^ 2| ≤
      2*(pi*k)*signal N t P + (pi*k)^2 := by
  have he := (Finset.mem_filter.mp hz).2
  have hf : sqrt ((t:ℝ)*(N-t:ℝ)) ≤ sqrt t * sqrt N := by
    rw [← Real.sqrt_mul (by positivity)]
    gcongr
    exact sub_le_self _ (by positivity)
  have hu : radius N t P k ≤
      2*pi*k*(sqrt t * sqrt N)/P + pi^2*k^2*N/(P:ℝ)^2 := by
    unfold radius
    gcongr
  rw [observed_sq hN,signal_sq,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (P:ℝ)^2/N)]
  refine (mul_le_mul_of_nonneg_left (he.trans hu) (by positivity : 0 ≤ (P:ℝ)^2/N)).trans_eq ?_
  have hs := Real.sq_sqrt (by positivity : 0 ≤ (N:ℝ))
  rw [signal]
  field_simp
  have hj := congrArg (fun w => 2 * k * P * sqrt t * w) hs
  linarith only [hj]

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
