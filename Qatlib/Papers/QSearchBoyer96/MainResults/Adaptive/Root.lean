/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Phase
public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Nested
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Error in the square root of an observed count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.AmplitudeCore.PreparedReadout

/-- Count amplitude at a real phase, in units of the square root of a label count. -/
def root (N : ℕ) (x : ℝ) := sqrt N * |Real.sin (pi*x)|

/-- One-bin error in count amplitude. -/
def tolerance (N P : ℕ) : ℝ := sqrt N * pi * (1/P)

/-- The observed estimator always has nonnegative sign. -/
theorem nonnegative (N : ℕ) (z : Fin P) : 0 ≤ estimate N z := by
  unfold estimate aeEstimate
  positivity

/-- The readout for the unperturbed phase is the square root of t. -/
theorem exact_root (hN : 0 < N) (ht : t ≤ N) : root N (phase N t) = sqrt t := by
  rw [root,phase_sin hN ht,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_div (by positivity)]
  field_simp

/-- Lifting and sign folding do not change the observed count amplitude. -/
theorem observed {a : ℤ} (N : ℕ) (z : Fin P)
    (he : (Real.sin (pi * ((a:ℝ)/P)))^2 = aeEstimate P z) :
    root N ((a:ℝ)/P) = sqrt (estimate N z) := by
  rw [root,estimate,Real.sqrt_mul (by positivity),← he,Real.sqrt_sq_eq_abs]

/-- Uniform Lipschitz control of the folded amplitude. -/
theorem lipschitz (N : ℕ) (x y : ℝ) :
    |root N x - root N y| ≤ sqrt N * pi * |x-y| := by
  rw [root,root,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ((Real.abs_sin_sub_sin_le _ _).trans_eq ?_)
  rw [← mul_sub,abs_mul,abs_of_pos Real.pi_pos]

/-- The measured amplitude and its true value on each good label. -/
theorem accuracy (hN : 0 < N) (ht : t ≤ N) {z : Fin P}
    (hz : z ∈ close P (phase N t)) :
    |sqrt (estimate N z) - sqrt t| ≤ tolerance N P := by
  obtain ⟨a,h,he⟩ := (Finset.mem_filter.mp hz).2
  rw [← exact_root hN ht,← observed N z he,abs_sub_comm]
  exact (lipschitz _ _ _).trans (mul_le_mul_of_nonneg_left h.le (by positivity))

/-- The two measured amplitudes differ by at most the coarser tolerance
on the joint good event. No unknown count appears in the tolerances. -/
theorem joint {u v x : ℝ} {z : Fin (dyadic u)} {w : Fin (dyadic v)} (N : ℕ)
    (hz : z ∈ close (dyadic u) x) (hw : w ∈ close (dyadic v) x) :
    |sqrt (estimate N w) - sqrt (estimate N z)| ≤
      max (tolerance N (dyadic u)) (tolerance N (dyadic v)) := by
  obtain ⟨a,h,he⟩ := (Finset.mem_filter.mp hz).2
  obtain ⟨b,k,ke⟩ := (Finset.mem_filter.mp hw).2
  rw [← observed N z he,← observed N w ke]
  refine (lipschitz _ _ _).trans ?_
  simpa only [tolerance,mul_max_of_nonneg _ _ (show 0 ≤ sqrt N * pi by positivity)] using
    mul_le_mul_of_nonneg_left (nested h k) (show 0 ≤ sqrt N * pi by positivity)

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
