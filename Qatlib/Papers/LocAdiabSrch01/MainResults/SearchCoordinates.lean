/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchPlane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Excitation probability in the search plane

For the matrix in Eq. (11) of [RolandCerf2002], `I - 2H` on the search
plane has real diagonal and off-diagonal components `fieldZ` and `fieldX`.
The normalized projection of the state onto this axis determines its
upper-level probability. The transverse component controls how rapidly
that probability can change.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

/-- Coefficient of half the angular speed in the local schedule. -/
def turnFactor (R : ℝ) := Real.sqrt (R-1) / R

/-- Off-diagonal component of `I - 2H` in the search plane. -/
def fieldX (R s : ℝ) := 2 * (1-s) * turnFactor R

/-- First diagonal component of `I - 2H` in the search plane. -/
def fieldZ (R s : ℝ) := 1 - 2 * (1-s) * ((R-1)/R)

/-- Real coherence of the two amplitudes. -/
def coherence (v : QState (Fin 2)) : ℝ := 2 * ((starRingEnd ℂ) (v 1) * v 0).re

/-- Signed transverse component, with the second amplitude conjugated. -/
def transverse (v : QState (Fin 2)) : ℝ := 2 * ((starRingEnd ℂ) (v 1) * v 0).im

/-- Population difference of the marked and symmetric unmarked states. -/
def imbalance (v : QState (Fin 2)) : ℝ := ‖v 0‖^2 - ‖v 1‖^2

/-- Upper-level population of a normalized pair at interpolation parameter `s`. -/
def leakage (R s : ℝ) (v : QState (Fin 2)) : ℝ :=
  (1 - (fieldZ R s * imbalance v + fieldX R s * coherence v) / gap R s)/2

variable {R s : ℝ} {v : QState (Fin 2)}

/-- Length of the interpolation axis, squared. -/
theorem field_length (hR : 1 < R) (s : ℝ) :
    fieldX R s ^ 2 + fieldZ R s ^ 2 = gapSq R s := by
  have hn : 0 < R := by linarith
  unfold fieldX fieldZ turnFactor gapSq
  field_simp
  linear_combination 4*(1-s)^2 * Real.sq_sqrt (by linarith : 0 ≤ R-1)

/-- The marked and unmarked populations sum to one. -/
theorem pair_total (hv : Normalized v) : ‖v 0‖^2 + ‖v 1‖^2 = 1 := by
  simpa only [Normalized, Fin.sum_univ_two] using hv

/-- Pure-state coordinates lie on the unit sphere. -/
theorem sphere (hv : Normalized v) :
    coherence v ^ 2 + transverse v ^ 2 + imbalance v ^ 2 = 1 := by
  have he : coherence v ^ 2 + transverse v ^ 2 = 4 * (‖v 1‖ ^ 2 * ‖v 0‖ ^ 2) := by
    unfold coherence transverse
    rw [mul_pow, mul_pow, ← mul_add, sq ((starRingEnd ℂ) (v 1) * v 0).re,
      sq ((starRingEnd ℂ) (v 1) * v 0).im, ← Complex.normSq_apply, ← Complex.sq_norm,
      norm_mul, mul_pow, Complex.norm_conj]
    norm_num
  rw [he, imbalance]
  linear_combination (‖v 0‖^2 + ‖v 1‖^2 + 1) * pair_total hv

/-- The transverse component is small whenever either level is sparsely
occupied. -/
theorem transverse_bound (hR : 1 < R) (hv : Normalized v) (s : ℝ) :
    transverse v ^ 2 ≤ 4 * leakage R s v * (1 - leakage R s v) := by
  have hg : 0 < gap R s := Real.sqrt_pos.mpr (gapSq_pos hR)
  have hsq : gap R s ^ 2 = fieldX R s ^ 2 + fieldZ R s ^ 2 := by
    rw [gap, Real.sq_sqrt (gapSq_pos hR).le, field_length hR]
  have he : 4 * leakage R s v * (1 - leakage R s v) - transverse v ^ 2 =
      ((fieldX R s * imbalance v - fieldZ R s * coherence v) / gap R s)^2 := by
    unfold leakage
    field_simp
    linear_combination 4 * (1 - transverse v ^ 2) * hsq -
      4 * (fieldX R s ^ 2 + fieldZ R s ^ 2) * sphere hv
  exact sub_nonneg.mp (he.symm ▸ sq_nonneg _)

/-- The leakage function is a probability for normalized states. -/
theorem leakage_range (hR : 1 < R) (hv : Normalized v) (s : ℝ) :
    leakage R s v ∈ Set.Icc (0:ℝ) 1 := by
  have h := (sq_nonneg _).trans (transverse_bound hR hv s)
  constructor
  · nlinarith [sq_nonneg (leakage R s v)]
  · nlinarith [sq_nonneg (1-leakage R s v)]

/-- At the terminal point only the marked coordinate is a ground state. -/
theorem leakage_end (R : ℝ) (hv : Normalized v) :
    leakage R 1 v = 1 - ‖v 0‖^2 := by
  simp [leakage, fieldX, fieldZ, gap, gapSq, imbalance]
  linarith [pair_total hv]

/-- Uniform preparation has zero transverse component. -/
theorem transverse_start (R : ℝ) : transverse (start R) = 0 := by
  simp [transverse, start, Complex.mul_im]

/-- Uniform preparation is exactly aligned with the initial ground axis. -/
theorem leakage_start (hN : 1 < N) : leakage N 0 (start N) = 0 := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have ha : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr hp
  have he : coherence (start N) = fieldX N 0 := by
    simp [coherence, start, fieldX, turnFactor, Complex.mul_re]
    field_simp
  have hz : imbalance (start N) = fieldZ N 0 := by
    have hu : ‖start N 0‖ ^ 2 = 1 / (N:ℝ) := by
      simp [start, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        inv_pow, Real.sq_sqrt hp.le, one_div]
    rw [imbalance, show ‖start N 1‖^2 = 1 - ‖start N 0‖^2 by
      linarith [pair_total (start_normalized hN)], hu, fieldZ]
    field_simp
    ring
  rw [leakage, he, hz, ← sq, ← sq, add_comm, field_length hn]
  simp [gap, gapSq]

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
