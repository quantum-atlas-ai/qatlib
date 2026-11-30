/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Perturbation of fixed points at a mixing step

The fixed-point comparison in Lemma II.1 and the contraction comparison in Proposition E.4
of [Quantum Thermal State Preparation](https://arxiv.org/abs/2303.18224v2) use the same
operator difference estimate. This module separates the norm argument at the mixing time
from the Duhamel estimate for the continuous-time generators.
-/

namespace Qatlib.Papers.ThermalState23.MainResults

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An operator perturbation adds its operator-norm budget to the contraction rate at
every vector on which the reference contraction holds. -/
theorem perturbed_step_contraction (P Q : E →L[ℝ] E) (v : E) {c δ : ℝ}
    (hP : ‖P v‖ ≤ c * ‖v‖) (hPQ : ‖Q - P‖ ≤ δ) :
    ‖Q v‖ ≤ (c + δ) * ‖v‖ := by
  have hdiff : ‖Q v - P v‖ ≤ δ * ‖v‖ :=
    ((Q - P).le_opNorm v).trans (mul_le_mul_of_nonneg_right hPQ (norm_nonneg v))
  calc
    ‖Q v‖ = ‖P v + (Q v - P v)‖ := congrArg norm (by abel : Q v = P v + (Q v - P v))
    _ ≤ ‖P v‖ + ‖Q v - P v‖ := norm_add_le _ _
    _ ≤ c * ‖v‖ + δ * ‖v‖ := add_le_add hP hdiff
    _ = (c + δ) * ‖v‖ := by rw [add_mul]

/-- A contraction on the difference of two fixed points converts an operator perturbation
bound into a fixed-point displacement bound. -/
theorem fixed_point_displacement_le (P Q : E →L[ℝ] E) (x y : E) {c δ : ℝ}
    (hx : P x = x) (hy : Q y = y) (hc : c < 1)
    (hmix : ‖P (x - y)‖ ≤ c * ‖x - y‖) (hPQ : ‖Q - P‖ ≤ δ) :
    ‖x - y‖ ≤ δ * ‖y‖ / (1 - c) := by
  have hdiff : ‖Q y - P y‖ ≤ δ * ‖y‖ :=
    ((Q - P).le_opNorm y).trans (mul_le_mul_of_nonneg_right hPQ (norm_nonneg y))
  have heq : x - y = P (x - y) - (Q y - P y) := by
    rw [map_sub, hx, hy]
    abel
  have hb : ‖x - y‖ ≤ c * ‖x - y‖ + δ * ‖y‖ := calc
    ‖x - y‖ = ‖P (x - y) - (Q y - P y)‖ := congrArg norm heq
    _ ≤ ‖P (x - y)‖ + ‖Q y - P y‖ := norm_sub_le _ _
    _ ≤ c * ‖x - y‖ + δ * ‖y‖ := add_le_add hmix hdiff
  apply (le_div_iff₀ (sub_pos.mpr hc)).mpr
  linarith only [hb]

/-- For a half-contractive mixing step and a perturbed fixed point of norm at most one,
a step difference bounded by `time * rate` gives twice that bound on displacement. -/
theorem half_mixing_fixed_point_displacement_le (P Q : E →L[ℝ] E) (x y : E)
    (time rate : ℝ) (ht : 0 ≤ time) (hr : 0 ≤ rate) (hy_norm : ‖y‖ ≤ 1)
    (hx : P x = x) (hy : Q y = y) (hmix : ‖P (x - y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖)
    (hPQ : ‖Q - P‖ ≤ time * rate) :
    ‖x - y‖ ≤ 2 * time * rate := by
  have hfix := fixed_point_displacement_le P Q x y hx hy (by norm_num) hmix hPQ
  have hw := mul_le_mul_of_nonneg_left hy_norm (mul_nonneg ht hr)
  have hmul := (le_div_iff₀ (by norm_num : 0 < (1 : ℝ) - 1 / 2)).mp hfix
  linarith only [hmul, hw]

end Qatlib.Papers.ThermalState23.MainResults
