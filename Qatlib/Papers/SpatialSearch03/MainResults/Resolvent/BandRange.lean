/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Symbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The only singular point of the continuum reciprocal

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d : ℕ}

variable {k l : ℕ} {f g : Torus d → ℂ}

theorem point_range (u : Circle) : |(u : ℂ).re| ≤ 1 := by
  simpa only [Circle.norm_coe] using Complex.abs_re_le_norm (u : ℂ)

theorem point_one (u : Circle) (h : (u : ℂ).re = 1) : u = 1 := by
  have he := Complex.sq_norm_sub_sq_re (u : ℂ)
  rw [Circle.norm_coe,h] at he
  apply Subtype.ext
  apply Complex.ext
  · exact h
  · change (u : ℂ).im = 0
    nlinarith

theorem band_range (z : Torus d) : 0 ≤ band z ∧ band z ≤ 4 * d := by
  unfold band
  constructor
  · exact mul_nonneg zero_le_two (sum_nonneg fun j _ =>
      sub_nonneg.mpr (abs_le.mp (point_range (z j))).2)
  · have h : ∑ j, (1 - (z j : ℂ).re) ≤ ∑ _j : Fin d, (2:ℝ) :=
      sum_le_sum fun i _ => by linarith [(abs_le.mp (point_range (z i))).1]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    linarith

theorem band_zero (z : Torus d) : band z = 0 ↔ z = 1 := by
  constructor
  · intro h
    have he := (mul_eq_zero.mp h).resolve_left (by norm_num : (2:ℝ) ≠ 0)
    have ht := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sub_nonneg.mpr (abs_le.mp (point_range (z i))).2)).mp he
    exact funext fun i => point_one _ (by linarith [ht i (mem_univ i)])
  · rintro rfl
    simp [band]

theorem scaled_range (z : Torus d) : 0 ≤ scaled z ∧ scaled z ≤ 1 :=
  ⟨div_nonneg (band_range z).1 (by positivity),
    div_le_one_of_le₀ (band_range z).2 (by positivity)⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
