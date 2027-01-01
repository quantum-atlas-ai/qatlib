/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Frequency.Single

@[expose] public section

/-!
# Two adjacent Fourier bins and their exact or off-grid success mass
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Frequency

open Real (pi sqrt)
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Foundations.PureStateMath

variable {P : ℕ}

open Finset
open scoped Classical

/-- Sum of a single positive phase peak on a set of labels. -/
def mass (φ : ℝ) (E : Fin P → Prop) : ℝ :=
  ∑ z ∈ univ.filter E, ‖qpeKernel P φ z‖ ^ 2

/-- Any subcollection of successful labels supplies a lower bound on their full mass. -/
theorem subset_mass (φ : ℝ) (E : Fin P → Prop) (S : Finset (Fin P))
    (hs : ∀ z ∈ S, E z) :
    ∑ z ∈ S, ‖qpeKernel P φ z‖ ^ 2 ≤ mass φ E :=
  sum_le_sum_of_subset_of_nonneg
    (fun z hz => mem_filter.mpr ⟨mem_univ z, hs z hz⟩) (fun _ _ _ => sq_nonneg _)

/-- A single good label contributes its full squared amplitude. -/
theorem one_mass (φ : ℝ) (E : Fin P → Prop) (z : Fin P) (hz : E z) :
    ‖qpeKernel P φ z‖ ^ 2 ≤ mass φ E := by
  simpa using subset_mass φ E {z} (by simpa)

/-- A positive phase at most a quarter-turn has adjacent grid points in the lower
half of each grid of size at least four. This includes the on-grid case. -/
theorem adjacent (hP : 4 ≤ P) {φ : ℝ} (hl : 0 ≤ φ) (hu : φ ≤ 1/4) :
    ∃ z w : Fin P, w.val = z.val + 1 ∧ 2 * w.val ≤ P ∧
      (z.val : ℝ) ≤ P * φ ∧ P * φ < w.val := by
  let k := ⌊(P : ℝ) * φ⌋₊
  have h₁ : (k : ℝ) ≤ P * φ := Nat.floor_le (by positivity)
  have h₂ : P * φ < k + 1 := Nat.lt_floor_add_one _
  have h₃ : 4 * k ≤ P := by
    have h : (4 : ℝ) * k ≤ P := by
      linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg P)]
    exact_mod_cast h
  exact ⟨⟨k, by omega⟩, ⟨k+1, by omega⟩, rfl, by dsimp; omega, h₁, by simpa using h₂⟩

private theorem pair_bound {d : ℝ} (h0 : 0 < d) (h1 : d < 1) :
    8 / pi ^ 2 ≤ Real.sin (pi * d) ^ 2 / (pi ^ 2 * d ^ 2) +
      Real.sin (pi * (d - 1)) ^ 2 / (pi ^ 2 * (d - 1) ^ 2) := by
  apply le_trans (div_le_div_of_nonneg_right (qpe_two_neighbour_scalar_bound h0 h1)
    (sq_nonneg pi))
  rw [mul_sub pi, mul_one, Real.sin_sub_pi, neg_sq, show (d - 1)^2 = (1-d)^2 by ring]
  apply le_of_eq
  field_simp [Real.pi_ne_zero, h0.ne', (sub_pos.mpr h1).ne']

/-- The adjacent bins alone have mass at least `8/π²` when strictly between grid points. -/
theorem two_mass (φ : ℝ) (E : Fin P → Prop) (z w : Fin P)
    (hz : E z) (hw : E w) (hs : w.val = z.val + 1)
    (hl : (z.val : ℝ) < P * φ) (hu : P * φ < w.val) :
    8 / pi ^ 2 ≤ mass φ E := by
  let d := (P : ℝ) * φ - z.val
  have hw' : (P : ℝ) * φ - w.val = d - 1 := by unfold d; rw [hs]; push_cast; ring
  have h0 : 0 < d := sub_pos.mpr hl
  have h1 : d < 1 := by linarith
  have hs' : z ≠ w := by intro he; subst w; omega
  have he := subset_mass φ E {z, w} (by
    intro u hu'
    rcases mem_insert.mp hu' with rfl | h
    · exact hz
    rwa [mem_singleton.mp h])
  rw [sum_pair hs'] at he
  exact (pair_bound h0 h1).trans
    ((add_le_add (offset φ z rfl h0.ne') (offset φ w hw' (by linarith))).trans he)

end Qatlib.Papers.QCounting98.MainResults.Frequency
