/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Frequency.Three
public import Qatlib.Papers.QCounting98.MainResults.ActualCounting.FoldedEstimate

@[expose] public section

/-!
# Low and high stopping probabilities for the folded-frequency test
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

open Qatlib.Papers.QCounting98.MainResults.ActualCounting

private theorem shifted (hP : 4 ≤ P) (φ : ℝ) {d : ℝ}
    (hd : 2 / 5 ≤ d) (hu : d ≤ 47 / 100) (he : (P : ℝ) * φ = 1 + d) :
    101 / 200 ≤ mass φ (fun z : Fin P => sourceFold P z ≤ 1) := by
  let a : Fin P := ⟨1, by omega⟩
  let b : Fin P := ⟨0, by omega⟩
  let c : Fin P := ⟨P - 1, by omega⟩
  have hp : 0 < P := by omega
  have ha : a ≠ b := by simp [a, b]
  have hb : b ≠ c := by simp only [b, c, ne_eq, Fin.mk.injEq]; omega
  have hc : a ≠ c := by simp only [a, c, ne_eq, Fin.mk.injEq]; omega
  have hs := subset_mass φ (fun z : Fin P => sourceFold P z ≤ 1) {a, b, c} (by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [sourceFold, a, b, c] <;> omega)
  rw [sum_insert (by simp [ha, hc]), sum_pair hb, ← add_assoc] at hs
  have lower (z : Fin P) (k : ℤ) (r : ℝ) (hr : 0 < r)
      (hr' : φ - (z.val : ℝ) / P = (k : ℝ) + r / P) :=
    qpeKernel_neighbour_lower P φ z hp 1 k d r (by simpa using he) hr' hr.ne'
  have h₁ := lower a 0 d (by linarith) (by
    simp only [a, Nat.cast_one, Int.cast_zero, zero_add]
    field_simp
    linarith)
  have h₂ := lower b 0 (d + 1) (by linarith) (by
    simp only [b, Nat.cast_zero, Int.cast_zero, zero_div, sub_zero, zero_add]
    field_simp
    linarith)
  have h₃ := lower c (-1) (d + 2) (by linarith) (by
    simp only [c, Nat.cast_sub (show 1 ≤ P by omega), Nat.cast_one, Int.cast_neg, Int.cast_one]
    field_simp
    linarith)
  exact (three_scalar hd hu).trans ((add_le_add (add_le_add h₁ h₂) h₃).trans hs)

/-- Before the true frequency exceeds 1.47 a single pilot continues with probability
at least 0.505. This goes beyond the implication from a unit-bin error bound. -/
theorem pilot_continue (hP : 4 ≤ P) {φ : ℝ} (hl : 0 ≤ φ) (hu : φ ≤ 1/4)
    (he : (P : ℝ) * φ ≤ 147 / 100) :
    101 / 200 ≤ mass φ (fun z : Fin P => sourceFold P z ≤ 1) := by
  by_cases h : (P : ℝ) * φ ≤ 1
  · refine (show (101 : ℝ) / 200 ≤ 4 / 5 by norm_num).trans (four_fifths.trans
      (whole hP hl hu _ ?_))
    intro z _ hz
    have hlt : (z.val : ℝ) < 2 := by linarith [(abs_lt.mp hz).1]
    have hz' : z.val < 2 := by exact_mod_cast hlt
    unfold sourceFold
    omega
  by_cases h' : (P : ℝ) * φ ≤ 7 / 5
  · let z : Fin P := ⟨1, by omega⟩
    have hd : |(P : ℝ) * φ - z.val| ≤ 2 / 5 := by
      simp only [z, Nat.cast_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (show (101 : ℝ) / 200 ≤ (1 - (22 / 7 * (2 / 5)) ^ 2 / 6) ^ 2 by norm_num).trans
      ((single φ z _ hd le_rfl).trans (one_mass φ _ z (by simp [z, sourceFold])))
  exact shifted hP φ (d := (P : ℝ) * φ - 1) (by linarith) (by linarith) (by ring)

/-- At frequency at least two both adjacent labels fire the source stop test. -/
theorem pilot_stop (hP : 4 ≤ P) {φ : ℝ} (hl : 0 ≤ φ) (hu : φ ≤ 1/4)
    (he : 2 ≤ (P : ℝ) * φ) :
    4 / 5 ≤ mass φ (fun z : Fin P => 1 < sourceFold P z) := by
  refine four_fifths.trans (whole hP hl hu _ ?_)
  intro z hz hd
  have hlt : 1 < (z.val : ℝ) := by linarith [(abs_lt.mp hd).2]
  have hz' : 1 < z.val := by exact_mod_cast hlt
  unfold sourceFold
  omega

end Qatlib.Papers.QCounting98.MainResults.Frequency
