/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Levels
public import Qatlib.Papers.JohnsonWalk16.MainResults.SearchTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# What survives when the common energy is dropped

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

/-- Both distinct energies of the compression are roots of the genuine
characteristic equation. -/
theorem energies (hn : 216 ≤ n) {v : Fin 3 → ℝ} (hm : mode n lam v) :
    mid n v - radius n v < mid n v + radius n v ∧
      (compressed n v - (mid n v - radius n v) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
      (compressed n v - (mid n v + radius n v) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  have hp : 0 < n := by linarith
  have hc : compressed n v 0 1 < 0 := lt_of_le_of_lt (coupling_negative hn hm)
    (neg_neg_of_pos (by positivity))
  have hr : 0 < radius n v := SearchDynamics.frequency_pos _ hc.ne
  exact ⟨by linarith,(roots hm _).mpr (Or.inr rfl),(roots hm _).mpr (Or.inl rfl)⟩

/-- The common shift cancels from the gap. Its error has the negative
five-halves power indicated by the leading-order calculation. -/
theorem gap_bound (hn : 216 ≤ n) {v : Fin 3 → ℝ} (hm : mode n lam v) :
    |(mid n v + radius n v) - (mid n v - radius n v) - SearchTime.reportedGap n| ≤
      5866/(n^2*Real.sqrt n) := by
  rw [show SearchTime.reportedGap n = 2*splitting n by
    rw [splitting,SearchTime.reportedGap];ring]
  have h := abs_le.mp (radius_bound hn hm)
  simp only [div_eq_mul_inv] at h ⊢
  exact abs_le.mpr ⟨by linarith only [h],by linarith only [h]⟩

/-- Keeping the common term restores second-order accuracy for both
individual energies. -/
theorem shifted_levels (hn : 216 ≤ n) {v : Fin 3 → ℝ} (hm : mode n lam v) :
    |mid n v + radius n v - (center n + splitting n)| ≤ 3009 / n^2 ∧
    |mid n v - radius n v - (center n - splitting n)| ≤ 3009 / n^2 := by
  have hp : 0 < n := by linarith
  have ht : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
  have a := abs_le.mp (centering hn hm).1
  have hb : 2933/(n^2*Real.sqrt n) ≤ 2933/n^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (le_mul_of_one_le_right (sq_nonneg _) ht)
  have b := abs_le.mp ((radius_bound hn hm).trans hb)
  simp only [div_eq_mul_inv] at a b ⊢
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [a,b]

/-- If p. 13 is read as a claim about absolute energies, even the error
of the order one over n cannot be discarded. -/
theorem omitted_energy (hn : 12036 ≤ n) {v : Fin 3 → ℝ} (hm : mode n lam v) :
    1/(4*n) ≤ |mid n v + radius n v - (-1 + splitting n)| ∧
    1/(4*n) ≤ |mid n v - radius n v - (-1 - splitting n)| := by
  have hp : 0 < n := by linarith
  have he : 3009/n^2 ≤ 1/(4*n) := by field_simp; linarith
  obtain ⟨a,b⟩ := shifted_levels (by linarith) hm
  have h₁ := (abs_le.mp a).2
  have h₂ := (abs_le.mp b).2
  rw [center] at h₁ h₂
  have eq : 1/(2*n) = 2*(1/(4*n)) := by ring
  constructor <;> refine le_trans ?_ (neg_le_abs _) <;>
    linarith only [h₁,h₂,he,eq]

/-- Failure of every fixed coefficient in the absolute-energy estimate,
not just a discrepancy at one value of n. -/
theorem printed_fails {C : ℝ} (hc : 0 ≤ C) (hn : 12036 ≤ n) (hl : 4*C < n)
    {v : Fin 3 → ℝ} (hm : mode n lam v) :
    C / (n^2*Real.sqrt n) < |mid n v + radius n v - (-1 + splitting n)| ∧
    C / (n^2*Real.sqrt n) < |mid n v - radius n v - (-1 - splitting n)| := by
  have hp : 0 < n := by linarith
  have ht : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
  have he : C/(n^2*Real.sqrt n) < 1/(4*n) := by
    refine lt_of_le_of_lt (div_le_div_of_nonneg_left hc (by positivity : 0 < n^2)
      (le_mul_of_one_le_right (sq_nonneg _) ht)) ?_
    field_simp
    linarith
  exact ⟨he.trans_le (omitted_energy hn hm).1,he.trans_le (omitted_energy hn hm).2⟩

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
