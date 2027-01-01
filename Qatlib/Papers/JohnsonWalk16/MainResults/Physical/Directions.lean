/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Missing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual eigendirections of the two-level compression

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

/-- Fix the coefficient of r and solve for the coefficient of u. -/
def slope (n : ℝ) (v : Fin 3 → ℝ) (x : ℝ) :=
  (x - compressed n v 0 0)/compressed n v 0 1

/-- Each of the two roots produces a genuine eigenvector. -/
theorem direction (hn : 216 ≤ n) {v : Fin 3 → ℝ} (hm : mode n lam v) {x : ℝ}
    (hx : (compressed n v - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0) :
    Module.End.HasEigenvector (compressed n v).toLin' x ![1,slope n v x] := by
  have hp : 0 < n := by linarith
  have hb : compressed n v 0 1 ≠ 0 := (lt_of_le_of_lt (coupling_negative hn hm)
    (neg_neg_of_pos (by positivity))).ne
  rw [Matrix.det_fin_two] at hx
  simp at hx
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
  refine ⟨?_,?_⟩
  · change compressed n v *ᵥ ![1,slope n v x] = _
    funext i
    fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,slope]
    · field_simp
      ring
    · field_simp
      linarith
  intro h
  have he := congrFun h 0
  norm_num at he

/-- Both signs in the source are the leading terms of the eigendirections.
The lower energy has the plus sign in the vector. -/
theorem slopes (hn : 216 ≤ n) {v : Fin 3 → ℝ} (hm : mode n lam v) :
    |slope n v (mid n v - radius n v) - 1| ≤ 3065 / Real.sqrt n ∧
    |slope n v (mid n v + radius n v) + 1| ≤ 3065 / Real.sqrt n := by
  have hp : 0 < n := by linarith
  have hs : 0 < Real.sqrt n := by positivity
  have h₁ : 1/(n*Real.sqrt n) ≤ |compressed n v 0 1| :=
    le_trans (neg_le_neg_iff.mp (by
      rw [neg_neg]
      exact coupling_negative hn hm)) (neg_le_abs _)
  have hb : compressed n v 0 1 ≠ 0 := (lt_of_le_of_lt (coupling_negative hn hm)
    (neg_neg_of_pos (by positivity))).ne
  have h₂ : 3065/n^2 ≤ 3065 / Real.sqrt n * |compressed n v 0 1| := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ (by positivity))
    field_simp
    rw [Real.sq_sqrt hp.le]
  have e₁ := abs_le.mp (entries_bound hn hm).1
  have e₂ := abs_le.mp ((entries_bound hn hm).2.2.1.trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0 < n^2)
      (le_mul_of_one_le_right (sq_nonneg n) (Real.one_le_sqrt.mpr (by linarith)))))
  obtain ⟨a,b⟩ := shifted_levels hn hm
  rw [abs_le] at a b
  rw [slope,slope,div_sub_one hb,div_add_one hb,abs_div,abs_div,
    div_le_iff₀ (abs_pos.mpr hb),div_le_iff₀ (abs_pos.mpr hb)]
  simp only [div_eq_mul_inv] at e₁ e₂ a b
  constructor <;> refine le_trans ?_ h₂ <;> rw [abs_le] <;>
    simp only [div_eq_mul_inv] <;> constructor <;> linarith only [e₁,e₂,a,b]

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
