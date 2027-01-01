/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Rebase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identification of the exact unmarked uniform column

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Basis

open BasisExact CubicSpectrum
variable {n : ℕ} {w : JohnsonVertex n 3} {γ t : ℝ}

open BasisChange

/-- Agreement between the explicit r vector and the full orthogonal matrix. -/
theorem r_column {x : ℝ} (hx : 6 ≤ x) (i : Fin 4) :
    sourceBasis x i 1 = rvec x i := by
  have h₀ : 0 ≤ x-4 := by linarith
  have h₁ : 0 ≤ x-5 := by linarith
  have h₂ : 0 < x^2+2 := by positivity
  fin_cases i
  · rfl
  · change 3*Real.sqrt 2 / Real.sqrt (x^2+2) = Real.sqrt (18/(x^2+2))
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt h₂.le,
      Real.sq_sqrt (by positivity)]
    ring
  · change 3*Real.sqrt (x-4)/Real.sqrt (x^2+2) =
      Real.sqrt (18/(x^2+2))*Real.sqrt ((x-4)/2)
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt h₀,Real.sq_sqrt h₂.le,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  change Real.sqrt (x-4)*Real.sqrt (x-5)/Real.sqrt (x^2+2) =
    Real.sqrt (18/(x^2+2))*Real.sqrt ((x-4)*(x-5)/18)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt h₀,Real.sq_sqrt h₁,Real.sq_sqrt h₂.le,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  ring

/-- Exact factorization of the number of unmarked triples. -/
theorem rest (hn : 6 ≤ n) :
    (n.choose 3:ℝ)-1 = ((n:ℝ)-3)*(n^2+2)/6 := by
  linarith only [three_count (n:=n) (by omega)]

/-- The unmarked portion has positive size. -/
theorem rest_pos (hn : 6 ≤ n) : 0 < (n.choose 3:ℝ)-1 := by
  rw [rest hn]
  have h : 0 < (n:ℝ)-3 := by
    have he : 6 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  positivity

/-- The column weights are in the exact proportions of unmarked layer sizes. -/
theorem column_sizes (hn : 6 ≤ n) (w : JohnsonVertex n 3) (i : Fin 4) (hi : i ≠ 0) :
    (rvec n i)^2 * ((n.choose 3:ℝ) - 1) = Layers.size w i := by
  have h : (6:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ (n:ℝ)-4 := by linarith
  have hb : 0 ≤ (n:ℝ)-5 := by linarith
  have hc : 0 < (n:ℝ)^2+2 := by positivity
  obtain ⟨_,h₁,h₂,h₃⟩ := counts hn w
  rw [rest hn]
  fin_cases i
  · exact (hi rfl).elim
  · change (Real.sqrt (18 / ((n:ℝ)^2 + 2)))^2 * _ = (shellCount w 1:ℝ)
    rw [Real.sq_sqrt (by positivity),h₁]
    field_simp
    ring
  · change (Real.sqrt (18 / ((n:ℝ)^2 + 2)) * Real.sqrt (((n:ℝ)-4)/2))^2 * _ =
      (shellCount w 2:ℝ)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
    linarith only [h₂]
  · change (Real.sqrt (18 / ((n:ℝ)^2 + 2)) *
      Real.sqrt (((n:ℝ)-4)*(n-5)/18))^2 * _ = (shellCount w 3:ℝ)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
    linarith only [h₃]

/-- With the source's sign choice, r is exactly the uniform state
on unmarked vertices in their layer coordinates. -/
theorem uniform_component (hn : 6 ≤ n) (w : JohnsonVertex n 3) (i : Fin 4) (hi : i ≠ 0) :
    sourceBasis n i 1 * Real.sqrt ((n.choose 3:ℝ)-1) = Real.sqrt (Layers.size w i) := by
  have hp := rest_pos hn
  have hr : 0 ≤ rvec n i := by
    fin_cases i <;> simp [rvec] <;> positivity
  rw [r_column (by exact_mod_cast hn)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (Layers.positive hn w i).le]
  exact column_sizes hn w i hi

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
