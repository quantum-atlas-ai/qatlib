/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Conjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The missing square root in the second component on page 13

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

/-- The spectral interval already certified by the cubic calculation. -/
def near (n lam : ℝ) := |lam-(-1-1/(2*n))| ≤ 54/n^2

/-- At sufficiently large size the near-root interval is below -1,
with offset between a quarter over n and one over n. -/
theorem displacement (hn : 216 ≤ n) (hl : near n lam) :
    1/(4*n) ≤ -(1+lam) ∧ -(1+lam) ≤ 1/n := by
  have hp : 0 < n := by linarith
  have h₀ : 54/n^2 ≤ 1/(4*n) := by field_simp; linarith
  have h₁ : 1/(2*n) = 2*(1/(4*n)) := by ring
  have h₂ : 1/n = 4*(1/(4*n)) := by ring
  obtain ⟨ha,hb⟩ := abs_le.mp (show |lam-(-1-1/(2*n))| ≤ _ from hl)
  constructor <;> linarith

/-- A useful lower separation for the second diagonal pivot. -/
theorem pivot (hn : 216 ≤ n) (hl : near n lam) :
    lam + gammaC n * (2*n-17) ≤ -(1/3) := by
  have hp : 0 < n := by linarith
  have hg : gammaC n * (2*n-17) ≤ 2/3 := by
    unfold gammaC
    field_simp
    linarith
  linarith only [hg,(displacement hn hl).1,show 0 < 1/(4*n) by positivity]

/-- First two rows of the actual three-dimensional leading block. -/
theorem component_equations {v : Fin 3 → ℝ}
    (hv : Module.End.HasEigenvector (Hred0 (gammaC n) n).toLin' lam v) :
    gammaC n * Real.sqrt (3*n) * v 2 = -(1+lam) * v 0 ∧
    (lam + gammaC n * (2*n-17)) * v 1 = 2*gammaC n*Real.sqrt (2*n)*v 2 := by
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff] at hv
  have he : (Hred0 (gammaC n) n).mulVec v = lam • v := hv.1
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  simp [Hred0,mulVec,dotProduct,Fin.sum_univ_three] at h₀ h₁
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  constructor <;> linarith only [h₀,h₁]

/-- Both denominators involved in elimination are nonzero. -/
theorem divisors (hn : 216 ≤ n) (hl : near n lam) :
    0 < gammaC n * Real.sqrt (3*n) ∧ lam + gammaC n*(2*n-17) < 0 := by
  have hp : 0 < n := by linarith
  refine ⟨by unfold gammaC; positivity,?_⟩
  linarith only [pivot hn hl]

/-- The two eliminated components are determined without a sign convention.
The numerator of the r' component contains the square root of twice n. -/
theorem ratios (hn : 216 ≤ n) (hl : near n lam) {v : Fin 3 → ℝ}
    (hv : Module.End.HasEigenvector (Hred0 (gammaC n) n).toLin' lam v) :
    v 2 = -(1+lam)/(gammaC n * Real.sqrt (3*n)) * v 0 ∧
    v 1 = 2*Real.sqrt (2*n)/(2*n-17+lam/gammaC n)*v 2 := by
  obtain ⟨a,b⟩ := component_equations hv
  obtain ⟨hc,hd⟩ := divisors hn hl
  have hp : 0 < n := by linarith
  have hg : 0 < gammaC n := by unfold gammaC; positivity
  have he : 2*n-17+lam/gammaC n = (lam+gammaC n*(2*n-17))/gammaC n := by
    field_simp
    ring
  constructor
  · rw [div_mul_eq_mul_div,eq_div_iff hc.ne',mul_comm]
    exact a
  rw [he,div_div_eq_mul_div,div_mul_eq_mul_div,eq_div_iff hd.ne]
  linear_combination b

/-- Neither the marked component nor the final component can vanish in this interval. -/
theorem nonzero (hn : 216 ≤ n) (hl : near n lam) {v : Fin 3 → ℝ}
    (hv : Module.End.HasEigenvector (Hred0 (gammaC n) n).toLin' lam v) :
    v 0 ≠ 0 ∧ v 2 ≠ 0 := by
  have h := ratios hn hl hv
  have he := (component_equations hv).1
  have h₀ : v 0 ≠ 0 := by
    intro hz
    have h₂ : v 2 = 0 := by rw [h.1,hz,mul_zero]
    have h₁ : v 1 = 0 := by rw [h.2,h₂,mul_zero]
    rw [Module.End.hasEigenvector_iff] at hv
    apply hv.2
    funext i
    fin_cases i <;> assumption
  refine ⟨h₀,fun hz => ?_⟩
  have hp : 0 < n := by linarith
  have h₁ := lt_of_lt_of_le (by positivity : 0 < 1/(4*n)) (displacement hn hl).1
  rw [hz,mul_zero] at he
  exact mul_ne_zero h₁.ne' h₀ he.symm

/-- The printed second elimination fails on every genuine near-root eigenvector
for all sufficiently large sizes. -/
theorem missing_factor (hn : 216 ≤ n) (hl : near n lam) {v : Fin 3 → ℝ}
    (hv : Module.End.HasEigenvector (Hred0 (gammaC n) n).toLin' lam v) :
    (lam + gammaC n * (2*n-17)) * v 1 ≠ 2*gammaC n*Real.sqrt n*v 2 := by
  have hp : 0 < n := by linarith
  have hg : 0 < gammaC n := by unfold gammaC; positivity
  rw [(component_equations hv).2]
  intro h
  have he := mul_right_cancel₀ (nonzero hn hl hv).2 h
  have hs := mul_left_cancel₀ (by positivity : 2*gammaC n ≠ 0) he
  exact (Real.sqrt_lt_sqrt hp.le (by linarith : n < 2*n)).ne hs.symm

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
