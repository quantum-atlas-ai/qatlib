module

public import Qatlib.Papers.ThriftyShadow22.MainResults.FreshSettings
public import Qatlib.Papers.ThriftyShadow22.MainResults.OptimalReuse
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ThriftyShadow22.MainResults

namespace QatlibTests.ThriftyReuseRegression

/-- Consume the finite grouped execution for arbitrary setting and outcome samplers. -/
public theorem source_grouped_cost : groupedCostSpec := grouped_run_cost

/-- Consume Equation (6) with the measured execution cost and fresh-setting count. -/
public theorem source_variance_budget : varianceBudgetSpec := variance_budget_identity

example :
    ((thriftyRun 12 2 3 (fun i j => 2 * i + j) (fun _ _ u r => 10 * u + r)).map
      (List.map fun b => (b.setting, b.first :: b.later))) =
      [[(0, [0, 1, 2]), (1, [10, 11, 12])], [(2, [20, 21, 22]), (3, [30, 31, 32])]] := by decide

example (law : MeasureTheory.Measure Bool) [MeasureTheory.IsProbabilityMeasure law] :
    ProbabilityTheory.iIndepFun (fun (p : Fin 2 × Fin 2) tape =>
      recordedSetting (tapeRun 2 false tape (fun _ _ u _ => u)) false p.1 p.2)
      (MeasureTheory.Measure.pi fun _ : Fin 2 × Fin 2 => law) :=
  recorded_settings_independent law 2 false (fun _ _ _ u _ => u)

example : ¬ ∃ N : ℕ, 0 < N ∧ 1 * 2 ∣ N ∧
    runCost 2 (thriftyRun N 1 2 (fun _ _ => ()) (fun _ _ _ _ => ())) = 10 := by
  rw [fixed_cost_feasibility 2 10 1 2 (by norm_num) (by decide) (by decide)]
  rintro ⟨m, _, hm⟩
  norm_num at hm
  have h : m * 3 = 10 := by exact_mod_cast hm
  omega

example : (1 - (2 : ℝ)) * |1 - reuseCoefficient 0| / reuseCoefficient 0 < 0 :=
  (printed_radicand_negative 0 (by norm_num) (by norm_num [reuseCoefficient])).1

example (y : ℝ) (hy : 0 < y) : reuseObjective 4 70 30 2 ≤ reuseObjective 4 70 30 y := by
  have h := (unique_relaxed_minimum (α := 4) (V := 70) (b := 30) (by norm_num) (by norm_num) hy).1
  norm_num at h
  rwa [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h

end QatlibTests.ThriftyReuseRegression
