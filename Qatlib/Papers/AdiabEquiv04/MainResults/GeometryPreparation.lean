/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeReadout
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryAdiabatic
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryHistoryError

@[expose] public section

/-!
# Preparation of the geometrical history by the full lattice path

[AharonovEtAl2007Adiabatic], §4.5, uses a state near the ideal
physical history before measuring its shape. Separate accuracy
budgets control the terminal ground-state error and the actual
adiabatic evolution error.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The actual prescribed-penalty geometrical evolution prepares the ideal history within
the sum of its terminal perturbation and adiabatic accuracy budgets. -/
theorem geometry_history_preparation {n R : ℕ} (h : 2 ≤ n) (hL : 10 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (p a T : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 < a)
    (hT : 528768 * (clockLength n R : ℝ) ^ 8 / a ≤ T) :
    let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    PhaseClose (geometryEvolution h C (geometryPrintedPenalty (clockLength n R) p) T)
      (geometryHistory hn C) (a + p) := by
  intro hn
  let η := geometryHistory hn C
  obtain ⟨χ, z, hχ, hz, hpert⟩ := geometry_printed_history_error h hL C p hp hp'
  have hdist : l2Dist (z • χ) η = l2Dist η (z • χ) := by
    unfold l2Dist normSq
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change Complex.normSq ((z • χ) i - η i) = Complex.normSq (η i - (z • χ) i)
    rw [← Complex.normSq_neg (η i - (z • χ) i), neg_sub]
  have hterminal : PhaseClose χ η p := by
    refine ⟨z, hz, ?_⟩
    rw [hdist]
    exact hpert
  exact phase_close_add _ _ _ a p (geometry_adiabatic_error h hL C p a T hp hp' ha hT χ hχ) hterminal

/-- A single positive tolerance gives an explicit duration for the actual history preparation. -/
theorem geometry_history_time {n R : ℕ} (h : 2 ≤ n) (hL : 10 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    let T := 1057536 * (clockLength n R : ℝ) ^ 8 / ε
    PhaseClose (geometryEvolution h C (geometryPrintedPenalty (clockLength n R) (ε / 2)) T)
      (geometryHistory hn C) ε := by
  intro hn T
  have hp : 0 < ε / 2 := by positivity
  have hp' : ε / 2 ≤ 1 := by linarith
  have hT : 528768 * (clockLength n R : ℝ) ^ 8 / (ε / 2) ≤ T := by
    apply le_of_eq
    dsimp only [T]
    field_simp [hε.ne']
    ring
  have h := geometry_history_preparation h hL C (ε / 2) (ε / 2) T hp hp' hp hT
  simpa only [add_halves] using h

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
