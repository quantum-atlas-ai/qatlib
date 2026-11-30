/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ViscositySol25.MainResults.ColeHopf
import Mathlib.Tactic.FinCases

open Qatlib.Papers.ViscositySol25.MainResults

namespace QatlibTests.ViscositySol25ColeHopf

private def action (t : ℝ) (x : Fin 2 → ℝ) : ℝ := t + (x 0 + 2 * x 1)

private def gradient (i : Fin 2) (_ : ℝ) : ℝ := if i = 0 then 1 else 2

example :
    let u : ℝ → (Fin 2 → ℝ) → ℝ := fun t x ↦ coleHopf 1 2 (action t x)
    let x : Fin 2 → ℝ := fun _ ↦ 0
    deriv (fun t ↦ u t x) 0 - (-7 / 2) / 2 * u 0 x =
      ∑ i, deriv (deriv fun z ↦ u 0 (Function.update x i z)) (x i) := by
  let x : Fin 2 → ℝ := fun _ ↦ 0
  have hTime : HasDerivAt (fun t ↦ action t x) 1 0 := by
    simpa [action, x] using (hasDerivAt_id' (0 : ℝ))
  have hSpace : ∀ i y, HasDerivAt (fun z ↦ action 0 (Function.update x i z))
      (gradient i y) y := by
    intro i y
    fin_cases i
    · simpa [action, x, gradient, Function.update] using hasDerivAt_id' y
    · simpa [action, x, gradient, Function.update] using (hasDerivAt_id y).const_mul 2
  have hCurv : ∀ i, HasDerivAt (gradient i) 0 (x i) := fun i ↦
    hasDerivAt_const (x i) (gradient i 0)
  have h := (cole_hopf_solves_heat_iff action 0 x 1 2 (-7 / 2) 1 gradient (fun _ ↦ 0)
    (by norm_num) (by norm_num) hTime hSpace hCurv).2
  simpa using h (by norm_num [Fin.sum_univ_two, gradient, x])

example : -2 * (3 : ℝ) * Real.log (2 * coleHopf 3 2 5) = 5 :=
  cole_hopf_log_inverse (by norm_num) (by norm_num) 5

end QatlibTests.ViscositySol25ColeHopf
