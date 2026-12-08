/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPreparation
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryTotalNorm

@[expose] public section

/-!
# Norm-weighted running time of the geometrical history preparation

Theorem 4.1 of [AharonovEtAl2007Adiabatic] asks for polynomial
time in the arranged gate count and the inverse tolerance. The
time is measured with the norm of the full Hamiltonian.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The actual history preparation schedule also satisfies a polynomial norm-weighted cost bound. -/
theorem geometry_history_runtime {n R : ℕ} (h : 2 ≤ n) (hL : 10 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    let L := clockLength n R
    let J := geometryPrintedPenalty L (ε / 2)
    let T := 1057536 * (L : ℝ) ^ 8 / ε
    0 < T ∧ PhaseClose (geometryEvolution h C J T) (geometryHistory hn C) ε ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        T * ‖(geometryPath h C J s).mat‖ ≤ 25380864 * (L : ℝ) ^ 15 / ε ^ 3 := by
  intro hn L J T
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by dsimp only [L]; omega)
  have hT : 0 < T := by dsimp only [T]; positivity
  have hPrep : PhaseClose (geometryEvolution h C J T) (geometryHistory hn C) ε :=
    geometry_history_time h hL C ε hε hε'
  refine ⟨hT, hPrep, fun s hs hs' => ?_⟩
  have hp : 0 < ε / 2 := by positivity
  have hp' : ε / 2 ≤ 1 := by linarith
  have hN := geometry_printed_norm h hL C (ε / 2) s hp hp' hs hs'
  calc
    _ ≤ T * (6 * J * (L : ℝ)) := mul_le_mul_of_nonneg_left hN hT.le
    _ = _ := by
      dsimp only [T, J, geometryPrintedPenalty]
      field_simp [hε.ne']
      ring

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
