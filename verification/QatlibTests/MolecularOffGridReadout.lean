/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.EnergySpec09.MainResults.FinitePrecisionReadout

/-!
# Molecular phase-estimation consumer

Both eigenstates of the identity Hamiltonian have phase `1/8` at time `-π/4`.
A two-qubit phase register has spacing `1/4`, so the example uses the finite-precision
bound with a degenerate eigenvalue between grid points.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QatlibTests.MolecularOffGridReadout

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.EnergySpec09.MainResults
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation.PoweredProgram

/-- The strict consumer obtains the window probability and exact costs for a degenerate
off-grid eigenphase from the finite-Hamiltonian theorem. -/
theorem degenerate_off_grid_consumer :
    8 / Real.pi ^ 2 ≤
      MeasureProb (molecularPhaseReadout 2
        (HamiltonianEvolution (1 : Matrix (Fin 2) (Fin 2) ℂ) (-Real.pi / 4))
        (Ket (0 : Fin 2)))
        (molecularPhaseWindow 2 (1 / 8) ×ˢ (Finset.univ : Finset (Fin 2))) ∧
    deviceCalls (word 2) = 2 ∧ localGates (word 2) = 6 := by
  let c : Fin 2 → ℂ := fun j => if j = 0 then 1 else 0
  have htrial : (∑ j, c j • Ket j) = Ket (0 : Fin 2) := by
    simp [c]
  have h :=
    molecular_hamiltonian_readout_window_and_cost 2 (by decide)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (by simp [Matrix.IsHermitian]) (-Real.pi / 4)
      c Ket (fun _ => 1) (by intro j k; by_cases h : j = k <;> simp [inner_ket_ket, h])
      (by intro j; simp)
      (htrial.symm ▸ normalized_ket (0 : Fin 2)) 0
  have hphase : -(-Real.pi / 4) / (2 * Real.pi) = 1 / 8 := by
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [mul_one, hphase] at h
  simpa [htrial, inner_ket_ket] using h.2

end QatlibTests.MolecularOffGridReadout
