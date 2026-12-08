/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SparseNetwork13.MainResults.Spectral.ContractProbe
import Qatlib.Papers.SparseNetwork13.MainResults.TerminalResistance

/-! A single edge of conductance one quarter has terminal resistance four. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QatlibTests.TerminalResistance

open Matrix
open Qatlib.Papers.SparseNetwork13.MainResults.Model
open Qatlib.Papers.SparseNetwork13.MainResults.Spectral
open Qatlib.Papers.SparseNetwork13.MainResults.Spectral.ContractProbe
open Qatlib.Papers.SparseNetwork13.MainResults

/-- The exact resistance follows by matching the energy of the unit flow with the lower
certificate from a voltage drop of four. -/
theorem one_edge_resistance :
    terminalResistance smallEdge (0 : Fin 2) 1 = 4 := by
  have hpath : JoinedByEdges smallEdge (0 : Fin 2) 1 :=
    Relation.EqvGen.rel 0 1 ⟨0, rfl, rfl⟩
  let f : Fin 1 → ℝ := Pi.single 0 1
  have hf : incident smallEdge *ᵥ f = terminalCurrent 0 1 := by
    rw [show f = Pi.single 0 1 from rfl, Matrix.mulVec_single_one]
    funext i
    fin_cases i <;> norm_num [Matrix.col, incident, smallEdge, terminalCurrent, Pi.single_apply]
  let u : Fin 2 → ℝ := fun i => if i = 0 then 4 else 0
  obtain ⟨hl, hu⟩ := terminal_resistance_certificate smallEdge hpath u f hf
  rw [laplacian_quadratic_eq] at hl
  have hlow : 4 ≤ terminalResistance smallEdge 0 1 := by
    norm_num [smallEdge, u] at hl
    exact hl
  have hupp : terminalResistance smallEdge 0 1 ≤ 4 := by
    norm_num [energy, smallEdge, f] at hu
    exact hu
  exact le_antisymm hupp hlow

end QatlibTests.TerminalResistance
