/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QSystemSim96.MainResults.CoupledGridCircuit
import Mathlib.Tactic.NormNum

/-!
# Coupled grid circuit consumer

Checks a mixed-width Fourier circuit and the zero-slice case of the loaded evolution.
-/

set_option warningAsError true

namespace QatlibTests.CoupledGridCircuit

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.QSystemSim96.MainResults
open Qatlib.Papers.QSystemSim96.MainResults

/-- The one-bit and two-bit Fourier circuits act on the same joint state and cost five gates. -/
theorem mixed_width_fourier (ψ : QState (CoupledGrid 1 2)) :
    Run 1 (coupledQft 1 2) ψ = ApplyGate (TensorGate (zmodFourier 2) (zmodFourier 4)) ψ ∧
    GateCount (coupledQft 1 2) = 5 ∧ QueryCount (coupledQft 1 2) = 0 := by
  obtain ⟨hrun, hg, hq⟩ := coupled_qft_run_and_cost 1 2 ψ
  exact ⟨hrun, by simpa [qftGateCost] using hg, hq⟩

/-- With zero time slices, the counted run preserves the loader charge and normalization. -/
theorem empty_evolution (loader : Circuit (CoupledGrid 1 2)) (ψ : QState (CoupledGrid 1 2))
    (hloader : IsUnitaryCircuit loader) (hψ : Normalized ψ) :
    let C := loader ++ coupledEvolution 1 2 []
    GateCount C = GateCount loader ∧ Normalized (Run 1 C ψ) := by
  have h := loaded_coupled_readout_and_cost 1 2 (2 * Real.pi / (2 : ℝ)) 1
    (2 * Real.pi / (4 : ℝ)) 1 1 [] loader ψ ψ ∅ hloader hψ
    (by norm_num) (by norm_num) (by simp) (by simp)
  exact ⟨by simpa using h.2.2.1, h.2.2.2.2⟩

end QatlibTests.CoupledGridCircuit
