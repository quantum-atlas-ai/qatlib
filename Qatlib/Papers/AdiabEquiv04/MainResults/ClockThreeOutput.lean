/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeEvolution
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeReadout

@[expose] public section

/-!
# Physical sweep followed by three-local clock readout

[AharonovEtAl2007Adiabatic], Theorem 3.15, printed p. 20, reads out
the padded physical Schrödinger state by taking the partial trace.
The only accuracy input here is preparation of the terminal
ground state by that physical sweep.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A physical three-local sweep with the indicated final ground-state
accuracy gives the original circuit output in trace distance. -/
theorem source_three_readout_from_sweep {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (ε : ℝ) (hε : 0 < ε) (hwidth : n ≤ 2 * L) :
    let e := min ε (1 / 96)
    let p := e / 4
    let M := ⌈2 * (L : ℝ) / e⌉₊
    let J := (p ^ 2)⁻¹ * (M : ℝ) ^ 6
    ∃ (hM : 2 ≤ M) (χ : Vector (TotalBasis n M)),
      IsGroundVector (sourcePathThree n M hM (padGates gates L) J 1) χ ∧
      ∀ T : ℝ,
        let ψ := sourceThreeEvolution n M hM (padGates gates L) J T
        PhaseClose ψ χ p → StateClose (partialTrace (ketDensity ψ)) (alpha gates L) ε := by
  intro e p M J
  obtain ⟨hM, χ, hχ, hReadout⟩ := source_three_endpoint_readout hL gates ε hε hwidth
  refine ⟨hM, χ, hχ, fun T hPrep => ?_⟩
  exact hReadout _ (source_three_evolution_normalized hM (padGates gates L) J T) hPrep

end Qatlib.Papers.AdiabEquiv04.MainResults
