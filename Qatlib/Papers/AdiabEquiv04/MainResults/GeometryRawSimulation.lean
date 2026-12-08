/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryDenseInput
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryNonempty

@[expose] public section

/-!
# Geometrical simulation of the original nonempty gate sequence

Theorem 4.1 of [AharonovEtAl2007Adiabatic] is applied after
active-wire normalization and Figure 3 routing. The physical
evolution and shape measurement preserve the original output
after the local register has been restored to the source wires.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The actual construction works on any nonempty original two-qubit sequence, with cost
polynomial in its original gate count and the inverse tolerance. -/
theorem geometry_raw_simulation {n L : ℕ} (hL : 0 < L) (gates : GateSeq n)
    (ε : ℝ) (hε : 0 < ε) :
    let keys := gateKeys L gates
    let m := (normalize keys).1
    let R := denseRoundCount hL gates
    let hW : 2 ≤ m := by
      dsimp only [m, keys]
      rw [gate_width]
      omega
    let a := min ε (1 / 2)
    let P := ⌈((R + 5 : ℕ) : ℝ) / (a / 4)⌉₊
    let M := clockLength m (R + 5 + P)
    let J := geometryPrintedPenalty M (a / 16)
    let T := 1057536 * (M : ℝ) ^ 8 / (a / 8)
    let C := ((denseGeometry hL gates).padRounds 5).padRounds P
    let k : Fin (M + 1) := ⟨clockLength m (R + 5), by
      dsimp only [M]
      rw [ArrangedCircuit.padded_length m (R + 5) P]
      omega⟩
    let ψ := geometryEvolution hW C J T
    0 < T ∧ IsNormalized ψ ∧
      max (1 / 2) (1 - ε) ≤ normSq (geometryAcceptVector k ψ) ∧
      IsDensityMatrix (restoreMap n keys (geometryOutcome k ψ)) ∧
      StateClose (restoreMap n keys (geometryOutcome k ψ)) (alpha gates L) ε ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → T * ‖(geometryPath hW C J s).mat‖ ≤
        (25380864 * (6 : ℝ) ^ 30 * (8 : ℝ) ^ 3 * (16 : ℝ) ^ 15) *
          (L : ℝ) ^ 45 * (2 + ε⁻¹) ^ 18 := by
  intro keys m R hW a P M J T C k ψ
  obtain ⟨hT, hn, hProb, hD, hF, hCost⟩ :=
    geometry_nonempty_simulation hW (dense_round_pos hL gates) (denseGeometry hL gates) ε hε
  refine ⟨hT, hn, hProb, geometry_restore_density n keys _ hD,
    dense_geometry_restore hL gates _ ε hF, fun s hs hs' => (hCost s hs hs').trans ?_⟩
  have hLength : (clockLength m R : ℝ) ≤ 16 * (L : ℝ) ^ 3 := by
    exact_mod_cast dense_geometry_count hL gates
  calc
    _ ≤ (25380864 * (6 : ℝ) ^ 30 * (8 : ℝ) ^ 3) *
        (16 * (L : ℝ) ^ 3) ^ 15 * (2 + ε⁻¹) ^ 18 := by gcongr
    _ = _ := by ring

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
