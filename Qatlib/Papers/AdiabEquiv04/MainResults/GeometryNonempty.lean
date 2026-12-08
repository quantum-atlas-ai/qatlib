/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryTolerance

@[expose] public section

/-!
# The geometrical construction on any nonempty arranged input

Theorem 4.1 of [AharonovEtAl2007Adiabatic] requires no minimum
nonempty circuit length. A constant number of complete identity
rounds lets the printed penalty analysis apply to small inputs.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- Five identity rounds suffice for the spectral estimates and preserve the full output
and polynomial cost for every nonempty arranged circuit. -/
theorem geometry_nonempty_simulation {n R : ℕ} (h : 2 ≤ n) (hR : 0 < R)
    (C : ArrangedCircuit n R) (ε : ℝ) (hε : 0 < ε) :
    let a := min ε (1 / 2)
    let P := ⌈((R + 5 : ℕ) : ℝ) / (a / 4)⌉₊
    let M := clockLength n (R + 5 + P)
    let J := geometryPrintedPenalty M (a / 16)
    let T := 1057536 * (M : ℝ) ^ 8 / (a / 8)
    let circuit := (C.padRounds 5).padRounds P
    let k : Fin (M + 1) := ⟨clockLength n (R + 5), by
      dsimp only [M]
      rw [ArrangedCircuit.padded_length n (R + 5) P]
      omega⟩
    let ψ := geometryEvolution h circuit J T
    0 < T ∧ IsNormalized ψ ∧
      max (1 / 2) (1 - ε) ≤ normSq (geometryAcceptVector k ψ) ∧
      IsDensityMatrix (geometryOutcome k ψ) ∧
      StateClose (geometryOutcome k ψ) (C.logicalHistory (clockLength n R) (fun _ => 0)) ε ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → T * ‖(geometryPath h circuit J s).mat‖ ≤
        (25380864 * (6 : ℝ) ^ 30 * (8 : ℝ) ^ 3) *
          (clockLength n R : ℝ) ^ 15 * (2 + ε⁻¹) ^ 18 := by
  intro a P M J T circuit k ψ
  have hBase : 10 ≤ clockLength n (R + 5) := by
    unfold clockLength
    exact le_trans (by decide : 10 ≤ 2 * 2 * 5)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (by omega))
  have hLen (i : ℕ) : clockLength n i ≤ clockLength n (i + 5) := by
    rw [ArrangedCircuit.padded_length]
    omega
  have hf : (C.padRounds 5).logicalHistory (clockLength n (R + 5)) (fun _ => 0) =
      C.logicalHistory (clockLength n R) (fun _ => 0) := by
    unfold ArrangedCircuit.logicalHistory
    rw [ArrangedCircuit.padded_prefix_eq, C.terminal_prefix _ (hLen R)]
  obtain ⟨hT, hNorm, hProb, hOutput, hClose, hCost⟩ :=
    geometry_positive_tolerance h hBase (C.padRounds 5) ε hε
  rw [hf] at hClose
  refine ⟨hT, hNorm, hProb, hOutput, hClose, fun s hs hs' => (hCost s hs hs').trans ?_⟩
  have hR₁ : 1 ≤ R := hR
  have hMul : clockLength n (R + 5) ≤ 6 * clockLength n R := by
    unfold clockLength
    convert Nat.mul_le_mul_left (2 * n) (show R + 5 ≤ 6 * R by omega) using 1
    ring
  have hMul' : (clockLength n (R + 5) : ℝ) ≤ 6 * (clockLength n R : ℝ) := by exact_mod_cast hMul
  calc
    _ ≤ (25380864 * (6 : ℝ) ^ 15 * (8 : ℝ) ^ 3) *
        (6 * (clockLength n R : ℝ)) ^ 15 * (2 + ε⁻¹) ^ 18 := by gcongr
    _ = _ := by ring

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
