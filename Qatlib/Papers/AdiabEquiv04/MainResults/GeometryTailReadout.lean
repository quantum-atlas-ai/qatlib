/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPadding
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryShapeReadout
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-!
# Reading the late shapes of the identity-padded geometrical history

[AharonovEtAl2007Adiabatic], §4.5, accepts a shape whose clock
has reached the end of the original circuit. Every such branch
keeps the same logical output.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- Every accepted shape of the padded ideal history decodes to the original final circuit state. -/
theorem geometry_padded_late_decode {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R) (P : ℕ)
    (t : Fin (clockLength n (R + P) + 1)) (ht : clockLength n R ≤ t.val) :
    ((Real.sqrt ((clockLength n (R + P) : ℝ) + 1) : ℝ) : ℂ) •
        geometrySlice t (geometryHistory hn (C.padRounds P)) =
      C.logicalHistory (clockLength n R) (fun _ => 0) := by
  rw [geometry_history_shape_decode, ArrangedCircuit.logicalHistory,
    ArrangedCircuit.padded_prefix_eq, C.terminal_prefix _ ht]
  rfl

/-- The Born probabilities of the disjoint late shapes sum to their fraction of the clock. -/
theorem geometry_late_probability {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (k : Fin (clockLength n R + 1)) :
    (∑ t ∈ Finset.Ici k, normSq (geometryShapeProjector t *ᵥ geometryHistory hn C)) =
      (↑(clockLength n R + 1 - k.val) : ℝ) / ((clockLength n R : ℝ) + 1) := by
  simp only [geometry_history_shape_prob hn C, Finset.sum_const, nsmul_eq_mul, Fin.card_Ici,
    div_eq_mul_inv, one_mul]

/-- Padding by the ceiling of rounds divided by the budget meets the ideal success guarantee. -/
theorem geometry_padding_success {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (ε : ℝ) (hε : 0 < ε) :
    let P := ⌈(R : ℝ) / ε⌉₊
    let k : Fin (clockLength n (R + P) + 1) := ⟨clockLength n R, by
      rw [ArrangedCircuit.padded_length]
      omega⟩
    1 - ε ≤ ∑ t ∈ Finset.Ici k, normSq (geometryShapeProjector t *ᵥ geometryHistory hn (C.padRounds P)) := by
  intro P k
  let L := clockLength n R
  let M := clockLength n (R + P)
  have hL : L ≤ M := by dsimp only [L, M]; rw [ArrangedCircuit.padded_length]; omega
  have hM : (M : ℝ) = (L : ℝ) + 2 * (n : ℝ) * (P : ℝ) := by
    simp only [M, ArrangedCircuit.padded_length, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, L]
  have hL' : (L : ℝ) = 2 * (n : ℝ) * (R : ℝ) := by simp [L, clockLength]
  have hP : (R : ℝ) ≤ (P : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hcalc : (L : ℝ) ≤ (2 * (n : ℝ) * (P : ℝ)) * ε := by
    have he := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 2 * (n : ℝ))
    nlinarith only [he, hL']
  have hprod : (L : ℝ) ≤ ((M : ℝ) + 1) * ε :=
    hcalc.trans (mul_le_mul_of_nonneg_right (by linarith only [hM, show (0 : ℝ) ≤ (L : ℝ) by positivity]) hε.le)
  rw [geometry_late_probability hn (C.padRounds P) k]
  change 1 - ε ≤ (↑(M + 1 - L) : ℝ) / ((M : ℝ) + 1)
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  apply (le_div_iff₀ (by positivity : 0 < (M : ℝ) + 1)).mpr
  nlinarith only [hprod]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
