/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Synthesis.GateSynthesis.LocalQFTSynth.ControlledCliffordT
public import Qatlib.Foundations.Circuit.Synthesis.GateSynthesis.LocalQFTSynth.DyadicPrecision
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Abel

/-!
# Composition of phase-sensitive clean-input approximations

Unitary words can reuse a single auxiliary bit across approximate local gates.
The clean-input error of the composition is bounded by the sum of the local
errors. The bound controls leakage without assuming exact cleanup between gates.
-/

@[expose] public section

namespace Qatlib.Foundations.GateSynthesis.LocalQFTSynth

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open scoped Matrix.Norms.L2Operator

/-- Left multiplication by the later padded unitary and right multiplication by the
earlier ideal unitary preserve the individual clean-input error bounds. -/
theorem clean_action_compose_le {w : ℕ} {A B : Matrix (Padded w) (Padded w) ℂ}
    {U V : Matrix (Reg w) (Reg w) ℂ} (hA : A ∈ unitaryGroup (Padded w) ℂ)
    (hV : V ∈ unitaryGroup (Reg w) ℂ) {ε η : ℝ}
    (hleft : ‖A * insertAux 0 - insertAux 0 * U‖ ≤ ε)
    (hright : ‖B * insertAux 0 - insertAux 0 * V‖ ≤ η) :
    ‖(A * B) * insertAux 0 - insertAux 0 * (U * V)‖ ≤ ε + η := by
  let E := insertAux (w := w) 0
  change ‖A * E - E * U‖ ≤ ε at hleft
  change ‖B * E - E * V‖ ≤ η at hright
  change ‖(A * B) * E - E * (U * V)‖ ≤ ε + η
  have hsplit :
      (A * B) * E - E * (U * V) =
        (A * E - E * U) * V + A * (B * E - E * V) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hsplit]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · have h := Matrix.l2_opNorm_mul (A * E - E * U) V
    rw [CStarRing.norm_of_mem_unitary hV, mul_one] at h
    exact h.trans hleft
  · have h := Matrix.l2_opNorm_mul A (B * E - E * V)
    rw [CStarRing.norm_of_mem_unitary hA, one_mul] at h
    exact h.trans hright

/-- The ceiling binary logarithm of the word length suffices as extra precision
for the sum of all local dyadic error bounds. -/
theorem length_mul_dyadic_tolerance_le (n k : ℕ) :
    (n : ℝ) * dyadicTolerance (k + Nat.clog 2 n) ≤ dyadicTolerance k := by
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hp : 0 < (2 : ℝ) ^ Nat.clog 2 n := by positivity
  unfold dyadicTolerance
  rw [pow_add]
  calc
    _ = ((n : ℝ) / (2 : ℝ) ^ Nat.clog 2 n) * ((2 : ℝ)⁻¹) ^ k := by
      simp only [inv_pow, div_eq_mul_inv]
      ring
    _ ≤ 1 * ((2 : ℝ)⁻¹) ^ k :=
      mul_le_mul_of_nonneg_right ((div_le_one hp).mpr hn) (by positivity)
    _ = _ := one_mul _

end Qatlib.Foundations.GateSynthesis.LocalQFTSynth
