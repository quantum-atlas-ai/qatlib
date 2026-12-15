/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockThreshold
public import Qatlib.Papers.DiscreteClock22.MainResults.ClockFourier
public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.PrepareUnitary
public import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Prepare-select encoding of the truncated clock generator

The clock term in [DiscreteClock22], Eqs. (104)–(106), selects diagonal
threshold signatures in the Fourier basis. The physical select matrix
factors through one Fourier change of basis on each side. A positive
uniform coefficient prepare-select-unprepare product block encodes the
truncated clock to the rounding tolerance with explicit coefficient mass.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.QuditTeleport.TeleportCore
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N]

/-- The truncated clock generator in the position basis. -/
noncomputable def clockCutoffOp (J : ℕ) (T : ℝ) : Matrix (ZMod N) (ZMod N) ℂ :=
  zmodQFTGateᴴ * Matrix.diagonal (fun k => (clockCutoff J (T / (N : ℝ)) k : ℂ)) * zmodQFTGate

/-- The actual clock signature with Fourier changes of basis. -/
noncomputable def clockCutSelect (J : ℕ) (δ T : ℝ) (l : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  zmodQFTGateᴴ * clockSignGate δ (clockCutoff J (T / (N : ℝ))) l * zmodQFTGate

/-- Every selected frequency signature is a unitary position-register gate. -/
theorem clock_cut_select_unit (J : ℕ) (δ T : ℝ) (l : ℕ) :
    clockCutSelect (N := N) J δ T l ∈ Matrix.unitaryGroup (ZMod N) ℂ := by
  unfold clockCutSelect
  have hF := zmodQFTGate_unitary (NeZero.pos N)
  have hFstar := Unitary.star_mem hF
  rw [Matrix.star_eq_conjTranspose] at hFstar
  exact mul_mem (mul_mem hFstar (clock_sign_unit δ _ l)) hF

private theorem select_mult {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (A B : X → Matrix I I ℂ) : select A * select B = select (fun j => A j * B j) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [select, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply]
  rw [Fintype.sum_eq_single i]
  · by_cases h : i = j <;> simp [h]
  · intro z hz
    simp [Ne.symm hz]

private theorem select_const {I X : Type*} [Fintype I] [DecidableEq I] [DecidableEq X]
    (F : Matrix I I ℂ) : select (fun _ : X => F) = TensorGate (1 : Matrix X X ℂ) F := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases h : i = j <;> simp [select, h, tensorGate_apply]

/-- A whole controlled SELECT uses a common pair of Fourier gates and
the table of diagonal comparator signatures between them. -/
theorem clock_cut_select_word (J K : ℕ) (δ T : ℝ) :
    select (fun l : Fin K => clockCutSelect (N := N) J δ T l.val) =
      TensorGate (1 : Matrix (Fin K) (Fin K) ℂ) (zmodQFTGateᴴ : Matrix (ZMod N) (ZMod N) ℂ) *
      select (fun l : Fin K => clockSignGate δ (clockCutoff J (T / (N : ℝ))) l.val) *
      TensorGate (1 : Matrix (Fin K) (Fin K) ℂ) (zmodQFTGate : Matrix (ZMod N) (ZMod N) ℂ) := by
  rw [← select_const, ← select_const, select_mult, select_mult]
  rfl

/-- The Fourier-basis comparator sum retains the diagonal rounding error
after conjugation to the position basis. -/
theorem clock_round_norm (J K : ℕ) {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    (hK : 2 * Real.pi * (J : ℝ) / T ≤ δ * (K : ℝ)) :
    ‖clockCutoffOp (N := N) J T -
      ∑ l : Fin K, (δ : ℂ) • clockCutSelect J δ T l.val‖ ≤ 2 * δ := by
  let F : Matrix (ZMod N) (ZMod N) ℂ := zmodQFTGate
  let w := clockCutoff (N := N) J (T / (N : ℝ))
  let D := Matrix.diagonal (fun k => (w k : ℂ))
  let S (l : Fin K) := clockSignGate δ w l.val
  let R := ∑ l, (δ : ℂ) • S l
  have hsum : (∑ l : Fin K, (δ : ℂ) • clockCutSelect J δ T l.val) = Fᴴ * R * F := by
    change (∑ l : Fin K, (δ : ℂ) • (Fᴴ * S l * F)) = Fᴴ * R * F
    simp only [R, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  change ‖Fᴴ * D * F - _‖ ≤ _
  rw [hsum, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hF := zmodQFTGate_unitary (NeZero.pos N)
  have hFstar := Unitary.star_mem hF
  rw [Matrix.star_eq_conjTranspose] at hFstar
  have hD : ‖D - R‖ ≤ 2 * δ :=
    clock_sign_error K w hδ (fun k => (cutoff_bound J k hT).trans hK)
  calc
    _ ≤ ‖Fᴴ * (D - R)‖ * ‖F‖ := norm_mul_le _ _
    _ ≤ ‖Fᴴ‖ * ‖D - R‖ * ‖F‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * (2 * δ) * 1 :=
      mul_le_mul (mul_le_mul (l2_norm_unitary_le_one hFstar) hD
        (norm_nonneg _) zero_le_one) (l2_norm_unitary_le_one hF) (norm_nonneg _) (by positivity)
    _ = _ := by simp

/-- The explicit prepare-select-unprepare product block encodes the
truncated clock with scale `δ * K` and rounding error at most `2δ`. -/
theorem clock_cutoff_encoding (J K : ℕ) (l₀ : Fin K) {δ T : ℝ}
    (hδ : 0 < δ) (hT : 0 < T) (hK : 2 * Real.pi * (J : ℝ) / T ≤ δ * (K : ℝ)) :
    BlockEncoding (clockCutoffOp (N := N) J T)
      (coefficientLCUUnitary (fun _ : Fin K => (δ : ℂ)) (fun l => clockCutSelect J δ T l.val) l₀)
      (prepareLift (Ket l₀)) (prepareLift (Ket l₀)) (δ * K) (2 * δ) := by
  let c : Fin K → ℂ := fun _ => (δ : ℂ)
  let U : Fin K → Matrix (ZMod N) (ZMod N) ℂ := fun l => clockCutSelect J δ T l.val
  have hc : coefficientMass c = δ * (K : ℝ) := by
    simp [coefficientMass, c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, mul_comm]
  have hpos : 0 < coefficientMass c := by
    rw [hc]
    exact mul_pos hδ (by exact_mod_cast (Nat.zero_lt_of_lt l₀.isLt))
  have h := coefficientLCUUnitary_blockEncoding c U l₀ hpos (fun l => clock_cut_select_unit J δ T l.val)
  have he := norm_le_zero_iff.mp h.error_le
  refine ⟨h.unitary, h.left_isometry, h.right_isometry, hc ▸ hpos, by positivity, ?_⟩
  have he' := (sub_eq_zero.mp he).symm
  rw [← hc, he']
  exact clock_round_norm J K hδ hT hK

end Qatlib.Papers.DiscreteClock22.MainResults
