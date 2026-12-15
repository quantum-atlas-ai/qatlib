/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockCutoffLCU
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Joint clock and system block encoding

For [DiscreteClock22], Eqs. (87)–(92) and (107)–(108), the clock position
selects the discretized system coefficients. One prepare-select product
combines their threshold signs with the Fourier-conjugated clock signs.
The coefficient norm and both sources of operator rounding are explicit.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.ReferenceError.RefTraceError
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N] {I S : Type} [Fintype I] [Fintype S] [DecidableEq S]

/-- The truncated joint Hamiltonian has the actual time-sector system
term plus the number of retained clock frequencies in the clock term. -/
noncomputable def clockJointOp (α : I → ZMod N → ℝ) (U : I → Matrix S S ℂ)
    (J : ℕ) (T : ℝ) : Matrix (S × ZMod N) (S × ZMod N) ℂ :=
  Matrix.blockDiagonal (fun j => ∑ i, (α i j : ℂ) • U i) + (1 : Matrix S S ℂ) ⊗ₖ clockCutoffOp J T

/-- The selector indices consist of the system term and its threshold, or
one of the independent clock thresholds. -/
abbrev ClockChoice {I : Type} (K : I → ℕ) (L : ℕ) := (Σ i, Fin (K i)) ⊕ Fin L

/-- The two selector branches use their own rounding steps as coefficients. -/
def clockJointCoef (K : I → ℕ) (L : ℕ) (δ γ : ℝ) : ClockChoice K L → ℂ
  | .inl _ => δ
  | .inr _ => γ

/-- The system branch applies the supplied unitary and its clock-position
sign. The clock branch applies the Fourier-conjugated sign to the clock alone. -/
noncomputable def clockJointSel (α : I → ZMod N → ℝ) (U : I → Matrix S S ℂ)
    (K : I → ℕ) (L J : ℕ) (δ γ T : ℝ) : ClockChoice K L → Matrix (S × ZMod N) (S × ZMod N) ℂ
  | .inl i => U i.1 ⊗ₖ clockSignGate δ (α i.1) i.2.val
  | .inr l => (1 : Matrix S S ℂ) ⊗ₖ clockCutSelect J γ T l.val

omit [Fintype I] in
private theorem joint_sel_unit (α : I → ZMod N → ℝ) (U : I → Matrix S S ℂ)
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup S ℂ) (K : I → ℕ) (L J : ℕ) (δ γ T : ℝ)
    (l : ClockChoice K L) : clockJointSel α U K L J δ γ T l ∈ Matrix.unitaryGroup (S × ZMod N) ℂ := by
  cases l with
  | inl i => exact Matrix.kronecker_mem_unitary (hU i.1) (clock_sign_unit δ _ i.2.val)
  | inr l => exact Matrix.kronecker_mem_unitary (one_mem _) (clock_cut_select_unit J γ T l.val)

/-- The coefficient one-norm of the joint select word is its two step sizes
times the respective numbers of threshold terms. -/
theorem joint_coef_mass (K : I → ℕ) (L : ℕ) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    coefficientMass (clockJointCoef K L δ γ) = δ * (∑ i, (K i : ℝ)) + γ * (L : ℝ) := by
  classical
  simp [coefficientMass, clockJointCoef, Fintype.sum_sum_type,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, abs_of_pos hγ, Finset.mul_sum, mul_comm]

omit [NeZero N] [Fintype S] [DecidableEq S] in
private theorem system_expansion (α : I → ZMod N → ℝ) (U : I → Matrix S S ℂ) :
    Matrix.blockDiagonal (fun j => ∑ i, (α i j : ℂ) • U i) =
      ∑ i, U i ⊗ₖ Matrix.diagonal (fun j => (α i j : ℂ)) := by
  ext ⟨a, j⟩ ⟨b, k⟩
  by_cases h : j = k
  · subst k
    simp only [Matrix.blockDiagonal_apply, ite_true, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.kronecker_apply, Matrix.diagonal_apply_eq, mul_comm]
  · simp [Matrix.blockDiagonal_apply, Matrix.sum_apply, h]

omit [NeZero N] [Fintype S] [DecidableEq S] in
private theorem kron_threshold (A : Matrix S S ℂ) (K : ℕ) (δ : ℝ)
    (B : Fin K → Matrix (ZMod N) (ZMod N) ℂ) :
    (∑ l, (δ : ℂ) • (A ⊗ₖ B l)) = A ⊗ₖ (∑ l, (δ : ℂ) • B l) := by
  ext ⟨a, j⟩ ⟨b, k⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem joint_error (α : I → ZMod N → ℝ) (U : I → Matrix S S ℂ)
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup S ℂ) (K : I → ℕ) (L J : ℕ) {δ γ T : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hT : 0 < T)
    (hK : ∀ i j, |α i j| ≤ δ * (K i : ℝ)) (hL : 2 * Real.pi * (J : ℝ) / T ≤ γ * (L : ℝ)) :
    ‖clockJointOp α U J T - ∑ l, clockJointCoef K L δ γ l • clockJointSel α U K L J δ γ T l‖ ≤
      (Fintype.card I : ℝ) * (2 * δ) + 2 * γ := by
  classical
  let D (i : I) := Matrix.diagonal fun j => (α i j : ℂ)
  let R (i : I) := ∑ l : Fin (K i), (δ : ℂ) • clockSignGate δ (α i) l.val
  let V := ∑ l : Fin L, (γ : ℂ) • clockCutSelect (N := N) J γ T l.val
  have hsum : (∑ l, clockJointCoef K L δ γ l • clockJointSel α U K L J δ γ T l) =
      (∑ i, U i ⊗ₖ R i) + (1 : Matrix S S ℂ) ⊗ₖ V := by
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, clockJointCoef, clockJointSel, kron_threshold, R, V]
  have hdiff : clockJointOp α U J T - ∑ l, clockJointCoef K L δ γ l • clockJointSel α U K L J δ γ T l =
      (∑ i, U i ⊗ₖ (D i - R i)) + (1 : Matrix S S ℂ) ⊗ₖ (clockCutoffOp J T - V) := by
    rw [hsum, clockJointOp, system_expansion, add_sub_add_comm, ← Finset.sum_sub_distrib]
    simp only [D, kronecker_sub_right]
  have hsystem : ‖∑ i, U i ⊗ₖ (D i - R i)‖ ≤ (Fintype.card I : ℝ) * (2 * δ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : I, 2 * δ := by
        apply Finset.sum_le_sum
        intro i _
        exact (l2_norm_kronecker_le _ _).trans (by
          simpa only [one_mul] using mul_le_mul (l2_norm_unitary_le_one (hU i))
            (clock_sign_error (K i) (α i) hδ (hK i)) (norm_nonneg _) zero_le_one)
      _ = _ := by simp [nsmul_eq_mul]
  have hclockNorm : ‖(1 : Matrix S S ℂ) ⊗ₖ (clockCutoffOp J T - V)‖ ≤ 2 * γ :=
    (l2_norm_kronecker_le _ _).trans (by
      simpa only [one_mul] using mul_le_mul (l2_norm_one_le (I := S))
        (clock_round_norm (N := N) J L hγ hT hL) (norm_nonneg _) zero_le_one)
  rw [hdiff]
  exact (norm_add_le _ _).trans (add_le_add hsystem hclockNorm)

/-- One unitary PREP–SELECT–UNPREP product encodes the joint Hamiltonian
with the full coefficient mass and both rounding errors in Eq. (107). -/
theorem joint_encoding (α : I → ZMod N → ℝ) (U : I → Matrix S S ℂ)
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup S ℂ) (K : I → ℕ) (L J : ℕ)
    [DecidableEq (ClockChoice K L)] (l₀ : ClockChoice K L)
    {δ γ T : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hT : 0 < T)
    (hK : ∀ i j, |α i j| ≤ δ * (K i : ℝ)) (hL : 2 * Real.pi * (J : ℝ) / T ≤ γ * (L : ℝ)) :
    BlockEncoding (clockJointOp α U J T)
      (coefficientLCUUnitary (clockJointCoef K L δ γ) (clockJointSel α U K L J δ γ T) l₀)
      (prepareLift (Ket l₀)) (prepareLift (Ket l₀))
      (δ * (∑ i, (K i : ℝ)) + γ * (L : ℝ)) ((Fintype.card I : ℝ) * (2 * δ) + 2 * γ) := by
  let c := clockJointCoef K L δ γ
  let W := clockJointSel α U K L J δ γ T
  have hm : 0 < coefficientMass c := by
    unfold coefficientMass
    apply lt_of_lt_of_le _ (Finset.single_le_sum (fun l _ => norm_nonneg (c l)) (Finset.mem_univ l₀))
    cases l₀ with
    | inl i => simpa [c, clockJointCoef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    | inr l => simpa [c, clockJointCoef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ]
  have h := coefficientLCUUnitary_blockEncoding c W l₀ hm (joint_sel_unit α U hU K L J δ γ T)
  have hmass := joint_coef_mass K L hδ hγ
  have he := (sub_eq_zero.mp (norm_le_zero_iff.mp h.error_le)).symm
  refine ⟨h.unitary, h.left_isometry, h.right_isometry, hmass ▸ hm, by positivity, ?_⟩
  rw [← hmass, he]
  exact joint_error α U hU K L J hδ hγ hT hK hL

end Qatlib.Papers.DiscreteClock22.MainResults
