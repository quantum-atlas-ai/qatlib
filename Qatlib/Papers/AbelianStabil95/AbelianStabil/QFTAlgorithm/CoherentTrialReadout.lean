/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CoherentTrialBank
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicLabelCopyError
public import Qatlib.Concepts.Circuit.Words.CircuitLang.WireReg

@[expose] public section

/-!
# A reversible readout with an intact source trial bank

[Kitaev1995], Section 5, Equation (23). Take the actual bank
of addressed trial matrices, act on the output register by
the record-controlled reversible label permutation, and
reverse the trial bank. The label permutation is specified
by its basis action here.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.CircuitLang.WireReg
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- Each lifted addressed trial is unitary whenever the data gate is unitary. -/
theorem coherent_trial_matrix_unitary {E : Type} [Fintype E] [DecidableEq E] {l s : ℕ}
    (U : Matrix E E ℂ) (hU : U ∈ Matrix.unitaryGroup E ℂ) (t : TrialPosition l s) :
    coherentTrialMatrix U t ∈ Matrix.unitaryGroup (TrialBankIndex E l s) ℂ := by
  unfold coherentTrialMatrix relabelGate
  apply reidxUnitary
  apply tensorGate_unitary _ (Submonoid.one_mem _)
  apply denote_unitary (powerTrialOracle U l) (power_trial_oracle_unitary U l hU)
  exact power_trial_word_unitary E l t.1 (decide (s ≤ t.2.val))

/-- Multiply the matrix word in execution order. -/
def coherentTrialBankMatrix {E : Type} [Fintype E] [DecidableEq E] {l s : ℕ}
    (U : Matrix E E ℂ) :
    List (TrialPosition l s) → Matrix (TrialBankIndex E l s) (TrialBankIndex E l s) ℂ
  | [] => 1
  | t :: ts => coherentTrialBankMatrix U ts * coherentTrialMatrix U t

/-- The coherent trial bank matrix acts by the actual chronological word. -/
theorem coherent_trial_bank_matrix_apply {E : Type} [Fintype E] [DecidableEq E] {l s : ℕ}
    (U : Matrix E E ℂ) (ts : List (TrialPosition l s)) (v : QState (TrialBankIndex E l s)) :
    ApplyGate (coherentTrialBankMatrix U ts) v = coherentTrialBankRun U ts v := by
  induction ts generalizing v with
  | nil => exact applyGate_one v
  | cons t ts ih => rw [coherentTrialBankMatrix, applyGate_mul, ih, coherentTrialBankRun]

/-- The full bank operation is unitary, admitting its actual adjoint. -/
theorem coherent_trial_bank_matrix_unitary {E : Type} [Fintype E] [DecidableEq E] {l s : ℕ}
    (U : Matrix E E ℂ) (hU : U ∈ Matrix.unitaryGroup E ℂ) (ts : List (TrialPosition l s)) :
    coherentTrialBankMatrix U ts ∈ Matrix.unitaryGroup (TrialBankIndex E l s) ℂ := by
  induction ts with
  | nil => exact Submonoid.one_mem _
  | cons t ts ih => exact Submonoid.mul_mem _ ih (coherent_trial_matrix_unitary U hU t)

/-- Compute the source record bank, perform the label permutation
coherently, and reverse the bank. -/
def coherentTrialReadoutMatrix {E A : Type} [Fintype E] [DecidableEq E]
    [AddGroup A] [Fintype A] [DecidableEq A] {l s : ℕ}
    (U : Matrix E E ℂ) (ts : List (TrialPosition l s)) (label : TrialBankIndex E l s → A) :
    Matrix (TrialBankIndex E l s × A) (TrialBankIndex E l s × A) ℂ :=
  let B := TensorGate (coherentTrialBankMatrix U ts) (1 : Matrix A A ℂ)
  Bᴴ * permMatrix (recordLabelPermutation label) * B

/-- Uncomputing the actual bank preserves the sum of squared copy
errors. This certifies the forward coherent readout on clean
output labels whenever the copy error is bounded. -/
theorem coherent_trial_readout_error_sq {E A : Type} [Fintype E] [DecidableEq E]
    [AddGroup A] [Fintype A] [DecidableEq A] {l s : ℕ}
    (U : Matrix E E ℂ) (hU : U ∈ Matrix.unitaryGroup E ℂ)
    (ts : List (TrialPosition l s)) (label : TrialBankIndex E l s → A)
    (initial : QState (TrialBankIndex E l s)) (a : A) :
    let v := coherentTrialBankRun U ts initial
    ∑ x, ‖ApplyGate (coherentTrialReadoutMatrix U ts label) (TensorState initial (Ket (0 : A))) x -
      TensorState initial (Ket a) x‖^2 =
      2 * ∑ z ∈ Finset.univ.filter (fun z => label z ≠ a), ‖v z‖^2 := by
  let B := TensorGate (coherentTrialBankMatrix U ts) (1 : Matrix A A ℂ)
  let C := permMatrix (recordLabelPermutation label)
  let v := coherentTrialBankRun U ts initial
  let w := TensorState initial (Ket a)
  have hB : B ∈ Matrix.unitaryGroup (TrialBankIndex E l s × A) ℂ :=
    tensorGate_unitary (coherent_trial_bank_matrix_unitary U hU ts) (Submonoid.one_mem _)
  have hB' : Bᴴ ∈ Matrix.unitaryGroup (TrialBankIndex E l s × A) ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hB
  have hBB : Bᴴ * B = 1 := Matrix.mem_unitaryGroup_iff'.mp hB
  have hrun (b : A) : ApplyGate B (TensorState initial (Ket b)) = TensorState v (Ket b) := by
    unfold B
    rw [applyGate_tensorGate, applyGate_one, coherent_trial_bank_matrix_apply]
  have hclear : ApplyGate Bᴴ (TensorState v (Ket a)) = w := by
    rw [← hrun a, ← applyGate_mul, hBB, applyGate_one]
  let δ := ApplyGate C (TensorState v (Ket (0 : A))) - TensorState v (Ket a)
  have herror :
      ApplyGate (coherentTrialReadoutMatrix U ts label) (TensorState initial (Ket (0 : A))) - w =
        ApplyGate Bᴴ δ := by
    change ApplyGate (Bᴴ*C*B) _ - w = _
    rw [applyGate_mul, applyGate_mul, hrun, ← hclear]
    exact (Matrix.mulVec_sub _ _ _).symm
  change ∑ x, ‖(ApplyGate (coherentTrialReadoutMatrix U ts label)
    (TensorState initial (Ket (0 : A))) - w) x‖^2 = _
  rw [herror]
  simp_rw [← Complex.normSq_eq_norm_sq]
  change (∑ x, Complex.normSq ((Bᴴ *ᵥ δ) x)) = _
  rw [sum_normSq_mulVec_of_mem_unitaryGroup hB' δ]
  simp_rw [Complex.normSq_eq_norm_sq]
  exact record_label_copy_error_sq label v a

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
