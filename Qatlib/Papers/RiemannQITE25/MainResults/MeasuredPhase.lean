/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.MeasuredLadder
public import Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase

@[expose] public section

/-!
# A reference phase with measured uncomputation

The branch identity holds on the full output register, including the
reset work bits. It is linear on all input vectors. For a unit input
the squared norms give the uniform distribution on recorded bit strings.
No independence or fair-coin assumptions are inputs to the proof.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.MeasuredPhase

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredLadder
open Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase
open Qatlib.Papers.RiemannQITE25.MainResults.Word

/-- The coherent prefix contains one variable-angle phase on the last flag. -/
def prefixProgram (n : ℕ) (hn : 2 ≤ n) (r : ℝ) : List (ReflectionGate (n + (n - 1))) :=
  reflectionDataFlips n ++ ladder n (n - 1) ++ [.inl (lastFlag n hn, Rz r)]

/-- The unnormalized output for one string of measurement results. -/
def branch (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (bits : Reg (n - 1)) (ψ : QState (Reg n)) :
    QState (Reg (n + (n - 1))) :=
  Run 1 (reflectionCompile (reflectionDataFlips n))
    (ApplyGate (decoder n bits (n - 1))
      (Run 1 (reflectionCompile (prefixProgram n hn r)) (reflectionEmbed n ψ)))

private theorem branch_basis (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (bits : Reg (n - 1))
    (x : Reg n) :
    branch n hn r bits (Ket x) =
      (Real.sqrt 2 : ℂ)⁻¹ ^ (n - 1) • reflectionEmbed n (ApplyGate (referenceMatrix n r) (Ket x)) := by
  rw [branch, prefixProgram, reference_matrix_ket, reflectionEmbed_smul, reflectionEmbed_ket]
  simp only [reflectionCompile_append, run_append]
  rw [reflectionDataFlips_action, ladder_action n _ le_rfl, phase_on_flag,
    reflectionApplyGate_smul, decoder_action n bits _ le_rfl, run_reflectionCompile_smul,
    run_reflectionCompile_smul, reflectionDataFlips_action]
  simp only [all_zero_flag, Bool.not_not]
  exact smul_comm _ _ _

/-- Every branch realizes the same linear operation on arbitrary input
superpositions, including exact restoration of all clean work bits. -/
theorem branch_exact (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (bits : Reg (n - 1))
    (ψ : QState (Reg n)) :
    branch n hn r bits ψ =
      (Real.sqrt 2 : ℂ)⁻¹ ^ (n - 1) • reflectionEmbed n (ApplyGate (referenceMatrix n r) ψ) := by
  have he : branch n hn r bits ψ = ∑ x, ψ x • branch n hn r bits (Ket x) := by
    conv_lhs => rw [state_ket_expansion ψ]
    simp only [branch, reflectionEmbed_sum, reflectionEmbed_smul, run_reflectionCompile_sum,
      run_reflectionCompile_smul, ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [he]
  conv_rhs => rw [state_ket_expansion ψ]
  simp only [branch_basis, ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul, reflectionEmbed_sum,
    reflectionEmbed_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- Born mass of one measurement record, obtained from the unnormalized
joint state of the data and the work register. -/
def branchMass (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (ψ : QState (Reg n)) (bits : Reg (n - 1)) : ℝ :=
  ∑ y, ‖branch n hn r bits ψ y‖ ^ 2

/-- Measurement strings are uniform for every normalized input and angle. -/
theorem branch_mass (n : ℕ) (hn : 2 ≤ n) (r : ℝ) {ψ : QState (Reg n)} (hψ : Normalized ψ)
    (bits : Reg (n - 1)) :
    branchMass n hn r ψ bits = ((2 : ℝ) ^ (n - 1))⁻¹ := by
  have huv : referenceMatrix n r ∈ Matrix.unitaryGroup (Reg n) ℂ :=
    (pulse (reference_hermitian (zeroAddress n)) r).property
  have hu : Normalized (reflectionEmbed n (ApplyGate (referenceMatrix n r) ψ)) := by
    rw [reflectionEmbed_tensor]
    exact BornBridge.normalized_relabelState _
      (normalized_tensorState (normalized_applyGate huv hψ) (normalized_ket _))
  unfold Normalized at hu
  simp only [branchMass, branch_exact, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum,
    hu, mul_one, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]

/-- The branch probabilities sum to one without postselection. -/
theorem mass_total (n : ℕ) (hn : 2 ≤ n) (r : ℝ) {ψ : QState (Reg n)} (hψ : Normalized ψ) :
    ∑ bits, branchMass n hn r ψ bits = 1 := by
  simp only [branch_mass n hn r hψ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Reg]

end Qatlib.Papers.RiemannQITE25.MainResults.MeasuredPhase
