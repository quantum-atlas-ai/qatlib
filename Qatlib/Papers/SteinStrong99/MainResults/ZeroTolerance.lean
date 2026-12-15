/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import QuantumInfo.ForMathlib.Matrix
public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupCoreDefs
public import Qatlib.Papers.StateTesting26.MainResults.Model.StateModel

@[expose] public section

/-!
# Zero type-I tolerance in quantum Stein testing

The tests in [Ogawa and Nagaoka, Theorem 2](https://arxiv.org/pdf/quant-ph/9906090v1)
are arbitrary binary effects on the full tensor product. This module evaluates
the optimum at zero type-I tolerance for a full-rank qubit pair, including
all collective tests and all copy numbers.
-/

namespace Qatlib.Papers.SteinStrong99.MainResults

open Matrix Filter
open Qatlib.Concepts.LindbladFlow.GkslSemigroup (matrixLog relativeEntropy)
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator Topology

set_option autoImplicit false
set_option warningAsError true

/-- Computational-basis words for the tensor product of `n` qubits. -/
abbrev CopyBasis (n : ℕ) := Fin n → Fin 2

/-- A finite complex matrix on the full `n`-copy register. -/
abbrev CopyMatrix (n : ℕ) := Matrix (CopyBasis n) (CopyBasis n) ℂ

/-- The tensor power of a qubit matrix in the product basis. -/
abbrev qubitTensorPower := @Qatlib.Papers.StateTesting26.MainResults.Model.tensorPowerMat 2

/-- Tensoring a diagonal qubit matrix multiplies its diagonal weights coordinate by coordinate. -/
theorem qubitTensorPower_diagonal (d : Fin 2 → ℂ) (n : ℕ) :
    qubitTensorPower (Matrix.diagonal d) n = Matrix.diagonal (fun x => ∏ i, d (x i)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [qubitTensorPower, Qatlib.Papers.StateTesting26.MainResults.Model.tensorPowerMat]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using h
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

/-- The maximally mixed null hypothesis on one qubit. -/
noncomputable def nullState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun _ => (1 / 2 : ℂ)

/-- The full-rank diagonal alternative with weights `3/4` and `1/4`. -/
noncomputable def altState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = 0 then 3 / 4 else 1 / 4

/-- The null tensor power is a strictly positive scalar times the identity. -/
theorem null_copies (n : ℕ) :
    qubitTensorPower nullState n = ((1 / 2 : ℂ) ^ n) • (1 : CopyMatrix n) := by
  rw [nullState, qubitTensorPower_diagonal]
  ext x y
  by_cases h : x = y
  · subst y
    simp [Finset.prod_const]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Diagonal qubit tensor products preserve unit trace. -/
theorem qubitTensorPower_diagonal_trace_one (d : Fin 2 → ℂ) (hd : ∑ j, d j = 1) (n : ℕ) :
    (qubitTensorPower (Matrix.diagonal d) n).trace = 1 := by
  rw [qubitTensorPower_diagonal, Matrix.trace_diagonal, ← Fintype.sum_pow, hd, one_pow]

/-- Strictly positive real diagonal weights give full-rank tensor-power states. -/
theorem qubitTensorPower_diagonal_posDef (d : Fin 2 → ℝ) (hd : ∀ j, 0 < d j) (n : ℕ) :
    (qubitTensorPower (Matrix.diagonal fun j => (d j : ℂ)) n).PosDef := by
  rw [qubitTensorPower_diagonal, Matrix.posDef_diagonal_iff]
  intro x
  rw [← Complex.ofReal_prod]
  exact_mod_cast Finset.prod_pos (fun i _ => hd (x i))

/-- Both hypotheses at every copy number have positive spectrum and unit trace. -/
theorem copy_states_physical (n : ℕ) :
    (qubitTensorPower nullState n).PosDef ∧ (qubitTensorPower nullState n).trace = 1 ∧
    (qubitTensorPower altState n).PosDef ∧ (qubitTensorPower altState n).trace = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [nullState] using qubitTensorPower_diagonal_posDef (fun _ => 1 / 2)
      (fun _ => by norm_num) n
  · exact qubitTensorPower_diagonal_trace_one _ (by norm_num [Fin.sum_univ_two]) n
  · have hp : ∀ j : Fin 2, 0 < (if j = 0 then 3 / 4 else 1 / 4 : ℝ) := by
      intro j
      split <;> norm_num
    simpa [altState, apply_ite Complex.ofReal] using qubitTensorPower_diagonal_posDef _ hp n
  · exact qubitTensorPower_diagonal_trace_one _ (by norm_num [Fin.sum_univ_two]) n

/-- A binary quantum test consists of an acceptance effect and its positive complement. -/
def IsTest {n : ℕ} (A : CopyMatrix n) : Prop := A.PosSemidef ∧ (1 - A).PosSemidef

/-- Every native two-outcome POVM gives a source test by accepting outcome zero. -/
theorem binaryPOVM_isTest {n : ℕ} (E : POVM (Fin 2) (CopyBasis n)) :
    IsTest (E.mats 0).mat := by
  have hsum : (E.mats 0).mat + (E.mats 1).mat = (1 : CopyMatrix n) := by
    have h := congrArg HermitianMat.mat E.normalized
    simpa [Fin.sum_univ_two, HermitianMat.mat_add, HermitianMat.mat_one] using h
  have hcomp : 1 - (E.mats 0).mat = (E.mats 1).mat := by
    rw [← hsum]
    abel
  exact ⟨HermitianMat.zero_le_iff.mp (E.nonneg 0), hcomp.symm ▸
    HermitianMat.zero_le_iff.mp (E.nonneg 1)⟩

/-- First-kind error, the null-state probability of the complementary effect. -/
noncomputable def typeI {n : ℕ} (A : CopyMatrix n) : ℝ :=
  (Matrix.trace (qubitTensorPower nullState n * (1 - A))).re

/-- Second-kind error, the alternative-state probability of the acceptance effect. -/
noncomputable def typeII {n : ℕ} (A : CopyMatrix n) : ℝ :=
  (Matrix.trace (qubitTensorPower altState n * A)).re

/-- For a maximally mixed null state, any collective test of zero first-kind error accepts everywhere. -/
theorem zero_typeI_forces_acceptance {n : ℕ} {A : CopyMatrix n} (hA : IsTest A)
    (hα : typeI A ≤ 0) : A = 1 := by
  have hs : (Matrix.trace (1 - A)).re ≥ 0 :=
    (RCLike.nonneg_iff.mp hA.2.trace_nonneg).1
  have hi : (Matrix.trace (1 - A)).im = 0 :=
    (RCLike.nonneg_iff.mp hA.2.trace_nonneg).2
  have hscalar : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have hre : typeI A = ((1 / 2 : ℝ) ^ n) * (Matrix.trace (1 - A)).re := by
    unfold typeI
    rw [null_copies, Matrix.smul_mul, one_mul, Matrix.trace_smul]
    have hc : ((1 / 2 : ℂ) ^ n) = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hc, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hzre : (Matrix.trace (1 - A)).re = 0 := by
    rw [hre] at hα
    exact le_antisymm (nonpos_of_mul_nonpos_right hα hscalar) hs
  have hz : Matrix.trace (1 - A) = 0 := Complex.ext hzre hi
  exact (sub_eq_zero.mp (hA.2.trace_eq_zero_iff.mp hz)).symm

/-- The achievable second-kind probabilities under the source's first-kind tolerance. -/
def secondKindValues (n : ℕ) (ε : ℝ) : Set ℝ :=
  {p | ∃ A : CopyMatrix n, IsTest A ∧ typeI A ≤ ε ∧ typeII A = p}

/-- The optimum second-kind probability, interpreted as an attained minimum at zero tolerance. -/
noncomputable def bestSecondKind (n : ℕ) (ε : ℝ) : ℝ := sInf (secondKindValues n ε)

/-- At zero tolerance the attainable set is exactly the singleton containing one. -/
theorem zero_tolerance_values (n : ℕ) : secondKindValues n 0 = {1} := by
  ext p
  constructor
  · rintro ⟨A, hA, hα, hβ⟩
    rw [zero_typeI_forces_acceptance hA hα] at hβ
    exact Set.mem_singleton_iff.mpr (hβ.symm.trans (by simp [typeII, (copy_states_physical n).2.2.2]))
  · intro hp
    refine ⟨1, ⟨Matrix.PosSemidef.one, ?_⟩, ?_, ?_⟩
    · simpa using (Matrix.PosSemidef.zero : (0 : CopyMatrix n).PosSemidef)
    · simp [typeI]
    · rw [Set.mem_singleton_iff.mp hp]
      simp [typeII, (copy_states_physical n).2.2.2]

/-- Every copy number has the same attained optimal endpoint value. -/
theorem bestSecondKind_zero (n : ℕ) : bestSecondKind n 0 = 1 := by
  simp [bestSecondKind, zero_tolerance_values]

/-- The printed normalized log at zero tolerance is identically zero. -/
theorem normalized_log_zero (n : ℕ) : Real.log (bestSecondKind n 0) / (n : ℝ) = 0 := by
  simp [bestSecondKind_zero]

/-- The sequence in the printed zero-tolerance limit converges to zero. -/
theorem zero_tolerance_limit :
    Tendsto (fun n : ℕ => Real.log (bestSecondKind n 0) / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [normalized_log_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- Matrix relative entropy on positive diagonal states is computed from their diagonal logs. -/
private theorem relativeEntropy_diagonal (r s : Fin 2 → ℝ) :
    relativeEntropy (Matrix.diagonal fun i => (r i : ℂ)) (Matrix.diagonal fun i => (s i : ℂ)) =
      ∑ i, r i * (Real.log (r i) - Real.log (s i)) := by
  have hlog (d : Fin 2 → ℝ) :
      matrixLog (Matrix.diagonal fun i => (d i : ℂ)) =
        Matrix.diagonal (fun i => (Real.log (d i) : ℂ)) :=
    Matrix.cfc_diagonal (𝕜 := ℂ) d Real.log
  unfold relativeEntropy
  rw [hlog r, hlog s, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- The source relative entropy of the two concrete density operators is `log (4/3) / 2`. -/
theorem qubit_relative_entropy : relativeEntropy nullState altState = Real.log (4 / 3) / 2 := by
  have hr : nullState = Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) := by
    simp [nullState]
  have hs : altState = Matrix.diagonal (fun i : Fin 2 =>
      ((if i = 0 then 3 / 4 else 1 / 4 : ℝ) : ℂ)) := by
    unfold altState
    congr 1
    funext i
    split <;> simp
  rw [hr, hs, relativeEntropy_diagonal, Fin.sum_univ_two]
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp only [ite_true, ite_eq_right h]
  rw [← Real.log_div (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (3 / 4 : ℝ) ≠ 0),
    ← Real.log_div (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (1 / 4 : ℝ) ≠ 0),
    ← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
  have hratio : ((1 / 2 : ℝ) / (3 / 4)) * ((1 / 2) / (1 / 4)) = 4 / 3 := by norm_num
  rw [hratio]
  ring

/-- The two density operators have positive quantum relative entropy. -/
theorem qubit_relative_entropy_pos : 0 < relativeEntropy nullState altState := by
  rw [qubit_relative_entropy]
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

/-- The zero-tolerance instance of the printed limit fails for this full-rank pair. -/
theorem printed_zero_tolerance_limit_false :
    ¬ Tendsto (fun n : ℕ => Real.log (bestSecondKind n 0) / (n : ℝ)) atTop
      (𝓝 (- relativeEntropy nullState altState)) := by
  intro h
  have hzero : -relativeEntropy nullState altState = 0 := tendsto_nhds_unique h zero_tolerance_limit
  exact (neg_ne_zero.mpr qubit_relative_entropy_pos.ne') hzero

end Qatlib.Papers.SteinStrong99.MainResults
