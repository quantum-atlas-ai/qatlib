/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalPauli.Lift
public import Qatlib.Papers.LindbladSim16.MainResults.LocalPauli.Norm

@[expose] public section

/-!
# Combining duplicate Pauli labels without increasing coefficient mass
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalPauli

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.PauliClifford.PauliBasis
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped Classical

variable {D n k m p q r : ℕ} {S : Finset (Fin n)} {A B : Operator D}
  {v : Fin D ≃ Reg n}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- Sum the coefficients of all inputs at the same ambient address. -/
def collect (f : I → J) (c : I → ℂ) (j : J) := ∑ i, if f i=j then c i else 0

theorem collect_sum (f : I → J) (c : I → ℂ) (U : J → Operator D) :
    (∑ j, collect f c j • U j) = ∑ i, c i • U (f i) := by
  simp only [collect,Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [ite_smul]

theorem collect_mass (f : I → J) (c : I → ℂ) :
    coefficientMass (collect f c) ≤ coefficientMass c := by
  rw [coefficientMass,coefficientMass]
  refine (Finset.sum_le_sum fun j _ =>
    norm_sum_le (Finset.univ : Finset I) (fun i => if f i=j then c i else 0)).trans_eq ?_
  rw [Finset.sum_comm]
  simp [apply_ite norm]

/-- A k-local operator can have an arbitrary complex support matrix.
The off-support wires carry exactly the identity. -/
def Supported (v : Fin D ≃ Reg n) (k : ℕ) (A : Operator D) :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ TensorLocalOn S (A.submatrix v.symm v.symm)

theorem on_support (v : Fin D ≃ Reg n) (hk : S.card ≤ k)
    (M : Matrix (Reg S.card) (Reg S.card) ℂ) :
    ∑ w, pauliCoefficient M w • gate v (encode hk w) =
      (partitionLift (split S) M).submatrix v v := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,gate,Matrix.submatrix_apply,lifted hk,
    partitionLift_apply]
  by_cases he : outside S (v i) = outside S (v j)
  · simp only [he,ite_true]
    have hm := congrArg (fun N : Matrix (Reg S.card) (Reg S.card) ℂ =>
      N (mask S (v i)) (mask S (v j))) (word_expansion M)
    simp only [Matrix.sum_apply,Matrix.smul_apply] at hm
    exact hm.symm
  · simp [he]

/-- Reuse the same padded alphabet at every support. The mass is
controlled by the true operator norm, independent of the ambient width. -/
theorem expansion (h : Supported v k A) :
    ∃ c : Address n k → ℂ,
      (∑ a, c a • gate v a) = A ∧ coefficientMass c ≤ (4:ℝ)^k*‖A‖ := by
  obtain ⟨S,hk,M,he⟩ := h
  refine ⟨collect (encode hk) (pauliCoefficient M),?_,?_⟩
  · rw [collect_sum,on_support,←he]
    ext i j
    simp
  · refine (collect_mass _ _).trans ((coefficient_mass M).trans ?_)
    rw [support_norm he]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (norm_nonneg _)

end Qatlib.Papers.LindbladSim16.MainResults.LocalPauli
