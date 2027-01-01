/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalPauli.Address
public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Bounds
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RelabelOperatorNorm

@[expose] public section

/-!
# Coefficient estimates in the operator norm of the original summands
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

open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.OperatorErrors.OperatorError

/-- The operator norm is unchanged by embedding the support matrix
and by renumbering the computational basis. -/
theorem support_norm {M : Matrix (Reg S.card) (Reg S.card) ℂ}
    (he : A.submatrix v.symm v.symm = partitionLift (split S) M) : ‖M‖ = ‖A‖ := by
  have hm : ‖partitionLift (split S) M‖ = ‖M‖ := by
    change ‖relabelGate (split S).symm (M ⊗ₖ (1 : Matrix (Outside n S) _ ℂ))‖ = _
    rw [l2_norm_relabelGate,l2_norm_kronecker,CStarRing.norm_one,mul_one]
  rw [←hm,←he]
  exact l2_norm_relabelGate v A

private theorem entry {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ I := EuclideanSpace.single j 1
  have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv I ℂ).symm (A *ᵥ e)) i).trans
    (Matrix.l2_opNorm_mulVec A e)
  simpa [e,PiLp.norm_single] using h

/-- Each normalized Pauli trace coefficient is at most the
operator norm of the support matrix, without a Hermitian premise. -/
theorem coefficient_bound (M : Matrix (Reg r) (Reg r) ℂ) (w : Fin r → Fin 4) :
    ‖pauliCoefficient M w‖ ≤ ‖M‖ := by
  have h : ‖pauliWord w*M‖ ≤ ‖M‖ :=
    (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg M) (l2_norm_unitary_le_one (word_unitary w)))
  have ht : ‖Matrix.trace (pauliWord w*M)‖ ≤ (2:ℝ)^r*‖M‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => (entry (pauliWord w*M) i i).trans h)).trans_eq ?_
    simp only [Reg,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [pauliCoefficient,norm_mul,norm_pow,norm_div,norm_one,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  rw [←mul_assoc,←mul_pow,one_div,inv_mul_cancel₀ (by norm_num),one_pow,one_mul]

theorem coefficient_mass (M : Matrix (Reg r) (Reg r) ℂ) :
    coefficientMass (pauliCoefficient M) ≤ (4:ℝ)^r*‖M‖ := by
  refine (Finset.sum_le_sum (s:=Finset.univ) fun w _ => coefficient_bound M w).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end Qatlib.Papers.LindbladSim16.MainResults.LocalPauli
