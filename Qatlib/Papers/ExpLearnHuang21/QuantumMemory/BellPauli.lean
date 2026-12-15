/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.HHLManyBody22.HomOverlap.BornReadout
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliAlgebra.CliffordStabilizerCoreDefs

/-!
# Two-copy Bell signs for Pauli queries

[ExpLearnHuang21], Appendix D.2, Eqs. (D1)–(D6). Readout applies CNOT and a
Hadamard to each pair and records two bits. A later Pauli query assigns a sign
to each recorded pair. The sign-weighted matrix elements of this circuit pull
back to the queried Pauli operator on both copies, even for entangled inputs
within each copy.
-/

@[expose] public section

namespace Qatlib.Papers.ExpLearnHuang21

open Qatlib.Papers.HHLManyBody22.HomOverlap
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Foundations.PureStateMath

/-- The two output bits of the CNOT/Hadamard Bell analyzer determine the
eigenvalue of the doubled Pauli letter (the Y eigenvalue carries a minus sign). -/
def bellPauliSign : Pauli1 → Bool × Bool → ℝ
  | .I, _ => 1
  | .X, z => if z.1 then -1 else 1
  | .Z, z => if z.2 then -1 else 1
  | .Y, z => if z.1 = z.2 then -1 else 1

/-- Pulling the sign of a Bell record through the implemented two-qubit analyzer
gives the matrix element of the queried Pauli on each copy. -/
theorem bell_sign_pullback (p : Pauli1) (x y : Bool × Bool) :
    ((∑ z, homBell z x * bellPauliSign p z * homBell z y : ℝ) : ℂ) =
      pauli1Matrix p (boolEquivFin2 x.1) (boolEquivFin2 y.1) *
      pauli1Matrix p (boolEquivFin2 x.2) (boolEquivFin2 y.2) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases p <;> cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, homBell_entry, homHadamard,
      bellPauliSign, div_eq_mul_inv, hom_inv_sqrt_two_sq, boolEquivFin2, pauli1Matrix,
      pauliX, pauliY, pauliZ, Matrix.one_apply, Complex.I_mul_I]

/-- The n-qubit readout is a tensor product across pairs. Summing the signed
Born kernel factorizes over all pairs and gives two full Pauli-word entries. -/
theorem bell_word_pullback {n : ℕ} (p : PauliWord n) (x y u v : Reg n) :
    ((∑ z : Fin n → Bool × Bool, ∏ i, homBell (z i) (x i, u i) *
      bellPauliSign (p i) (z i) * homBell (z i) (y i, v i) : ℝ) : ℂ) =
      pauliWordOp n p x y * pauliWordOp n p u v := by
  rw [← Fintype.prod_sum (fun i : Fin n => fun z : Bool × Bool =>
    homBell z (x i, u i) * bellPauliSign (p i) z * homBell z (y i, v i)), Complex.ofReal_prod]
  simp_rw [bell_sign_pullback]
  rw [Finset.prod_mul_distrib]
  rfl

open Matrix
open scoped Kronecker

/-- The tensor Bell analyzer, with input columns arranged as two ordinary
n-qubit registers and output rows indexed by the n recorded bit pairs. -/
noncomputable def pairedAnalyzer (n : ℕ) : Matrix (HomBits n) (Reg n × Reg n) ℂ :=
  (homTensor n).submatrix id (homPairEquiv n).symm

/-- The measured diagonal sign observable, conjugated back through the circuit,
is exactly the doubled queried Pauli operator on the input registers. -/
theorem measured_pauli_operator {n : ℕ} (p : PauliWord n) :
    (pairedAnalyzer n)ᴴ * diagonal (fun z : HomBits n => ((∏ i, bellPauliSign (p i) (z i) : ℝ) : ℂ)) *
      pairedAnalyzer n = (pauliWordOp n p) ⊗ₖ (pauliWordOp n p) := by
  have hpair (a b : Reg n) (i : Fin n) : (homPairEquiv n).symm (a,b) i = (a i,b i) := rfl
  ext ⟨x,u⟩ ⟨y,v⟩
  simp only [mul_apply, conjTranspose_apply, pairedAnalyzer, submatrix_apply, id_eq,
    homTensor, Complex.star_def, Complex.conj_ofReal, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    kronecker_apply, homTensorReal, hpair]
  simpa only [Finset.prod_mul_distrib] using! bell_word_pullback p x y u v

/-- Equation (D6) for any density matrix, including mixed or entangled states
within a copy: the sign expectation is the square of the one-copy Pauli trace.
The matrix identity holds without positivity or normalization. -/
theorem two_copy_born_moment {n : ℕ} (p : PauliWord n) (ρ : Matrix (Reg n) (Reg n) ℂ) :
    (diagonal (fun z : HomBits n => ((∏ i, bellPauliSign (p i) (z i) : ℝ) : ℂ)) *
      (pairedAnalyzer n * (ρ ⊗ₖ ρ) * (pairedAnalyzer n)ᴴ)).trace =
      (pauliWordOp n p * ρ).trace ^ 2 := by
  let D := diagonal (fun z : HomBits n => ((∏ i, bellPauliSign (p i) (z i) : ℝ) : ℂ))
  let B := pairedAnalyzer n
  change (D * (B * (ρ ⊗ₖ ρ) * Bᴴ)).trace = _
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  change (((pairedAnalyzer n)ᴴ * D * pairedAnalyzer n) * (ρ ⊗ₖ ρ)).trace = _
  rw [show (pairedAnalyzer n)ᴴ * D * pairedAnalyzer n = _ from measured_pauli_operator p,
    ← mul_kronecker_mul, trace_kronecker, pow_two]

/-- For a Hermitian state matrix the measured moment is the squared magnitude
of the possibly signed one-copy expectation in Eq. (D6). -/
theorem bell_magnitude_moment {n : ℕ} (p : PauliWord n) (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.IsHermitian) :
    (diagonal (fun z : HomBits n => ((∏ i, bellPauliSign (p i) (z i) : ℝ) : ℂ)) *
      (pairedAnalyzer n * (ρ ⊗ₖ ρ) * (pairedAnalyzer n)ᴴ)).trace =
      ((‖(pauliWordOp n p * ρ).trace‖ ^ 2 : ℝ) : ℂ) := by
  have letter (a : Pauli1) : (pauli1Matrix a).IsHermitian := by
    ext i j
    cases a <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, pauli1Matrix, pauliX, pauliY, pauliZ]
  have word : (pauliWordOp n p).IsHermitian := by
    ext x y
    simp only [conjTranspose_apply, pauliWordOp, ← starRingEnd_apply, map_prod]
    exact Finset.prod_congr rfl fun i _ => (letter (p i)).apply _ _
  have realTrace : star (pauliWordOp n p * ρ).trace = (pauliWordOp n p * ρ).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hρ.eq, word.eq, trace_mul_comm]
  rw [two_copy_born_moment, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
    ← Complex.star_def, realTrace, pow_two]

/-- Storing every raw record from N rounds on n qubits requires exactly
2nN binary digits when all possible outcome sequences must be representable. -/
theorem raw_record_count (n rounds : ℕ) :
    Fintype.card (Fin rounds → HomBits n) = 2 ^ (2 * n * rounds) := by
  rw [Fintype.card_fun, Fintype.card_fin, hom_measured_card, ← pow_mul]

end Qatlib.Papers.ExpLearnHuang21
