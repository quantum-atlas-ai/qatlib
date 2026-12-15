/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The spectrum of a Pauli mixture

[PauliChen21], Eq. (2)
([arXiv:2108.08488v2](https://arxiv.org/abs/2108.08488v2)).
A mixture of Pauli conjugations acts diagonally on the Pauli words.
Its eigenvalues are the symplectic Walsh coefficients of the error
distribution. The proof uses actual Pauli matrices on the quantum register.
The signed single-Pauli code of Appendix B.1 then admits unique decoding
when all nonidentity eigenvalues are estimated within half a unit.
-/

@[expose] public section

open scoped BigOperators Matrix
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.PauliChen21.ChannelSpectrum

/-- The commutation character of two phase-free Pauli words. -/
def commutationSign {n : ℕ} (a b : PauliWord n) : ℂ :=
  (-1 : ℂ) ^ (symplecticForm (symplecticX a, symplecticZ a)
    (symplecticX b, symplecticZ b)).val

/-- The action of a Pauli channel given its classical error weights. A
nonnegative normalized weight function gives the physical mixture. -/
noncomputable def pauliMixture {n : ℕ} (p : PauliWord n → ℝ)
    (ρ : Matrix (Reg n) (Reg n) ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  ∑ a, (p a : ℂ) • (pauliWordOp n a * ρ * pauliWordOp n a)

/-- The symplectic Walsh coefficient at the queried Pauli word. -/
noncomputable def pauliEigenvalue {n : ℕ} (p : PauliWord n → ℝ) (b : PauliWord n) : ℂ :=
  ∑ a, (p a : ℂ) * commutationSign a b

/-- A single error conjugation contributes the commutation sign to the
eigenvalue of the queried Pauli. -/
theorem pauli_conjugation {n : ℕ} (a b : PauliWord n) :
    pauliWordOp n a * pauliWordOp n b * pauliWordOp n a =
      commutationSign a b • pauliWordOp n b := by
  have ha := Matrix.mem_unitaryGroup_iff'.mp (pauliWordOp_unitary n a)
  rw [Matrix.star_eq_conjTranspose, pauliWordOp_herm] at ha
  rw [pauliWordOp_symplectic, Matrix.smul_mul, Matrix.mul_assoc, ha, Matrix.mul_one]
  rfl

/-- Pauli words diagonalize the mixture, with eigenvalues given by the
signed average of the error weights as in Eq. (2). -/
theorem pauli_mixture_on_word {n : ℕ} (p : PauliWord n → ℝ) (b : PauliWord n) :
    pauliMixture p (pauliWordOp n b) = pauliEigenvalue p b • pauliWordOp n b := by
  simp only [pauliMixture, pauli_conjugation, smul_smul, pauliEigenvalue, Finset.sum_smul]

/-- The signed codeword of Eq. (B2) on nonidentity Pauli labels, with the
always-one coordinate omitted. -/
noncomputable def signedCodeword {ι : Type*} [DecidableEq ι] (a : ι) (s : Bool)
    (i : ι) : ℝ :=
  if i = a then if s then 1 else -1 else 0

/-- Distinct label/sign pairs cannot both explain the same eigenvalue
estimate to strict error less than a half in every coordinate. -/
theorem signed_codeword_unique {ι : Type*} [DecidableEq ι] (est : ι → ℝ)
    {a b : ι} {s t : Bool}
    (ha : ∀ i, |est i - signedCodeword a s i| < 1 / 2)
    (hb : ∀ i, |est i - signedCodeword b t i| < 1 / 2) :
    a = b ∧ s = t := by
  have hnear : |signedCodeword a s a - signedCodeword b t a| < 1 := by
    calc
      _ = |(signedCodeword a s a - est a) + (est a - signedCodeword b t a)| := by
        congr 1
        abel
      _ ≤ |signedCodeword a s a - est a| + |est a - signedCodeword b t a| := abs_add_le _ _
      _ < _ := by
        rw [abs_sub_comm (signedCodeword a s a) (est a)]
        linarith [ha a, hb a]
  have hab : a = b := by
    by_contra h
    cases s <;> norm_num [signedCodeword, h] at hnear
  subst b
  refine ⟨rfl, ?_⟩
  cases s <;> cases t <;> first | rfl | norm_num [signedCodeword] at hnear

end Qatlib.Papers.PauliChen21.ChannelSpectrum
