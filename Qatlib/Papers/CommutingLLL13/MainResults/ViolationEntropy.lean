/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Entropy.Entanglement.Separability.EntanglementLOCC

@[expose] public section

/-!
# Entropy of a projective violation branch

[Sattath and Arad, Section 2](https://arxiv.org/abs/1310.7766v1) use a
rank bound for the local state conditioned on the violating outcome.
The explicit six-wire branch below distinguishes its entropy from its
entropy loss relative to the maximally mixed register.
-/

set_option autoImplicit false

namespace Qatlib.Papers.CommutingLLL13.MainResults

open Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC
open Qatlib.Concepts.QuantumEntropy.EntropyCalculus (entropy)

/-- Basis labels for the rank-sixteen accept space and its complement. -/
abbrev LocalBasis := Fin 16 ⊕ Fin 48

/-- The sixteen accepted labels have uniform weight after the violation measurement. -/
noncomputable def violatedSpectrum : LocalBasis → ℝ
  | .inl _ => 1/16
  | .inr _ => 0

/-- The normalized violating branch, with a rank-sixteen support on six wires. -/
noncomputable def violatedDensity :=
  diagonalDensity violatedSpectrum (by intro i; cases i <;> norm_num [violatedSpectrum]) (by
    rw [Fintype.sum_sum_type]
    norm_num [violatedSpectrum])

/-- The projective violation outcome selects the first summand of the local basis. -/
def violationProjector : Matrix LocalBasis LocalBasis ℂ :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => 0))

/-- Projecting the fully mixed six-wire register gives the displayed diagonal
state after multiplying by the inverse of the outcome probability, which is four. -/
theorem violated_density_projector :
    violatedDensity.1 = (4 : ℂ) •
      (violationProjector * ((1/64 : ℂ) • (1 : Matrix LocalBasis LocalBasis ℂ)) * violationProjector) := by
  classical
  change Matrix.diagonal (fun i => (violatedSpectrum i : ℂ)) = _
  rw [Matrix.mul_smul, mul_one, smul_mul_assoc, violationProjector, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    cases i <;> norm_num [violatedSpectrum]
  · simp [h]

/-- The branch entropy is four bits. In particular it exceeds the printed
local upper bound of two bits for k=6 and r=16 in Section 2. -/
theorem violated_entropy_witness :
    entropy violatedDensity = 4 * Real.log 2 ∧
      (6 * Real.log 2 - Real.log 16) < entropy violatedDensity := by
  have hexact : entropy violatedDensity = 4 * Real.log 2 := by
    rw [violatedDensity, entropy_diagonal]
    rw [Fintype.sum_sum_type]
    simp [violatedSpectrum, Real.negMulLog]
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
  refine ⟨hexact, ?_⟩
  rw [hexact, show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
  have hz : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num at *
  linarith

end Qatlib.Papers.CommutingLLL13.MainResults
