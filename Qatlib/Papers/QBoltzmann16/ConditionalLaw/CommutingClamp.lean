/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QBoltzmann16.MainResults.BoltzmannDefs
import Qatlib.Papers.QHamDescent23.MainResults.Subspace

@[expose] public section

/-!
# Conditional Gibbs law on an invariant sector

[AminEtAl2018], Eqs. (41)–(44) in the fixed preprint, identify conditioning
with clamping when the input projection commutes with the Hamiltonian. We
use compression along the sector isometry to define the clamped Hamiltonian.
This treats a sharp sector directly, without taking a logarithm of the
singular projection. Noncommuting clamping is outside the result.

<https://arxiv.org/pdf/1601.02036v1#page=5>
-/

namespace Qatlib.Papers.QBoltzmann16.ConditionalLaw

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QBoltzmann16.MainResults
open Qatlib.Papers.QHamDescent23.MainResults.Subspace (exp_intertwine)

set_option autoImplicit false
set_option warningAsError true

/-- The Gibbs operator compresses exactly to a sector that is invariant under the
Hamiltonian. -/
theorem commuting_clamp_exponential {D E : ℕ} (H : Operator D)
    (V : Matrix (Fin D) (Fin E) ℂ) (hV : Vᴴ * V = 1)
    (hcomm : Commute H (V * Vᴴ)) :
    Vᴴ * (exp (-H) * V) = exp (-clampHamiltonian V H) := by
  have hPV : (V * Vᴴ) * V = V := by
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hHV : H * V = V * clampHamiltonian V H := by
    calc
      _ = H * ((V * Vᴴ) * V) := by rw [hPV]
      _ = ((V * Vᴴ) * H) * V := by rw [← Matrix.mul_assoc, hcomm.eq]
      _ = _ := by simp only [clampHamiltonian, Matrix.mul_assoc]
  have hinter : (-H) * V = V * (-clampHamiltonian V H) := by
    rw [Matrix.neg_mul, Matrix.mul_neg, hHV]
  rw [exp_intertwine _ _ _ hinter, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- The invariant sector has positive Gibbs probability, and its conditional outcome
probabilities equal the Gibbs law of the compressed Hamiltonian. -/
theorem commuting_clamp_probability {D E : ℕ} (H : Operator D)
    (V : Matrix (Fin D) (Fin E) ℂ) (L : Operator E)
    (hD : 0 < D) (hE : 0 < E) (hH : H.IsHermitian)
    (hV : Vᴴ * V = 1) (hcomm : Commute H (V * Vᴴ)) :
    0 < marginalizedProbability D H (V * Vᴴ) ∧
      marginalizedProbability D H (V * L * Vᴴ) / marginalizedProbability D H (V * Vᴴ) =
        conditionalProbability E (clampHamiltonian V H) L := by
  have hexp := commuting_clamp_exponential H V hV hcomm
  have htrace (B : Operator E) :
      Matrix.trace ((V * B * Vᴴ) * exp (-H)) =
        Matrix.trace (B * exp (-clampHamiltonian V H)) := by
    calc
      _ = Matrix.trace (V * (B * (Vᴴ * exp (-H)))) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((B * (Vᴴ * exp (-H))) * V) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc, hexp]
  have hsector :
      Matrix.trace ((V * Vᴴ) * exp (-H)) = Matrix.trace (exp (-clampHamiltonian V H)) := by
    simpa only [Matrix.mul_one, Matrix.one_mul] using htrace (1 : Operator E)
  have hz := gibbsPartition_pos D H hD hH
  have hzSector := gibbsPartition_pos E _ hE (clamp_hermitian V H hH)
  unfold conditionalProbability marginalizedProbability
  rw [htrace, hsector]
  exact ⟨div_pos hzSector hz, div_div_div_cancel_right₀ hz.ne' _ _⟩

end Qatlib.Papers.QBoltzmann16.ConditionalLaw
