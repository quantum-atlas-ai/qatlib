/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalLists.Printed
public import Qatlib.Papers.LindbladSim16.MainResults.JumpFactor.Mass

@[expose] public section

/-!
# The local specification and its norm in Eqs. (9) and (10)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalLists

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Printed)
open Qatlib.Papers.LindbladSim16.MainResults.LocalPauli
  (Supported dictionary width combine represent)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

variable {D n k m p q r : ℕ} {v : Fin D ≃ Reg n}

/-- A local specification, with no given Pauli decomposition and
no bound on either input length. Only the total Hamiltonian needs
to be Hermitian. Supports can differ between all the terms. -/
structure Data (v : Fin D ≃ Reg n) (k p m : ℕ) where
  /-- The p individual operators in the sum (9). -/
  energy : Fin p → Operator D
  /-- The sum is the Hamiltonian of the actual evolution. -/
  hermitian : (∑ j, energy j).IsHermitian
  /-- All m original Lindblad operators. -/
  jump : Fin m → Operator D
  /-- Each Hamiltonian summand acts on at most k qubits. -/
  local_energy : ∀ j, Supported v k (energy j)
  /-- Each jump separately acts on at most k qubits. -/
  local_jump : ∀ j, Supported v k (jump j)

namespace Data

variable (L : Data v k p m)

def spec : Spec D m := ⟨∑ j, L.energy j,L.hermitian,L.jump⟩

/-- The local norm from Eq. (10), before any collection of terms. -/
def size := (∑ j, ‖L.energy j‖) + ∑ j, ‖L.jump j‖^2

theorem size_nonneg : 0 ≤ L.size :=
  add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem energy_row :
    ∃ c : Fin (width n k) → ℂ, combine (dictionary v k) c = L.spec.ham ∧
      coefficientMass c ≤ (4:ℝ)^k * ∑ j, ‖L.energy j‖ :=
  LocalPauli.aggregate L.energy L.local_energy

theorem jump_rows :
    ∃ C : Matrix (Fin m) (Fin (width n k)) ℂ,
      JumpFactor.jumps (dictionary v k) C = L.jump ∧
      JumpFactor.mass C ≤ ((4:ℝ)^k)^2 * ∑ j, ‖L.jump j‖^2 := by
  choose c hc hb using fun j => represent (L.local_jump j)
  refine ⟨Matrix.of c,funext hc,?_⟩
  rw [JumpFactor.mass,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    (pow_le_pow_left₀ (coefficientMass_nonneg _) (hb j) 2).trans_eq (mul_pow _ _ _)

/-- After one Gram factorization the jump count depends only on
the support bound and system width. The gain map stays exact. -/
theorem reduced_jumps :
    ∃ R : Matrix (Fin (width n k)) (Fin (width n k)) ℂ,
      gain (JumpFactor.jumps (dictionary v k) R) = gain L.jump ∧
      JumpFactor.mass R ≤ width n k * (((4:ℝ)^k)^2 * ∑ j, ‖L.jump j‖^2) := by
  obtain ⟨C,hc,hb⟩ := L.jump_rows
  obtain ⟨R,hr,ha⟩ := JumpFactor.replace (dictionary v k) C
  rw [hc] at hr
  exact ⟨R,hr,ha.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))⟩

end Data

end Qatlib.Papers.LindbladSim16.MainResults.LocalLists
