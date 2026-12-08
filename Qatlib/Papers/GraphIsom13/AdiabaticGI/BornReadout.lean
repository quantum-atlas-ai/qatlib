/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Qatlib.Papers.GraphIsom13.DiagonalModel.NativeSpectrum
public import Qatlib.Papers.GraphIsom13.CostLedger

@[expose] public section

/-!
# Born readout for the graph-isomorphism Hamiltonian

In [GaitanClark2014], Section III, each measured register is accepted exactly when
it has zero cost. This module proves soundness and the failure probability for
fresh executions, starting from the actual diagonal entries of the final
Hamiltonian. The bound uses measured energy and does not require a unique
zero-energy state.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GraphIsom13.AdiabaticGI

open scoped BigOperators Matrix
open Qatlib.Papers.GraphIsom13.GiCost
open Qatlib.Papers.GraphIsom13.BinaryEncoding
open Qatlib.Papers.GraphIsom13.DiagonalModel
open Qatlib.Papers.GraphIsom13.CostLedger

variable {N : ℕ} (G H : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Registers rejected by the zero-energy test. -/
noncomputable def rejected : Finset (Bits N) :=
  Finset.univ.filter fun b => bitCost G H b ≠ 0

/-- Exact Born probability of a single rejection for a normalized output vector. -/
noncomputable def rejectionMass (ψ : Bits N → ℂ) : ℝ :=
  ∑ b ∈ rejected G H, ‖ψ b‖ ^ 2

/-- Expected energy of the final diagonal Hamiltonian in the register state. -/
noncomputable def expectedEnergy (ψ : Bits N → ℂ) : ℝ :=
  ∑ b, ((bitHamiltonian G H) b b).re * ‖ψ b‖ ^ 2

/-- The integer-valued problem Hamiltonian has an energy of at least one at every
rejected outcome. Consequently its expected energy bounds the Born rejection
probability, even for a degenerate zero eigenspace. -/
theorem rejectionMass_le_energy (ψ : Bits N → ℂ) :
    rejectionMass G H ψ ≤ expectedEnergy G H ψ := by
  classical
  unfold rejectionMass rejected expectedEnergy
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro b _
  simp only [bitHamiltonian, Matrix.diagonal_apply_eq, Complex.natCast_re]
  by_cases hb : bitCost G H b = 0
  · simp [hb]
  · rw [ite_eq_left hb]
    have hpos : 1 ≤ bitCost G H b := Nat.pos_of_ne_zero hb
    have hcast : (1 : ℝ) ≤ bitCost G H b := by exact_mod_cast hpos
    nlinarith [mul_nonneg (sub_nonneg.mpr hcast) (sq_nonneg ‖ψ b‖)]

/-- Each accepted register encodes a relabeling that conjugates the adjacency
matrix of the first graph to the adjacency matrix of the second. -/
theorem accepted_register_witness (b : Bits N) (hb : bitCost G H b = 0) :
    ∃ π : Equiv.Perm (Fin N),
      sigmaMat (parseEquiv N b) = (π.permMatrix ℤ)ᵀ ∧
      H.adjMatrix ℤ = (π.permMatrix ℤ)ᵀ * G.adjMatrix ℤ * (π.permMatrix ℤ) :=
  gi_cop_witness G H (parseEquiv N b) hb

/-- On a negative instance, every normalized output is rejected with probability
one, regardless of the final dynamics. -/
theorem rejectionMass_of_not_iso (ψ : Bits N → ℂ)
    (hψ : ∑ b, ‖ψ b‖ ^ 2 = 1) (hGH : ¬ Nonempty (G ≃g H)) :
    rejectionMass G H ψ = 1 := by
  classical
  have hall : ∀ b : Bits N, bitCost G H b ≠ 0 :=
    fun b hb => hGH ((bitCost_zero_iff G H).mp ⟨b, hb⟩)
  simpa [rejectionMass, rejected, hall] using hψ

/-- The repeated readout accepts exactly when one of the measured registers has zero cost. -/
def acceptsAny {runs : ℕ} (result : Fin runs → Bits N) : Bool :=
  decide (∃ i, bitCost G H (result i) = 0)

/-- Rejection of an actual record agrees with membership in the joint failure event. -/
theorem acceptsAny_eq_false_iff {runs : ℕ} (result : Fin runs → Bits N) :
    acceptsAny G H result = false ↔
      result ∈ Fintype.piFinset (fun _ : Fin runs => rejected G H) := by
  simp [acceptsAny, rejected, Fintype.mem_piFinset]

/-- Joint rejection probability of fresh executions. The outcome space consists of
tuples of measured registers, with their product Born weights. -/
noncomputable def jointRejectionMass (ψ : Bits N → ℂ) (runs : ℕ) : ℝ :=
  ∑ result ∈ Fintype.piFinset (fun _ : Fin runs => rejected G H),
    ∏ i, ‖ψ (result i)‖ ^ 2

/-- Formula from Section III and Appendix A. The product measure counts exactly
the tuples for which every measured energy is positive. -/
theorem joint_rejection_exact (ψ : Bits N → ℂ) (runs : ℕ) :
    jointRejectionMass G H ψ runs = rejectionMass G H ψ ^ runs := by
  unfold jointRejectionMass rejectionMass
  exact (Finset.sum_pow' (rejected G H) (fun b : Bits N => ‖ψ b‖ ^ (2 : ℕ)) runs).symm

/-- If the final expected energy on a positive instance is at most ε, then
`runs` fresh executions fail with probability at most ε to that power. Their
Boolean readout budget comprises exactly `runs * numQubits N` measured bits. -/
theorem joint_rejection_le_of_energy (ψ : Bits N → ℂ) (runs : ℕ) (ε : ℝ)
    (hε : expectedEnergy G H ψ ≤ ε) :
    jointRejectionMass G H ψ runs ≤ ε ^ runs ∧
      Fintype.card (Fin runs × Fin (N * encBits N)) = runs * numQubits N := by
  constructor
  · rw [joint_rejection_exact]
    apply pow_le_pow_left₀
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact (rejectionMass_le_energy G H ψ).trans hε
  · simp [numQubits]

/-- The source confidence bound expressed as a logarithmic condition on the run
count. Here `δ` is the desired upper bound on the final failure probability. -/
theorem joint_rejection_le_confidence (ψ : Bits N → ℂ) (runs : ℕ) (ε δ : ℝ)
    (henergy : expectedEnergy G H ψ ≤ ε) (hε : 0 < ε) (he : ε < 1)
    (hδ : 0 < δ) (hruns : Real.log δ / Real.log ε ≤ (runs : ℝ)) :
    jointRejectionMass G H ψ runs ≤ δ := by
  have hlog := (div_le_iff_of_neg (Real.log_neg hε he)).mp hruns
  calc
    jointRejectionMass G H ψ runs ≤ ε ^ runs :=
      (joint_rejection_le_of_energy G H ψ runs ε henergy).1
    _ = Real.exp ((runs : ℝ) * Real.log ε) := by rw [Real.exp_nat_mul, Real.exp_log hε]
    _ ≤ δ := by
      calc
        _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hlog
        _ = δ := Real.exp_log hδ

end Qatlib.Papers.GraphIsom13.AdiabaticGI
