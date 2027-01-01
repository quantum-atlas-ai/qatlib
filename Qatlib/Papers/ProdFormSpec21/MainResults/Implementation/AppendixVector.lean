/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpinEcho
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The dynamical phase in the vector limit on page four

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Appendix

open PhaseCircuit Filter Set
variable {C : ℝ}
open scoped Topology

/-- A fixed two-level Hamiltonian on the whole interpolation interval. -/
theorem constant_path (s : ℝ) : drive pauliZ pauliZ s = pauliZ := by simp [drive]

/-- Evolution on the positive line has unit overlap for every duration. -/
theorem fixed_line (t : ℝ) :
    act (HamiltonianEvolution pauliZ t) (computational 0) =
      phase (-t) • computational 0 ∧
    ‖⟪computational 0,act (HamiltonianEvolution pauliZ t) (computational 0)⟫_ℂ‖ = 1 := by
  have he := eigenphase (z_energies 0) t
  rw [show zEnergy 0=1 by rfl,mul_one] at he
  exact ⟨he,by rw [he,inner_smul_right,self_overlap (computational.orthonormal.1 _),
    mul_one,phase_norm]⟩

/-- Two arbitrarily late outputs separated by π are antipodal unit vectors. -/
theorem antipodes (t : ℝ) :
    dist (act (HamiltonianEvolution pauliZ t) (computational 0))
      (act (HamiltonianEvolution pauliZ (t+Real.pi)) (computational 0)) = 2 := by
  have hp : phase (-Real.pi) = -1 := by simp [phase_trig]
  rw [dist_eq_norm,(fixed_line t).1,(fixed_line (t+Real.pi)).1,
    neg_add,phase_add,hp,mul_neg_one,neg_smul,sub_neg_eq_add,← two_smul ℝ,
    norm_smul,norm_smul,phase_norm,(computational.orthonormal.1 0)]
  norm_num

/-- Even for this constant gapped path there is no limit in the stated vector space
unless a phase convention is imposed. -/
theorem no_vector_limit (v : EuclideanSpace ℂ (Fin 2)) :
    ¬ Tendsto (fun t => act (HamiltonianEvolution pauliZ t) (computational 0)) atTop
      (𝓝 v) := by
  intro h
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp h) 1 zero_lt_one)
  have h₁ := hT T le_rfl
  have h₂ := hT (T+Real.pi) (le_add_of_nonneg_right Real.pi_pos.le)
  rw [dist_comm] at h₂
  have hh := (dist_triangle _ v _).trans_lt (add_lt_add h₁ h₂)
  rw [antipodes] at hh
  norm_num at hh

end Appendix

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
