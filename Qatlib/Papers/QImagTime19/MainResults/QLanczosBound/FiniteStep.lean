/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.KrylovSpace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A finite-step boundary for the QLanczos comparison

The limit on p. 5 of arXiv:1901.07653v3 does not assert equality
at every small nonzero step. Use two retained columns in a four-level
register with three distinct energies and a uniform initial state.
One second difference separates the finite trial spaces at every
nonzero step, however small.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.FiniteStep

open Matrix
open scoped Matrix.Norms.L2Operator
open KrylovSpace Trajectory Pencil EvenTable

/-- Real energies on the four computational addresses of a two-qubit system. -/
def energy : Fin 4 → ℝ := ![0,1/2,1,1]

/-- A Hermitian Hamiltonian of norm at most one. -/
def H : Matrix (Fin 4) (Fin 4) ℂ := diagonal fun i => (energy i : ℂ)

/-- The uniform superposition on four addresses. -/
def seed : State (Fin 4) := WithLp.toLp 2 fun _ => (1/2:ℂ)

/-- The concrete choices meet Hermiticity, the norm bound and normalization. -/
theorem admissible : H.IsHermitian ∧ ‖H‖ ≤ 1 ∧ ‖seed‖ = 1 := by
  refine ⟨?_,?_,?_⟩
  · rw [H,Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  · rw [H,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
    intro i
    fin_cases i <;> norm_num [energy]
  · have hs : ‖seed‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      norm_num [seed]
    nlinarith [norm_nonneg seed]

private theorem two_powers {x : State (Fin 4)} (h : x ∈ space H seed 1) :
    x 0 + x 2 = 2*x 1 := by
  obtain ⟨c,rfl⟩ := trial_iff.mp h
  have h₀ : powers H seed 1 0 = seed := power_zero _ _
  have h₁ : powers H seed 1 1 = act H seed := by
    change power H seed 1 = _
    rw [power,pow_one,ham_apply]
  rw [synthesize,Fin.sum_univ_two,h₀,h₁]
  norm_num [act,H,seed,mulVec_diagonal,energy]
  ring

private theorem time_amplitude (τ : ℝ) (i : Fin 4) :
    raw H τ seed 2 i = (Real.exp (-(2*τ) * energy i) : ℂ) * (1/2:ℂ) := by
  rw [raw,FilterScale.filterOp,H,← diagonal_smul,Matrix.exp_diagonal]
  simp only [act,PiLp.coe_continuousLinearEquiv,PiLp.coe_symm_continuousLinearEquiv,
    mulVec_diagonal,Pi.coe_exp,Pi.smul_apply,Nat.cast_ofNat,Complex.real_smul,
    ← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,Complex.ofReal_mul]
  rfl

/-- The raw column at time 2τ does not belong to the span of the initial
state and H applied once. The obstruction is (1−exp(−τ))². -/
theorem outside {τ : ℝ} (ht : τ ≠ 0) : raw H τ seed 2 ∉ space H seed 1 := by
  intro h
  have he := two_powers h
  rw [time_amplitude,time_amplitude,time_amplitude] at he
  have h₀ : -(2*τ) * energy 0 = 0 := by simp [energy]
  have h₁ : -(2*τ) * energy 1 = -τ := by norm_num [energy]; ring
  have h₂ : -(2*τ) * energy 2 = -τ + -τ := by norm_num [energy]; ring
  rw [h₀,h₁,h₂,Real.exp_zero,Real.exp_add,Complex.ofReal_mul,Complex.ofReal_one] at he
  have hz : ((Real.exp (-τ) : ℂ) - 1)^2 = 0 := by
    calc
      _ = 2 * (1 * (1/2 : ℂ) + (Real.exp (-τ) : ℂ) * Real.exp (-τ) * (1/2:ℂ) -
          2 * ((Real.exp (-τ) : ℂ) * (1/2:ℂ))) := by ring
      _ = 0 := by rw [he,sub_self,mul_zero]
  have heq : Real.exp (-τ) = Real.exp 0 := by
    rw [Real.exp_zero]
    exact Complex.ofReal_inj.mp ((sub_eq_zero.mp (sq_eq_zero_iff.mp hz)).trans
      Complex.ofReal_one.symm)
  exact ht (neg_eq_zero.mp (Real.exp_injective heq))

/-- No punctured interval of exact equality exists in this example.
The statement uses the same normalized columns as the physical pencil. -/
theorem distinct {τ : ℝ} (ht : τ ≠ 0) : trialSpace (columns H τ seed 1) ≠ space H seed 1 := by
  intro h
  have hx : seed ≠ 0 := norm_ne_zero_iff.mp (admissible.2.2.trans_ne one_ne_zero)
  rw [same_space H τ hx] at h
  apply outside ht
  rw [← h]
  exact mem_trial (rawColumns H τ seed 1) 1

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.FiniteStep
