/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.Hierarchy
public import Qatlib.Papers.SwitchAdiab12.MainResults.SwitchingEnds
public import Qatlib.Papers.SwitchAdiab12.MainResults.PhysicalSystem

@[expose] public section

/-!
# Cancellation in the truncated adiabatic series

For the same ordered propagator and coefficients in
[ElgartHagedorn2012SwitchAdiab, (II.6)], the finite sum obeys the exact
Heisenberg equation with a single residual term at the last retained order.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

open Evolution Finset

/-- The finite adiabatic projection sum through order N with inverse powers of τ. -/
def truncation (τ : ℝ) (N : ℕ) (s : ℝ) : (E →L[ℂ] E) :=
  ∑ j ∈ range (N + 1), (τ⁻¹) ^ j • A.B j s

/-- For a switching Hamiltonian, every truncation starts at the same full projection. -/
theorem truncation_initial (hs : Function.support (deriv A.H) ⊆ Icc (0 : ℝ) 1)
    (τ : ℝ) (N : ℕ) : A.truncation τ N 0 = A.P 0 := by
  unfold truncation
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    have he : A.B j 0 = 0 := by
      simpa using A.flat hs j 0 (by omega) 0 (Or.inl le_rfl)
    rw [he, smul_zero]
  · simp

private theorem generator_succ (τ s : ℝ) (n : ℕ) :
    generator A.H τ s * A.B (n + 1) s - A.B (n + 1) s * generator A.H τ s =
      τ • deriv (A.B n) s := by
  rw [generator, smul_mul_assoc, mul_smul_comm, ← smul_sub, A.commutator, smul_smul]
  have he : -Complex.I * (τ : ℂ) * Complex.I = τ := by
    rw [neg_mul, neg_mul, mul_comm Complex.I, mul_assoc, Complex.I_mul_I]
    ring
  rw [he, Complex.coe_smul]

private theorem generator_zero (τ s : ℝ) :
    generator A.H τ s * A.B 0 s - A.B 0 s * generator A.H τ s = 0 := by
  rw [generator, smul_mul_assoc, mul_smul_comm, ← smul_sub, A.commutator_zero, smul_zero]

private theorem telescope {τ : ℝ} (hτ : τ ≠ 0) (N : ℕ) (s : ℝ) :
    generator A.H τ s * A.truncation τ N s - A.truncation τ N s * generator A.H τ s =
      ∑ j ∈ range N, (τ⁻¹) ^ j • deriv (A.B j) s := by
  unfold truncation
  rw [mul_sum, sum_mul, ← sum_sub_distrib, sum_range_succ']
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, A.generator_zero,
    smul_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [A.generator_succ, smul_smul, pow_succ, mul_assoc, inv_mul_cancel₀ hτ, mul_one]

/-- Differentiation of the truncation leaves just τ⁻ᴺ times the last
coefficient derivative after subtracting the generator commutator. -/
theorem truncation_derivative {τ : ℝ} (hτ : τ ≠ 0) (N : ℕ) (s : ℝ) :
    HasDerivAt (A.truncation τ N)
      ((generator A.H τ s * A.truncation τ N s - A.truncation τ N s * generator A.H τ s) +
      (τ⁻¹) ^ N • deriv (A.B N) s) s := by
  have hd (j : ℕ) : HasDerivAt (A.B j) (deriv (A.B j) s) s :=
    (((A.smooth_B j).differentiable (by simp)) s).hasDerivAt
  rw [A.telescope hτ, ← sum_range_succ (fun j => (τ⁻¹) ^ j • deriv (A.B j) s) N]
  exact HasDerivAt.fun_sum (A := fun j t => (τ⁻¹) ^ j • A.B j t)
    (u := range (N + 1)) fun j _ => (hd j).const_smul ((τ⁻¹) ^ j)

/-- Exact finite expansion (II.6) for the transported spectral projection.
Its only remainder is the time integral of the transported top derivative,
with the negative sign and inverse time power shown in the paper. -/
theorem equation_II_6 (hs : Function.support (deriv A.H) ⊆ Icc (0 : ℝ) 1)
    {τ : ℝ} (hτ : τ ≠ 0) (N : ℕ) (s : ℝ) :
    transport A.H τ (A.P 0) s = A.truncation τ N s - (τ⁻¹) ^ N •
      ∫ r in (0 : ℝ)..s, propagator A.H τ s r * deriv (A.B N) r * propagator A.H τ r s := by
  have hc := (contDiff_infty_iff_deriv.mp (A.smooth_B N)).2.continuous
  have hr := duhamel A.smooth.continuous (fun t => (A.isolated t).hermitian) τ
    (F := A.truncation τ N) (G := fun t => (τ⁻¹) ^ N • deriv (A.B N) t)
    (hc.const_smul ((τ⁻¹) ^ N)) (A.truncation_derivative hτ N) s
  rw [A.truncation_initial hs] at hr
  simp only [mul_smul_comm, smul_mul_assoc, intervalIntegral.integral_smul] at hr
  rw [← hr]
  abel

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
