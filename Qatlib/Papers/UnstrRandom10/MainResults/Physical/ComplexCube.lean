/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.HermitianTrial
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.PhysicalGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reading the scrambled Hamiltonian over complex amplitudes

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- Equation (3) over the complex numbers in the computational basis. -/
def operator (π : Equiv.Perm (Bits n)) (s : ℝ) := liftReal (model π s)

/-- Hermiticity of the full complex operator. -/
theorem operator_hermitian (π : Equiv.Perm (Bits n)) (s : ℝ) :
    (operator π s).IsHermitian := lift_hermitian (field_hermitian (cost π) s)

/-- The conditions on the off-diagonal entries are literal in this basis. -/
theorem operator_signed (π : Equiv.Perm (Bits n)) (hs : s ≤ 1) :
    Signed (operator π s) := by
  intro i j hij
  exact ⟨rfl,(field_sign (cost π) hs).2 i j hij⟩

/-- Degree, endpoint and cost terms for arbitrary complex amplitudes. -/
theorem complex_row (π : Equiv.Perm (Bits n)) (s : ℝ) (x : Bits n) (ψ : Bits n → ℂ) :
    (operator π s *ᵥ ψ) x =
      (((1-s)/2*n+s*cost π x:ℝ):ℂ)*ψ x -
      (((1-s)/2:ℝ):ℂ)*(∑ i, ψ (turn i x)) := by
  have hh (y : Bits n) : model π s x y =
      (if x = y then ((1-s)/2*n + s*cost π x) else 0) - (1-s)/2*hops n x y := by
    by_cases hx : x = y
    · subst y
      simp [model,field_diagonal,hops_diagonal]
    rw [model,field_off _ _ hx]
    simp [hx]
  rw [mulVec_apply_eq_sum]
  change (∑ y, ((model π s x y):ℂ)*ψ y) = _
  simp_rw [hh,Complex.ofReal_sub,Complex.ofReal_mul,sub_mul]
  rw [Finset.sum_sub_distrib]
  congr 1
  · simp [apply_ite Complex.ofReal]
  simp only [hops,of_apply,Complex.ofReal_sum,mul_assoc,Finset.sum_mul]
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp [apply_ite Complex.ofReal]

/-- The ground and first-excited energies of the complex operator, with multiplicities. -/
theorem actual_levels (π : Equiv.Perm (Bits n)) (s : ℝ) :
    complexLow (operator_hermitian π s) = energy π s ∧
    (operator_hermitian π s).eigenvalues (nextIndex (Bits n)) -
      complexLow (operator_hermitian π s) = gap π s :=
  ⟨lift_low (field_hermitian _ _),lift_gap (field_hermitian _ _)⟩

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
