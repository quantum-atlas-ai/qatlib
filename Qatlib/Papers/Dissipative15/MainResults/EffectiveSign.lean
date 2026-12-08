/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sign of the effective density evolution

[Di Candia et al., Equation (15)](https://www.nature.com/articles/srep09981)
define the effective Hamiltonian with a negative imaginary part.
Evolving the bra with the adjoint then gives a negative contribution
to the density derivative in the one-dimensional example below.
-/

set_option autoImplicit false

namespace Qatlib.Papers.Dissipative15.MainResults

/-- The one-dimensional derivative obtained from evolving the ket with the effective
Hamiltonian and the bra with its adjoint. -/
def effectiveDensityDerivative (J ρ : ℂ) : ℂ :=
  -Complex.I * (J * ρ - ρ * star J)

/-- At H=0, Γ=1 and density 1, the effective Hamiltonian J=−i gives derivative −2,
while the plus anticommutator in the printed equation gives +2. -/
theorem effective_density_sign_witness :
    effectiveDensityDerivative (-Complex.I) 1 = -2 ∧
      (1 : ℂ) * 1 + 1 * 1 = 2 ∧
      effectiveDensityDerivative (-Complex.I) 1 ≠ (1 : ℂ) * 1 + 1 * 1 := by
  have h : effectiveDensityDerivative (-Complex.I) 1 = -2 := by
    rw [effectiveDensityDerivative, show star (-Complex.I) = Complex.I by
      simp [Complex.star_def, Complex.conj_I]]
    simp only [mul_one, one_mul]
    calc
      -Complex.I * (-Complex.I - Complex.I) = 2 * (Complex.I * Complex.I) := by ring
      _ = -2 := by rw [Complex.I_mul_I]; ring
  have hplus : (1 : ℂ) * 1 + 1 * 1 = 2 := by norm_num
  refine ⟨h, hplus, ?_⟩
  rw [h, hplus]
  intro he
  have hZ : (-2 : ℤ) = 2 := by exact_mod_cast he
  exact (by decide : (-2 : ℤ) ≠ 2) hZ

end Qatlib.Papers.Dissipative15.MainResults
