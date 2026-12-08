/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabaticNP01.MainResults.SourceExactCover
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Exact Cover simulation coordinates

[FarhiEtAl2001ExactCover], Sections 4 and 7, use the computational basis to
integrate the Schrödinger equation as a real system. The real and imaginary
components retain every complex coefficient and reproduce the same right-hand
side. The counts refer to that dense state representation.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabaticNP01.MainResults

open Qatlib.Papers.AdiabaticNP01.MainResults

/-- The source's computational basis has one vector per bit assignment. -/
theorem simulation_basis_card (n : ℕ) : Fintype.card (Bitstring n) = 2 ^ n := by
  simp [Bitstring]

/-- Each complex amplitude contributes one real and one imaginary coordinate. -/
theorem simulation_coordinate_card (n : ℕ) :
    Fintype.card (Bitstring n × Bool) = 2 * 2 ^ n := by
  simp [Nat.mul_comm]

/-- At twenty qubits the real differential equation has 2,097,152 variables. -/
theorem simulation_coordinate_card_twenty :
    Fintype.card (Bitstring 20 × Bool) = 2097152 := by
  rw [simulation_coordinate_card]
  rfl

/-- Separate the real and imaginary parts without losing any amplitude data. -/
def simulationCoordinates (n : ℕ) : (Bitstring n → ℂ) ≃ (Bitstring n × Bool → ℝ) where
  toFun ψ address := if address.2 then (ψ address.1).im else (ψ address.1).re
  invFun x z := ⟨x (z, false), x (z, true)⟩
  left_inv ψ := by
    funext z
    apply Complex.ext <;> rfl
  right_inv x := by
    funext address
    rcases address with ⟨z, b⟩
    cases b <;> rfl

/-- The real right-hand side in the split coordinates of the Schrödinger system. -/
def simulationRhs {n : ℕ} (H : Matrix (Bitstring n) (Bitstring n) ℂ)
    (x : Bitstring n × Bool → ℝ) (address : Bitstring n × Bool) : ℝ :=
  if address.2 then
    ∑ w, ((H address.1 w).im * x (w, true) - (H address.1 w).re * x (w, false))
  else
    ∑ w, ((H address.1 w).re * x (w, true) + (H address.1 w).im * x (w, false))

/-- At each time the ordinary real system has the same vector field as
`dψ/dt = -i H(t) ψ` in the paper's coefficient representation. -/
theorem simulation_rhs_schrodinger {n : ℕ} (H : Matrix (Bitstring n) (Bitstring n) ℂ)
    (ψ : Bitstring n → ℂ) :
    simulationRhs H (simulationCoordinates n ψ) =
      simulationCoordinates n (fun z => -(Complex.I * H.mulVec ψ z)) := by
  funext address
  rcases address with ⟨z, b⟩
  cases b <;>
    simp [simulationRhs, simulationCoordinates, Matrix.mulVec, dotProduct,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      ← Finset.sum_neg_distrib, neg_sub]

/-- The simulator can read an outcome event directly from the real coordinates
by adding the squared real and imaginary components of its coefficients. -/
theorem simulation_event_weight {n : ℕ} (ψ : Bitstring n → ℂ) (event : Finset (Bitstring n)) :
    ∑ z ∈ event, Complex.normSq (ψ z) =
      ∑ z ∈ event, ((simulationCoordinates n ψ (z, false)) ^ 2 +
        (simulationCoordinates n ψ (z, true)) ^ 2) := by
  simp [simulationCoordinates, Complex.normSq_apply, pow_two]

end Qatlib.Papers.AdiabaticNP01.MainResults
