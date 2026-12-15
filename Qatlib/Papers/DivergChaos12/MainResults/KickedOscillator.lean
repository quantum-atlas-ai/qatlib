/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Particles.BosonFock.BosonOperators.Basic
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Qatlib.Papers.DivergChaos12.MainResults.PolynomialProxies

@[expose] public section

/-!
# The finite kicked Kerr oscillator

[KowalewskaKudlaszyk2012], Equations (11)–(15), use alternating free
and kick evolutions and change only the kick strength in the perturbed orbit.
Here the oscillator has one bosonic mode with a fixed number cutoff. The free
step uses the coefficient printed in Equation (12), and the coefficient from
direct evolution under Equation (9) is accounted for separately. The model
specifies analytic unitary steps at the cutoff.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Matrix
open Qatlib.Concepts.BosonFock.BosonOperators
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.DivergChaos12.MainResults

/-- The diagonal operator with entries n(n−1) in the finite Fock basis. -/
noncomputable def fallingNumber (cutoff : ℕ) : Matrix (CutBasis 1 cutoff) (CutBasis 1 cutoff) ℂ :=
  Matrix.diagonal fun n => (((n.1.val : ℝ) * ((n.1.val : ℝ) - 1) : ℝ) : ℂ)

/-- The falling-number operator has real diagonal coefficients. -/
theorem falling_number_hermitian (cutoff : ℕ) : (fallingNumber cutoff).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro n
  exact Complex.conj_ofReal _

/-- The one-mode quadrature used in the kick of Equation (13). -/
noncomputable def kickHamiltonian (cutoff : ℕ) :
    Matrix (CutBasis 1 cutoff) (CutBasis 1 cutoff) ℂ :=
  cutCreate 1 cutoff 0 + (cutCreate 1 cutoff 0)ᴴ

/-- The quadrature in the kick is Hermitian at every finite cutoff. -/
theorem kick_hamiltonian_hermitian (cutoff : ℕ) : (kickHamiltonian cutoff).IsHermitian := by
  change (kickHamiltonian cutoff)ᴴ = kickHamiltonian cutoff
  simp [kickHamiltonian, add_comm]

/-- The one-pulse free evolution with the coefficient printed in Equation (12). -/
noncomputable def freeStep (cutoff : ℕ) (χ interval : ℝ) :
    Matrix (CutBasis 1 cutoff) (CutBasis 1 cutoff) ℂ :=
  HamiltonianEvolution (fallingNumber cutoff) (χ * interval)

/-- The kick of Equation (13) at a real field strength. -/
noncomputable def kickStep (cutoff : ℕ) (strength : ℝ) :
    Matrix (CutBasis 1 cutoff) (CutBasis 1 cutoff) ℂ :=
  HamiltonianEvolution (kickHamiltonian cutoff) strength

/-- The printed free step is the square of the direct half-coefficient evolution
of the same diagonal operator. -/
theorem printed_free_step_eq_half_coefficient_squared (cutoff : ℕ) (χ interval : ℝ) :
    freeStep cutoff χ interval =
      (HamiltonianEvolution (fallingNumber cutoff) ((χ / 2) * interval)) ^ 2 := by
  simp only [freeStep, pow_two, ← hamiltonianEvolution_add]
  congr 1
  ring

/-- One period applies the kick first and the free evolution second. -/
noncomputable def pulseCycle (cutoff : ℕ) (χ interval strength : ℝ) :
    Matrix (CutBasis 1 cutoff) (CutBasis 1 cutoff) ℂ :=
  freeStep cutoff χ interval * kickStep cutoff strength

/-- Every period gives a unitary matrix without assuming unitarity as an input. -/
theorem pulse_cycle_unitary (cutoff : ℕ) (χ interval strength : ℝ) :
    pulseCycle cutoff χ interval strength ∈ Matrix.unitaryGroup (CutBasis 1 cutoff) ℂ :=
  Submonoid.mul_mem _ (hamiltonianEvolution_unitary (falling_number_hermitian cutoff) _)
    (hamiltonianEvolution_unitary (kick_hamiltonian_hermitian cutoff) _)

/-- Equation (11) acts on its initial amplitudes by the repeated kick and free word. -/
noncomputable def pulseState (cutoff : ℕ) (χ interval strength : ℝ) (pulses : ℕ)
    (initial : CutBasis 1 cutoff → ℂ) : CutBasis 1 cutoff → ℂ :=
  (pulseCycle cutoff χ interval strength ^ pulses) *ᵥ initial

/-- With no kicks the trajectory retains the exact initial wave function. -/
@[simp] theorem pulse_state_zero (cutoff : ℕ) (χ interval strength : ℝ)
    (initial : CutBasis 1 cutoff → ℂ) :
    pulseState cutoff χ interval strength 0 initial = initial := by
  simp [pulseState]

/-- The power representation gives the ordered iterative trajectory for every pulse count. -/
theorem pulse_state_succ (cutoff : ℕ) (χ interval strength : ℝ) (pulses : ℕ)
    (initial : CutBasis 1 cutoff → ℂ) :
    pulseState cutoff χ interval strength (pulses + 1) initial =
      freeStep cutoff χ interval *ᵥ
        (kickStep cutoff strength *ᵥ pulseState cutoff χ interval strength pulses initial) := by
  simp only [pulseState, Matrix.mulVec_mulVec, pow_succ', pulseCycle, mul_assoc]

/-- With the same initial projection, the exact finite unitary words for Equations
(11)–(15) retain the three-halves relation between the proxies at every pulse. -/
theorem kicked_orbit_proxy_scaling (cutoff : ℕ) (χ interval strength perturbation : ℝ)
    (initial : Matrix (CutBasis 1 cutoff) (CutBasis 1 cutoff) ℂ)
    (hInitial : initial * initial = initial) (pulses : ℕ) :
    let F := freeStep cutoff χ interval
    let K := kickStep cutoff strength
    let Kp := kickStep cutoff (strength + perturbation)
    let P := Qatlib.Papers.DivergChaos12.MainResults.pulseOrbit (F * K) initial pulses
    let Q := Qatlib.Papers.DivergChaos12.MainResults.pulseOrbit (F * Kp) initial pulses
    Qatlib.Papers.DivergChaos12.MainResults.quadraticProxy P Q =
      (3 / 2 : ℂ) * Qatlib.Papers.DivergChaos12.MainResults.linearProxy P Q := by
  have left_identity {U : Matrix (CutBasis 1 cutoff) (CutBasis 1 cutoff) ℂ}
      (hU : U ∈ Matrix.unitaryGroup (CutBasis 1 cutoff) ℂ) : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  exact Qatlib.Papers.DivergChaos12.MainResults.common_pulse_orbit_scaling _ _ _ initial
    (left_identity (hamiltonianEvolution_unitary (falling_number_hermitian cutoff) _))
    (left_identity (hamiltonianEvolution_unitary (kick_hamiltonian_hermitian cutoff) _))
    (left_identity (hamiltonianEvolution_unitary (kick_hamiltonian_hermitian cutoff) _))
    hInitial pulses

end Qatlib.Papers.DivergChaos12.MainResults
