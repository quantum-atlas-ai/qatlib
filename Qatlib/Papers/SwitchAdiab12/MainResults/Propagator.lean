/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.DysonUnitary
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

@[expose] public section

/-!
# Rescaled Schrödinger evolution and its two-time propagator

For [ElgartHagedorn2012SwitchAdiab, (I.1) and (II.7)] the generator
is −iτH(s). Continuity and self-adjointness suffice for the dynamics,
independently of the choice of a spectral branch.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Evolution

open Filter Set

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {H : ℝ → (E →L[ℂ] E)}

/-- The rescaled generator −iτH in the time variable s, with τ the physical
duration of a unit interval in s. -/
def generator (H : ℝ → (E →L[ℂ] E)) (τ s : ℝ) : (E →L[ℂ] E) :=
  (-Complex.I * (τ : ℂ)) • H s

/-- Evolution from the initial time zero via the ordered integrals of −iτH. -/
def U (H : ℝ → (E →L[ℂ] E)) (τ : ℝ) : ℝ → (E →L[ℂ] E) := Dyson.evolution (generator H τ)

/-- The propagator from rescaled time r to time s. -/
def propagator (H : ℝ → (E →L[ℂ] E)) (τ s r : ℝ) : (E →L[ℂ] E) :=
  U H τ s * star (U H τ r)

omit [CompleteSpace E] in
private theorem continuous_generator (hc : Continuous H) (τ : ℝ) :
    Continuous (generator H τ) := hc.const_smul (-Complex.I * (τ : ℂ))

private theorem skew (hh : ∀ s, IsSelfAdjoint (H s)) (τ s : ℝ) :
    star (generator H τ s) = -generator H τ s := by
  simp only [generator, star_smul, star_mul, star_neg, show star (H s) = H s from hh s,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_neg, ← neg_smul]
  rw [mul_comm, neg_mul, neg_neg]

/-- Evolution from zero starts at the identity. -/
theorem initial (hc : Continuous H) (τ : ℝ) : U H τ 0 = 1 :=
  Dyson.at_zero (continuous_generator hc τ)

/-- The ordered evolution solves the rescaled Schrödinger equation in operator norm. -/
theorem derivative (hc : Continuous H) (τ s : ℝ) :
    HasDerivAt (U H τ) (generator H τ s * U H τ s) s :=
  Dyson.derivative (continuous_generator hc τ) s

/-- The fundamental solution is continuous for a continuous Hamiltonian. -/
theorem continuous_U (hc : Continuous H) (τ : ℝ) : Continuous (U H τ) :=
  continuous_iff_continuousAt.mpr fun s => (derivative hc τ s).continuousAt

/-- The adjoint evolution obeys the equation for propagation backwards in time. -/
theorem derivative_adjoint (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s)) (τ s : ℝ) :
    HasDerivAt (fun r => star (U H τ r)) (-(star (U H τ s) * generator H τ s)) s :=
  Dyson.adjoint_derivative (continuous_generator hc τ) (skew hh τ) s

/-- Self-adjointness of H makes the initial evolution unitary for every real time. -/
theorem unitary_U (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s)) (τ s : ℝ) :
    U H τ s ∈ unitary (E →L[ℂ] E) :=
  Dyson.mem_unitary (continuous_generator hc τ) (skew hh τ) s

/-- The two-time propagator is unitary for either ordering of its time arguments. -/
theorem unitary_propagator (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s)) (τ s r : ℝ) :
    propagator H τ s r ∈ unitary (E →L[ℂ] E) :=
  mul_mem (unitary_U hc hh τ s) (Unitary.star_mem (unitary_U hc hh τ r))

/-- The two-time evolution has identity initial condition at every reference time r. -/
theorem propagator_self (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s)) (τ r : ℝ) :
    propagator H τ r r = 1 := (unitary_U hc hh τ r).2

/-- Equation (II.7) for a fixed reference time r and arbitrary target time s. -/
theorem propagator_derivative (hc : Continuous H) (τ s r : ℝ) :
    HasDerivAt (fun t => propagator H τ t r) (generator H τ s * propagator H τ s r) s := by
  unfold propagator
  rw [← mul_assoc]
  exact (derivative hc τ s).mul_const _

/-- Forward propagation through an intermediate time v agrees with direct propagation. -/
theorem compose (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s)) (τ s v r : ℝ) :
    propagator H τ s v * propagator H τ v r = propagator H τ s r := by
  unfold propagator
  rw [← mul_assoc, mul_assoc (U H τ s), (unitary_U hc hh τ v).1, mul_one]

end Qatlib.Papers.SwitchAdiab12.MainResults.Evolution
