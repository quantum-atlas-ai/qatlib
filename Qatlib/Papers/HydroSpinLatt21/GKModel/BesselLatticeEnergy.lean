/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HydroSpinLatt21.GKModel.BesselProfile
public import Qatlib.Papers.HydroSpinLatt21.GKModel.LatticeEnergy

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bessel coupling and inertial energy on a symmetric lattice

[Saenz2021HydroSpinLattices], Methods, equations (23)–(26),
[DOI](https://doi.org/10.1038/s41586-021-03682-1).
On a finite collinear lattice the well spacing may vary from pair to pair.
The radial Bessel profile and the reduced pair potential are exchange symmetric.
An exact chain rule cancels the pair torques from the derivative of kinetic plus
potential energy. The remaining power separates applied torque and damping.
The Rayleigh source law is recovered as a specialization and can inject power
when the angular speeds are below the natural frequency.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.HydroSpinLatt21.GKModel

open Qatlib.Papers.HydroSpinLatt21.GKModel
open scoped BigOperators

/-- The radial (J_0) profile evaluated between two wave positions. -/
def besselWaveKernel {X : Type*} [PseudoMetricSpace X] (k : ℝ) (x y : X) : ℝ :=
  besselJ0Profile (k * dist x y)

/-- The actual radial Bessel profile is unchanged by exchanging the two positions. -/
theorem bessel_wave_kernel_exchange {X : Type*} [PseudoMetricSpace X] (k : ℝ) (x y : X) :
    besselWaveKernel k x y = besselWaveKernel k y x := by
  simp only [besselWaveKernel, dist_comm x y]

/-- The signed longitudinal coefficient from equation (25). -/
def besselAlpha (F k r L : ℝ) : ℝ := F * k * r * besselJ0Curv (k * L)

/-- The signed transverse coefficient from equation (26). -/
def besselBeta (F k r L : ℝ) : ℝ := F * r / L * besselJ0Slope (k * L)

/-- The reduced pair potential at a specified well spacing. -/
def besselPairPotential (F k r L φ ψ : ℝ) : ℝ :=
  gkPairPotential (besselAlpha F k r L) (besselBeta F k r L) φ ψ

/-- The reduced torque on the receiving well at a specified well spacing. -/
def besselPairTorque (F k r L φ ψ : ℝ) : ℝ :=
  gkPairForce (besselAlpha F k r L) (besselBeta F k r L) φ ψ

/-- The reduced potential is symmetric under exchanging both well and phase. -/
theorem bessel_pair_potential_exchange (F k r x y φ ψ : ℝ) :
    besselPairPotential F k r (dist x y) φ ψ =
      besselPairPotential F k r (dist y x) ψ φ := by
  rw [dist_comm y x]
  exact gk_pair_potential_exchange _ _ _ _

/-- Weighted torque received by a site in a collinear array of wells. -/
def receivedTorque {ι : Type*} [Fintype ι] (F k r : ℝ)
    (center : ι → ℝ) (link : ι → ι → ℝ) (φ : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, link i j * besselPairTorque F k r (dist (center i) (center j)) (φ i) (φ j)

/-- The potential of a weighted lattice, counting each pair through its two orientations. -/
def besselLatticePotential {ι : Type*} [Fintype ι] (F k r : ℝ)
    (center : ι → ℝ) (link : ι → ι → ℝ) (φ : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, link i j * besselPairPotential F k r (dist (center i) (center j)) (φ i) (φ j)

/-- Angular kinetic energy with inertia `m * r` plus the Bessel pair potential. -/
def besselLatticeEnergy {ι : Type*} [Fintype ι] (F k r m : ℝ)
    (center : ι → ℝ) (link : ι → ι → ℝ) (φ ω : ι → ℝ) : ℝ :=
  latticeKineticEnergy m r ω + besselLatticePotential F k r center link φ

/-- With symmetric weights, the derivative of the potential is minus the power of
the received torques, even when the well spacings differ between links. -/
theorem bessel_lattice_potential_hasDerivAt {ι : Type*} [Fintype ι]
    (F k r : ℝ) (center : ι → ℝ) (link : ι → ι → ℝ) (hsym : ∀ i j, link i j = link j i)
    (φ : ι → ℝ → ℝ) (ω : ι → ℝ) (t₀ : ℝ) (hφ : ∀ i, HasDerivAt (φ i) (ω i) t₀) :
    HasDerivAt (fun t => besselLatticePotential F k r center link (fun i => φ i t))
      (-(∑ i, ω i * receivedTorque F k r center link (fun j => φ j t₀) i)) t₀ := by
  let Q (i j : ι) := besselPairTorque F k r (dist (center i) (center j)) (φ i t₀) (φ j t₀)
  have hswap : (∑ i, ∑ j, link i j * (Q j i * ω j)) = ∑ i, ∑ j, link i j * (Q i j * ω i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]
  have hterm (i j : ι) :
      HasDerivAt (fun t => link i j *
        besselPairPotential F k r (dist (center i) (center j)) (φ i t) (φ j t))
        (-(link i j * (Q i j * ω i + Q j i * ω j))) t₀ := by
    have h := gk_pair_potential_hasDerivAt_pair
      (besselAlpha F k r (dist (center i) (center j)))
      (besselBeta F k r (dist (center i) (center j))) (φ i) (φ j) t₀
      (ω i) (ω j) (hφ i) (hφ j)
    simpa only [mul_neg, Q, besselPairTorque, besselPairPotential, dist_comm (center j) (center i)]
      using h.const_mul (link i j)
  have hsum := HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) => hterm i j))
  refine (hsum.const_mul (1 / 2)).congr_deriv ?_
  simp only [Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib, hswap]
  have hpow : (∑ i, ∑ j, link i j * (Q i j * ω i)) =
      ∑ i, ω i * receivedTorque F k r center link (fun j => φ j t₀) i := by
    simp only [receivedTorque, Finset.mul_sum, Q]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hpow]
  ring

/-- The inertial equation `m*r*ω̇ = drive − drag*ω + coupling` gives an
exact mechanical energy derivative, including nonuniform damping. -/
theorem bessel_lattice_energy_balance {ι : Type*} [Fintype ι]
    (F k r m : ℝ) (center : ι → ℝ) (link : ι → ι → ℝ)
    (hsym : ∀ i j, link i j = link j i) (drive drag : ι → ℝ)
    (φ ω a : ι → ℝ → ℝ) (t₀ : ℝ)
    (hφ : ∀ i, HasDerivAt (φ i) (ω i t₀) t₀)
    (hω : ∀ i, HasDerivAt (ω i) (a i t₀) t₀)
    (hacc : ∀ i, m * r * a i t₀ = drive i - drag i * ω i t₀ +
      receivedTorque F k r center link (fun j => φ j t₀) i) :
    HasDerivAt (fun t => besselLatticeEnergy F k r m center link (fun i => φ i t) (fun i => ω i t))
      (∑ i, (drive i * ω i t₀ - drag i * (ω i t₀) ^ 2)) t₀ := by
  refine ((lattice_kinetic_energy_hasDerivAt m r ω a t₀ hω).add
    (bessel_lattice_potential_hasDerivAt F k r center link hsym φ (fun i => ω i t₀) t₀ hφ)
    ).congr_deriv ?_
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show m * r * (ω i t₀ * a i t₀) = (m * r * a i t₀) * ω i t₀ by ring, hacc i]
  ring

/-- Without applied torque, nonnegative linear damping gives the Lyapunov derivative inequality. -/
theorem bessel_lattice_energy_deriv_nonpos {ι : Type*} [Fintype ι]
    (F k r m : ℝ) (center : ι → ℝ) (link : ι → ι → ℝ)
    (hsym : ∀ i j, link i j = link j i) (drag : ι → ℝ) (hdrag : ∀ i, 0 ≤ drag i)
    (φ ω a : ι → ℝ → ℝ) (t₀ : ℝ)
    (hφ : ∀ i, HasDerivAt (φ i) (ω i t₀) t₀)
    (hω : ∀ i, HasDerivAt (ω i) (a i t₀) t₀)
    (hacc : ∀ i, m * r * a i t₀ = -(drag i * ω i t₀) +
      receivedTorque F k r center link (fun j => φ j t₀) i) :
    deriv (fun t => besselLatticeEnergy F k r m center link (fun i => φ i t) (fun i => ω i t))
      t₀ ≤ 0 := by
  have h := bessel_lattice_energy_balance F k r m center link hsym (fun _ => 0) drag φ ω a t₀
    hφ hω (fun i => by simpa using hacc i)
  rw [h.deriv]
  exact Finset.sum_nonpos fun i _ => by
    simp only [zero_mul, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (hdrag i) (sq_nonneg _))

/-- The Rayleigh acceleration of equation (23) gives precisely the total
Rayleigh power on a weighted lattice with heterogeneous well separations. -/
theorem bessel_lattice_rayleigh_balance {ι : Type*} [Fintype ι]
    (F k r m τ ω₀ : ℝ) (center : ι → ℝ) (link : ι → ι → ℝ)
    (hsym : ∀ i j, link i j = link j i) (φ ω a : ι → ℝ → ℝ) (t₀ : ℝ)
    (hφ : ∀ i, HasDerivAt (φ i) (ω i t₀) t₀)
    (hω : ∀ i, HasDerivAt (ω i) (a i t₀) t₀)
    (hacc : ∀ i, m * r * a i t₀ = m * r * rayleighAngularAcceleration τ ω₀ (ω i t₀) +
      receivedTorque F k r center link (fun j => φ j t₀) i) :
    HasDerivAt (fun t => besselLatticeEnergy F k r m center link (fun i => φ i t) (fun i => ω i t))
      (latticeRayleighPower m r τ ω₀ (fun i => ω i t₀)) t₀ := by
  have h := bessel_lattice_energy_balance F k r m center link hsym
    (fun i => m * r * rayleighAngularAcceleration τ ω₀ (ω i t₀)) (fun _ => 0)
    φ ω a t₀ hφ hω (fun i => by simpa using hacc i)
  refine h.congr_deriv ?_
  unfold latticeRayleighPower
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold rayleighAngularAcceleration
  ring

end Qatlib.Papers.HydroSpinLatt21.GKModel
