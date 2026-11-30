/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite postselection in hyperbolic heat simulation

In [JinLiu2024], §III.A, the readout following Eq. (20) uses auxiliary postselection and
then projects the signal–flux register onto its signal component.

This finite-register model computes the joint Born probability using the mass of the full
input. When the retained signal amplitudes factor into auxiliary and signal profiles and
their joint mass is nonzero, tracing out the auxiliary register gives the normalized pure
signal density. The flux and rejected auxiliary slices can be arbitrary. Relating this
finite filter to the paper's continuous evolution and readout requires further hypotheses.
[Fixed preprint](https://arxiv.org/abs/2407.01913v1).
-/

@[expose] public section

namespace Qatlib.Concepts.PdeDilation

open scoped BigOperators

variable {E I J : Type*}

/-- Squared norm in the finite computational basis. -/
noncomputable def basisMass [Fintype I] (u : I → ℂ) : ℝ :=
  ∑ i, Complex.normSq (u i)

/-- Unnormalized Born mass when only the auxiliary labels in `cut` survive. -/
noncomputable def retainedMass [Fintype I] (cut : Finset E) (profile : E → I → ℂ) : ℝ :=
  ∑ e ∈ cut, basisMass (profile e)

/-- A factored branch has the product of the auxiliary weight and the physical weight. -/
theorem retained_mass_product [Fintype I] (cut : Finset E) (g : E → ℂ) (u : I → ℂ) :
    retainedMass cut (fun e i => g e * u i) =
      (∑ e ∈ cut, Complex.normSq (g e)) * basisMass u := by
  simp only [retainedMass, basisMass, map_mul, ← Finset.mul_sum, Finset.sum_mul]

/-- The signal and flux contribute additively to the mass of the tagged state. -/
theorem basis_mass_signal_flux [Fintype I] [Fintype J] (u : I → ℂ) (v : J → ℂ) :
    basisMass (Sum.elim u v) = basisMass u + basisMass v := by
  simp [basisMass, Fintype.sum_sum_type]

/-- The joint Born probability for a nonzero state, with the full input mass in the denominator.
The formula assigns zero to the zero input by the field's division convention. -/
noncomputable def signalReadoutProbability [Fintype E] [Fintype I] [Fintype J]
    (cut : Finset E) (z : E → I ⊕ J → ℂ) : ℝ :=
  retainedMass cut (fun e i => z e (.inl i)) / retainedMass Finset.univ z

/-- With a factored retained signal, the joint numerator is the retained auxiliary mass
times the signal mass. The denominator remains the mass of the full input. -/
theorem signal_readout_probability [Fintype E] [Fintype I] [Fintype J]
    (cut : Finset E) (z : E → I ⊕ J → ℂ) (g : E → ℂ) (u : I → ℂ)
    (hfactor : ∀ e ∈ cut, ∀ i, z e (.inl i) = g e * u i) :
    signalReadoutProbability cut z =
      (∑ e ∈ cut, Complex.normSq (g e)) * basisMass u / retainedMass Finset.univ z := by
  unfold signalReadoutProbability
  congr 1
  rw [← retained_mass_product]
  unfold retainedMass
  exact Finset.sum_congr rfl fun e he => congrArg basisMass (funext (hfactor e he))

/-- The signal block obtained by summing over accepted auxiliary labels and dividing by
the retained signal mass. This is a normalized density when that mass is nonzero. -/
noncomputable def acceptedSignalDensity [Fintype I] (cut : Finset E) (z : E → I → ℂ) :
    Matrix I I ℂ :=
  fun i j => (∑ e ∈ cut, z e i * star (z e j)) / (retainedMass cut z : ℂ)

/-- If the factored signal branch has nonzero mass, its normalized marginal is exactly the
pure signal density. This calculation needs no model for labels outside the cut. -/
theorem accepted_signal_density_eq [Fintype I]
    (cut : Finset E) (z : E → I → ℂ) (g : E → ℂ) (u : I → ℂ)
    (hfactor : ∀ e ∈ cut, ∀ i, z e i = g e * u i)
    (hnz : retainedMass cut z ≠ 0) (i j : I) :
    acceptedSignalDensity cut z i j = u i * star (u j) / (basisMass u : ℂ) := by
  let a : ℝ := ∑ e ∈ cut, Complex.normSq (g e)
  have hmass : retainedMass cut z = a * basisMass u := by
    rw [← retained_mass_product]
    unfold retainedMass
    exact Finset.sum_congr rfl fun e he => congrArg basisMass (funext (hfactor e he))
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun h =>
    hnz (by simp [hmass, h])
  have hu : (basisMass u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun h =>
    hnz (by simp [hmass, h])
  have hsum : (∑ e ∈ cut, z e i * star (z e j)) = (a : ℂ) * (u i * star (u j)) := by
    have hac : (a : ℂ) = ∑ e ∈ cut, (Complex.normSq (g e) : ℂ) := by
      simp [a]
    rw [hac, Finset.sum_mul]
    apply Finset.sum_congr
    · rfl
    intro e he
    rw [hfactor e he i, hfactor e he j, star_mul]
    change g e * u i * (star (u j) * (starRingEnd ℂ) (g e)) = _
    rw [← Complex.mul_conj]
    ring
  change (∑ e ∈ cut, z e i * star (z e j)) / ((retainedMass cut z : ℝ) : ℂ) = _
  rw [hsum, hmass, Complex.ofReal_mul]
  field_simp

end Qatlib.Concepts.PdeDilation
