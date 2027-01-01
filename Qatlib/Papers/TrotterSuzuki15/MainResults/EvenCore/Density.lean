/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Bridge
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dense range of every shifted power on compact tests and on Schwartz space
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger


open scoped InnerProductSpace

/-- A fixed shifted Hamiltonian power on compact tests, with
output in the physical L² space. -/
def powerTest (d n : ℕ) : Packet →ₗ[ℂ] Hilbert 1 :=
  includeTest.comp (shiftedOperator d ^ n)

/-- The scalar pairing with the output of a fixed shifted
power is a polynomially bounded functional on the translated
test packets. -/
theorem power_tame (d n : ℕ) (z : Hilbert 1) :
    Tame ((innerSL ℂ z).toLinearMap.comp (powerTest d n)) := by
  obtain ⟨k,C,hC,hb⟩ := (probes_closed d n).bound
  have hh (a : ℝ) (ha : 2 ≤ |a|) :
      ‖inner ℂ z (powerTest d n (probe a))‖ ≤ ‖z‖*C*|a|^k := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [powerTest,LinearMap.comp_apply,include_norm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb a ha) (norm_nonneg _)
  refine ⟨k,‖z‖*C,by positivity,fun a ha => ?_⟩
  have ha₀ : 0 ≤ a := by linarith
  have h₁ := hh a (by rwa [abs_of_nonneg ha₀])
  have h₂ := hh (-a) (by rwa [abs_neg,abs_of_nonneg ha₀])
  rw [abs_of_nonneg ha₀] at h₁
  rw [abs_neg,abs_of_nonneg ha₀] at h₂
  exact ⟨h₁,h₂⟩

/-- Each higher power can be stripped from a vanishing
pairing. Density of the original compact tests then forces
the orthogonal vector to be zero. -/
theorem orthogonal_zero (d n : ℕ) (z : Hilbert 1)
    (h : ∀ v : Packet, inner ℂ z (powerTest d n v) = 0) : z = 0 := by
  induction n with
  | zero =>
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    exact include_dense.induction_on (p := fun w => inner ℂ z w = 0) z
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) h
  | succ n ih =>
    apply ih
    apply annihilator (d := d) (power_tame d n z)
    intro f
    have he := h f
    rw [powerTest,LinearMap.comp_apply,pow_succ,Module.End.mul_apply] at he
    exact he

/-- Every power of the shifted even Hamiltonian has dense
range already on compactly supported smooth functions. -/
theorem power_dense (d n : ℕ) : DenseRange (powerTest d n) := by
  let K := LinearMap.range (powerTest d n)
  intro z
  change z ∈ K.topologicalClosure
  rw [← K.orthogonal_orthogonal_eq_closure]
  apply (Kᗮ.mem_orthogonal z).mpr
  intro w hw
  have hz := orthogonal_zero d n w fun v =>
    (K.mem_orthogonal' w).mp hw _ (LinearMap.mem_range_self _ v)
  rw [hz,inner_zero_left]

/-- The same density holds on the Schwartz realization used
for the physical derivative and finite graph core. -/
theorem shifted_dense (d n : ℕ) :
    DenseRange (fun v : Wave 1 => inclusion 1 ((shiftedWave d ^ n) v)) := by
  refine (power_dense d n).mono ?_
  rintro _ ⟨v,rfl⟩
  exact ⟨lift v,by change inclusion 1 ((shiftedWave d^n) (lift v)) = _; rw [power_lift]; rfl⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
