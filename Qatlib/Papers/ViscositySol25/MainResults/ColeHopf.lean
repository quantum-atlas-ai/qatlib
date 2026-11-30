/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Cole–Hopf linearization with a potential

For the quadratic Hamiltonian of [JinLiuViscosity25], §II.2.1, equations (5)–(8),
the normalized Cole–Hopf transform converts the viscous Hamilton–Jacobi residual
pointwise into a linear heat residual. The derivatives here are classical
coordinate derivatives in an arbitrary finite spatial dimension. A positive
normalization constant is supplied separately from the pointwise identity.

[Fixed preprint](https://arxiv.org/html/2512.07919v2#S2.SS2.SSS1)
-/

@[expose] public section

open Finset

namespace Qatlib.Papers.ViscositySol25.MainResults

/-- The normalized exponential transform of a scalar action. -/
noncomputable def coleHopf (ν N s : ℝ) : ℝ := Real.exp (-(1 / (2 * ν)) * s) / N

/-- The exponential transform is positive when the normalization is positive. -/
theorem cole_hopf_pos (ν s : ℝ) {N : ℝ} (hN : 0 < N) : 0 < coleHopf ν N s :=
  div_pos (Real.exp_pos _) hN

/-- Multiply by the normalization before taking the logarithm to recover the action. -/
theorem cole_hopf_log_inverse {ν N : ℝ} (hν : ν ≠ 0) (hN : N ≠ 0) (s : ℝ) :
    -2 * ν * Real.log (N * coleHopf ν N s) = s := by
  have h : N * coleHopf ν N s = Real.exp (-(1 / (2 * ν)) * s) := by
    unfold coleHopf
    field_simp
  rw [h, Real.log_exp]
  field_simp

/-- The scalar chain rule for the Cole–Hopf transform. -/
theorem has_deriv_at_cole_hopf {S : ℝ → ℝ} {s' t : ℝ} (hS : HasDerivAt S s' t)
    (ν N : ℝ) :
    HasDerivAt (fun y ↦ coleHopf ν N (S y))
      (coleHopf ν N (S t) * (-(1 / (2 * ν)) * s')) t := by
  convert ((hS.const_mul (-(1 / (2 * ν)))).exp.div_const N) using 1 <;>
    simp [coleHopf, div_mul_eq_mul_div, neg_div]

/-- A second coordinate derivative contains the squared first derivative of the action
and the scaled second derivative of the action. -/
theorem second_deriv_cole_hopf {S G : ℝ → ℝ} {Sxx x : ℝ}
    (hS : ∀ y, HasDerivAt S (G y) y) (hG : HasDerivAt G Sxx x) (ν N : ℝ) :
    deriv (deriv fun y ↦ coleHopf ν N (S y)) x =
      coleHopf ν N (S x) * ((-(1 / (2 * ν))) ^ 2 * (G x) ^ 2 +
        (-(1 / (2 * ν))) * Sxx) := by
  have hFirst : (deriv fun y ↦ coleHopf ν N (S y)) =
      fun y ↦ coleHopf ν N (S y) * (-(1 / (2 * ν)) * G y) :=
    funext fun y ↦ (has_deriv_at_cole_hopf (hS y) ν N).deriv
  have hSecond := ((has_deriv_at_cole_hopf (hS x) ν N).mul
    (hG.const_mul (-(1 / (2 * ν))))).deriv
  change deriv (fun y ↦ coleHopf ν N (S y) * (-(1 / (2 * ν)) * G y)) x = _ at hSecond
  rw [hFirst, hSecond]
  ring

/-- This identity relates the actual time and spatial derivatives of the transformed
action to the quadratic viscous Hamilton–Jacobi residual at the same point. -/
theorem cole_hopf_heat_residual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℝ → (ι → ℝ) → ℝ) (t : ℝ) (x : ι → ℝ)
    (ν N potential St : ℝ) (G : ι → ℝ → ℝ) (Sxx : ι → ℝ) (hν : ν ≠ 0)
    (hTime : HasDerivAt (fun τ ↦ S τ x) St t)
    (hSpace : ∀ i y, HasDerivAt (fun z ↦ S t (Function.update x i z)) (G i y) y)
    (hCurvature : ∀ i, HasDerivAt (G i) (Sxx i) (x i)) :
    let u : ℝ → (ι → ℝ) → ℝ := fun τ y ↦ coleHopf ν N (S τ y)
    deriv (fun τ ↦ u τ x) t - potential / (2 * ν) * u t x -
        ν * (∑ i, deriv (deriv fun z ↦ u t (Function.update x i z)) (x i)) =
      -u t x / (2 * ν) *
        (St + (∑ i, (G i (x i)) ^ 2) / 2 + potential - ν * ∑ i, Sxx i) := by
  dsimp
  rw [(has_deriv_at_cole_hopf hTime ν N).deriv]
  have hLap :
      (∑ i, deriv (deriv fun z ↦ coleHopf ν N (S t (Function.update x i z))) (x i)) =
        (coleHopf ν N (S t x) * (-(1 / (2 * ν))) ^ 2) * (∑ i, (G i (x i)) ^ 2) +
        (coleHopf ν N (S t x) * (-(1 / (2 * ν)))) * (∑ i, Sxx i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [second_deriv_cole_hopf (hSpace i) (hCurvature i), Function.update_eq_self]
    ring
  rw [hLap]
  field_simp
  ring

/-- With positive viscosity and normalization, the heat residual vanishes exactly
when the quadratic Hamilton–Jacobi residual vanishes. -/
theorem cole_hopf_solves_heat_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℝ → (ι → ℝ) → ℝ) (t : ℝ) (x : ι → ℝ)
    (ν N potential St : ℝ) (G : ι → ℝ → ℝ) (Sxx : ι → ℝ) (hν : 0 < ν) (hN : 0 < N)
    (hTime : HasDerivAt (fun τ ↦ S τ x) St t)
    (hSpace : ∀ i y, HasDerivAt (fun z ↦ S t (Function.update x i z)) (G i y) y)
    (hCurvature : ∀ i, HasDerivAt (G i) (Sxx i) (x i)) :
    let u : ℝ → (ι → ℝ) → ℝ := fun τ y ↦ coleHopf ν N (S τ y)
    (deriv (fun τ ↦ u τ x) t - potential / (2 * ν) * u t x =
      ν * ∑ i, deriv (deriv fun z ↦ u t (Function.update x i z)) (x i)) ↔
      St + (∑ i, (G i (x i)) ^ 2) / 2 + potential = ν * ∑ i, Sxx i := by
  dsimp
  rw [← sub_eq_zero, cole_hopf_heat_residual S t x ν N potential St G Sxx hν.ne' hTime hSpace
    hCurvature, mul_eq_zero]
  have hne : -coleHopf ν N (S t x) / (2 * ν) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (cole_hopf_pos ν (S t x) hN).ne')
      (mul_ne_zero (by norm_num) hν.ne')
  simp [hne, sub_eq_zero]

end Qatlib.Papers.ViscositySol25.MainResults
