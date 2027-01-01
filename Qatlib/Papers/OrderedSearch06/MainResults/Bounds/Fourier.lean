/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Bounds.Modes
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite real Fourier sums for a comparison cut
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Bounds

open Finset
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open scoped Real

variable {n k : ℕ} {ι : Type*}

/-- Cosine sum on an arbitrary part of the input labels. -/
def reSum (u : Fin n → ℝ) (S : Finset (Fin n)) (x : ℝ) :=
  ∑ i ∈ S, u i * Real.cos (i.val*x)

/-- Sine sum for the same frequencies. -/
def imSum (u : Fin n → ℝ) (S : Finset (Fin n)) (x : ℝ) :=
  ∑ i ∈ S, u i * Real.sin (i.val*x)

/-- Squared modulus of the restricted Fourier sum. -/
def energy (u : Fin n → ℝ) (S : Finset (Fin n)) (x : ℝ) :=
  reSum u S x ^ 2 + imSum u S x ^ 2

/-- Imaginary cross term for two disjoint parts, with the linear
multiplier that produces reciprocal distances after integration. -/
def cross (u : Fin n → ℝ) (S T : Finset (Fin n)) (x : ℝ) :=
  (π-x) * (reSum u S x * imSum u T x - imSum u S x * reSum u T x)

/-- Pairing two modes in an energy gives a cosine at the difference. -/
theorem energy_sum (u : Fin n → ℝ) (S : Finset (Fin n)) (x : ℝ) :
    energy u S x = ∑ i ∈ S, ∑ j ∈ S,
      u i * u j * Real.cos ((j.val-(i.val:ℝ))*x) := by
  unfold energy reSum imSum
  simp_rw [sq,sum_mul,mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sub_mul,Real.cos_sub]
  ring

/-- The antisymmetric pairing gives the sine of each difference. -/
theorem cross_sum (u : Fin n → ℝ) (S T : Finset (Fin n)) (x : ℝ) :
    cross u S T x = ∑ i ∈ S, ∑ j ∈ T,
      u i * u j * ((π-x) * Real.sin ((j.val-(i.val:ℝ))*x)) := by
  unfold cross reSum imSum
  simp_rw [sum_mul,mul_sum]
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sub_mul (j.val:ℝ),Real.sin_sub]
  ring

/-- The square integral reduces exactly to the sum of the squared
coefficients on the specified side. -/
theorem energy_integral (u : Fin n → ℝ) (S : Finset (Fin n)) :
    (∫ x in (0:ℝ)..2*π, energy u S x) = 2*π * ∑ i ∈ S, (u i)^2 := by
  simp_rw [energy_sum]
  rw [intervalIntegral.integral_finsetSum (fun _ _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_finsetSum (fun _ _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [intervalIntegral.integral_const_mul,cosine]
  rw [sum_eq_single i]
  · rw [ite_eq_left rfl]
    ring
  · exact fun j _ hj => by simp [Ne.symm hj]
  · exact fun h => (h hi).elim

/-- A strict separation of the two frequency sets prevents a zero
denominator in the reciprocal-distance kernel. -/
theorem cross_integral (u : Fin n → ℝ) (S T : Finset (Fin n))
    (h : ∀ i ∈ S, ∀ j ∈ T, i < j) :
    (∫ x in (0:ℝ)..2*π, cross u S T x) =
      2*π * ∑ i ∈ S, ∑ j ∈ T, u i*u j / (j.val-(i.val:ℝ)) := by
  simp_rw [cross_sum]
  rw [intervalIntegral.integral_finsetSum (fun _ _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_finsetSum (fun _ _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _),mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [intervalIntegral.integral_const_mul,sine _ _ (h i hi j hj)]
  ring

end Qatlib.Papers.OrderedSearch06.MainResults.Bounds
