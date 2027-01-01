/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.RealField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Both energy levels vary continuously for arbitrary signed costs

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}


namespace Crossing

/-- The maximal absolute diagonal entry bounds the quadratic form also for negative costs. -/
theorem diagonal_size (f : Reg n → ℝ) (u : Reg n → ℝ) :
    |qform (diagonal f) u| ≤ ‖f‖ * (u ⬝ᵥ u) := by
  simp only [qform, dotProduct, mulVec_diagonal]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h : |f i| ≤ ‖f‖ := by simpa using norm_le_pi_norm f i
  rw [show u i * (f i * u i) = f i * (u i)^2 by ring, abs_mul,
    abs_of_nonneg (sq_nonneg (u i)), ← sq]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- Form control of an arbitrary affine cost interpolation in actual energy units. -/
theorem form_move (f : Reg n → ℝ) (s t : ℝ) (u : Reg n → ℝ) :
    qform (field f s) u ≤ qform (field f t) u + ((‖f‖+n)*|s-t|)*(u ⬝ᵥ u) := by
  obtain ⟨hl, hh⟩ := kinetic_bound u
  obtain ⟨hm, hp⟩ := abs_le.mp (diagonal_size f u)
  have h : |qform (diagonal f) u - qform (kinetic n) u| ≤ (‖f‖+n)*(u ⬝ᵥ u) := by
    rw [abs_le]
    constructor <;> nlinarith
  have e := mul_le_mul_of_nonneg_left h (abs_nonneg (s-t))
  rw [← abs_mul] at e
  rw [affine_form, affine_form]
  linarith [(abs_le.mp e).2]

/-- Continuity of both ordered eigenvalues, allowing either of them to be multiple. -/
theorem continuous_levels [NeZero n] (f : Reg n → ℝ) :
    Continuous (bottom f) ∧ Continuous (upper f) := by
  have l : ∀ s t, dist (bottom f s) (bottom f t) ≤ (‖f‖+n) * dist s t := by
    intro s t
    have a := low_compare (field_hermitian f s) (field_hermitian f t) _ (form_move f s t)
    have b := low_compare (field_hermitian f t) (field_hermitian f s) _ (form_move f t s)
    rw [abs_sub_comm t s] at b
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    unfold bottom
    constructor <;> linarith
  have u : ∀ s t, dist (upper f s) (upper f t) ≤ (‖f‖+n) * dist s t := by
    intro s t
    have a := second_compare (field_hermitian f s) (field_hermitian f t) _ (form_move f s t)
    have b := second_compare (field_hermitian f t) (field_hermitian f s) _ (form_move f t s)
    rw [abs_sub_comm t s] at b
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    unfold upper
    constructor <;> linarith
  exact ⟨(LipschitzWith.of_dist_le' l).continuous, (LipschitzWith.of_dist_le' u).continuous⟩

end Crossing

end Qatlib.Papers.AdiabPower02.MainResults.Physical
