/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Momenta
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Resolvent coordinates for a continuously varying hopping rate

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

/-- Fourier coefficient of the positive resolvent of the free Hamiltonian
at parameter y, omitting the mark-dependent phase. -/
def kernel (m : V n d) (y : ℝ) := (1 + y^2 * energy m)⁻¹

/-- The positive magnitude of the ground energy, including the zero mode. -/
def depth (n d : ℕ) [NeZero n] (y : ℝ) :=
  (∑ m : V n d, kernel m y) / (n:ℝ)^d

/-- Choosing this hopping rate realizes the desired ground vector. -/
def coupling (n d : ℕ) [NeZero n] (y : ℝ) := y^2 * depth n d y

/-- Euclidean normalization of the unphased Fourier coefficients. -/
def lengthScale (n d : ℕ) [NeZero n] (y : ℝ) :=
  Real.sqrt (∑ m : V n d, kernel m y ^ 2)

/-- Real normalized coordinates of the ground vector. The physical phases
are inserted separately by the Fourier synthesis map. -/
def profile (m : V n d) (y : ℝ) := kernel m y / lengthScale n d y

omit [NeZero n] in
/-- The free resolvent denominator stays strictly positive through y = 0. -/
theorem denominator_pos (m : V n d) (y : ℝ) : 0 < 1 + y^2 * energy m :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (energy_nonneg m))

omit [NeZero n] in
/-- Each coefficient lies in the positive unit interval. -/
theorem kernel_range (m : V n d) (y : ℝ) : 0 < kernel m y ∧ kernel m y ≤ 1 := by
  exact ⟨inv_pos.mpr (denominator_pos m y),
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (energy_nonneg m)))⟩

/-- The weight at the zero mode is identically one. -/
theorem kernel_origin (n d : ℕ) [NeZero n] (y : ℝ) : kernel (0 : V n d) y = 1 := by
  simp [kernel,energy_zero]

/-- Normalization cannot vanish, since the zero mode always has weight one. -/
theorem lengthScale_pos (n d : ℕ) [NeZero n] (y : ℝ) : 0 < lengthScale n d y :=
  Real.sqrt_pos.mpr (sum_pos (fun i _ => pow_pos (kernel_range i y).1 _) univ_nonempty)

/-- The squared scale is the sum of the squared kernel entries. -/
theorem lengthScale_sq (n d : ℕ) [NeZero n] (y : ℝ) :
    lengthScale n d y ^ 2 = ∑ m : V n d, kernel m y ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- The mean kernel is positive for every real parameter. -/
theorem depth_pos (n d : ℕ) [NeZero n] (y : ℝ) : 0 < depth n d y :=
  div_pos (sum_pos (fun m _ => (kernel_range m y).1) univ_nonempty) (volume_pos n d)

/-- The normalized Fourier profile is real and strictly positive. -/
theorem profile_pos (m : V n d) (y : ℝ) : 0 < profile m y :=
  div_pos (kernel_range m y).1 (lengthScale_pos n d y)

/-- The normalized profile has unit Euclidean norm. -/
theorem profile_sum_sq (n d : ℕ) [NeZero n] (y : ℝ) :
    ∑ m : V n d, profile m y ^ 2 = 1 := by
  simp only [profile,div_pow,← sum_div,← lengthScale_sq]
  exact div_self (pow_ne_zero _ (lengthScale_pos n d y).ne')

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
