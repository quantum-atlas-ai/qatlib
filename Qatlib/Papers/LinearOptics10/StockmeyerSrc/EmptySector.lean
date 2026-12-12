/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.CoherentModel
public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.Gaussian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalization at zero dimension

The density comparison in [LinearOptics10], §5.1 uses normalized measures.
The empty matrix has unit Gaussian mass, so giving the comparison density a free
prefactor produces exactly the absolute error of that prefactor from one.
This calculation concerns the empty sector with unconstrained normalization.
-/

noncomputable section
open MeasureTheory
namespace Qatlib.Papers.LinearOptics10.StockmeyerSrc.CoherentModel
open Qatlib.Concepts.CountingClasses.ClassTransport
open Qatlib.Papers.LinearOptics10.StockmeyerSrc.HaarTail

/-- The empty Gram spectrum has real supremum zero. -/
theorem lambda_max_sq_empty (X : Fin 0 → Fin 0 → ℂ) : lambdaMaxSq X = 0 := by
  simp [lambdaMaxSq]

/-- Every nonnegative threshold has exactly zero empty-sector Gaussian spectral tail. -/
theorem gaussian_tail_empty (k : ℝ) (hk : 0 ≤ k) : gTail 0 k = 0 := by
  simp [gTail, lambda_max_sq_empty, not_lt_of_ge hk]

/-- The empty-sector head integral is the unnormalized density error for every c. -/
theorem head_error_empty (c : ℕ → ℕ → ℝ) (m : ℕ) (k : ℝ) (hk : 0 ≤ k) :
    deltaHeadTilde c m 0 k = |1 - c m 0| := by
  have hs : {X : Fin 0 → Fin 0 → ℂ | lambdaMaxSq X ≤ k} = Set.univ := by
    ext X
    simp [lambda_max_sq_empty, hk]
  simp only [deltaHeadTilde, hs, MeasureTheory.setIntegral_univ]
  simp [loGaussianMatDensity, reffyDensity, measureReal_def,
    Measure.volume_pi_eq_dirac (0 : Fin 0 → Fin 0 → ℂ)]

/-- The empty-sector truncation expression is the same unnormalized density error. -/
theorem trunc_distance_empty (c : ℕ → ℕ → ℝ) (m : ℕ) (δ : ℝ) :
    truncDistance c m 0 δ = |1 - c m 0| := by
  simp only [truncDistance, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    zero_div, Real.log_zero]
  rw [head_error_empty _ _ _ le_rfl]
  simp [gTail, lambda_max_sq_empty, sTail]

/-- No uniform linear bound in the tolerance holds over all prefactors,
even with the size hypothesis from the density comparison. -/
theorem unbounded_free_prefactor :
    ¬ ∀ (c : ℕ → ℕ → ℝ) (δ : ℝ), 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), n ≤ m →
        (n : ℝ) ^ 5 / δ * (Real.log ((n : ℝ) / δ)) ^ 2 ≤ (m : ℝ) →
        truncDistance c m n δ ≤ C * δ := by
  intro h
  obtain ⟨C, _, hb⟩ := h (fun m _ => (m : ℝ) + 1) 1 (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have he := hb m 0 (Nat.zero_le m) (by simp)
  rw [trunc_distance_empty] at he
  have hz : |1 - ((m : ℝ) + 1)| = (m : ℝ) := by
    have heq : 1 - ((m : ℝ) + 1) = -(m : ℝ) := by ring
    rw [heq, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
  rw [hz] at he
  norm_num at he
  exact (not_le_of_gt hm) he

end Qatlib.Papers.LinearOptics10.StockmeyerSrc.CoherentModel
