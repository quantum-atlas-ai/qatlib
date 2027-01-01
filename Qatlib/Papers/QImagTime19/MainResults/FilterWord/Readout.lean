/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterWord.Path

@[expose] public section

/-!
# Exact normalization of the response at every chosen prefix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterWord

open Matrix Finset LocalSupport LocalFilter FilterScale
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Laws Weak Away)
open Qatlib.Papers.QImagTime19.MainResults.OrderedFilters (run ratio)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op Local mean overlap)

variable {N L : ℕ} {S : Finset (Fin N)} {s : Fin L → Finset (Fin N)}
  {H : Fin L → Op N} {A : Op N} {D : Finset (Option (Fin L))}
  {ψ : State (Bits N)} {τ : ℝ}

/-- No unmarked physical product can have zero normalization. -/
theorem denominator (H : Fin L → Op N) (τ : ℝ) (A : Op N) (hψ : ‖ψ‖ = 1)
    (hD : D ⊆ updates L) (l : List (Fin L)) :
    mean ψ (run (perturb H τ A) ∅ D (order l)) ≠ 0 := by
  induction l generalizing ψ with
  | nil =>
    have hd : none ∉ D := fun h => not_update L (hD h)
    simp [order,run,hd,FilterSupport.mean_one hψ]
  | cons i l ih =>
    rw [advance H τ A ∅ i (notMem_empty _) l hψ]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (weight_pos _ _ hψ).ne')
      (ih (norm_imaginaryStep_eq_one hψ))

/-- Deleting an arbitrary set of filters computes the exact
expectation on the trajectory with precisely those updates skipped. -/
theorem readout (H : Fin L → Op N) (τ : ℝ) (A : Op N) (hψ : ‖ψ‖ = 1)
    (hD : D ⊆ updates L) (l : List (Fin L)) :
    ratio (perturb H τ A) (mean ψ) (order l) {none} D =
      mean (path (keep H D) τ l ψ) A := by
  induction l generalizing ψ with
  | nil =>
    have hd : none ∉ D := fun h => not_update L (hD h)
    simp [order,run,hd,ratio,path,perturb,FilterSupport.mean_one hψ]
  | cons i l ih =>
    rw [path_cons,←ih (norm_imaginaryStep_eq_one hψ),ratio,ratio,
      advance H τ A {none} i (by simp) l hψ,advance H τ A ∅ i (notMem_empty _) l hψ]
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (weight_pos _ _ hψ).ne')

theorem keep_all (H : Fin L → Op N) : keep H (updates L) = H := by
  funext i
  exact ite_eq_left (mem_update i)

end Qatlib.Papers.QImagTime19.MainResults.FilterWord
