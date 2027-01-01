/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterWord.Input

@[expose] public section

/-!
# The measured trajectory of the selected filters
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

/-- Omitted updates are represented by zero Hamiltonian terms, so
the physical indexing and the number of time slots are unchanged. -/
def keep (H : Fin L → Op N) (D : Finset (Option (Fin L))) (j : Fin L) :=
  if some j ∈ D then H j else 0

/-- A normalized pulse sequence in its original chronological order. -/
def path (H : Fin L → Op N) (τ : ℝ) (l : List (Fin L)) (ψ : State (Bits N)) :=
  l.foldl (fun φ i => imaginaryStep (H i) τ φ) ψ

theorem path_cons (H : Fin L → Op N) (τ : ℝ) (l : List (Fin L))
    (i : Fin L) (ψ : State (Bits N)) :
    path H τ (i::l) ψ = path H τ l (imaginaryStep (H i) τ ψ) := rfl

theorem normalized (H : Fin L → Op N) (τ : ℝ) (l : List (Fin L)) (hψ : ‖ψ‖ = 1) :
    ‖path H τ l ψ‖ = 1 := by
  induction l generalizing ψ with
  | nil => exact hψ
  | cons i l ih => exact ih (norm_imaginaryStep_eq_one hψ)

/-- The exact weight in the normalization of one step cancels
when numerator and denominator are propagated together. -/
theorem one (G X : Op N) (τ : ℝ) (hψ : ‖ψ‖ = 1) :
    mean ψ ((filterOp G τ)ᴴ*X*filterOp G τ) =
      (weight G τ ψ:ℂ) * mean (imaginaryStep G τ ψ) X := by
  have hn : act (filterOp G τ) ψ ≠ 0 := by
    intro he
    have hh := weight_pos G τ hψ
    simp [weight,he] at hh
  rw [mean,act_mul,act_mul,← FilterIdentity.move]
  exact (FilterIdentity.rescale X hn).symm

theorem advance (H : Fin L → Op N) (τ : ℝ) (A : Op N) (P : Finset (Option (Fin L)))
    (i : Fin L) (hi : some i ∉ P) (l : List (Fin L)) (hψ : ‖ψ‖ = 1) :
    mean ψ (run (perturb H τ A) P D (order (i::l))) =
      (weight (keep H D i) τ ψ:ℂ) * mean (imaginaryStep (keep H D i) τ ψ)
        (run (perturb H τ A) P D (order l)) := by
  rw [←one _ _ _ hψ]
  change mean ψ (run _ _ _ (some i :: order l)) = _
  by_cases h : some i ∈ D
  · simp only [run,hi,h,perturb,keep,ite_true,ite_false,FilterSupport.change,
      add_sub_cancel]
  · simp [run,hi,h,keep,filterOp]

end Qatlib.Papers.QImagTime19.MainResults.FilterWord
