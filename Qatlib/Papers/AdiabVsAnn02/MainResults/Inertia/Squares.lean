/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Eliminate
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Completion of squares for a tridiagonal form

The proof explicitly matches the two boundary rows. No spectral
ordering assumption or division occurs in this algebraic identity.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

open Finset

variable {n : ℕ}

/-- Quadratic form with diagonal d and off-diagonal entries -b. -/
def tri (d : Fin (n+1) → ℝ) (b : Fin n → ℝ) (x : Fin (n+1) → ℝ) :=
  (∑ i, d i * (x i)^2) - ∑ i : Fin n, 2 * b i * x i.castSucc * x i.succ

/-- Diagonal quadratic form with signed weights. -/
def diagonal (p x : Fin (n+1) → ℝ) := ∑ i, p i * (x i)^2

private theorem initial (d p : Fin (n+1) → ℝ) (a : Fin n → ℝ) (x : Fin (n+1) → ℝ)
    (h₀ : d 0 = p 0) (h : ∀ i : Fin n, d i.succ = p i.succ + p i.castSucc*(a i)^2) :
    diagonal d x = diagonal p x + ∑ i : Fin n, p i.castSucc*(a i)^2*(x i.succ)^2 := by
  unfold diagonal
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => p i * x i^2),add_assoc,h₀,
    ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by rw [h i,add_mul]

/-- Exact factorization of the real quadratic form. -/
theorem complete (d p : Fin (n+1) → ℝ) (a b : Fin n → ℝ)
    (h₀ : d 0 = p 0) (h : ∀ i : Fin n, d i.succ = p i.succ + p i.castSucc*(a i)^2)
    (hb : ∀ i : Fin n, b i = p i.castSucc*a i) (x : Fin (n+1) → ℝ) :
    tri d b x = diagonal p (eliminate a x) := by
  change diagonal d x - (∑ i, 2*b i*x i.castSucc*x i.succ) = _
  rw [initial d p a x h₀ h,add_sub_assoc,
    ← sum_sub_distrib]
  unfold diagonal
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (fun i => p i * (eliminate a x i)^2),
    last,add_right_comm,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [earlier,hb]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
