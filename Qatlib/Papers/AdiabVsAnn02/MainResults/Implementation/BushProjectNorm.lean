/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlling the exact omitted mass by the physical energy

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X T₁ W : ℕ → ℝ} {C M : ℝ} {v w : ℝ × ℝ} {u₁ u₂ : ℕ → ℝ × ℝ}

/-- Total scalar energy on the short physical chain at the reference shift. -/
def scalarCost (n : ℕ) (s : ℝ) (f : ℕ → ℝ) :=
  weighted n (Oscillator.weight n s reserveAt) f+motion n s f

/-- The physical mass lost at one site under the projection. -/
def missing (n : ℕ) (s : ℝ) (u : ℕ → ℝ × ℝ) (i : ℕ) := mass₂ (u i)-lower n s u i^2

/-- The local projection has norm at most one. -/
theorem missing_nonneg (n i : ℕ) (s : ℝ) (u : ℕ → ℝ × ℝ) :
    0 ≤ missing n s u i := sub_nonneg.mpr (direction_contract _ _)

/-- Summed omitted probability. -/
theorem missing_eq (n : ℕ) (s : ℝ) (u : ℕ → ℝ × ℝ) :
    ∑ i ∈ range (n+1), missing n s u i = total n u-mass₁ n (lower n s u) := by
  rw [total,mass₁,← sum_sub_distrib]
  rfl

/-- The projection does not increase the norm. -/
theorem lower_mass (n : ℕ) (s : ℝ) (u : ℕ → ℝ × ℝ) :
    mass₁ n (lower n s u) ≤ total n u := by
  rw [← sub_nonneg,← missing_eq]
  exact sum_nonneg fun _ _ => missing_nonneg _ _ _ _

/-- The omitted probability costs four powers of the critical scale,
uniformly on the full interval of sites. -/
theorem projection_loss (hs : Safe n s β) (u : ℕ → ℝ × ℝ) :
    total n u-mass₁ n (lower n s u) ≤ core n^4/(1-s)*form n s β u := by
  rw [← missing_eq,form,mul_add,mul_sum]
  have hp := div_nonneg (by positivity : 0 ≤ core n^4) (sub_nonneg.mpr hs.inside.2.le)
  apply le_add_of_le_of_nonneg
  · refine sum_le_sum fun i hi => (root_loss hs.inside.2 n i (u i)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hp
    exact le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans
      (hs.one (Nat.le_of_lt_succ (mem_range.mp hi)))) (mass₂_nonneg _))
  exact mul_nonneg hp (sum_nonneg fun i hi =>
    mul_nonneg (conduct_bounds hs.inside (mem_range.mp hi)).1 (mass₂_nonneg _))

/-- The projected diagonal cannot exceed the exact layer energy. -/
theorem projection_layer (hs : Safe n s β) (hi : i ≤ n) (u : ℕ → ℝ × ℝ) :
    Oscillator.weight n s β i*lower n s u i^2 ≤ layer n s β i (u i) :=
  (mul_le_mul_of_nonneg_left (direction_contract _ _)
    (zero_le_one.trans (hs.one hi))).trans (hs.diagonal _ _)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
