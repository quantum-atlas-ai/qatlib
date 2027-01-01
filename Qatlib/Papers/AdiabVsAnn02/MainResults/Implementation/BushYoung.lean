/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushDefectForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A signed square estimate for the correction relative to a low eigenstate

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

/-- A quadratic perturbation with a site weight and a relative bond weight. -/
def effect (n : ℕ) (X W f : ℕ → ℝ) :=
  weighted n X f + ∑ i ∈ range n, W i*bondCost n f i

/-- The same form with both weights squared. -/
def expense (n : ℕ) (X W f : ℕ → ℝ) :=
  effect n (fun i => X i^2) (fun i => W i^2) f

/-- A single signed variation. The constant 12 matches the uniform excess bound. -/
theorem signed_square (x y c d z : ℝ) :
    |d*(z*x^2-c^2*(z*y^2))| ≤
      (x-c*y)^2/12+6*d^2*(z^2*x^2+c^2*(z^2*y^2)) := by
  have hm := sq_nonneg (d*z*(x-c*y))
  rw [abs_le]
  constructor
  · linarith only [hm,sq_nonneg ((x-c*y)+6*d*z*(x+c*y))]
  linarith only [hm,sq_nonneg ((x-c*y)-6*d*z*(x+c*y))]

/-- Nodal sum with the same numerical constants. -/
theorem site_young (n : ℕ) (X f g : ℕ → ℝ) (c d : ℝ) :
    |d*(weighted n X f-c^2*weighted n X g)| ≤ mass₁ n (f-c • g)/12+
      6*d^2*(weighted n (fun i => X i^2) f+c^2*weighted n (fun i => X i^2) g) := by
  simp only [weighted,mass₁,mul_sum,← sum_sub_distrib,← sum_add_distrib,sum_div,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => signed_square _ _ _ _ _)

/-- Difference of two gradients on a single edge, with the signed
weights outside the nonnegative stiffness. -/
theorem bond_young (hi : i < n) (W f g : ℕ → ℝ) (c d : ℝ) :
    |d*(W i*bondCost n f i-c^2*(W i*bondCost n g i))| ≤
      bondCost n (f-c • g) i/12+
        6*d^2*(W i^2*bondCost n f i+c^2*(W i^2*bondCost n g i)) := by
  have hp := (stiffness_bounds hi).1
  have ht := mul_le_mul_of_nonneg_left
    (signed_square (f (i+1)-f i) (g (i+1)-g i) c d (W i)) hp
  rw [← abs_of_nonneg hp,← abs_mul,abs_of_nonneg hp] at ht
  simp only [bondCost,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  convert ht using 1
  · congr 1
    ring
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
