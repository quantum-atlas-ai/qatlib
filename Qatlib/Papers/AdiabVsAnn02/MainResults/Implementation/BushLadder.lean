/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushTranslate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The translated harmonic lower barrier on every finite spin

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

/-- The potential on the auxiliary spin, retaining the exact finite correction. -/
def diagonal (n : ℕ) (a : ℝ) (i : ℕ) :=
  quartic a (site n i) + Hermite.slope width*Hermite.error n i

/-- A scalar finite model with mesh asymptotically matched to the physical one. -/
def bench (n : ℕ) (a : ℝ) (g : ℕ → ℝ) :=
  weighted n (diagonal n a) g + Hermite.kinetic n width g

/-- Multiplication by the centered perturbation in the position basis. -/
def change (n : ℕ) (g : ℕ → ℝ) (i : ℕ) := probe (site n i)*g i

/-- The translated form is the unchanged harmonic ladder plus a multiplication operator. -/
theorem bench_eq (h : Dual n f g) (a : ℝ) :
    bench n a g = weighted n (number width) f+weighted n (fun i => rest a (site n i)) g := by
  have hu := h.number_cost width_pos a
  rw [Hermite.cost] at hu
  have hv : weighted n (diagonal n a) g - weighted n (Hermite.field n width a) g =
      weighted n (fun i => rest a (site n i)) g -
        weighted n (fun i => Hermite.residual width a (location n width i)) g := by
    simp only [weighted,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [diagonal,Hermite.field,rest,Hermite.residual,site,add_sub_cancel_right]
    ring
  rw [bench]
  linarith only [hu,hv]

/-- The ladder and its codimension-two restriction at all sizes. -/
theorem ladder_bound (h : Dual n f g) (ha : Band a) :
    weighted n (number width) f-0.51*mass₁ n f ≤ bench n a g := by
  rw [bench_eq h,← h.mass,sub_eq_add_neg]
  apply add_le_add le_rfl
  rw [mass₁,mul_sum,← sum_neg_distrib,weighted]
  refine sum_le_sum fun i _ => ?_
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right (rest_bound ha _) (sq_nonneg _)

/-- The two missing occupations force a strict barrier above the second level. -/
theorem third_bound (h : Dual n f g) (ha : Band a) (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    0.71*mass₁ n g ≤ bench n a g := by
  refine le_trans ?_ (ladder_bound h ha)
  rw [h.mass,le_sub_iff_add_le,← add_mul,mass₁,mul_sum,weighted]
  refine sum_le_sum fun i _ => ?_
  match i with
  | 0 => simp [h₀]
  | 1 => simp [h₁]
  | i+2 =>
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hi : (2:ℝ) ≤ ↑(i+2) := by exact_mod_cast Nat.le_add_left 2 i
    rw [number]
    linarith only [slope_range.1,mul_le_mul_of_nonneg_left hi (slope_pos width_pos).le]

/-- Control the norm of the perturbation by the energy for arbitrary inputs. -/
theorem change_bound (hn : 1 ≤ n) (ha : Band a) (g : ℕ → ℝ) :
    1.7*mass₁ n (change n g)-0.46*mass₁ n g ≤ bench n a g := by
  rw [bench]
  apply le_add_of_le_of_nonneg _ (kinetic_nonneg width_pos _ _)
  simp only [mass₁,mul_sum,← sum_sub_distrib,weighted]
  refine sum_le_sum fun i hi => ?_
  have hu := error_nonneg hn (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [change,mul_pow,← mul_assoc,← sub_mul,diagonal]
  exact mul_le_mul_of_nonneg_right ((well_bound ha _).trans
    (le_add_of_nonneg_right (mul_nonneg (slope_pos width_pos).le hu))) (sq_nonneg _)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
