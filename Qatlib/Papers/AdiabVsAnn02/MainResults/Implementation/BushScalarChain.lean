/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushWeightedGradient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The auxiliary spin satisfies the weighted chain inequality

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

/-- One scalar chain as a two-component sequence with the second component zero. -/
def single (f : ℕ → ℝ) (i : ℕ) : ℝ × ℝ := (f i,0)

/-- Coefficient of a squared difference on the translated spin. -/
def stiffness (n i : ℕ) := Hermite.slope width*Coherent.edge n i

/-- Exact scalar squared norm in the embedding. -/
theorem single_norm (f : ℕ → ℝ) (i : ℕ) : mass₂ (single f i) = f i^2 := by simp [single,mass₂]

/-- The scalar increment has its ordinary squared norm. -/
theorem single_step (f : ℕ → ℝ) (i : ℕ) :
    mass₂ (single f (i+1)-single f i) = (f (i+1)-f i)^2 := by simp [mass₂,single]

/-- The coordinate step is uniformly at most one. -/
theorem spacing_small (n : ℕ) : spacing n width ≤ 1 := by
  have hh : 1 ≤ Hermite.radius n := one_le_sqrt.mpr (mark_ge n)
  rw [spacing,div_le_one (radius_pos _)]
  exact (by norm_num [width] : 2*width ≤ 1).trans hh

/-- The exact grid step before translation. -/
theorem site_step (n i : ℕ) : site n (i+1)-site n i = spacing n width := by
  rw [site,site,location_add,Nat.cast_one,one_mul]
  ring

/-- The limiting kinetic coefficient is smaller than one. -/
theorem kinetic_le : kineticRate ≤ 1 := by
  have h := NumberData.kinetic_bounds.2
  norm_num [NumberData.den] at h
  linarith only [h]

/-- Both bounds on the edge terms hold uniformly through the last link. -/
theorem stiffness_bounds (hi : i < n) :
    0 ≤ stiffness n i ∧ stiffness n i*spacing n width^2 ≤ 1 := by
  rw [stiffness,← intensity_eq width_pos,div_mul_cancel₀ _
    (sq_pos_of_pos (spacing_pos _ width_pos)).ne']
  exact ⟨div_nonneg (intensity_nonneg _ _) (sq_nonneg _),(intensity_upper hi).trans kinetic_le⟩

/-- A linear coercive lower bound on the auxiliary field. -/
theorem scalar_site (ha : Band a) (hn : 1 ≤ n) (hi : i ≤ n) :
    weightAt (site n i) ≤ diagonal n a i+4 := by
  let x := site n i
  have hh := well_bound ha x
  unfold probe at hh
  have hx := sq_nonneg (|x|-1)
  rw [sub_sq,sq_abs] at hx
  have hz : 1+|x| ≤ quartic a x+4 := by
    linarith only [hh,hx,sq_nonneg (x^2-0.5),sq_nonneg x,show 0 ≤ x^4 by positivity]
  rw [diagonal,weightAt]
  exact hz.trans (by linarith only [mul_nonneg (slope_pos width_pos).le (error_nonneg hn hi)])

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
