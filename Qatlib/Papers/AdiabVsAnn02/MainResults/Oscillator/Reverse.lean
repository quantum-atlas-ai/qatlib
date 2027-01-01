/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Gradient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compact scalar trials obtained from all finite physical vectors
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- The scalar interpolation grid at all physical layers. -/
def actualGrid (n : ℕ) : Grid := ⟨n,point n 0,mesh n,mesh_pos _⟩

/-- The oscillator coordinate of each physical grid node is exact. -/
theorem actual_point (n i : ℕ) : (actualGrid n).atIndex i = point n i := by
  simpa [actualGrid,Grid.atIndex] using (point_add n 0 i).symm

/-- The projected profile has zero endpoint data on every sufficiently large chain. -/
theorem projected_ends (hU : (U : Filter ℕ) ≤ atTop) (he : 0 < ε) (S : ℕ → ℝ) :
    ∀ᶠ n in U, ∀ F, Dirichlet n (project n (S n) ε F) := by
  filter_upwards [grid_ends hU (-(1/ε)) (1/ε)] with n hn F
  exact ⟨project_zero he (by linarith only [hn.1,neg_le_abs (point n 0)]) _ _,
    project_zero he (hn.2.le.trans (le_abs_self _)) _ _⟩

/-- Local energy, after projection, compared with any nodal bound close
to the physical diagonal on the support. -/
theorem Safe.project_weight (hs : Safe n s β) (hi : i ≤ n) (he : 0 < ε)
    (hb : |point n i| ≤ 1/ε → a ≤ weight n s β i+ε) (F : ℕ → ℝ × ℝ) :
    a*project n s ε F i^2 ≤ (1+ε)^2*layer n s β i (F i) := by
  have hl := hs.diagonal i (F i)
  have hu := hs.one hi
  have hh : 0 ≤ weight n s β i := zero_le_one.trans hu
  by_cases hx : |point n i| ≤ 1/ε
  · have hc : a ≤ (1+ε)^2*weight n s β i := by
      linarith only [hb hx,le_mul_of_one_le_right he.le hu,
        mul_nonneg (sq_nonneg ε) hh,he]
    exact (mul_le_mul hc (project_contract he.le n i s F) (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) hh)).trans
        (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hl (sq_nonneg _))
  rw [project_zero he (le_of_not_ge hx),zero_pow (by decide),mul_zero]
  exact mul_nonneg (sq_nonneg _) ((mul_nonneg hh (mass₂_nonneg _)).trans hl)

/-- Choose the same nodal majorants for the images of all physical vectors.
The estimate only uses near-diagonal approximation inside the cutoff. -/
theorem Window.projected_weights (w : Window U S α β) (he : 0 < ε) :
    ∀ᶠ n in U, ∃ c, (actualGrid n).Covers α β c ∧ ∀ F,
      weighted n c (project n (S n) ε F) ≤
        (1+ε)^2*∑ i ∈ range (n+1), layer n (S n) β i (F i) := by
  filter_upwards [w.safe,w.local_estimate (R := 1/ε) he w.small] with n hs hv
  obtain ⟨c,hc,ht⟩ := (actualGrid n).maximal w.high
  refine ⟨c,hc,?_⟩
  intro F
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hm := Nat.le_of_lt_succ (mem_range.mp hi)
  refine hs.project_weight hm he ?_ F
  intro hx
  obtain ⟨y,hy,hz⟩ := ht i
  rw [actual_point] at hy
  have hb := (abs_le.mp ((hv i hm hx).2 y hy)).1
  linarith only [hb,hz]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
