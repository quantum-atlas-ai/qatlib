/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Reverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Joint energy and mass bounds for projection to the scalar mesh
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

/-- Dimensionless upper loss factor for the scalar trial energy. -/
def inflate (ε : ℝ) := (1+ε)^2+4*kineticRate*ε

/-- This factor is strictly positive at any nonnegative cutoff slope. -/
theorem inflate_pos (he : 0 ≤ ε) : 0 < inflate ε := by
  have hh := kinetic_pos
  unfold inflate
  positivity

/-- The energy of each projected scalar trial is bounded by the
physical form times the same small loss factor. -/
theorem Window.projected_cost (w : Window U S α β) (he : 0 < ε) (hu : ε ≤ 1) :
    ∀ᶠ n in U, ∃ c, (actualGrid n).Covers α β c ∧ ∀ F,
      (actualGrid n).cost c (project n (S n) ε F) ≤ inflate ε*form n (S n) β F := by
  filter_upwards [w.safe,w.projected_motion he hu,w.projected_weights he] with n hs hm hv
  obtain ⟨c,hc,ht⟩ := hv
  refine ⟨c,hc,fun F => ?_⟩
  have ha := mul_le_mul_of_nonneg_left (hs.majorizes F)
    (by have hp := kinetic_pos;positivity : 0 ≤ 4*kineticRate*ε)
  rw [inflate,add_mul]
  refine (add_le_add (ht F) (hm F)).trans ?_
  rw [form] at ha ⊢
  linarith only [ha]

/-- The missing mass in the piecewise linear lower estimate is controlled
by the kinetic energy multiplied by the square of the mesh. -/
theorem Grid.Covers.difference (hc : D.Covers α β c) (f : ℕ → ℝ) :
    jumps D.last f ≤ (D.step^2/kineticRate)*D.cost c f := by
  have hp := kinetic_pos
  have hh := D.positive
  have hv : 0 ≤ weighted D.last c f := (mass₁_nonneg _ _).trans (hc.mass f)
  rw [Grid.cost,mul_add,← mul_assoc]
  rw [show D.step^2/kineticRate*(kineticRate/D.step^2) = 1 by field_simp,one_mul]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) hv)

/-- The compactly supported image of every physical vector satisfies all
the scalar trial inequalities at once, with errors proportional to its energy. -/
theorem Window.transfer (w : Window U S α β) (he : 0 < ε) (hu : ε ≤ 1) :
    ∀ᶠ n in U, ∃ c, (actualGrid n).Covers α β c ∧ ∀ F,
      Dirichlet n (project n (S n) ε F) ∧
      total n F-2*ε*form n (S n) β F ≤ capacity n (project n (S n) ε F) ∧
      (actualGrid n).cost c (project n (S n) ε F) ≤ inflate ε*form n (S n) β F := by
  have hh := (((w.small.pow 2).div_const kineticRate).mul_const (inflate ε))
  rw [zero_pow (by decide),zero_div,zero_mul] at hh
  filter_upwards [w.safe,w.projected_cost he hu,projected_ends w.large he S,
    w.root_error.eventually (gt_mem_nhds he),hh.eventually (gt_mem_nhds he)]
    with n hs hv hd hp hm
  obtain ⟨c,hc,ht⟩ := hv
  refine ⟨c,hc,fun F => ⟨hd F,?_,ht F⟩⟩
  have h₁ := hs.mass he.le hp.le F
  have h₂ := (hc.difference (project n (S n) ε F)).trans
    (mul_le_mul_of_nonneg_left (ht F)
      (div_nonneg (sq_nonneg _) kinetic_pos.le))
  have hx : 0 ≤ total n F := sum_nonneg fun _ _ => mass₂_nonneg _
  have hy := mul_le_mul_of_nonneg_right hm.le (hx.trans (hs.majorizes F))
  rw [← mul_assoc] at h₂
  have hj : jumps n (project n (S n) ε F) ≤ ε*form n (S n) β F := h₂.trans hy
  rw [capacity]
  linarith only [h₁,hj]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
