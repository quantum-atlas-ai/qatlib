/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Fit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform bounds on the fitted coordinates at every active layer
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

/-- Radius containing every fitted sample from this finite trial grid. -/
def Grid.radius (D : Grid) := |D.start|+D.last*D.step+1

/-- All active sites lie in one bounded scaled window, including both endpoints. -/
theorem Fit.bounded (d : Fit D n l p) (hi : l ≤ i) (hj : i ≤ l+p*D.last) :
    |point n i| ≤ D.radius := by
  have hm : mesh n ≤ 1 := pow_le_one₀ (core_pos _).le (core_le_one _) (n := 2)
  have ha := (point_strict n).monotone hi
  have hb := (point_strict n).monotone hj
  rw [point_add,Nat.cast_mul] at hb
  have hv := mul_le_mul_of_nonneg_left d.width.1 (Nat.cast_nonneg (α := ℝ) D.last)
  have hu := mul_nonneg (Nat.cast_nonneg (α := ℝ) D.last) D.positive.le
  unfold Grid.radius
  exact abs_le.mpr ⟨by linarith only [ha,hm,d.left.2,hu,neg_le_abs D.start],
    by linarith only [hb,hv,d.left.1,le_abs_self D.start]⟩

/-- Every residue in a coarse cell belongs to the physical window. -/
theorem Fit.interior (d : Fit D n l p) (hi : i < D.last) (hj : j < p) :
    l+(p*i+j) < l+p*D.last ∧ l+(p*i+j) ≤ n := by
  have hh := Nat.mul_le_mul_left p hi
  rw [Nat.mul_succ] at hh
  have ht := d.valid
  omega

/-- Choose a point on the original coarse cell by undoing the rounding of
the cell origin. Both coarse nodal weights control the potential there. -/
theorem Fit.near (d : Fit D n l p) (hi : i < D.last) (hj : j < p) :
    ∃ y, |y-D.atIndex i| ≤ D.step ∧ |y-D.atIndex (i+1)| ≤ D.step ∧
      |y-point n (l+(p*i+j))| ≤ (D.last+1:ℝ)*mesh n := by
  have h₁ : (i:ℝ) ≤ D.last := by exact_mod_cast hi.le
  have h₂ : (j:ℝ) ≤ p := by exact_mod_cast hj.le
  have hj' := (mul_le_mul_of_nonneg_right h₂ (mesh_pos n).le).trans d.width.1
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (mesh_pos n).le
  refine ⟨D.atIndex i+j*mesh n,?_,?_,?_⟩
  · rwa [add_sub_cancel_left,abs_of_nonneg hp]
  · unfold Grid.atIndex
    rw [Nat.cast_succ]
    exact abs_le.mpr ⟨by linarith only [hp],by linarith only [hj',D.positive]⟩
  rw [point_add,Nat.cast_add,Nat.cast_mul,Grid.atIndex]
  have ha := mul_le_mul_of_nonneg_left d.width.1 (Nat.cast_nonneg (α := ℝ) i)
  have hb := mul_le_mul_of_nonneg_left d.width.2.le (Nat.cast_nonneg (α := ℝ) i)
  have hc := mul_le_mul_of_nonneg_right h₁ (mesh_pos n).le
  have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) D.last) (mesh_pos n).le
  exact abs_le.mpr ⟨by linarith only [ha,d.left.1,he,mesh_pos n],
    by linarith only [hb,hc,d.left.2]⟩

/-- The maximal displacement of all the rounded cell origins vanishes. -/
theorem Window.rounding (w : Window U S α β) (D : Grid) :
    Tendsto (fun n => (D.last+1:ℝ)*mesh n) U (𝓝 0) := by
  simpa only [mul_zero] using! w.small.const_mul ((D.last:ℝ)+1)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
