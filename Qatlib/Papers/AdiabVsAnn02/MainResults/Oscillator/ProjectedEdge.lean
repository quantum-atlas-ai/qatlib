/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Projection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A local kinetic estimate for the projected trial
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

/-- Projecting direction incorporating the Lipschitz cutoff. -/
def atom (n : ℕ) (s ε : ℝ) (i : ℕ) := tent ε (point n i) • ray n s i

/-- Cauchy inequality for the two root amplitudes. -/
theorem pair_bound₂ (v w : ℝ × ℝ) : pair₂ v w^2 ≤ mass₂ v*mass₂ w := by
  rw [pair₂,mass₂,mass₂]
  linarith only [sq_nonneg (v.1*w.2-v.2*w.1)]

/-- The squared norm of the projecting direction is at most one. -/
theorem atom_contract (he : 0 ≤ ε) (n i : ℕ) (s : ℝ) : mass₂ (atom n s ε i) ≤ 1 := by
  have ha := mass_lift n i s (fun j => tent ε (point n j))
  exact ha.trans_le (pow_le_one₀ (tent_unit he _).1 (tent_unit he _).2)

/-- The projecting direction changes by an arbitrarily small multiple of
the grid spacing when both the field variation and cutoff are small. -/
theorem atom_step (hs : s ∈ Set.Ioo (0:ℝ) 1) (he : 0 ≤ ε)
    (ht : turn n s ≤ ε^2) (i : ℕ) :
    mass₂ (atom n s ε (i+1)-atom n s ε i) ≤ 2*ε^2*mesh n^2 := by
  have hh := (mul_le_of_le_one_left (tent_unit he (point n (i+1))).1
    (tent_unit he (point n i)).2).trans (tent_unit he (point n (i+1))).2
  have ha := (mul_le_of_le_one_left (mass₂_nonneg (ray n s (i+1)-ray n s i)) hh).trans
    ((ray_step hs n i).trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _)))
  rw [atom,atom,ray,ray,lift_distance]
  unfold ray at ha
  linarith only [ha,tent_step he n i]

private theorem error_algebra (he : 0 < ε) (hu : ε ≤ 1) {M : ℝ}
    (hx : x^2 ≤ a) (hy : y^2 ≤ 2*ε^2*M) (hM : 0 ≤ M) :
    (x+y)^2 ≤ (1+ε)*a+4*ε*M := by
  have hh := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1+ε by positivity)
  apply le_of_mul_le_mul_left _ he
  linarith only [mul_le_mul_of_nonneg_left hh he.le,sq_nonneg (ε*x-y),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ 1+ε by positivity),
    mul_nonneg (mul_nonneg (sq_nonneg ε) hM) (sub_nonneg.mpr hu)]

/-- The projected difference is the sum of the projected vector difference
and the contribution from movement of the projection itself. -/
theorem project_jump (hs : s ∈ Set.Ioo (0:ℝ) 1) (he : 0 < ε) (hu : ε ≤ 1)
    (ht : turn n s ≤ ε^2) (i : ℕ) (F : ℕ → ℝ × ℝ) :
    (project n s ε F (i+1)-project n s ε F i)^2 ≤
      (1+ε)*mass₂ (F (i+1)-F i)+4*ε*(mesh n^2*mass₂ (F i)) := by
  let a := atom n s ε
  have ha := (pair_bound₂ (a (i+1)) (F (i+1)-F i)).trans
    (mul_le_of_le_one_left (mass₂_nonneg _) (atom_contract he.le _ _ _))
  have hb := (pair_bound₂ (a (i+1)-a i) (F i)).trans
    (mul_le_mul_of_nonneg_right (atom_step hs he.le ht i) (mass₂_nonneg _))
  rw [mul_assoc (2*ε^2)] at hb
  have hh : project n s ε F (i+1)-project n s ε F i =
      pair₂ (a (i+1)) (F (i+1)-F i)+pair₂ (a (i+1)-a i) (F i) := by
    simp only [a,atom,project,pair₂,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]
    ring
  rw [hh]
  exact error_algebra he hu ha hb (mul_nonneg (sq_nonneg _) (mass₂_nonneg _))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
