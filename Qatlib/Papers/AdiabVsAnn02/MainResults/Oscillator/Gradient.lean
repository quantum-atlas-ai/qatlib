/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.ProjectedEdge
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of the projected kinetic energy on the entire chain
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

/-- The finite vector has no projected mass outside the cutoff radius. -/
theorem project_zero (he : 0 < ε) (hi : 1/ε ≤ |point n i|) (s : ℝ) (F : ℕ → ℝ × ℝ) :
    project n s ε F i = 0 := by rw [project,tent_zero he hi,zero_mul]

/-- The projected kinetic cost is small on a physical edge throughout the chain,
including the transition to the region where the trial vanishes. -/
theorem projected_link (hs : s ∈ Set.Ioo (0:ℝ) 1) (he : 0 < ε) (hu : ε ≤ 1)
    (ht : turn n s ≤ ε^2)
    (hc : |point n i| ≤ 1/ε+1 → kineticRate ≤ (1+ε)*tension n s i) (F : ℕ → ℝ × ℝ) :
    kineticRate/mesh n^2*(project n s ε F (i+1)-project n s ε F i)^2 ≤
      (1+ε)^2*link n s i (F i) (F (i+1))+4*kineticRate*ε*mass₂ (F i) := by
  have hk := kinetic_pos
  have hm := mesh_pos n
  by_cases hi : |point n i| ≤ 1/ε+1
  · refine (mul_le_mul_of_nonneg_left (project_jump hs he hu ht i F)
      (by positivity : 0 ≤ kineticRate/mesh n^2)).trans ?_
    rw [mul_add,link]
    apply add_le_add
    · rw [← mul_assoc,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (mass₂_nonneg _)
      rw [div_mul_eq_mul_div,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left (hc hi) (by positivity : 0 ≤ 1+ε)]
    apply le_of_eq
    field_simp
  have ho : 1/ε ≤ |point n i| := by linarith only [hi]
  have hh : 1/ε ≤ |point n (i+1)| := by
    have ht' := abs_sub_abs_le_abs_sub (point n i) (point n (i+1))
    rw [abs_sub_comm,increment,add_sub_cancel_left,abs_of_pos hm] at ht'
    rw [increment]
    linarith only [ht',hi,pow_le_one₀ (core_pos n).le (core_le_one n) (n := 2),
      show mesh n = core n^2 from rfl]
  rw [project_zero he hh,project_zero he ho,sub_self,zero_pow (by decide),mul_zero,link]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg
    (div_nonneg (tension_nonneg hs.2.le n i) (sq_nonneg _)) (mass₂_nonneg _)))
    (mul_nonneg (by positivity) (mass₂_nonneg _))

/-- A relative lower estimate on the true kinetic coefficients throughout
the fixed cutoff window. -/
theorem Window.kinetic_lower (w : Window U S α β) (he : 0 < ε) (R : ℝ) :
    ∀ᶠ n in U, ∀ i, i ≤ n → |point n i| ≤ R →
      kineticRate ≤ (1+ε)*tension n (S n) i := by
  have hv := kinetic_pos
  have hp : 0 < 1+ε := by positivity
  filter_upwards [w.local_estimate (R := R)
    (div_pos (mul_pos he hv) hp) w.small] with n h i hi hr
  have ht := (abs_le.mp (h i hi hr).1).1
  rw [← neg_div,div_le_iff₀ hp] at ht
  linarith only [ht]

/-- Kinetic cost after localization and projection, uniformly for all real inputs. -/
theorem Window.projected_motion (w : Window U S α β) (he : 0 < ε) (hu : ε ≤ 1) :
    ∀ᶠ n in U, ∀ F, kineticRate/mesh n^2*jumps n (project n (S n) ε F) ≤
      (1+ε)^2*(∑ i ∈ range n, link n (S n) i (F i) (F (i+1)))+
        4*kineticRate*ε*total n F := by
  filter_upwards [w.inside,w.turn_zero.eventually (gt_mem_nhds (sq_pos_of_pos he)),
    w.kinetic_lower he (1/ε+1)] with n hs ht hv F
  have hh := sum_le_sum (s := range n) fun i hi =>
    projected_link hs he hu ht.le (hv i (mem_range.mp hi).le) F
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
  refine hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_
    (by have hk := kinetic_pos;positivity)) _)
  rw [total,sum_range_succ]
  exact le_add_of_nonneg_right (mass₂_nonneg _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
