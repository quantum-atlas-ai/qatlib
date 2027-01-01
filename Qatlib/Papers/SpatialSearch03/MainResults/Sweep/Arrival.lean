/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.SearchState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Error at and before the junction of the two segments

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath.BornBridge

/-- Combining displacement of the true walk and closeness of the ground
vector to the uniform input. -/
theorem arrival_bound (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate)
    {L t a : ℝ} (hl : 0 < L) (hw : 0 < width n d) (hy : L*width n d ≤ y^2)
    (ht : t ∈ Set.Icc 0 a) :
    ‖toEuclidean_fromVec (searchState w rate t - ground w y)‖ ≤
      a / Real.sqrt ((n:ℝ)^d) + 2/L := by
  refine (state_triangle _ (Uniform (V n d)) _).trans (add_le_add ?_ ?_)
  · rw [div_eq_inv_mul]
    apply (ramp_bound w h ht.1).trans
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · rw [state_symm]
    exact ground_initial w hl hw hy

/-- The entrance ramp stays close to an instantaneous ground vector
at each time, even for an arbitrarily large initial offset. -/
theorem tracks_ramp (w : V n d) {B L Y a t : ℝ} (q : ℝ)
    (hb : 0 ≤ B) (hl : 0 < L) (hw : 0 < width n d)
    (hy : 0 ≤ Y) (hY : L*width n d ≤ Y^2) (ha : 0 < a) (ht : t ∈ Set.Icc 0 a) :
    TracksAt w (program n d B Y q a) t (a / Real.sqrt ((n:ℝ)^d) + 2/L) := by
  obtain ⟨u,hu,he⟩ := ramp_coordinate n d hb hy ha ht.2 q
  refine tracks_of_profile w he.symm (norm_one (α:=ℂ)) ?_
  rw [one_smul]
  exact arrival_bound w (program_continuous _ _ _ _ _ _) hl hw
    (hY.trans (pow_le_pow_left₀ hy hu 2)) ht

/-- Uniform error budget, including initialization, the ground profile
tail and all three terms from the corrected-state argument. -/
def errorBound (n d : ℕ) (L Y q a : ℝ) :=
  a / Real.sqrt ((n:ℝ)^d) + 2/L + 3*(pathBound d*(1+Y)/q)

/-- The sweep track begins with the state actually delivered by the
ramp, in the same time-ordered evolution. -/
theorem sweep_distance (w : V n d) (B : ℝ) {L Y q a t : ℝ}
    (hl : 0 < L) (hw : 0 < width n d) (hY : L*width n d ≤ Y^2)
    (ha : 0 < a) (hq : 0 < q) (ht : t ∈ Set.Icc a (a+q*Y)) :
    ‖toEuclidean_fromVec (searchState w (program n d B Y q a) t -
      dynamical n d Y q a t • ground w (coordinate Y q a t))‖ ≤ errorBound n d L Y q a := by
  have h := program_continuous n d B Y q a
  have hu := track_ground w h hq ht (fun _ hu => program_last _ _ _ _ _ hu.1)
    (searchState w (program n d B Y q a) a)
  rw [searchState_continue w h] at hu
  exact hu.trans (add_le_add (arrival_bound w h hl hw hY (Set.right_mem_Icc.mpr ha.le))
    (le_refl _))

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
