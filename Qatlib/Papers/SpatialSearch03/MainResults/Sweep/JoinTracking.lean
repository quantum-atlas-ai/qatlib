/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.JoinRange
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.GainTracking
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Arrival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Transferring the tracking estimate through a speed change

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

/-- Error after the entrance ramp and the first sweep. -/
def firstLoss (n d : ℕ) (a L g Y q : ℝ) :=
  a / Real.sqrt ((n:ℝ)^d) + 2/L + 3*(pathBound d/g*(1+Y)/q)

/-- The total includes three terms from each sweep and one charge
for the incoming state at the start of the first interval. -/
def wholeLoss (n d : ℕ) (a L g Y Z q Q : ℝ) :=
  firstLoss n d a L g Y q + 3*(pathBound d*(1+Z)/Q)

variable {B Y Z q Q a b : ℝ} {γ : ℝ → ℝ}
variable (j : Joined n d B Y Z q Q a b γ) {L g : ℝ}

include j

/-- Ground-state tracking over the whole first sweep at high hopping. -/
theorem Joined.middle_close (w : V n d) (hl : 0 < L) (hw : 0 < width n d)
    (hY : L*width n d ≤ Y^2) (hg : 0 < g) (hc : g ≤ coupling n d Z)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖toEuclidean_fromVec (searchState w γ t -
      dynamical n d Y q a t • ground w (coordinate Y q a t))‖ ≤ firstLoss n d a L g Y q := by
  have hx (u : ℝ) (hu : u ∈ Set.Icc a t) : u ∈ Set.Icc a b := ⟨hu.1,hu.2.trans ht.2⟩
  have h1 (u : ℝ) (hu : u ∈ Set.Icc a t) : g ≤ γ u := by
    rw [j.middle _ (hx u hu)]
    have h2 := j.above (hx u hu)
    exact hc.trans ((coupling_strict n d).monotoneOn j.cutoff.le (j.cutoff.le.trans h2) h2)
  have he := track_gain w j.continuous j.fast ⟨ht.1,ht.2.trans j.time.2⟩ hg
    (fun u hu => j.middle _ (hx u hu)) h1 (searchState w γ a)
  rw [searchState_continue w j.continuous] at he
  exact he.trans (add_le_add (arrival_bound w j.continuous hl hw hY
    (Set.right_mem_Icc.mpr j.ramp.le)) (le_refl _))

/-- The second estimate starts from the actual incoming state. Its
global phase includes contributions from both segments. -/
theorem Joined.late_close (w : V n d) (hl : 0 < L) (hw : 0 < width n d)
    (hY : L*width n d ≤ Y^2) (hg : 0 < g) (hc : g ≤ coupling n d Z)
    {t : ℝ} (ht : t ∈ Set.Icc b (b+Q*Z)) :
    ‖toEuclidean_fromVec (searchState w γ t -
      (dynamical n d Y q a b * dynamical n d Z Q b t) • ground w (coordinate Z Q b t))‖ ≤
      wholeLoss n d a L g Y Z q Q := by
  have he := j.middle_close w hl hw hY hg hc (Set.right_mem_Icc.mpr j.time.1)
  rw [coord_join j.fast j.split] at he
  refine (track_phase w j.continuous j.slow ht
    (fun u hu => j.late u ⟨hu.1,hu.2.trans ht.2⟩) (dynamical_norm n d Y q a b)).trans ?_
  exact add_le_add he (le_refl _)

/-- The complete error includes the error at the beginning of the
coordinate descent as well as that at the switch. -/
theorem Joined.loss_order (L : ℝ) (hg : 0 < g) :
    a / Real.sqrt ((n:ℝ)^d) + 2/L ≤ firstLoss n d a L g Y q ∧
    firstLoss n d a L g Y q ≤ wholeLoss n d a L g Y Z q Q := by
  have hp := pathBound_pos d
  have hy := j.cutoff.trans_le j.order
  have hz := j.cutoff
  have hq := j.fast
  have hQ := j.slow
  unfold wholeLoss firstLoss
  constructor <;> exact le_add_of_nonneg_right (by positivity)

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
