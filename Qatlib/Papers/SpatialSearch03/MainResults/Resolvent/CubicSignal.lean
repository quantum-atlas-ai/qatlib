/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.RootSequence
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Duration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The amplitude bound (106) survives the cubic shift

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

variable [NeZero n] {γ x : ℝ}

/-- A uniform bound for all times in terms of the actual negative eigenvalue. -/
theorem branchEnergy_signal (hg : 0 < γ) (w : V n d) (t : ℝ) :
    ‖signal γ w t‖ ≤ 2 * Real.sqrt ((n:ℝ)^d) * (-branchEnergy n d γ) := by
  obtain ⟨he,hf,_⟩ := branchEnergy_spec n d hg
  have hp := neg_pos.mpr he
  have h := signal_upper γ w hg hp (by rwa [neg_neg]) t
  have hi := inv_pos.mpr (scale_pos n d)
  have hu := mul_le_mul_of_nonneg_left (lowMass_le γ w)
    (show 0 ≤ 2 * Real.sqrt ((n:ℝ)^d) * (-branchEnergy n d γ) by positivity)
  linarith

/-- The change in the negative solution is in the favorable direction for
(106), so the unshifted coefficient can still be used in that upper bound. -/
theorem cubic_level_bound (a : ℝ) (hx : x < 0) (ha : limitResponse 3 x = a) :
    ∀ᶠ k : ℕ in atTop, 0 < cubicCoupling a (k+1) ∧
      ((k+1:ℕ):ℝ)^2 * (-branchEnergy (k+1) 3 (cubicCoupling a (k+1))) <
        4*π^2 * continuum 3 * |x| := by
  obtain ⟨z,y,hzy,hy,hz,_,ht⟩ := cubic_root_shift a
  have hxz := (limitResponse_strict (d:=3) le_rfl).injOn hx
    (hzy.trans hy) (ha.trans hz.symm)
  subst z
  have h1 := mul_lt_mul_of_pos_left hzy
    (show 0 < 4*π^2 * continuum 3 from mul_pos (by positivity) continuum_three_pos)
  filter_upwards [ht.eventually (Ioi_mem_nhds h1),
    ((cubicCoupling_limit a).comp (tendsto_add_atTop_nat 1)).eventually
      (Ioi_mem_nhds continuum_three_pos)] with k hk hg
  refine ⟨hg,?_⟩
  rw [abs_of_neg hx,mul_neg,mul_neg]
  exact neg_lt_neg hk

theorem cubic_signal_at (hg : 0 < γ)
    (he : (n:ℝ)^2 * (-branchEnergy n 3 γ) < 4*π^2 * continuum 3 * |x|)
    (w : V n 3) (t : ℝ) :
    ‖signal γ w t‖ * Real.sqrt n < 8*π^2 * continuum 3 * |x| := by
  have h := mul_le_mul_of_nonneg_right (branchEnergy_signal hg w t) (Real.sqrt_nonneg n)
  have hu : Real.sqrt ((n:ℝ)^3) * Real.sqrt n = (n:ℝ)^2 := by
    rw [← Real.sqrt_mul (by positivity),show (n:ℝ)^3 * n = ((n:ℝ)^2)^2 by ring,
      Real.sqrt_sq (by positivity)]
  refine h.trans_lt ?_
  linarith [congrArg (fun u : ℝ => u * (-branchEnergy n 3 γ)) hu]

/-- Formula (106) holds for the root used in the paper. With one unit per
initialization the same explicit coefficient gives the repaired (110). -/
theorem cubic_signal_and_cost (a : ℝ) (hx : x < 0) (ha : limitResponse 3 x = a) :
    ∀ᶠ k : ℕ in atTop, ∀ w : V (k+1) 3, ∀ t : ℝ,
      let g := cubicCoupling a (k+1)
      let C := 8*π^2 * continuum 3 * |x|
      ‖signal g w t‖ * Real.sqrt ((k+1:ℕ):ℝ) ≤ C ∧
      (0 ≤ t → ((k+1:ℕ):ℝ)^2 / C ≤ (1+t) / success g w t) := by
  filter_upwards [cubic_level_bound a hx ha] with k hk w t
  let g := cubicCoupling a (k+1)
  let C := 8*π^2 * continuum 3 * |x|
  have hc : 0 < C := by
    have hi := continuum_three_pos
    have hu := abs_pos.mpr hx.ne
    unfold C
    positivity
  have hs := cubic_signal_at hk.1 hk.2 w t
  refine ⟨hs.le,?_⟩
  intro ht
  refine le_trans ?_ (charged_speed_limit g w hk.1 ht).2
  have hp := (inv_pos.mpr (scale_pos (k+1) 3)).trans_le (signal_floor g w hk.1 t)
  rw [div_le_div_iff₀ hc hp]
  have hn : 0 < ((k+1:ℕ):ℝ) := by positivity
  have hr : Real.sqrt (((k+1:ℕ):ℝ)^3) * Real.sqrt ((k+1:ℕ):ℝ) = ((k+1:ℕ):ℝ)^2 := by
    rw [← Real.sqrt_mul (by positivity),show ((k+1:ℕ):ℝ)^3 * ((k+1:ℕ):ℝ) =
        (((k+1:ℕ):ℝ)^2)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [← hr,mul_assoc,mul_comm (Real.sqrt ((k+1:ℕ):ℝ)) ‖signal g w t‖]
  exact mul_le_mul_of_nonneg_left hs.le (Real.sqrt_nonneg _)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
