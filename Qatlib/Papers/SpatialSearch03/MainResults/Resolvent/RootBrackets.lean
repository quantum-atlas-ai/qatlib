/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.GroundCoordinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Ground root control uniform over a compact detuning window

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

variable {a b x y : ℝ}

/-- Strict inequalities in the limiting equation give a simultaneous
bracket for all sufficiently large side lengths and all marked sites. -/
theorem response_interval (hd : d ≤ 3) (hx : x < 0) (hy : y < 0)
    (ha : limitResponse d x < a) (hb : b < limitResponse d y) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ z : ℝ,
      scaledDetuning n d γ ∈ Set.Icc a b → GroundCoordinate n d γ z → x < z ∧ z < y := by
  have hl := (finiteResponse_limit hd hx (y:=fun _ => x) tendsto_const_nhds).eventually
    (Iio_mem_nhds ha)
  have hu := (finiteResponse_limit hd hy (y:=fun _ => y) tendsto_const_nhds).eventually
    (Ioi_mem_nhds hb)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (hl.and hu)
  refine ⟨n₀,?_⟩
  intro n hn inst γ z h hz
  have h1 : finiteResponse n d x < a := (h₀ n hn).1
  have h2 : b < finiteResponse n d y := (h₀ n hn).2
  constructor
  · apply ((finiteResponse_strict n d).lt_iff_lt hx hz.1).mp
    rw [hz.2]
    exact h1.trans_le h.1
  · apply ((finiteResponse_strict n d).lt_iff_lt hz.1 hy).mp
    rw [hz.2]
    exact h.2.trans_lt h2

/-- Fixed real detuning from the finite first moment, or an error tending
to zero on that scale, gives the limiting negative root of (105). -/
theorem response_root_approx (hd : d ≤ 3) (hx : x < 0) (h : limitResponse d x = a)
    {η : ℝ} (he : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ z : ℝ,
      |scaledDetuning n d γ - a| ≤ δ → GroundCoordinate n d γ z → |z-x| < η := by
  let u := x - η/2
  let v := min (x + η/2) (x/2)
  have hu : u < x := by unfold u;linarith
  have hv : v < 0 := (min_le_right _ _).trans_lt (by linarith)
  have hw : x < v := lt_min (by linarith) (by linarith)
  have h1 := limitResponse_strict hd (hu.trans hx) hx hu
  have h2 := limitResponse_strict hd hx hv hw
  rw [h] at h1 h2
  let δ := min (a - limitResponse d u) (limitResponse d v - a) / 2
  have hp : 0 < δ := half_pos (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
  have h3 : limitResponse d u < a - δ := by
    have he : δ ≤ (a - limitResponse d u)/2 := by unfold δ;gcongr;exact min_le_left _ _
    linarith
  have h4 : a + δ < limitResponse d v := by
    have he : δ ≤ (limitResponse d v - a)/2 := by unfold δ;gcongr;exact min_le_right _ _
    linarith
  obtain ⟨k,hk⟩ := response_interval hd (hu.trans hx) hv h3 h4
  refine ⟨δ,hp,k,?_⟩
  intro n hn inst γ z hg hz
  obtain ⟨hl,hr⟩ := abs_le.mp hg
  obtain ⟨hz1,hz2⟩ := hk n hn γ z ⟨by linarith,by linarith⟩ hz
  have hz3 := hz2.trans_le (min_le_left _ _)
  unfold u at hz1
  rw [abs_lt]
  constructor <;> linarith

/-- Every bounded detuning gives an energy coordinate ranging over a
compact subinterval of the negative half-line. -/
theorem bounded_ground_coordinate (hd : 2 ≤ d) (hu : d ≤ 3) (B : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ z : ℝ,
      |scaledDetuning n d γ| ≤ B → GroundCoordinate n d γ z → c ≤ -z ∧ -z ≤ C := by
  obtain ⟨u,hu',ha⟩ := limitResponse_below hd hu (-B)
  obtain ⟨v,hv,hb⟩ := limitResponse_above hu B
  obtain ⟨k,hk⟩ := response_interval hu hu' hv ha hb
  refine ⟨-v,-u,neg_pos.mpr hv,neg_pos.mpr hu',k,?_⟩
  intro n hn inst γ z hg hz
  obtain ⟨h1,h2⟩ := hk n hn γ z (abs_le.mp hg) hz
  exact ⟨neg_le_neg h2.le,neg_le_neg h1.le⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
