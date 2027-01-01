/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.LocalBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An arc estimate that excludes singular times by Baire category
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


/-- A short-interval consequence of a differential inequality:
on a bounded arc of radius r the final value is at most twice
the value at the starting point. -/
def Doubles (f : ℝ → ℝ) (r : ℝ) :=
  ∀ x y, dist x y < r → BddAbove (f '' uIcc x y) → f y ≤ 2*f x

/-- A derivative bound proportional to the maximum on an arc
gives the uniform factor-two estimate whenever the arc is bounded. -/
theorem doubles_of_estimate {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) {K : ℝ} (hk : 0 ≤ K)
    (he : ∀ x y M, 0 ≤ M → (∀ z ∈ uIcc x y, f z ≤ M) →
      f y ≤ f x + K*M*dist x y) :
    ∃ r, 0 < r ∧ Doubles f r := by
  refine ⟨1/(2*(K+1)),by positivity,?_⟩
  intro x y hd hb
  let M := sSup (f '' uIcc x y)
  have hm (z) (hz : z ∈ uIcc x y) : f z ≤ M :=
    le_csSup hb (mem_image_of_mem _ hz)
  have hM := (hf x).trans (hm x left_mem_uIcc)
  have hc : M ≤ f x + M/2 := by
    apply csSup_le (Set.Nonempty.image f ⟨x,left_mem_uIcc⟩)
    rintro _ ⟨z,hz,rfl⟩
    refine (he x z M hM (fun w hw => hm w
      (uIcc_subset_uIcc left_mem_uIcc hz hw))).trans (add_le_add_right ?_ _)
    have hlt := (interval_dist hz).trans_lt hd
    rw [lt_div_iff₀ (by positivity)] at hlt
    have hsmall : K * dist x z ≤ 1/2 := by linarith [dist_nonneg (x := x) (y := z)]
    linarith only [mul_le_mul_of_nonneg_right hsmall hM]
  linarith only [hm y right_mem_uIcc,hc]

/-- A nearest exceptional point is approached through arcs of
good points. Reversing the local estimate first bounds the entire
connecting arc, including the exceptional endpoint. -/
theorem nearest_arc {f : ℝ → ℝ} {r : ℝ} (hd : Doubles f r)
    {x y : ℝ} (hr : dist x y < r)
    (hmin : ∀ w ∉ limited f, dist x y ≤ dist x w) :
    f x ≤ 2*f y := by
  apply hd y x (by rwa [dist_comm])
  rw [uIcc_comm]
  refine ⟨max (f y) (2*f x),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  by_cases hzy : z = y
  · rw [hzy]; exact le_max_left _ _
  have hlt := interval_strict hz hzy
  apply le_trans _ (le_max_right _ _)
  apply hd x z (hlt.trans hr)
  apply compact_bound isCompact_uIcc
  intro w hw
  by_contra h
  exact (hmin w h).not_gt ((interval_dist hw).trans_lt hlt)

/-- Closed sublevels and a local propagation estimate rule out all
singular times. The Baire step is on the closed exceptional set,
so a thin set of possible blowups cannot be overlooked. -/
theorem all_limited {f : ℝ → ℝ} (hc : ∀ n : ℕ, IsClosed {x | f x ≤ n})
    {r : ℝ} (hr : 0 < r) (hd : Doubles f r) (a : ℝ) : a ∈ limited f := by
  by_contra ha
  let K := (limited f)ᶜ
  have hk : IsClosed K := (limited_open f).isClosed_compl
  have hn : K.Nonempty := ⟨a,ha⟩
  obtain ⟨b,hb,s,hs,n,he⟩ := relative_bound hc hk hn
  apply hb
  apply limited_of_eventually (C := 2*(n:ℝ))
  filter_upwards [Metric.ball_mem_nhds b (lt_min hr (half_pos hs))] with x hx
  have hx' := lt_min_iff.mp (Metric.mem_ball.mp hx)
  obtain ⟨y,hy,hmin⟩ := hk.exists_infDist_eq_dist hn x
  have hm (w) (hw : w ∈ K) : dist x y ≤ dist x w :=
    hmin ▸ Metric.infDist_le_dist_of_mem hw
  have hyb : dist y b < s := by
    linarith only [dist_triangle y x b,dist_comm y x,hm b hb,hx'.2]
  exact (nearest_arc hd ((hm b hb).trans_lt hx'.1) hm).trans
    (mul_le_mul_of_nonneg_left (he y hy hyb) (by norm_num))

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
