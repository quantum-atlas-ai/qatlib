/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.DetunedModes
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An upper bound on transfer through any subsequent contraction

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y u v : EuclideanSpace ℂ V}
variable {a b c d q E t γ δ ε : ℝ} {H : Matrix V V ℂ} {T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}

omit [DecidableEq V] in
/-- A phase approximation bounds the norm seen by every contraction. -/
theorem observed_bound (hc : ∀ u, ‖T u‖ ≤ ‖u‖)
    (h : ‖x-phase E t • y‖ ≤ a) : ‖T x‖ ≤ a + ‖T y‖ := by
  have he := (hc _).trans h
  rw [map_sub,map_smul] at he
  refine (norm_le_norm_sub_add (T x) (phase E t • T y)).trans ?_
  rw [phase_action]
  exact add_le_add he le_rfl

omit [DecidableEq V] in
/-- Detuning suppresses the component transferred into the output channel. -/
theorem mixture_bound (T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (q : ℝ) (x y : EuclideanSpace ℂ V) :
    ‖T (mixture q x y)‖ ≤ ‖T x‖ + share q * ‖T y‖ := by
  rw [mixture,map_smul,map_add,map_smul,smul_add,← mul_smul,← Complex.ofReal_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_comm (share q)]
    exact mul_le_of_le_one_left (norm_nonneg _) (diagonal_le q)
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (share_pos q)]

/-- Detuned transfer for all nonnegative times. The contraction may include
a second pulse and measurement of the entire marked event. -/
theorem Detuned.ceiling (h : Detuned H E c q ε x y) (hh : H.IsHermitian)
    (ht : 0 ≤ t) (hc : ∀ u, ‖T u‖ ≤ ‖u‖) :
    ‖T (walk H t x)‖ ≤ 2*‖T x‖ + share q * ‖T y‖ + 3*t*ε := by
  have hl := observed_bound hc (approximate hh ht h.lower)
  have hu := observed_bound hc (approximate hh ht h.upper)
  have ha := (norm_add_le _ _).trans (add_le_add hl hu)
  rw [← map_add,← map_add,show x + mixture q x y + (x-mixture q x y) = (2:ℂ) • x by module,
    map_smul,map_smul,norm_smul,Complex.norm_ofNat,map_add,map_sub] at ha
  linarith only [ha,norm_add_le (T x) (T (mixture q x y)),
    norm_sub_le (T x) (T (mixture q x y)),mixture_bound T q x y]

/-- Include errors of the normalized physical input and desired output. -/
theorem Detuned.endpoints (h : Detuned H E c q ε x y) (hh : H.IsHermitian)
    (ht : 0 ≤ t) (hc : ∀ u, ‖T u‖ ≤ ‖u‖) (hv : ‖v‖ = 1)
    (hx : ‖u-x‖ ≤ a) (hy : ‖y-v‖ ≤ b) (hu : ‖T u‖ ≤ d) :
    ‖T (walk H t u)‖ ≤ share q + (3*a + b + 2*d + 3*t*ε) := by
  have ha : ‖T (walk H t u) - T (walk H t x)‖ ≤ a := by
    rw [← map_sub,← map_sub]
    exact (hc _).trans ((walk_norm hh _ _).le.trans hx)
  have hb : ‖T x‖ ≤ a+d := by
    refine (norm_le_norm_sub_add _ (T u)).trans (add_le_add ?_ hu)
    rw [norm_sub_rev,← map_sub]
    exact (hc _).trans hx
  have hy' := (hc y).trans ((norm_le_norm_sub_add y v).trans (add_le_add hy hv.le))
  have hw := mul_le_mul_of_nonneg_left hy' (share_pos q).le
  have hs := mul_le_of_le_one_left ((norm_nonneg _).trans hy) (share_le q)
  linarith only [norm_le_norm_sub_add (T (walk H t u)) (T (walk H t x)),ha,
    h.ceiling hh ht hc,hb,hw,hs]

end Qatlib.Papers.WongMultimark16.Search.Physical
