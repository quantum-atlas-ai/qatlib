/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushScalarState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted summability on mesh-dependent finite intervals

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- Uniform control of a nonnegative array against every polynomial
weight in the coordinate array, with the given number of summands. -/
structure Moments (L₁ : ℕ → ℕ) (U V : ℕ → ℕ → ℝ) : Prop where
  /-- Signs are required only on physical indices and on a tail. -/
  nonneg : ∀ᶠ n in atTop, ∀ i, i < L₁ n → 0 ≤ V n i
  /-- No growth of the weighted totals with system size. -/
  bound : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    (∑ i ∈ range (L₁ n), weightAt (U n i)^k*V n i) ≤ C

/-- It suffices to prove a finite upper bound without checking its sign. -/
theorem moments_of (hp : ∀ᶠ n in atTop, ∀ i, i < L₁ n → 0 ≤ V n i)
    (h : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop,
      (∑ i ∈ range (L₁ n), weightAt (U n i)^k*V n i) ≤ C) :
    Moments L₁ U V := by
  refine ⟨hp,fun k => ?_⟩
  obtain ⟨C,hC⟩ := h k
  exact ⟨|C|+1,by positivity,hC.mono fun _ hh =>
    hh.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

/-- A pointwise smaller nonnegative array has all bounded moments. -/
theorem Moments.le (h : Moments L₁ U V)
    (he : ∀ᶠ n in atTop, ∀ i, i < L₁ n → W n i ∈ Set.Icc (0:ℝ) (V n i)) :
    Moments L₁ U W := by
  refine ⟨he.mono fun _ hh i hi => (hh i hi).1,fun k => ?_⟩
  obtain ⟨C,hC,ht⟩ := h.bound k
  refine ⟨C,hC,?_⟩
  filter_upwards [he,ht] with n hn hm
  exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hn i (mem_range.mp hi)).2
    (pow_pos (weight_pos _) _).le).trans hm

/-- Combine two arrays on the same grid. -/
theorem Moments.add (h : Moments L₁ U V) (g : Moments L₁ U W) :
    Moments L₁ U (fun n i => V n i+W n i) := by
  refine ⟨?_,fun k => ?_⟩
  · filter_upwards [h.nonneg,g.nonneg] with n hn hm i hi
    exact add_nonneg (hn i hi) (hm i hi)
  obtain ⟨C,hC,hc⟩ := h.bound k
  obtain ⟨D,hD,hd⟩ := g.bound k
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hc,hd] with n hn hm
  simp only [mul_add,sum_add_distrib]
  exact add_le_add hn hm

/-- A nonnegative fixed scalar can be factored out of all weighted sums. -/
theorem Moments.left (h : Moments L₁ U V) (hc : 0 ≤ C) :
    Moments L₁ U (fun n i => C*V n i) := by
  apply moments_of (h.nonneg.mono fun _ hh i hi => mul_nonneg hc (hh i hi))
  intro k
  obtain ⟨A,_,ht⟩ := h.bound k
  refine ⟨C*A,?_⟩
  filter_upwards [ht] with n hn
  simp only [mul_left_comm _ C,← mul_sum]
  exact mul_le_mul_of_nonneg_left hn hc

/-- The unweighted total is in particular bounded. -/
theorem Moments.sum (h : Moments L₁ U V) :
    Rate 0 (fun n => ∑ i ∈ range (L₁ n), V n i) := by
  obtain ⟨C,_,ht⟩ := h.bound 0
  apply rate_zero (C := C)
  filter_upwards [ht,h.nonneg] with n hn hp
  rw [abs_of_nonneg (sum_nonneg fun i hi => hp i (mem_range.mp hi))]
  simpa only [pow_zero,one_mul] using hn

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
