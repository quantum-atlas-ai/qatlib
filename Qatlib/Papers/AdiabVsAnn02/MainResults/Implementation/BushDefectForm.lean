/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushExcess
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relative form bound on the perpendicular error at both low indices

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

variable {A B D : ℕ → ℝ} {P : Doublet n a} {Q : Doublet m b}


/-- The form norm needed for the perturbation consists of the mass and
the original kinetic term. -/
def graphSize (n : ℕ) (f : ℕ → ℝ) :=
  mass₁ n f+Hermite.kinetic n width f

/-- The negative part of the full translated potential is uniformly bounded. -/
theorem kinetic_bound (ha : Band a) (hn : 1 ≤ n) (f : ℕ → ℝ) :
    Hermite.kinetic n width f ≤ bench n a f+0.46*mass₁ n f := by
  have ht : -0.46*mass₁ n f ≤ weighted n (diagonal n a) f := by
    rw [mass₁,weighted,mul_sum]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hu := well_bound ha (site n i)
    have hp := mul_nonneg (slope_pos width_pos).le
      (error_nonneg hn (Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [diagonal]
    linarith only [hu,hp,sq_nonneg (probe (site n i))]
  rw [bench]
  linarith only [ht]

/-- On either relevant family of trials the absolute signed excess dominates
the form norm of the perpendicular component. -/
theorem Regular.control (h : Regular P)
    (he : 0.2*mass₁ n (away n (P.vec q) f) ≤ |surplus P q f|) :
    graphSize n (away n (P.vec q) f) ≤ 12* |surplus P q f| := by
  let v := away n (P.vec q) f
  have ht := kinetic_bound h.band h.size v
  have hh := h.ceiling q
  have hm := mass_nn n v
  change graphSize n v ≤ _
  rw [graphSize]
  change 0.2*mass₁ n v ≤ _ at he
  have hx : surplus P q f = bench n a v-P.val q*mass₁ n v := P.residual q f
  linarith only [ht,he,hx,le_abs_self (surplus P q f),hm,mul_le_mul_of_nonneg_right hh hm]

/-- Signed version for lower comparisons. -/
theorem Regular.lower_control (h : Regular P) (hf : q = true → dot n (P.vec false) f = 0) :
    graphSize n (away n (P.vec q) f) ≤ 12*surplus P q f := by
  have ht := h.lower_excess hf
  have hh := h.control (ht.trans (le_abs_self _))
  rwa [abs_of_nonneg ((mul_nonneg (by norm_num) (mass_nn _ _)).trans ht)] at hh

/-- Signed version for upper comparisons. -/
theorem Regular.upper_control (h : Regular P) (hf : Trial P q f) :
    graphSize n (away n (P.vec q) f) ≤ 12*(-surplus P q f) := by
  have ht := h.upper_excess hf
  have hh := h.control (ht.trans (neg_le_abs _))
  rw [abs_of_nonpos (by linarith only [ht,mass_nn n (away n (P.vec q) f)])] at hh
  exact hh

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
