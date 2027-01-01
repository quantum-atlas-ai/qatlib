/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushDivide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First corrections for the finite and limiting spin fields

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
open Bifurcation
variable {W V : ℝ → ℝ → ℝ}

/-- The transverse spin amplitude has a common correction despite
its two endpoint square-root singularities. -/
theorem expands_span : Expands (fun _ u => Critical.span u) :=
  (expands_layer.mul ((expands_const 1).sub expands_layer)).root
    (mul_pos center_in.1 (sub_pos.mpr center_in.2))
    (fun _ _ _ hu => mul_nonneg hu.1 (sub_nonneg.mpr hu.2))

/-- The two spinor components have a nonvanishing radial length. -/
theorem expands_radial (h : Expands W) :
    Expands (fun s u => radial s (W s u)) := by
  have hp := sub_pos.mpr split_in.2
  exact ((((expands_const 1).sub expands_time).pow 2).add
    ((expands_time.mul h).pow 2)).root
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _))
      (fun _ _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Normalization of the transverse and longitudinal fields. -/
theorem expands_length : Expands (fun s _ => Oscillator.length s) :=
  ((expands_time.pow 2).add (((expands_const 1).sub expands_time).pow 2)).root
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos split_in.1) (sq_nonneg _))
    (fun _ _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- First direction cosine. -/
theorem expands_first : Expands (fun s _ => Oscillator.first s) :=
  expands_time.div expands_length fun _ _ => length_pos _

/-- Second direction cosine. -/
theorem expands_second : Expands (fun s _ => Oscillator.second s) :=
  ((expands_const 1).sub expands_time).div expands_length fun _ _ => length_pos _

/-- The scalar reference changes by second order in the critical window. -/
theorem expands_reference : Expands (fun s _ => reference s) :=
  ((expands_const 1).add expands_second).div ((expands_const 2).mul expands_first)
    fun _ _ => mul_pos zero_lt_two (fields split_in).1

/-- Rationalized spatial factor of the critical square. -/
theorem expands_factor : Expands (fun _ u => factor u rootAtSplit) := by
  have hh := expands_layer.root center_in.1 (fun _ _ _ h => h.1)
  have ht := ((expands_const 1).sub expands_layer).root (sub_pos.mpr center_in.2)
    (fun _ _ _ h => sub_nonneg.mpr h.2)
  exact (expands_const (1+rootAtSplit^2)).div
    (hh.add ((expands_const rootAtSplit).mul ht)) fun _ h => factor_den h

/-- The potential after diagonalizing the root bit. -/
theorem expands_valley : Expands valley := by
  have hh := (expands_const 1).sub expands_time
  have ht := ((expands_time.mul expands_layer).sub
    (expands_radial expands_layer)).div (expands_const 2) fun _ _ => zero_lt_two
  exact (hh.add ht).sub (hh.mul expands_span)

/-- The multiplier of the reduced square has a uniform quadratic error
after retaining its linear variation. -/
theorem expands_multiple : Expands multiple := by
  have hv := (expands_const 1).sub expands_time
  have ht := (expands_const 1).sub expands_reference
  have hc := (expands_valley.sub (hv.mul ht)).add (expands_radial expands_layer)
  have hp := (fields split_in).1
  have hq := (fields split_in).2.1
  have hg := ((hv.pow 2).mul ((expands_const 1).add expands_second)).div
    (((expands_const 2).mul (expands_first.pow 2)).mul expands_second)
    (fun _ _ => mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hp)) hq)
  exact hg.div hc fun _ h =>
    conjugate_pos ⟨split_in.1.le,split_in.2⟩ h (reference_bound split_in)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
