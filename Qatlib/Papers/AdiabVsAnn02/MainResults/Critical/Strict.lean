/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A strict margin for the two-well quartic comparison
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open StrongField (clip)

variable {X Y : Shape} {E : ℝ} {c : Fin 2}

variable {x : ℝ}

/-- The transverse kinetic coefficient at any split well is small relative
to the coefficient of the finite branch preference. -/
theorem Twin.kinetic (h : Twin s x y) :
    (1-s)*span (home x) ∈ Set.Ioc (0:ℝ) (s/8) := by
  have hc := sub_pos.mpr h.stop
  refine ⟨mul_pos hc (span_pos (home_open h.pos)),?_⟩
  have hh := span_le (Set.Ioo_subset_Icc_self (home_open h.pos))
  linarith only [mul_le_mul_of_nonneg_left hh hc.le,h.time_lower]

/-- Even at a contact that tends to a window endpoint the limiting
comparison is strict. The window radius squared is N/(5d). -/
theorem strict_bump (hs : 0 < s) (ha : a ≤ 6*s) (hb : b ∈ Set.Ioc (0:ℝ) (s/8))
    (hu : u ∈ Set.Icc (-1:ℝ) 1) :
    a*u^2/5*bump u+5*b*evenPart u 0 < 7*s/5*bump u := by
  have he : u^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hu)
  rcases he.eq_or_lt with ht|ht
  · unfold bump evenPart
    rw [ht]
    linarith only [hb.1]
  have hp : 0 < bump u := sq_pos_of_pos (sub_pos.mpr ht)
  have hh := mul_le_mul_of_nonneg_right ha (sq_nonneg u)
  have h₁ := mul_le_mul_of_nonneg_right hh hp.le
  have h₂ := mul_pos hs hp
  have h₃ := mul_pos hs (mul_pos hp (sub_pos.mpr ht))
  have h₄ := mul_nonneg (sq_nonneg u) h₂.le
  have h₅ : 1-3*u^2 ≤ (1-u^2)*bump u := by
    unfold bump
    linarith only [mul_nonneg (sq_nonneg (u^2)) (show 0 ≤ 3-u^2 by linarith only [ht])]
  unfold evenPart
  rcases le_total (1-3*u^2) 0 with hf|hf
  · linarith only [h₁,h₂,h₃,mul_nonpos_of_nonneg_of_nonpos hb.1.le hf]
  linarith only [h₁,h₂,h₄,mul_le_mul_of_nonneg_left h₅ hs.le,
    mul_le_mul_of_nonneg_right hb.2 hf]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
