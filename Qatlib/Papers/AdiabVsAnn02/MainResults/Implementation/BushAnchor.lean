/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushContain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer translation of the physical chain into the longer comparison spin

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

/-- Integer shift aligning the first physical site from below. -/
def anchor (n : ℕ) :=
  ⌊(point n 0-site (long n) 0)/spacing (long n) width⌋₊

/-- The larger spin coordinate at physical layer i. -/
def aligned (n i : ℕ) := site (long n) (anchor n+i)

/-- Exact coordinate formula on the translated spin. -/
theorem site_add (n i j : ℕ) :
    site n (i+j) = site n i+j*spacing n width := by
  rw [site,site,location_add]
  ring

/-- All sites undergo the same rounding and the same small affine stretch. -/
theorem affine (n i : ℕ) :
    aligned n i-point n i = aligned n 0-point n 0+
      i*(spacing (long n) width-Oscillator.mesh n) := by
  have hh := point_add n 0 i
  rw [zero_add] at hh
  rw [aligned,aligned,add_zero,site_add,hh]
  ring

/-- Absolute error at the initial position. -/
theorem anchor_close :
    ∀ᶠ n in atTop, aligned n 0 ≤ point n 0 ∧
      point n 0 < aligned n 0+spacing (long n) width := by
  filter_upwards [contains] with n hn
  let X := point n 0-site (long n) 0
  have hp := spacing_pos (long n) width_pos
  have hx : 0 ≤ X := sub_nonneg.mpr hn.1.le
  have hl : anchor n*spacing (long n) width ≤ X :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hx hp.le))
  have hu : X < (anchor n+1:ℝ)*spacing (long n) width :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have ht := site_add (long n) 0 (anchor n)
  rw [zero_add] at ht
  rw [aligned,add_zero]
  unfold X at *
  constructor <;> linarith only [hl,hu,ht]

/-- The full translated chain fits, and even the final physical endpoint
precedes the right end of the longer spin. -/
theorem aligned_fits : ∀ᶠ n in atTop, anchor n+n < long n := by
  filter_upwards [contains,anchor_close] with n hn hm
  have hx := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
    (sub_nonpos.mpr (matched_le n))
  have he : site (long n) (anchor n+n) < site (long n) (long n) := by
    change aligned n n < _
    linarith only [affine n n,hx,hn.2,hm.1]
  rw [site,site,add_lt_add_iff_right] at he
  exact (location_strict _ width_pos).lt_iff_lt.mp he

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
