/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cutting off a translated auxiliary test without moving the cutoff origin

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

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
variable {D : Grid} {w : ℕ → ℝ}

/-- Grid for the limiting variational problem. Only the starting coordinate changes. -/
def forward (n : ℕ) : Grid :=
  ⟨n,site n 0,spacing n width,spacing_pos n width_pos⟩

/-- Exact positions on the translated grid. -/
theorem forward_node (n i : ℕ) :
    (forward n).atIndex i = location n width i+pivot := by
  have h := location_add n 0 i width
  rw [zero_add] at h
  rw [Grid.atIndex,forward,site,h]
  ring

/-- The untranslated cutoff loses at most a small multiple of the shifted energy. -/
theorem lost_mass (ha : Band a) (hn : 1 ≤ n) (he : 0 ≤ ε) (f : ℕ → ℝ) :
    mass₁ n f-mass₁ n (cut n width ε f) ≤ ε*positiveBench n a f := by
  refine le_trans (b := ε*weighted n (shiftedSite n a) f) ?_
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (kinetic_nonneg width_pos _ _)) he)
  rw [mass₁,mass₁,weighted,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have ht := translated_ge ha hn (Nat.le_of_lt_succ (mem_range.mp hi))
  have hu := (tent_loss he _).trans (mul_le_mul_of_nonneg_left ht he)
  rw [cut,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (f i))]

/-- A single covering potential gives the upper comparison on all cut columns. -/
theorem forward_field (hU : (U : Filter ℕ) ≤ atTop) (ha : Band a) (he : 0 < ε) :
    ∀ᶠ n in U, ∃ c, (forward n).Covers (time a) (shiftBy (time a)) c ∧
      ∀ f, weighted n c (cut n width ε f) ≤ (1+ε)^2*weighted n (shiftedSite n a) f := by
  filter_upwards [shifted_uniform hU a (1/ε) he (spacing_zero hU width),
    (eventually_ge_atTop 1).filter_mono hU] with n hh hn
  obtain ⟨w,hc,ht⟩ := (forward n).maximal (shift_high (time a))
  refine ⟨w,hc,fun f => ?_⟩
  rw [weighted,weighted,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hm := Nat.le_of_lt_succ (mem_range.mp hi)
  have hu := (le_add_of_nonneg_left (sq_nonneg _)).trans (translated_ge ha hn hm)
  have hp := zero_le_one.trans hu
  by_cases hx : |location n width i| ≤ 1/ε
  · obtain ⟨y,hy,hz⟩ := ht i
    rw [forward_node,← sub_sub] at hy
    have hy' : |y-pivot-location n width i| ≤ spacing n width := by
      rw [sub_sub,add_comm pivot]
      rwa [sub_sub] at hy
    have hb := (abs_le.mp (hh i hm hx (y-pivot) hy')).1
    rw [sub_add_cancel] at hb
    have hv : w i ≤ (1+ε)^2*shiftedSite n a i := by
      linarith only [hb,hz,le_mul_of_one_le_right he.le hu,mul_nonneg (sq_nonneg ε) hp,he]
    rw [cut,mul_pow,← mul_assoc ((1+ε)^2)]
    obtain ⟨h₁,h₂⟩ := tent_unit he.le (location n width i)
    exact mul_le_mul hv (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h₁ h₂))
      (by positivity) (mul_nonneg (sq_nonneg _) hp)
  rw [cut_zero he (le_of_not_ge hx),zero_pow (by decide),mul_zero]
  positivity

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
