/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Radii
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Locating an integer quartic window at a moving interior position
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
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}

/-- Nearest-center rounding displaces the well by at most half a layer. -/
theorem center_error (n : ℕ) (ha : a ≤ 1) :
    |N n*(pos n (center n a)-a)| ≤ 1/2 := by
  have hp := size_pos n
  have hh := mul_nonneg hp.le (sub_nonneg.mpr ha)
  rw [mul_sub,pos,mul_div_cancel₀ _ hp.ne',center]
  have ht := Nat.floor_le hh
  have he := Nat.lt_floor_add_one (N n*(1-a))
  unfold N at *
  exact abs_le.mpr ⟨by linarith only [ht],by linarith only [he]⟩

/-- The rounded window fits between the physical endpoints at all sufficiently large sizes. -/
theorem Scale.fits (h : Scale U D) (ha : Tendsto A U (𝓝 a)) (hu : a ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ n in U, radius n (D n) ≤ center n (A n) ∧
      center n (A n)+radius n (D n) ≤ n := by
  have hl := h.fraction.eventually_lt (tendsto_const_nhds.sub ha) (sub_pos.mpr hu.2)
  have hr := h.fraction.eventually_lt ha hu.1
  filter_upwards [hl,hr] with n h₁ h₂
  have hn := size_pos n
  have hs : (radius n (D n):ℝ) < N n*(1-A n) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hn).mp h₁
  have ht : (radius n (D n):ℝ) < A n*N n := (div_lt_iff₀ hn).mp h₂
  have hp := (Nat.cast_nonneg _).trans hs.le
  refine ⟨(Nat.le_floor_iff hp).mpr hs.le,?_⟩
  have hh : (↑(center n (A n)+radius n (D n):ℕ):ℝ) < ↑(n+1:ℕ) := by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,← N]
    unfold center
    linarith only [ht,Nat.floor_le hp]
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

/-- Integer rounding is negligible in units of the trial width. -/
theorem Scale.centered (h : Scale U D) (ha : ∀ᶠ n in U, A n ≤ 1) :
    Tendsto (fun n => scaled n (D n) (A n) (pos n (center n (A n)))) U (𝓝 0) := by
  apply goes_zero (tendsto_const_nhds (x := (1/2:ℝ)) |>.div_atTop h.many)
  filter_upwards [ha,h.positive] with n hn hd
  have hp := size_pos n
  have hw := width_pos n hd
  rw [scaled,abs_div,abs_of_pos hw,le_div_iff₀ (mul_pos hp hw)]
  have he := center_error n hn
  rw [abs_mul,abs_of_pos hp] at he
  rwa [mul_comm (N n),← mul_assoc,div_mul_cancel₀ _ hw.ne',mul_comm]

/-- Convert an integer displacement to the physical position difference. -/
theorem grid_difference (n i j : ℕ) :
    N n*(pos n i-pos n j) = (j:ℝ)-i := by
  rw [mul_sub,pos,pos,mul_div_cancel₀ _ (size_pos n).ne',mul_div_cancel₀ _ (size_pos n).ne']
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
