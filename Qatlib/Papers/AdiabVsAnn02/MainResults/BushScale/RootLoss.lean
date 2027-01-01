/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Reach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounded costs for changing the root bit in a moving layer
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
variable {X Y : Shape} {x y₀ : Site n → ℝ}

/-- A common bound on root-vector ratios and on branch comparison. -/
def rootLoss (n i : ℕ) (s : ℝ) := 4+4*(pos n i/(1-s))+4/(N n*(1-s))

/-- The common comparison constant is at least one. -/
theorem rootLoss_one (hi : i ≤ n) (hs : s < 1) : 1 ≤ rootLoss n i s := by
  have hp := sub_pos.mpr hs
  have hx := (pos_range hi).1
  have hn := size_pos n
  rw [rootLoss]
  linarith only [show 0 ≤ pos n i/(1-s) by positivity,show 0 ≤ 4/(N n*(1-s)) by positivity]

/-- Closed expression for the scaled comparison constant. -/
theorem loss_eq (n i : ℕ) (hs : s < 1) :
    rootLoss n i s*rootHop n s = 2*N n*(1-s)+2*N n*pos n i+2 := by
  have hc := sub_pos.mpr hs
  have hn := size_pos n
  rw [rootLoss,rootHop,drive]
  field_simp
  ring

/-- Every diagonal term is controlled by this multiple of the root edge. -/
theorem toll_bound (hi : i ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1) (c : Fin 2) :
    toll n i s c ≤ rootLoss n i s*rootHop n s := by
  have hn := size_pos n
  have he : N n*pos n i = (n:ℝ)-i+1/2 := mul_div_cancel₀ _ hn.ne'
  have hx : (i:ℝ) ≤ n := by exact_mod_cast hi
  have ht := mul_nonneg hn.le (sub_nonneg.mpr hs.2.le)
  have h₀ : (n:ℝ) ≤ N n := by unfold N;linarith only
  have hr := mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hs.2.le)
  rw [loss_eq n i hs.2,toll,localBase,drive]
  split
  · linarith only [he,ht,hr,mul_le_of_le_one_left (sub_nonneg.mpr hx) hs.2.le,hx]
  linarith only [he,ht,hr,hx,hs.2]

/-- The isolated two-spin minimum is nonnegative. -/
theorem block_nonneg (hi : i ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1) : 0 ≤ block n i s := by
  have he := radial_increment hs.2 0 (argument n i)
  have hh : radial s 0 = 1-s := by
    rw [radial,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,sqrt_sq
      (sub_nonneg.mpr hs.2.le)]
  rw [hh,sub_zero,abs_mul,abs_of_nonneg hs.1] at he
  have hn := size_pos n
  have ht := mul_le_mul_of_nonneg_left he hn.le
  rw [mul_add,mul_left_comm _ s,← abs_of_pos hn,← abs_mul,argument_eq,abs_of_pos hn] at ht
  have hx : (i:ℝ) ≤ n := by exact_mod_cast hi
  have hh' : |(n:ℝ)-i-1| ≤ n-i+1 :=
    abs_le.mpr ⟨by linarith only [hx],by linarith only⟩
  rw [block,localBase,drive]
  linarith only [ht,mul_le_mul_of_nonneg_left hh' hs.1,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hs.2.le)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
