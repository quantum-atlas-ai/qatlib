/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.EdgeUpper
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A positive balancing mode and two nonnegligible maxima
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

/-- At every sufficiently large size some parameter before the terminal time
puts half the probability on either side of the auxiliary cut. -/
theorem balanced_mode (hq : 3 ≤ q) (hn : 10000 ≤ n) :
    ∃ s x, Mode q n s x ∧ imbalance (clip n x) = 0 := by
  obtain ⟨s,hs,hb⟩ := balanced hq hn
  rcases hb with he|⟨v,hv,_,he,_⟩
  · exact ((symmetric_positive_at hq (by omega : 3 ≤ n) hs.2).ne' he).elim
  have hh (w) (hw : Ground (symH q n s) w) : imbalance w = 0 := by
    rw [← he]
    simp only [imbalance,same_square (by omega : 3 ≤ n) hq hs.2 hw hv]
  have ht : s < 1 := hs.2.lt_of_ne fun e => by
    subst s
    obtain ⟨w,hw,h₁⟩ := terminal hq hn
    exact zero_ne_one ((hh w hw).symm.trans h₁)
  obtain ⟨x,h⟩ := mode_exists (by omega : 4 ≤ n) hq ⟨hs.1,ht⟩
  exact ⟨s,x,h,hh _ h.ground⟩

/-- Lower bound on the squared amplitude, with a polynomial denominator. -/
def Large (n : ℕ) (x : ℕ → ℝ) (i : ℕ) := 1 ≤ 2*((n:ℝ)+1)*(x i)^2

private theorem split_cap {v : Fin (n+1) → ℝ} (hv : ∑ k, (v k)^2 = 1)
    (hh : ∀ k, (v k)^2 ≤ 2*(x i)^2) : Large n x i := by
  have h := sum_le_sum (s := univ) fun k _ => hh k
  rw [hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at h
  unfold Large
  linarith only [h]

/-- A maximum on the left side of the balancing cut is never too small. -/
theorem Mode.left_large (h : Mode q n s x) (hb : imbalance (clip n x) = 0)
    (hk : cut n ≤ n) (hi : ∀ j ≤ cut n, x j ≤ x i) : Large n x i := by
  apply split_cap (Tracking.split_norm h.ground.1 hb).1
  intro k
  unfold Tracking.left
  split
  · rename_i hg
    rw [mul_pow,sq_sqrt (by norm_num)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.pos (hg.trans hk)).le (hi _ hg) _) (by norm_num)
  rw [show (0:ℝ)^2 = 0 by norm_num]
  positivity

/-- A maximum on the right has the same polynomial lower bound. -/
theorem Mode.right_large (h : Mode q n s x) (hb : imbalance (clip n x) = 0)
    (hi : ∀ j, cut n < j → j ≤ n → x j ≤ x i) : Large n x i := by
  apply split_cap (Tracking.split_norm h.ground.1 hb).2
  intro k
  unfold Tracking.right
  split
  · rw [show (0:ℝ)^2 = 0 by norm_num]
    positivity
  rename_i hg
  have hk := Nat.le_of_lt_succ k.isLt
  rw [mul_pow,sq_sqrt (by norm_num)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.pos hk).le (hi _ (lt_of_not_ge hg) hk) _)
    (by norm_num)

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
