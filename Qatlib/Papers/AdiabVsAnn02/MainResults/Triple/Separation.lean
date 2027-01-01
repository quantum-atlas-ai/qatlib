/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.SupportAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed cost difference between the two restricted near minimizers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open Tracking Filter
open scoped Topology
variable {x y z : Fin (n+1) → ℝ} {a b : ℝ}

/-- Finite error when applying the compact comparison to the low
left and right restrictions. -/
def loss (q : ℕ) (b : ℝ) (n : ℕ) := error q n + 2*b*(32*width n^2+error q n)

/-- The exponentially small width used in the finite cut argument
tends to zero. -/
theorem width_limit : Tendsto width atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one rate_bounds.1.le rate_bounds.2
  have hv : Tendsto (fun n : ℕ => n/100) atTop atTop := by
    refine tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨100*b,fun a ha => ?_⟩
    omega
  exact h.comp hv

/-- The total comparison error tends to zero for each fixed penalty. -/
theorem loss_limit (q : ℕ) (b : ℝ) : Tendsto (loss q b) atTop (𝓝 0) := by
  have h := error_limit q
  have hw := (width_limit.pow 2).const_mul 32
  simpa only [loss,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using!
    h.add ((hw.add h).const_mul (2*b))

/-- Near minimizers on different sides of the cut are separated in
expectation of the actual scaled cost. -/
theorem cost_separation (hb : 0 < b) (H : Supports q a b) (ha : 0 < a)
    (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) (9/10)) (hε : loss q b n ≤ a)
    (hz : Ground (symH q n s) z)
    (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1)
    (hl : ∀ i, cut n < i.val → x i = 0) (hr : ∀ i, i.val ≤ cut n → y i = 0)
    (he : E q x s ≤ E q z s+32*width n^2) (hf : E q y s ≤ E q z s+32*width n^2) :
    a ≤ P q y-P q x := by
  have ht : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans (by norm_num)⟩
  have hi : 0 < n := by omega
  have hm := ground_le hn ht hz
  have h₁ : avg x (V q s)-bottom q s ≤ 32*width n^2+error q n := by
    linarith only [hm,he,avg_bound q hn ht hx]
  have h₂ : avg y (V q s)-bottom q s ≤ 32*width n^2+error q n := by
    linarith only [hm,hf,avg_bound q hn ht hy]
  have h₃ := mul_le_mul_of_nonneg_left (P_range q hi hx).2 hs.1
  have h₄ := mul_le_mul_of_nonneg_left (P_range q hi hy).1 hs.1
  have h₅ := mul_le_of_le_one_left (error_nonneg q n) ht.2
  have h₆ : a ≤ s*(P q y-P q x) := by
    unfold loss at hε
    linarith only [hε,left_tilt H hi hs hx hl,right_tilt H hi hs hy hr,
      mul_le_mul_of_nonneg_left h₁ hb.le,mul_le_mul_of_nonneg_left h₂ hb.le,h₃,h₄,h₅]
  have hp := pos_of_mul_pos_right (ha.trans_le h₆) hs.1
  exact h₆.trans (mul_le_of_le_one_left hp.le ht.2)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
