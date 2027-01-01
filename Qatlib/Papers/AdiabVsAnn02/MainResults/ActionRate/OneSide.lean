/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Negligible exponential losses at one-sided maxima
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}

/-- If a right endpoint is reached at subexponential cost, its square costs
arbitrarily little on the exponential scale, measured in units of the flux. -/
theorem right_square (hl : l ≤ atTop) (hm : ∀ᶠ n in l, Mode q n (S n) (X n))
    (hk : ∀ᶠ n in l, P n < n) (hj : ∀ᶠ n in l, J n ≤ n)
    (hε : 0 < ε)
    (hr : ∀ᶠ n in l, X n (J n) ≤ exp (n*(ε/4))*X n (P n+1)) :
    ∀ᶠ n in l, X n (J n)^2 ≤ exp (n*ε)*flux n (S n) (X n) (P n) := by
  have hh := absorb hl tendsto_const_nhds (show ε/2 < ε from half_lt_self hε) (100*ratioCost q) 1
  filter_upwards [hm,hk,hj,hr,hh] with n h hg hj' he hc
  rw [pow_one] at hc
  apply le_trans (pow_le_pow_left₀ (h.pos hj').le he 2)
  rw [mul_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ)*(n*(ε/4))=n*(ε/2) by push_cast; ring]
  have ht := mul_le_mul_of_nonneg_left (h.next_square hg) (exp_pos (n*(ε/2))).le
  exact ht.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hc (h.flux_pos hg).le))

/-- Before the limiting terminal time, the cost of using a left maximum
immediately adjacent to the cut is also subexponential. -/
theorem left_square (hU : (U : Filter ℕ) ≤ atTop)
    (hs : Tendsto S U (𝓝 s)) (ht : s < 1)
    (hm : ∀ᶠ n in U, Mode q n (S n) (X n)) (hk : ∀ᶠ n in U, P n < n) (hε : 0 < ε) :
    ∀ᶠ n in U, X n (P n)^2 ≤ exp (n*ε)*flux n (S n) (X n) (P n) := by
  obtain ⟨c,hc,hf⟩ := field_limit hs ht hm
  have hi : ∀ᶠ n in U, P n+1 ≤ n := hk
  obtain ⟨a,_,ha⟩ := site_limit hU hi
  have hh := excess_limit hU hs hm hi ha
  let C := |onsite q s a-bottom q s|+1
  have hC : 0 ≤ C := by unfold C; positivity
  have hl : onsite q s a-bottom q s < C := lt_add_of_le_of_pos (le_abs_self _) zero_lt_one
  have hu := absorb hU tendsto_const_nhds hε (C/(8*c^2)) 3
  filter_upwards [hm,hk,hf,hu,hh.eventually (gt_mem_nhds hl)] with n h hg hf' he hr
  rw [mul_zero,exp_zero,mul_one] at he
  exact (h.prev_square hg hc (hf' _ hg) hC hr.le).trans
    (mul_le_mul_of_nonneg_right he (h.flux_pos hg).le)

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
