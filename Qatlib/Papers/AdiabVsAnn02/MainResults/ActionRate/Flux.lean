/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite conductance estimates at the two sides of a cut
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

/-- Physical coupling stays uniformly positive if the limiting time is below one. -/
theorem bond_floor (h : Mode q n s x) (hk : k < n) : (1-s)/2 ≤ hopping n k s := by
  have hf := field_lower h.1 h.time.2
  change (1-s)/2 ≤ field n s*(1/2*edge n k)
  linarith only [hf.2,mul_le_mul_of_nonneg_left (edge_range hk).1 (hf.1.trans_le hf.2).le]

/-- Along any nonterminal sequence, a common strictly positive lower
bound works for all physical edge weights. -/
theorem field_limit (hs : Tendsto S l (𝓝 s)) (ht : s < 1)
    (hm : ∀ᶠ n in l, Mode q n (S n) (X n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in l, ∀ k < n, c ≤ hopping n k (S n) := by
  refine ⟨(1-s)/4,by linarith only [ht],?_⟩
  filter_upwards [hs.eventually (gt_mem_nhds (show s < (1+s)/2 by linarith)),hm] with n hn h
  intro k hk
  exact (show (1-s)/4 ≤ (1-S n)/2 by linarith only [hn]).trans (bond_floor h hk)

/-- At a cut with a lower bound on the field, the left square is
controlled by the flux with a cubic loss. -/
theorem Mode.prev_square (h : Mode q n s x) (hk : k < n)
    {c C : ℝ} (hc : 0 < c) (hf : c ≤ hopping n k s) (hC : 0 ≤ C)
    (hb : excess q n (k+1) s x ≤ C) :
    x k^2 ≤ C/(8*c^2)*n^3*flux n s x k := by
  have hn : 0 < n := by omega
  have hv := h.pos hk.le
  have hw := h.pos hk
  have hr := h.row hk
  have he : 0 ≤ nextBond n (k+1) s*x (k+1+1) := by
    rcases (show k+1 ≤ n from hk).eq_or_lt with hh|hh
    · rw [hh,next_last,zero_mul]
    exact mul_nonneg (next_nonneg _ _ h.time.2.le) (h.pos hh).le
  have hl : scale n*c*x k ≤ C*x (k+1) := by
    have ht := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (by unfold scale; positivity : 0 ≤ scale n)) hv.le
    rw [prevBond,ite_eq_right (Nat.succ_ne_zero k),Nat.succ_sub_one,nextBond] at hr
    linarith only [ht,hr,he,mul_le_mul_of_nonneg_right hb hw.le]
  have hm : 8*c*x k ≤ C*n^3*x (k+1) := by
    unfold scale at hl
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hl
    linarith only [hl]
  have hh := mul_le_mul_of_nonneg_right hm (mul_pos hc hv).le
  have hg := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ C*n^3*x k*x (k+1))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold flux
  linarith only [hh,hg]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
