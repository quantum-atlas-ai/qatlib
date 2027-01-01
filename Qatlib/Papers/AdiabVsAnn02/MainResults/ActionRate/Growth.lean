/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.BarrierProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Amplification ratios with a single barrier cost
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

variable {δ : ℝ}

/-- The positive tilt gives quantitative monotonicity along the physical grid. -/
theorem profile_growth (q : ℕ) (ht : s < 1) (hn : 0 < n)
    (hi : 0 < i) (hij : i < j) (hj : j < n) (hδ : 0 < δ) :
    δ ≤ profile q s δ n j-profile q s δ n i := by
  have hh (k : ℕ) (hk : 0 < k) (hk' : k < n) : position n k ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by unfold position; positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast hk')⟩
  have hv := primitive_mono q ht (hh i hi (hij.trans hj)) (hh j (hi.trans hij) hj)
    (position_mono n hij.le)
  have he (m : ℕ) :
      profile q s δ n m = (n:ℝ)*primitive q s (position n m)+δ*m := by
    rw [profile,shape,mul_add]
    congr 1
    unfold position
    field_simp
  rw [he,he]
  have hp : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n),mul_le_mul_of_nonneg_left hp hδ.le]

/-- Bound the product of amplitudes at two sites by the cut amplitudes and
one tilted action. -/
theorem Mode.amplification (h : Mode q n s x) (ht : t < 1) (hi : 0 < i) (hj : j < n)
    (hik : i ≤ k) (hkj : k < j) (hδ : 0 < δ)
    (hd : ∀ m, i ≤ m ∧ m ≤ j → LowerTest q n s x (profile q t δ n) m) :
    (1-exp (-δ))^2*(x i*x j) ≤
      exp ((n:ℝ)*(shape q t δ (position n j)-shape q t δ (position n i)))*(x k*x (k+1)) := by
  rw [mul_sub]
  have hn : 0 < n := by omega
  refine h.product hj.le hik hkj hd ?_ hδ
    (profile_growth q ht hn (by omega) (Nat.lt_succ_self k) (by omega) hδ)
  intro l m hl hlm hm
  rcases hlm.eq_or_lt with e|e
  · rw [e]
  exact sub_nonneg.mp (hδ.le.trans (profile_growth q ht hn (hi.trans_le hl) e (hm.trans_lt hj) hδ))

/-- Every fixed polynomial cost is absorbed into an arbitrarily small
strict increase of the exponential rate. -/
theorem absorb {A : ℕ → ℝ} (hl : l ≤ atTop) (ha : Tendsto A l (𝓝 a)) (hb : a < b)
    (C : ℝ) (k : ℕ) : ∀ᶠ n : ℕ in l, C*(n:ℝ)^k*exp (n*A n) ≤ exp (n*b) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hb
  have ht := ((tendsto_pow_mul_exp_neg_mul k (sub_pos.mpr hr')).const_mul C).mono_left hl
  rw [mul_zero] at ht
  filter_upwards [ha.eventually (gt_mem_nhds hr),ht.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hx
  change C*((n:ℝ)^k*exp (-(b-r)*n)) < 1 at hx
  rw [neg_mul,exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),one_mul] at hx
  refine (mul_le_mul_of_nonneg_right hx.le (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg n)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
