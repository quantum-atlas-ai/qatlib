/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Band
public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.On
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# An exponential central-band estimate at every fixed width

An arbitrarily narrow fixed band suffices. A polynomial difference
quotient at one gives a choice of a tilt with exponential decay for
each band, without a distributional approximation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

open Filter
open scoped Topology

/-- Base of the per-bit mean of the tilted upper-tail test. -/
def ratio (s : ℕ) (a : ℝ) :=
  (a ^ (width s + 1))⁻¹ * ((1/2:ℝ)*a^(2*width s)+(1-1/2))

/-- For every fixed width there is a tilt with base strictly below one. -/
theorem exists_tilt (s : ℕ) : ∃ a : ℝ, 1 < a ∧ 0 < ratio s a ∧ ratio s a < 1 := by
  let L := width s
  let g (k : ℕ) (x : ℝ) := ∑ i ∈ range k, x^i
  have hg (k) : Continuous (g k) :=
    continuous_finsetSum _ fun i _ => continuous_id.pow _
  have ht : Tendsto (fun x => g (2*L) x - 2 * g (L+1) x) (𝓝[>] 1)
      (𝓝 (g (2*L) 1 - 2 * g (L+1) 1)) :=
    ((hg _).sub (continuous_const.mul (hg _))).continuousWithinAt
  have he : g (2*L) 1 - 2 * g (L+1) 1 < 0 := by
    simp [g]
  obtain ⟨a,ha,h₁⟩ := ((ht.eventually (gt_mem_nhds he)).and self_mem_nhdsWithin).exists
  change 1 < a at h₁
  have h₀ : 0 < a := by linarith
  have h₂ := mul_neg_of_neg_of_pos ha (sub_pos.mpr h₁)
  dsimp only [g] at h₂
  rw [sub_mul,mul_assoc,geom_sum_mul,geom_sum_mul] at h₂
  unfold ratio
  refine ⟨a,h₁,?_,?_⟩
  · have hh : (0:ℝ) < 1 - 1/2 := by norm_num
    positivity
  · rw [← div_eq_inv_mul,div_lt_iff₀ (by positivity)]
    unfold L at h₂
    linarith

/-- Upper-tail test on ordinary leaf weight. -/
def tilt (s : ℕ) (a : ℝ) (z : Bits n) :=
  ((a^(width s+1))⁻¹)^n * (a^(2*width s))^hammingWeight z

/-- Markov comparison covers every leaf configuration at the threshold. -/
theorem covers_tail {s : ℕ} {a : ℝ} (ha : 1 < a) {z : Bits n}
    (hz : (width s + 1)*n ≤ 2 * width s * hammingWeight z) : 1 ≤ tilt s a z := by
  have h₀ : 0 < a := by linarith
  rw [tilt,inv_pow,← div_eq_inv_mul,one_le_div (by positivity),← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ ha.le hz

/-- Sum of upper- and lower-tail tests. -/
def tails (s : ℕ) (a : ℝ) (z : Bits n) := tilt s a z + tilt s a (Ties.reverseBits z)

/-- The two-sided test is nonnegative. -/
theorem tails_nonneg (s : ℕ) {a : ℝ} (ha : 1 < a) (z : Bits n) : 0 ≤ tails s a z := by
  have h₀ : 0 < a := by linarith
  unfold tails tilt
  positivity

/-- Both tails are included, using the number of zeros for the lower tail. -/
theorem covers_band {s : ℕ} {a : ℝ} (ha : 1 < a) {z : Bits n}
    (hz : ¬central s z) : 1 ≤ tails s a z := by
  have h₀ : 0 < a := by linarith
  unfold tails
  rcases le_or_gt ((width s + 1)*n) (2 * width s * hammingWeight z) with h|h
  · exact le_add_of_le_of_nonneg (covers_tail ha h) (by unfold tilt; positivity)
  have he : hammingWeight (Ties.reverseBits z) = n-hammingWeight z := by
    have hr := Ties.reverse_weight z
    rw [← Nat.cast_sub (weight_le z)] at hr
    exact_mod_cast hr
  refine le_add_of_nonneg_of_le (by unfold tilt; positivity) (covers_tail ha ?_)
  rw [he]
  exact le_of_not_gt (fun h' => hz ⟨h,h'⟩)

/-- The exact mean with uniformly random leaves. -/
theorem tails_mean (n s : ℕ) (a : ℝ) :
    avg (fair n) (tails s a) = 2 * ratio s a ^ n := by
  have hr := Ties.reverse_avg (fair n) (tilt s a)
  rw [ones_fair] at hr
  unfold tails
  rw [add_avg,← hr,← two_mul]
  unfold tilt
  rw [avg_scale,generating]
  simp only [fair,prod_const,card_univ,Fintype.card_fin,ratio,mul_pow]

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
