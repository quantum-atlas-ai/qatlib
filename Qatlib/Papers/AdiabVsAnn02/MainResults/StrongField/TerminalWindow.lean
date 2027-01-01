/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.TerminalBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed lower bound whenever n(1−s) is bounded

The cutoff is chosen for a fixed multiplier at least one and a fixed
bound on the remaining driver. The threshold in n is independent of the
actual interpolation point. The last point supplies the matching uniform
upper bound for the minimum.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Matrix Coherent Tunneling BushGap Finset
variable {n : ℕ} {d s : ℝ}

open Filter

/-- The final cost has ordered gap exactly one in the stored sector. -/
theorem final_gap (n : ℕ) (hd : 0 ≤ d) : bushLamGapAt n d 1 = 1 := by
  have hg := finish_ground n d
  have ht : finish n ⬝ᵥ off n = 0 := by
    rw [dotProduct,sum_eq_single_of_mem (target n) (mem_univ _)]
    · simp [off,target]
    · intro j _ hj
      simp [finish,hj]
  have hu := pair_bound (bushHLam_isHermitian n d 1) (size n)
    hg (finish_unit n) (off_unit n) ht
  change 2*mean (finish n) (bushHLam n d 1) + bushLamGapAt n d 1 ≤ _ at hu
  have hl := next_level hd (Set.right_mem_Icc.mpr zero_le_one) hg
  rw [finish_energy,off_energy] at hu
  rw [finish_energy] at hl
  unfold drive at *
  linarith

/-- An n-independent upper bound on the physical minimum. -/
theorem cap (n : ℕ) (hd : 0 ≤ d) : bushLamGap n d ≤ 1 :=
  (minimum_le n d (Set.right_mem_Icc.mpr zero_le_one)).trans_eq (final_gap n hd)

private theorem cutoff (hd : 1 ≤ d) {T : ℝ} (hn : 1 ≤ n) (hs : s ≤ 1)
    (ht : drive s*n ≤ T) : coupling n d s ≤ 2*d*T := by
  have hp : 0 ≤ drive s := div_nonneg (sub_nonneg.mpr hs) (by norm_num)
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm := le_mul_of_one_le_right hp hh
  unfold coupling strength
  have hu : drive s*((n:ℝ)+1) ≤ 2*T := by linarith
  linarith only [mul_le_mul_of_nonneg_left hu (zero_le_one.trans hd)]

/-- A bound on the residual ordinary field t=n(1−s)/2 controls the
whole terminal window, even when the location depends on n. -/
theorem near_end (hd : 1 ≤ d) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1,
      drive s*n ≤ T → 1/4 ≤ bushLamGapAt n d s := by
  obtain ⟨m,hm⟩ := exists_nat_gt (16*(2*d*T)^2)
  have ht (b : ℝ) : ∀ᶠ n : ℕ in atTop, b ≤ (n:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop b)
  filter_upwards [eventually_ge_atTop 1,ht (8*T),ht (256*T^2*(m+1:ℝ))] with n hn h₀ h₁
  intro s hs hu
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h₂ := pow_le_pow_left₀ (coupling_nonneg n (zero_le_one.trans hd) hs.2)
    (cutoff hd hn hs.2 hu) 2
  have ha : 0 ≤ drive s := div_nonneg (sub_nonneg.mpr hs.2) (by norm_num)
  have h₃ := pow_le_pow_left₀ (mul_nonneg ha hp.le) hu 2
  refine terminal (m := m) hd ⟨?_,hs.2⟩ (by linarith) ?_
  · apply le_of_mul_le_mul_right _ hp
    unfold drive at hu
    linarith only [hu,h₀]
  · apply le_of_mul_le_mul_right _ hp
    linarith only [h₁,mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (m:ℝ)+1)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
