/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A constant gap when the remaining driver energy is small

The target basis vector bounds the ground energy. On its orthogonal
complement every diagonal cost is at least one, so the second level is
at least s. The proof retains the common transverse energy shift.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

/-- Trial energy of the string satisfying all implications and the root clause. -/
theorem finish_energy (n : ℕ) (d s : ℝ) :
    mean (finish n) (bushHLam n d s) = drive s * (strength n d+n) := by
  have hj (A : Matrix (Site n) (Site n) ℝ) :
      mean (finish n) A = A (target n) (target n) := by
    simp [finish,mean,mulVec,dotProduct,Pi.single_apply]
  rw [hj]
  simp [bushHLam,bushH0Lam,bushHP,bushBitA,bushB,spinSx,target,bushCost,drive,strength]
  ring

/-- Outside the single target vertex the cost is at least one. -/
theorem away (z : Site n → ℝ) (hz : finish n ⬝ᵥ z = 0) :
    (∑ i, (z i)^2) ≤ mean z (bushHP n) := by
  have he : z (target n) = 0 := by simpa [finish,dotProduct,Pi.single_apply] using hz
  rw [cost_mean]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i = target n
  · simp [h,he]
  · exact le_mul_of_one_le_right (sq_nonneg _) (other_price h)

/-- The second ordered energy is at least s, independent of the
positive root strength. -/
theorem next_level (hd : 0 ≤ d) (hs : s ∈ Set.Icc (0:ℝ) 1)
    {x : Site n → ℝ} (hx : Ground (bushHLam n d s) x) :
    s ≤ mean x (bushHLam n d s) + bushLamGapAt n d s := by
  refine QuantumSpike.second_level (bushHLam_isHermitian n d s) (size n) (finish n) _ ?_ hx
  intro z hz
  rw [bushHLam,mean_add,mean_smul,mean_smul]
  exact le_add_of_nonneg_of_le
    (mul_nonneg (sub_nonneg.mpr hs.2) (driver_nonneg hd z))
    (mul_le_mul_of_nonneg_left (away z hz) hs.1)

/-- Lower estimate by comparing with the exact diagonal endpoint. -/
theorem terminal_comparison (n : ℕ) (hd : 0 ≤ d) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    s-drive s*(strength n d+n) ≤ bushLamGapAt n d s := by
  obtain ⟨x,hx,_⟩ := separated (bushHLam_isHermitian n d s) (size n)
  have he := (hx.2 _ (finish_unit n)).trans_eq (finish_energy n d s)
  linarith only [he,next_level hd hs hx]

/-- An explicit terminal interval on which the physical ordered gap
is bounded below by one half. -/
theorem terminal_bound (hn : 1 ≤ n) (hd : 0 ≤ d) (hu : strength n d ≤ n)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : drive s * n ≤ 1/8) : 1/2 ≤ bushLamGapAt n d s := by
  have hp : 0 ≤ drive s := div_nonneg (sub_nonneg.mpr hs.2) (by norm_num)
  have hx := le_mul_of_one_le_right hp (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hh := mul_le_mul_of_nonneg_left hu hp
  refine le_trans ?_ (terminal_comparison n hd hs)
  unfold drive at *
  linarith

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
