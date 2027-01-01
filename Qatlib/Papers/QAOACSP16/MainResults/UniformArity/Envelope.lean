/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Packed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniformly small exponential moments at the chosen group sizes

The same estimate serves a fixed group of N/2 active labels and a
group of N²/2 labels each independently active with probability 1/N.
The discount on the left tail is important in the second estimate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Holes

variable {h d : ℕ} {L : ℝ}

/-- A binomial exponential moment at mean N/2. -/
theorem tilt {c A : ℝ} (hc : 0 ≤ c) (ha : c-1 ≤ A) (hl : 1 ≤ L)
    (hd : 2*(d:ℝ) = size h * L) :
    (1+(c-1)/L)^d ≤ Real.exp (size h/2*A) := by
  have hp : 0 < L := by linarith
  have hn : 0 ≤ 1+(c-1)/L := by
    rw [← neg_le_iff_add_nonneg',le_div_iff₀ hp]
    linarith
  have he : 1+(c-1)/L ≤ Real.exp (A/L) := by
    rw [add_comm]
    exact (add_le_add (div_le_div_of_nonneg_right ha hp.le) le_rfl).trans
      (Real.add_one_le_exp _)
  refine (pow_le_pow_left₀ hn he d).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  rw [show (d:ℝ) = size h * L / 2 by linarith]
  field_simp

/-- Both tails are exponentially small in N, which itself is 2ʰ. -/
theorem discount (hh : 3 ≤ h) (hl : 1 ≤ L) (hd : 2*(d:ℝ) = size h * L) :
    (1+(plus hh-1)/L)^d + Real.exp (-size h/64)*(1+(minus hh-1)/L)^d ≤
      2*Real.exp (-size h/1024) := by
  have he := tilt (plus_nonneg hh)
    (by linarith only [plus_bound hh] : plus hh-1 ≤ -1/80) hl hd
  have hf := tilt (minus_nonneg hh)
    (by linarith only [minus_bound hh] : minus hh-1 ≤ 1/36) hl hd
  have hn := eight hh
  rw [two_mul]
  refine add_le_add (he.trans (Real.exp_le_exp.mpr (by linarith))) ?_
  refine (mul_le_mul_of_nonneg_left hf (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

/-- The case with a predetermined active set. -/
theorem fixed_envelope (hh : 3 ≤ h) (hd : 2*(d:ℝ) = size h) :
    envelope hh d ≤ 2*Real.exp (-size h/1024) := by
  have he := discount hh (le_refl (1:ℝ)) (hd.trans (mul_one _).symm)
  simpa [envelope,add_comm 1] using he

end Qatlib.Papers.QAOACSP16.MainResults.Holes
