/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Weights
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform lower remainder and a two-sided interior estimate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix

/-- The true diagonal error is of order the mesh on every interior compact set.
Only the upper bound deteriorates at either endpoint. -/
theorem diagonal_error (hn : 1 ≤ n) (hs : s ∈ Set.Ioo (0:ℝ) 1) (hi : i ≤ n) (β : ℝ) :
    weight n s β i-(localModel s (pos n i) (offset n s) (point n i)+β) ∈
      Set.Icc (-(mesh n/(1-s))) (mesh n/span (pos n i)^3) := by
  rw [weight_eq hs hi,add_sub_cancel_left,← scaled_error,← scaled_error,← neg_div]
  have hd := deficit_small hn hi
  have he := correction_bound n i ⟨hs.1.le,hs.2⟩
  have hf : deficit n i ≤ 1/(N n*span (pos n i)^3) := by
    have hh := span_pos (pos_range hi)
    rw [le_div_iff₀ (mul_pos (size_pos n) (by positivity : 0 < span (pos n i)^3)),
      ← mul_assoc]
    exact hd.2
  constructor <;> apply div_le_div_of_nonneg_right _ (core_pos _).le
  · linarith only [he.2,mul_nonneg (sub_nonneg.mpr hs.2.le) hd.1]
  linarith only [he.1,hf,mul_nonneg hs.1.le hd.1]

/-- A finite shift dominates the full diagonal, up to an explicit field remainder. -/
theorem diagonal_lower (hn : 1 ≤ n) (hs : s ∈ Set.Ioo (0:ℝ) 1) (hi : i ≤ n)
    (hβ : reserve s (pos n i) (offset n s) ≤ β) :
    point n i^2+2-mesh n/(1-s) ≤ weight n s β i := by
  have he := (diagonal_error hn hs hi β).1
  have hp := confining hs (Set.Ioo_subset_Icc_self (pos_range hi)) (offset n s) (point n i)
  linarith only [he,hβ,hp]

/-- An exact formula for the outgoing coupling in terms of the midpoint position. -/
theorem tension_span (n i : ℕ) (s : ℝ) :
    tension n s i = drive s*span (pos n i-core n^3/2) := by
  have hp := size_pos n
  have hh : core n^3 = 1/N n := (eq_div_iff hp.ne').mpr (by linarith only [core_cube n])
  have h₁ : ((i:ℝ)+1)*((n:ℝ)-i)/N n^2 =
      (pos n i-1/N n/2)*(1-(pos n i-1/N n/2)) := by
    unfold pos N
    field_simp
    ring
  rw [tension,edge,span,hh,← h₁,sqrt_div' _ (sq_nonneg _),sqrt_sq hp.le]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
