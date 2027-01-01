/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Square-root speedup and the marginal window at the finite critical point

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix Claims
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

variable {γ B D g A : ℝ}

/-- Full search speedup for each fixed dimension greater than four. One choice
of coupling and time works for all marked sites at each sufficiently large size. -/
theorem high_dimension (d : ℕ) (hd : 4 < d) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      0 < latSum1 n d ∧ Guarantee n d (latSum1 n d) 1 0 (bound d) := by
  obtain ⟨n₀,hu⟩ := exists_nat_gt (max 1 (bound d))
  refine ⟨n₀,?_⟩
  intro n hn inst
  have hx := hu.trans_le (Nat.cast_le.mpr hn)
  have hn' : 1 < n := by exact_mod_cast (le_max_left _ _).trans_lt hx
  have hb : bound d ≤ (n : ℝ) := (le_max_right _ _).trans hx.le
  refine ⟨latSum1_pos hn' (by omega),?_⟩
  simpa only [zero_mul] using high_finite (n := n) (d := d) (γ := latSum1 n d)
    hn' hd (le_refl (0:ℝ)) (by simp) (by simpa using hb) (by simp [Near])

/-- A band of order √(log N/N) on either side of the exact finite first moment.
The starting side length depends only on the chosen band constant. -/
theorem marginal_finite_center (A : ℝ) (ha : 0 ≤ A) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ : ℝ,
      Near n 4 γ (Real.log ((n : ℝ)^4)) A →
      Guarantee n 4 γ (Real.log ((n : ℝ)^4)) (A*bound 4) (bound 4) := by
  let F := max 1 (bound 4 * (A * bound 4 + 1)^2)
  obtain ⟨n₀,hu⟩ := exists_nat_gt (max 1 (max (Real.exp F) (4 * (A * bound 4)^2)))
  refine ⟨n₀,?_⟩
  intro n hn inst γ h
  have hx := hu.trans_le (Nat.cast_le.mpr hn)
  have hn' : 1 < n := by exact_mod_cast (le_max_left _ _).trans_lt hx
  have he := (le_max_right _ _).trans hx.le
  have hf : F ≤ Real.log n := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (NeZero.pos n))).mpr
    ((le_max_left _ _).trans he)
  exact four_finite hn' ((le_max_left _ _).trans hf) ha
    ((le_max_right _ _).trans he) ((le_max_right _ _).trans hf) h

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
