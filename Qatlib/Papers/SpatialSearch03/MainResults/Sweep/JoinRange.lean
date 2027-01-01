/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Endpoint and speed guarantees for the two-stage coordinate path

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

variable {B Y Z q Q a b : ℝ} {γ : ℝ → ℝ}

variable (j : Joined n d B Y Z q Q a b γ)

include j

/-- The join occurs between the start and the unconstrained endpoint
of the first coordinate law. -/
theorem Joined.time : b ∈ Set.Icc a (a+q*Y) := by
  rw [j.split]
  exact ⟨le_add_of_nonneg_right (mul_nonneg j.fast.le (sub_nonneg.mpr j.order)),
    add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_self _ j.cutoff.le) j.fast.le) _⟩

/-- Positive total duration. -/
theorem Joined.duration : 0 < b+Q*Z :=
  add_pos (j.ramp.trans_le j.time.1) (mul_pos j.slow j.cutoff)

/-- No coordinate visited during the first descent is below Z. -/
theorem Joined.above {t : ℝ} (ht : t ∈ Set.Icc a b) :
    Z ≤ coordinate Y q a t := by
  rw [coordinate,le_sub_comm,div_le_iff₀ j.fast]
  linarith [ht.2,j.split]

/-- Exact endpoints of the whole physical program. -/
theorem Joined.endpoints : γ 0 = coupling n d Y+B ∧ γ (b+Q*Z) = 0 := by
  constructor
  · rw [j.early _ (Set.left_mem_Icc.mpr j.ramp.le),sub_zero,div_mul_cancel₀ _ j.ramp.ne']
  · rw [j.late _ (Set.right_mem_Icc.mpr
      (le_add_of_nonneg_right (mul_nonneg j.slow.le j.cutoff.le))),coordinate_end _ _ j.slow,
        coupling_zero]

/-- One finite speed limit across all joins. -/
theorem Joined.descent {M σ : ℝ} (hm : 1 ≤ M) (hu : coupling n d Y ≤ M)
    (h1 : B/a ≤ σ) (h2 : 2*M/q ≤ σ) (h3 : 2*Z/Q ≤ σ) : DropsOn γ 0 (b+Q*Z) σ :=
  ((drops_linear j.offset j.ramp h1 j.early).join
    (drops_capped n d j.fast j.time.2 hm hu h2 j.middle)).join
      (drops_last n d j.slow h3 j.late)

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
