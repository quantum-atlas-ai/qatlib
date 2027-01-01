/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.GroundReadout
public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.Performance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform guarantees for ideal and digital measurements at one common setting

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We realize the proposed measurements in section V with the digital pointer of
[arXiv:quant-ph/0204013](https://arxiv.org/abs/quant-ph/0204013), equations (5) through (11).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Pointer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate Kronecker

variable {d n : ℕ} [NeZero n]

open ThetaSums

/-- At a common known coupling, both the ideal measurement and the
one-qubit implementation lead to a constant probability of the
marked position. The ideal lower bound counts only the ground
branch. The time charge is for the physical pointer. -/
theorem measurement_search (hd : 4 < d) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ γ τ : ℝ, γ = latSum1 n d ∧ 0 < γ ∧ 0 < τ ∧
        τ ≤ C*Real.sqrt ((n:ℝ)^d) ∧ Fintype.card (V n d × Bool) = 2*n^d ∧
        ∀ w : V n d, p ≤ outcome γ w τ w ∧ p ≤ idealOutcome γ w w ∧
          ∃ E ∈ labels γ w, (∀ i, E ≤ level γ w i) ∧ p ≤ jointWeight γ w E w := by
  have hb := zero_lt_one.trans_le (bound_ge d)
  have hx := loss_pos (by norm_num : (0:ℝ) ≤ 0)
  obtain ⟨N,h⟩ := high_dimension d hd
  refine ⟨1/(4*loss 0^2*bound d^3),8*Real.pi*bound d^2,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro inst
  obtain ⟨hg,t,ht,_,hu,hp,_⟩ := h n hn
  rw [clock,mul_one] at hu
  refine ⟨latSum1 n d,2*t,rfl,hg,by positivity,by linarith,joint_card n d,?_⟩
  intro w
  obtain ⟨E,he,hg',hj⟩ := perfect_compares w hg t
  have hl : 1/(4*loss 0^2*bound d^3) ≤ success (latSum1 n d) w t/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hp w]
  have hv := hl.trans hj
  refine ⟨hl.trans (le_trans ?_ (pointer_retains _ _ _)),hv.trans (ideal_branch _ _ _ he),
    E,he,hg',hv⟩
  unfold success
  linarith [sq_nonneg ‖signal (latSum1 n d) w t‖]

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
