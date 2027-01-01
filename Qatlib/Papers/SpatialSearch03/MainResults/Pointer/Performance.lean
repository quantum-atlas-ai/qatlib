/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.Readout
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FiniteCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The two-measurement search on periodic lattices of dimension above four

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

/-- The finite-size walk theorem directly bounds the duration of the
pointer interaction and the probability of the subsequent readout. -/
theorem finite_pointer {γ D : ℝ} (hd : 0 < D) (h : Guarantee n d γ 1 0 D) :
    ∃ τ : ℝ, 0 < τ ∧ Real.sqrt ((n:ℝ)^d) ≤ 2*D^2*τ ∧
      τ ≤ 8*Real.pi*D^2*Real.sqrt ((n:ℝ)^d) ∧
      ∀ w : V n d, 1/(2*loss 0^2*D^3) ≤ outcome γ w τ w := by
  obtain ⟨t,ht,hl,hu,hp,_⟩ := h
  rw [clock,mul_one] at hl hu
  refine ⟨2*t,by positivity,by linarith,by linarith,?_⟩
  intro w
  have hx := loss_pos (by norm_num : (0:ℝ) ≤ 0)
  refine le_trans ?_ (pointer_retains γ w t)
  rw [div_le_iff₀ (by positivity)]
  linarith [hp w]

/-- One qubit, one imperfect energy measurement and a final position
measurement suffice for constant success in order √N interaction
time. Neither the rate nor the pulse time depends on the marked site. -/
theorem high_pointer (hd : 4 < d) :
    ∃ p c C : ℝ, 0 < p ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      Fintype.card (V n d × Bool) = 2*n^d ∧ 0 < latSum1 n d ∧
      ∃ τ : ℝ, 0 < τ ∧ Real.sqrt ((n:ℝ)^d) ≤ c*τ ∧
        τ ≤ C*Real.sqrt ((n:ℝ)^d) ∧ ∀ w : V n d, p ≤ outcome (latSum1 n d) w τ w := by
  obtain ⟨N,h⟩ := high_dimension d hd
  have hb := zero_lt_one.trans_le (bound_ge d)
  have hx := loss_pos (by norm_num : (0:ℝ) ≤ 0)
  refine ⟨1/(2*loss 0^2*bound d^3),2*bound d^2,8*Real.pi*bound d^2,
    by positivity,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro inst
  obtain ⟨hg,hs⟩ := h n hn
  exact ⟨joint_card n d,hg,finite_pointer hb hs⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
