/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.Fidelity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Precise scope of reverse transfer in the unmodified walk

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We examine the reverse preparation proposed in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Transfer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n]

/-- The positive operational interpretation of reversing a bare
search run, at the exact same time and rate for every known site. -/
def SameTime (d : ℕ) : Prop :=
  ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∃ γ t : ℝ, 0 < γ ∧ 0 < t ∧ t ≤ C*Real.sqrt ((n:ℝ)^d) ∧
    ∀ w : V n d, p ≤ success γ w t ∧
      ‖Inner (Uniform (V n d)) (HamiltonianEvolution (H γ w) (-t) *ᵥ Ket w)‖^2 = success γ w t

/-- In high dimensions the finite center reaches a constant
reverse fidelity in the same time as forward constant success. -/
theorem same_time_high (hd : 4 < d) : SameTime d := by
  obtain ⟨N,h⟩ := high_dimension d hd
  have hb := zero_lt_one.trans_le (bound_ge d)
  have hx := loss_pos (le_refl (0:ℝ))
  refine ⟨1/(loss 0^2*bound d^3),4*Real.pi*bound d^2,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro inst
  obtain ⟨hg,t,ht,_,hu,hp,_⟩ := h n hn
  rw [clock,mul_one] at hu
  refine ⟨ThetaSums.latSum1 n d,t,hg,ht,by linarith,?_⟩
  intro w
  refine ⟨?_,reverse_probability _ _ _⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [hp w]

/-- Constant overlap at square-root time is available precisely
above the marginal dimension. Arbitrarily accurate bare preparation
is independently excluded by the uniform fidelity gap. -/
theorem same_time_iff (hd : 0 < d) : SameTime d ↔ 4 < d := by
  refine ⟨?_,same_time_high⟩
  intro h
  obtain ⟨p,_,hp,_,ha⟩ := h
  by_contra! hu
  obtain ⟨n,hn,h1,h2⟩ :=
    ((eventually_gt_atTop 0).and (ha.and (fades_low hd hu p hp))).exists
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨γ,t,_,_,_,hx⟩ := h1
  have he := h2 γ 0 t
  rw [(hx 0).2] at he
  exact (not_lt.mpr (hx 0).1) he

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
