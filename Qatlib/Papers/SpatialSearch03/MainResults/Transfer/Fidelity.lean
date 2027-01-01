/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.AllRates
public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.OtherRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A dimension threshold for constant fidelity by one backward walk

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

/-- At any fixed target fidelity all sufficiently large sizes fall
short, regardless of time, rate or chosen starting point. -/
def Fades (d : ℕ) : Prop :=
  ∀ p : ℝ, 0 < p → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∀ (γ : ℝ) (w : V n d) (t : ℝ),
      ‖Inner (Uniform (V n d)) (HamiltonianEvolution (H γ w) (-t) *ᵥ Ket w)‖^2 < p

/-- A uniform probability ceiling whose denominator diverges
suffices to exclude any fixed positive fidelity. -/
theorem fades_of_growth {f : ℕ → ℝ} {C : ℝ} (hf : Tendsto f atTop atTop)
    (hc : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (γ : ℝ) (w : V n d) (t : ℝ),
      success γ w t * f n ≤ C) : Fades d := by
  intro p hp
  filter_upwards [hc,hf.eventually (eventually_gt_atTop (C/p)),
    hf.eventually (eventually_gt_atTop 0)] with n hn hu hx
  intro inst γ w t
  rw [reverse_probability]
  apply lt_of_mul_lt_mul_right _ hx.le
  rw [mul_comm p]
  exact (hn γ w t).trans_lt ((div_lt_iff₀ hp).mp hu)

/-- Each of the first three dimensions has vanishing reverse fidelity. -/
theorem SideLimited.fades (h : SideLimited d) : Fades d := by
  obtain ⟨C,hc⟩ := h
  exact fades_of_growth (C:=C) (tendsto_natCast_atTop_atTop (R:=ℝ))
    (Eventually.of_forall fun n => @hc n)

/-- The critical dimension also has vanishing one-walk fidelity,
uniformly over possible detunings and arbitrarily long times. -/
theorem fades_four : Fades 4 := by
  obtain ⟨C,hc⟩ := marginal_all
  exact fades_of_growth (f:=fun n => Real.log ((n:ℝ)^4))
    (Real.tendsto_log_atTop.comp ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)) hc

/-- The bare reverse preparation has no constant fidelity in any
positive dimension at most four. -/
theorem fades_low (hd : 0 < d) (hu : d ≤ 4) : Fades d := by
  have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases h with h|h|h|h
  · subst d;exact side_one.fades
  · subst d;exact side_two.fades
  · subst d;exact side_three.fades
  · subst d;exact fades_four

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
