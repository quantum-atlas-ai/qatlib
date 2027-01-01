/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Rotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A deterministic resonant time depending only on lattice parameters

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state inner_smul_left_state inner_conj_state inner_sub_state
    inner_mulVec_adjoint hamiltonianEvolution_eigenvector spectral_weights_sum)

variable (γ : ℝ) (w : V n d)

theorem flip (a : ℝ) (ha : 0 < a) : phase a (Real.pi / a) = -1 := by
  have h : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [phase,Complex.ofReal_div,mul_assoc,div_mul_cancel₀ _ h,neg_mul,mul_comm,
    Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one]

/-- All other levels may remain present at this deterministic time. -/
theorem resonant_lower (hg : 0 < γ) {δ : ℝ} (hd : 0 < δ)
    (hf : secular γ n d (-δ) = 1) (i : V n d) (hi : 0 < level γ w i) :
    (Real.sqrt ((n : ℝ)^d))⁻¹ +
      2 * Real.sqrt ((n : ℝ)^d) * level γ w i * mass γ w i ≤
        ‖signal γ w (Real.pi / (δ + level γ w i))‖ := by
  have h := gain_lower γ w hg hd hf (Real.pi / (δ + level γ w i)) i
  rw [gain,flip _ (add_pos hd hi),Complex.neg_re,Complex.one_re,weight] at h
  linarith

/-- For any positive coupling, the initial success probability is a lower bound
at every time. -/
theorem signal_floor (hg : 0 < γ) (t : ℝ) :
    (Real.sqrt ((n : ℝ)^d))⁻¹ ≤ ‖signal γ w t‖ := by
  obtain ⟨e,he,hf⟩ := exists_secular_eq_one (d := d) hg (NeZero.pos n)
  have hs : secular γ n d (- -e) = 1 := by rwa [neg_neg]
  have hd := neg_pos.mpr he
  exact le_trans (le_add_of_nonneg_right (gain_nonneg γ w hg hd hs t 0))
    (gain_lower γ w hg hd hs t 0)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
