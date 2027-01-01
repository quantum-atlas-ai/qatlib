/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Suppression above the finite-volume critical coupling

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

theorem ground_exists (n d : ℕ) [NeZero n] (hg : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ secular γ n d (-δ) = 1 := by
  obtain ⟨e,he,hf⟩ := exists_secular_eq_one (d := d) hg (NeZero.pos n)
  exact ⟨-e,neg_pos.mpr he,by rwa [neg_neg]⟩

/-- Above the critical coupling the scaled signal stays bounded by the inverse
relative detuning. This holds at every time without assuming asymptotic expansions. -/
theorem above_critical (hc : latSum1 n d < γ) (t : ℝ) :
    ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^d) ≤ 2 * (γ / (γ - latSum1 n d)) := by
  have hn := NeZero.pos n
  have hg := (latSum1_nonneg hn d).trans_lt hc
  obtain ⟨δ,hd,hf⟩ := ground_exists γ n d hg
  have h := ground_energy_bound hg hn hc (neg_neg_of_pos hd) hf
  rw [abs_neg,abs_of_pos hd] at h
  have hn' := pow_pos (Nat.cast_pos.mpr hn : 0 < (n : ℝ)) d
  have h1 := (le_div_iff₀ (mul_pos hn' (sub_pos.mpr hc))).mp h
  apply (scaled_bound γ w hg hd hf t).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (mul_le_of_le_one_right (mul_nonneg hn'.le hd.le) (lowMass_le γ w)).trans ?_
  rw [le_div_iff₀ (sub_pos.mpr hc)]
  linarith

theorem high_coupling (hg : 0 < γ) (hc : 2 * latSum1 n d ≤ γ) (t : ℝ) :
    ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^d) ≤ 4 := by
  have h : latSum1 n d < γ := by linarith
  refine (above_critical γ w h t).trans ?_
  have hu : γ / (γ - latSum1 n d) ≤ 2 := by
    rw [div_le_iff₀ (sub_pos.mpr h)]
    linarith
  linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
