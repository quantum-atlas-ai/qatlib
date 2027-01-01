/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Dimension-dependent bounds valid at every time and coupling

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

variable {δ Γ : ℝ}

theorem energy_in_box (hg : γ ≤ Γ) {r : ℕ} (hr : r ≤ n)
    (hl : Γ * ((r-1 : ℕ) : ℝ)^2 ≤ (n : ℝ)^2 * δ)
    (hΓ : 0 ≤ Γ) {m : V n d} (hm : m ∈ positiveBox n d r) :
    γ * energy m ≤ 4 * Real.pi ^ 2 * d * δ := by
  have hn := (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n)
  refine (mul_le_mul hg (box_energy hr hm) (energy_nonneg m) hΓ).trans ?_
  calc
    _ = (4 * Real.pi ^ 2 * d / (n : ℝ)^2) * (Γ * ((r-1 : ℕ) : ℝ)^2) := by ring
    _ ≤ (4 * Real.pi ^ 2 * d / (n : ℝ)^2) * ((n : ℝ)^2 * δ) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by field_simp

/-- The scale n² times the depth times negative mass stays bounded, including at
criticality in dimensions two and three. -/
theorem depth_mass (hg : 0 < γ) (hg' : γ ≤ Γ) (hΓ : 1 ≤ Γ) (hdim : 2 ≤ d)
    (hd : 0 < δ) (hf : secular γ n d (-δ) = 1) :
    (n : ℝ)^2 * δ * lowMass γ w ≤ Γ * boxFactor d ^ 2 := by
  obtain ⟨r,hr,hrn,hu,hl⟩ := width_exists (n := n) hΓ hd (depth_le_one hg hd hf)
  have hp := zero_le_one.trans hΓ
  have h := box_mass γ w hg hd hf (positiveBox n d r)
    (fun _ hm => energy_in_box γ hg' hrn hl.le hp hm)
  rw [positiveBox_card _ hrn,Nat.cast_pow] at h
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have h2 := pow_le_pow_right₀ hr' hdim
  apply (mul_le_mul_of_nonneg_right
    (hu.trans (mul_le_mul_of_nonneg_left h2 hp)) (lowMass_nonneg γ w)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h hp

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
