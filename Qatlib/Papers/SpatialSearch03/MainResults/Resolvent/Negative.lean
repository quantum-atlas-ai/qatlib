/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Ground
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full-spectrum upper bounds from the negative-energy mass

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

/-- Part of the initial spectral measure supported on negative energies. -/
def low (i : V n d) := if level γ w i < 0 then mass γ w i else 0

def lowMass := ∑ i, low γ w i

theorem low_nonneg (i : V n d) : 0 ≤ low γ w i := by
  unfold low
  split
  · exact mass_nonneg _ _ _
  · exact le_rfl

theorem lowMass_nonneg : 0 ≤ lowMass γ w := sum_nonneg fun i _ => low_nonneg γ w i

theorem lowMass_le : lowMass γ w ≤ 1 := by
  rw [← mass_sum γ w]
  apply sum_le_sum
  intro i _
  unfold low
  split
  · exact le_rfl
  · exact mass_nonneg _ _ _

variable {δ : ℝ}

theorem absolute_weight (hg : 0 < γ) (hd : 0 < δ) (hf : secular γ n d (-δ) = 1)
    (i : V n d) :
    |weight γ w i| = 2 * Real.sqrt ((n : ℝ)^d) * δ * low γ w i - weight γ w i := by
  have hm := mass_nonneg γ w i
  unfold low weight
  split
  · next hi =>
      rw [negative_level γ w hg hd hf i hi,abs_of_nonneg
        (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg _))
          (neg_nonpos.mpr hd.le)) hm)]
      ring
  · next hi =>
      rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) (le_of_not_gt hi))
        hm),mul_zero,zero_sub]

theorem signal_upper (hg : 0 < γ) (hd : 0 < δ) (hf : secular γ n d (-δ) = 1) (t : ℝ) :
    ‖signal γ w t‖ ≤ 2 * Real.sqrt ((n : ℝ)^d) * δ * lowMass γ w -
      (Real.sqrt ((n : ℝ)^d))⁻¹ := by
  rw [signal_sum]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    absolute_weight γ w hg hd hf,sum_sub_distrib,← mul_sum,weight_sum,lowMass,le_refl]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
