/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReverseObstruction
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# No perfect transfer under the unmodified sparse-lattice walk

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


variable (γ : ℝ) (w : V n d) (t : ℝ)

theorem full_coordinate {ψ : QState (V n d)} (hv : Normalized ψ) (hp : ‖ψ w‖^2 = 1) :
    ψ = ψ w • Ket w := by
  funext i
  by_cases h : i = w
  · simp [h]
  · have hu := sum_le_sum_of_subset_of_nonneg (f:=fun j => ‖ψ j‖^2)
      (subset_univ ({i,w} : Finset (V n d))) (fun _ _ _ => sq_nonneg _)
    rw [sum_insert (by simpa using h),sum_singleton,hp,hv] at hu
    have hz : ‖ψ i‖ = 0 := by nlinarith
    simp [Ket,h,norm_eq_zero.mp hz]

theorem forward_transfer_inverse {p : ℂ} (hp : p ≠ 0)
    (he : evolved γ w t = p • Ket w) :
    HamiltonianEvolution (H γ w) (-t) *ᵥ Ket w = p⁻¹ • Uniform (V n d) := by
  have hh : HamiltonianEvolution (H γ w) (-t) *ᵥ (p • Ket w) = Uniform (V n d) := by
    rw [← he,evolved,mulVec_mulVec,← hamiltonianEvolution_add (H γ w),neg_add_cancel,
      hamiltonianEvolution_zero,one_mulVec]
  rw [mulVec_smul] at hh
  rw [← hh,inv_smul_smul₀ hp]

/-- Constant success is distinct from certainty, including at the high-dimensional
critical time. The obstruction uses no detuning or large-time hypothesis. -/
theorem success_strict (hs : 2*d+1 < n^d) : success γ w t < 1 := by
  refine lt_of_le_of_ne (success_le_one γ w t) ?_
  intro he
  have h : ‖evolved γ w t w‖^2 = 1 := by rw [mark_evolved];exact he
  have hp : evolved γ w t w ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at h
    norm_num at h
  have hh := full_coordinate w (evolved_normalized γ w t) h
  exact no_exact_reverse γ w hs (-t) _ (forward_transfer_inverse γ w t hp hh)

theorem reverse_strict (hs : 2*d+1 < n^d) :
    ‖Inner (Uniform (V n d)) (HamiltonianEvolution (H γ w) (-t) *ᵥ Ket w)‖^2 < 1 := by
  rw [reverse_probability]
  exact success_strict γ w t hs

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
