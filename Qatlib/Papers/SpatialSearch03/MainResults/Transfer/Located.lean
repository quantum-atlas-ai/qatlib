/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.KnownFlag
public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.Ceiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The marked output has no unknown ancillary state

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

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.ExactAmplification
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact
open scoped InnerProductSpace

/-- A localized register at w, with the ancillary bit set to one. -/
def localized (w : V n d) : SearchSpace n d × SearchSpace n d :=
  (0,WithLp.toLp 2 (Ket w))

/-- The exact amplified state has its flag set and all its support
on the single marked site. Only an overall phase is undetermined. -/
theorem flagged_state {γ t : ℝ} (w : V n d) (hp : 0 < success γ w t)
    (hu : success γ w t < 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ amplifiedState γ w t = z • localized w := by
  have h := amplified_exact w hp
  have hf := flag_one w hp hu
  unfold ExactReadout at h
  dsimp only at h
  rw [hf] at h
  let v := (amplifiedState γ w t).2
  have hn : ‖v‖^2 = 1 := by simpa only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    using h.1
  have hw : ‖v w‖^2 = 1 := by simpa using h.2
  have hv : Normalized v.ofLp := by
    rw [EuclideanSpace.norm_sq_eq] at hn
    exact hn
  refine ⟨v w,?_,Prod.ext ?_ ?_⟩
  · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hw.trans (one_pow _).symm)
  · simpa only [localized,Prod.smul_fst,smul_zero] using hf
  · apply WithLp.ofLp_injective
    exact full_coordinate w hv hw

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
