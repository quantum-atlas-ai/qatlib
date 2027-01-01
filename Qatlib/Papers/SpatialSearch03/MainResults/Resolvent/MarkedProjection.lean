/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PhysicalPreparation
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Marked projection and the controlled search phase on the amplified space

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

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.ExactAmplification
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact
open Qatlib.Foundations.PureStateMath
open scoped InnerProductSpace


variable (γ : ℝ) (w : V n d) (t : ℝ)

/-- Orthogonal projection onto the single marked coordinate. -/
def markedProjection (w : V n d) : SearchSpace n d →L[ℂ] SearchSpace n d :=
  (EuclideanSpace.proj w).smulRight (EuclideanSpace.single w 1)

theorem markedProjection_apply (v : SearchSpace n d) :
    markedProjection w v = EuclideanSpace.single w (v w) := by
  ext i
  simp [markedProjection,PiLp.single_apply,mul_ite]

theorem markedProjection_twice (v : SearchSpace n d) :
    markedProjection w (markedProjection w v) = markedProjection w v := by
  rw [markedProjection_apply,markedProjection_apply,PiLp.single_eq_same]

theorem markedProjection_inner (v : SearchSpace n d) :
    inner ℂ v (markedProjection w v) = (‖v w‖^2 : ℝ) := by
  rw [markedProjection_apply,EuclideanSpace.inner_single_right,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem markedProjection_norm (v : SearchSpace n d) :
    ‖markedProjection w v‖ = ‖v w‖ := by
  rw [markedProjection_apply,PiLp.norm_single]

theorem prepared_signal :
    prepareWalk γ w t (uniformSeed n d) w = signal γ w t :=
  mark_evolved γ w t

theorem prepared_probability :
    ‖markedProjection w (prepareWalk γ w t (uniformSeed n d))‖^2 = success γ w t := by
  rw [markedProjection_norm,prepared_signal,success]

/-- The only mark-dependent instruction apart from the walk and its
inverse is the oracle of (6) on the second ancillary component. -/
theorem amplified_phase (r : ℝ) (v : SearchSpace n d × SearchSpace n d) (i : V n d) :
    let u := ExactAmplification.step (prepareWalk γ w t) (uniformSeed n d)
      (markedProjection w) r 5 v
    u.1 = v.1 ∧ u.2 i = if i = w then -(v.2 i) else v.2 i := by
  change v.1 = v.1 ∧ (v.2 - (2:ℂ) • markedProjection w v.2 : SearchSpace n d) i = _
  rw [markedProjection_apply]
  refine ⟨rfl,?_⟩
  by_cases h : i = w
  · simp [h]
    ring
  · simp [h]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
