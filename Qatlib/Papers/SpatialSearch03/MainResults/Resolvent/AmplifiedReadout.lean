/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.MarkedProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An exact amplification program independent of the marked vertex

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


/-- Compute the design from the known reference instance with mark 0.
Neither instruction list nor ancillary angle uses the actual marked vertex. -/
def walkDesign (n d : ℕ) [NeZero n] (γ t : ℝ) := design (success γ (0 : V n d) t)

def amplifiedState (γ : ℝ) (w : V n d) (t : ℝ) :=
  let u := walkDesign n d γ t
  ExactAmplification.run (prepareWalk γ w t) (uniformSeed n d) (markedProjection w) u.1 u.2

/-- Norm and success of the state obtained by executing the instruction
list, with both possible values of the ancillary bit included. -/
def ExactReadout (γ : ℝ) (w : V n d) (t : ℝ) : Prop :=
  let v := amplifiedState γ w t
  ‖v.1‖^2 + ‖v.2‖^2 = 1 ∧ ‖v.1 w‖^2 + ‖v.2 w‖^2 = 1

theorem walkDesign_at (γ : ℝ) (w : V n d) (t : ℝ) :
    walkDesign n d γ t = design (success γ w t) := by
  rw [walkDesign,success_independent γ _ w]

theorem amplified_exact {γ t : ℝ} (w : V n d) (hp : 0 < success γ w t) :
    ExactReadout γ w t := by
  have hψ := prepareWalk_normalized γ w t
  have he := prepared_probability γ w t
  have hi : inner ℂ (prepareWalk γ w t (uniformSeed n d))
      (markedProjection w (prepareWalk γ w t (uniformSeed n d))) = (success γ w t:ℂ) := by
    rw [markedProjection_inner,prepared_signal,success]
  unfold ExactReadout amplifiedState
  rw [walkDesign_at γ w t]
  by_cases h1 : success γ w t = 1
  · have hu : ‖prepareWalk γ w t (uniformSeed n d) w‖^2 = 1 := by
      rw [prepared_signal,← h1,success]
    simp [design,h1,ExactAmplification.run,ExactAmplification.step,hψ,hu]
  · have hl := lt_of_le_of_ne (success_le_one γ w t) h1
    obtain ⟨hd,hd',hr,hr',hra,hm,_,_⟩ := parameters _ hp hl
    have hs := exact_state (prepareWalk γ w t) (uniformSeed n d) (markedProjection w)
      (success γ w t) (ratio (success γ w t)) (angle (success γ w t))
      (iterations (success γ w t)) hψ (markedProjection_twice _ _) he hi hr hr' hd hd' hra hm
    simp only [markedProjection_norm] at hs
    simp only [design,ite_eq_right h1]
    exact hs

/-- All other instructions together cost at most twice as many operations
as forward and inverse evolution calls. -/
theorem amplification_length (m : ℕ) : (program m).length = 2 + 6*m := by
  induction m with
  | zero => simp [program]
  | succ m ih =>
    simp only [program,List.length_append,List.replicate_succ,List.flatten_cons] at *
    norm_num at *
    omega

theorem design_resources {p : ℝ} (hp : 0 < p) (h : p ≤ 1) :
    0 ≤ (design p).1 ∧ (design p).1 ≤ 1 ∧
    (design p).2.length ≤ 3 * ExactAmplification.calls (design p).2 ∧
    (ExactAmplification.calls (design p).2 : ℝ) ≤ (Real.pi/2+2)/Real.sqrt p := by
  by_cases he : p = 1
  · subst p
    simp [design,ExactAmplification.calls]
    linarith [Real.pi_pos]
  obtain ⟨_,_,ha,hb,_,_,_,hu⟩ := parameters p hp (lt_of_le_of_ne h he)
  simp only [design,ite_eq_right he,program_calls,amplification_length]
  exact ⟨ha,hb,by omega,by push_cast;exact hu⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
