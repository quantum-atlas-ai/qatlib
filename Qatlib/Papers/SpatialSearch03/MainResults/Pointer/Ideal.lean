/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Complete Born distribution of the perfect two-measurement protocol

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We realize the proposed measurements in section V with the digital pointer of
[arXiv:quant-ph/0204013](https://arxiv.org/abs/quant-ph/0204013), equations (5) through (11).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Pointer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate Kronecker

variable {d n : ℕ} [NeZero n]

/-- The joint probability of observing energy E and then obtaining x
in the position readout. -/
def jointWeight (γ : ℝ) (w : V n d) (E : ℝ) (x : V n d) :=
  BornProb (project γ w E (Uniform (V n d))) x

/-- Vertex distribution after an ideal energy measurement and the
final refined oracle measurement, without selecting an energy label. -/
def idealOutcome (γ : ℝ) (w x : V n d) := ∑ E ∈ labels γ w, jointWeight γ w E x

/-- Born weight of a full eigenspace. -/
theorem joint_sum (γ : ℝ) (w : V n d) (E : ℝ) :
    ∑ x, jointWeight γ w E x = ∑ i, if level γ w i = E then mass γ w i else 0 := by
  unfold jointWeight BornProb
  rw [← parseval_real (basis_unitary γ w)]
  refine sum_congr rfl fun i _ => ?_
  change ‖Inner (state γ w i) (project γ w E (Uniform (V n d)))‖^2 = _
  rw [project_coordinate]
  split
  · rfl
  · simp

/-- The complete outcome distribution is normalized independently
of the degeneracies of all energies. -/
theorem ideal_normalized (γ : ℝ) (w : V n d) :
    (∀ x, 0 ≤ idealOutcome γ w x) ∧ ∑ x, idealOutcome γ w x = 1 := by
  refine ⟨fun _ => sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  unfold idealOutcome
  rw [sum_comm]
  simp_rw [joint_sum]
  rw [sum_comm,← mass_sum γ w]
  refine sum_congr rfl fun i _ => ?_
  have hi : level γ w i ∈ labels γ w := mem_image_of_mem _ (mem_univ _)
  simp [hi]

/-- A lower bound can keep the desired energy branch without
renormalizing by its probability. -/
theorem ideal_branch (γ : ℝ) (w x : V n d) {E : ℝ} (he : E ∈ labels γ w) :
    jointWeight γ w E x ≤ idealOutcome γ w x :=
  single_le_sum (f:=fun F => jointWeight γ w F x) (fun _ _ => sq_nonneg _) he

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
