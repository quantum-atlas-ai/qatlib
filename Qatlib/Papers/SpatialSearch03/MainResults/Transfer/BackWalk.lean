/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.Located
public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.Homogeneous
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AmplifiedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact reverse preparation by the full coherent search program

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

/-- Execute the inverse of the actual amplification circuit, from the
known vertex and the prescribed computational basis flag. -/
def reverseState (γ : ℝ) (w : V n d) (t : ℝ) :=
  let u := walkDesign n d γ t
  execute (prepareWalk γ w t) (uniformSeed n d) (markedProjection w)
    u.1 (backward u.2) (localized w)

/-- The inverse circuit prepares the exact uniform ray and resets its
flag. This uses the coherent amplified procedure from footnote 5. -/
theorem exact_reverse {γ t : ℝ} (w : V n d) (hp : 0 < success γ w t)
    (hu : success γ w t < 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ reverseState γ w t = z • (uniformSeed n d,0) := by
  have hn : ‖uniformSeed n d‖ = 1 := searchSpace_norm
    (normalized_uniform (I:=V n d) (by rw [volume];exact pow_pos (NeZero.pos n) _))
  obtain ⟨z,hz,hf⟩ := flagged_state w hp hu
  obtain ⟨hr,hr',_⟩ := design_resources hp hu.le
  rw [← walkDesign_at γ w t] at hr hr'
  refine ⟨z⁻¹,by rw [norm_inv,hz,inv_one],?_⟩
  exact undo_ray (prepareWalk γ w t) (uniformSeed n d) (markedProjection w)
    hn (markedProjection_twice w) hr hr' _ hz hf

/-- The same time convention for the inverse instruction list. -/
def reverseCost (n d : ℕ) [NeZero n] (γ t : ℝ) :=
  let L := backward (walkDesign n d γ t).2
  (ExactAmplification.calls L : ℝ) * t + (L.length : ℝ)

/-- Inversion preserves both the total duration of Hamiltonian
evolution and the number of elementary instructions. -/
theorem same_charge (n d : ℕ) [NeZero n] (γ t : ℝ) :
    reverseCost n d γ t = coherentCost n d γ t := by
  obtain ⟨hl,hc⟩ := backward_cost (walkDesign n d γ t).2
  simp only [reverseCost,coherentCost,hc,hl]

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
