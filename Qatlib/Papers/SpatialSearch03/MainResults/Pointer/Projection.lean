/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.Branches
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Displacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Ideal energy measurement respecting all spectral degeneracies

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

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state inner_smul_left_state inner_conj_state inner_add_state inner_sub_state
    inner_mulVec_adjoint hamiltonianEvolution_conjTranspose hamiltonianEvolution_eigenvector
    spectral_weights_sum rankOneProjector rankOneProjector_mulVec)

/-- A single outcome for each distinct energy value, even in a
degenerate eigenspace. -/
def labels (γ : ℝ) (w : V n d) : Finset ℝ := univ.image (level γ w)

/-- Unnormalized branch of a projective energy measurement. All
components inside the chosen eigenspace remain coherent. -/
def project (γ : ℝ) (w : V n d) (E : ℝ) (v : QState (V n d)) :=
  basis γ w *ᵥ (fun i => if level γ w i = E then Inner (state γ w i) v else 0)

/-- The projection retains exactly the coordinates at the measured level. -/
theorem project_coordinate (γ : ℝ) (w : V n d) (E : ℝ) (v : QState (V n d)) (i : V n d) :
    Inner (state γ w i) (project γ w E v) =
      if level γ w i = E then Inner (state γ w i) v else 0 := by
  have hu : (basis γ w)ᴴ * basis γ w = 1 := mem_unitaryGroup_iff'.mp (basis_unitary γ w)
  change ((basis γ w)ᴴ *ᵥ project γ w E v) i = _
  rw [project,mulVec_mulVec,hu,one_mulVec]

/-- The range of an energy projector satisfies the actual eigenvalue
equation, including a possible zero output branch. -/
theorem project_eigen (γ : ℝ) (w : V n d) (E : ℝ) (v : QState (V n d)) :
    H γ w *ᵥ project γ w E v = (E:ℂ) • project γ w E v := by
  apply spectral_ext γ w
  intro i
  rw [state_energy,inner_smul_state,project_coordinate]
  split
  · next he => rw [he]
  · simp

/-- Repeating a perfect energy measurement preserves the same branch
and annihilates every distinct branch. -/
theorem project_repeat (γ : ℝ) (w : V n d) (E F : ℝ) (v : QState (V n d)) :
    project γ w F (project γ w E v) = if E = F then project γ w E v else 0 := by
  apply spectral_ext γ w
  intro i
  rw [project_coordinate,project_coordinate]
  by_cases he : E = F
  · subst F
    by_cases hi : level γ w i = E <;> simp [project_coordinate,hi]
  · rw [ite_eq_right he]
    have hz : Inner (state γ w i) 0 = 0 := by
      simp [Qatlib.Foundations.PureStateMath.Inner,dotProduct]
    rw [hz]
    by_cases hi : level γ w i = E
    · rw [hi,ite_eq_right he]
    · simp [hi]

/-- Distinct energies are orthogonal outcomes for any pair of inputs. -/
theorem project_orthogonal (γ : ℝ) (w : V n d) {E F : ℝ} (hef : E ≠ F)
    (u v : QState (V n d)) :
    Inner (project γ w E u) (project γ w F v) = 0 := by
  rw [parseval_pair (basis_unitary γ w)]
  refine sum_eq_zero fun i _ => ?_
  change conj (Inner (state γ w i) _) * Inner (state γ w i) _ = _
  rw [project_coordinate,project_coordinate]
  by_cases h : level γ w i = E
  · simp [h,hef]
  · simp [h]

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
