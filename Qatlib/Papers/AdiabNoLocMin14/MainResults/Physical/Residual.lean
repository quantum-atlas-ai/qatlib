/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Mirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The diagonal potential cancels except for the sign change at the center

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ}


namespace Caterpillar

open Qatlib.Concepts.GraphLaplacian.LaplacianPsd

/-- Hamiltonian applied to the signed trial direction. -/
def residual (x : Tree k) := (hamiltonian (graph k) cost *ᵥ trial) x

/-- Subtract the zero-energy row, with its local sign. -/
theorem residual_eq (x : Tree k) :
    residual x = sign x*(∑ y ∈ (graph k).neighborFinset x, wave y) -
      ∑ y ∈ (graph k).neighborFinset x, trial y := by
  rw [residual,hamiltonian_mulVec,degree_eq_mathlib,← row]
  rw [trial]
  ring

/-- The outward site lies on the same side, including at an endpoint. -/
theorem prev_sign (s : Bool) (i : Fin (k+1)) : sign (prev s i) = phase s := by
  rw [prev]
  split <;> rfl

/-- Only the last beam on each branch sees a change of sign. -/
theorem beam_residual (s : Bool) (i : Fin (k+1)) :
    residual (beam s i) = if i = Fin.last k then phase s*(2/3)^(k+2) else 0 := by
  rw [residual_eq,sum_beam,sum_beam,sign]
  have hleaf (b : Bool) : sign (leaf s i b) = phase s := rfl
  simp only [trial,prev_sign,hleaf]
  split
  · subst i
    rw [inward_last,sign]
    simp only [wave]
    ring
  · rename_i h
    have hl : i.val < k := by
      by_contra hn
      exact h (Fin.ext (by rw [Fin.val_last]; omega))
    rw [inward,dite_eq_left hl,sign]
    ring

/-- At the middle vertex the contributions of the two sides cancel exactly. -/
theorem apex_residual (k : ℕ) : residual (k := k) apex = 0 := by
  rw [residual_eq,sum_apex,sum_apex,sign]
  simp only [trial,sign,phase,wave]
  norm_num

/-- The two neighboring beams are the entire support of the residual. -/
theorem support_residual (x : Tree k) (hx : x ∉
    ({beam false (Fin.last k),beam true (Fin.last k)} : Finset (Tree k))) : residual x = 0 := by
  induction x using sites with
  | center => exact apex_residual k
  | inner | ends | leaves =>
    rw [residual_eq,around]
    simp only [neighbors,Finset.sum_singleton,trial,sign,sub_self]
  | spine s i =>
    have h : i ≠ Fin.last k := by
      intro e
      subst i
      cases s <;> simp at hx
    rw [beam_residual,ite_eq_right h]

/-- Exact unnormalized numerator in (13). -/
theorem numerator (k : ℕ) : qform (hamiltonian (graph k) cost) trial =
    2*(2/3)^(k+2)*(2/3)^(k+1) := by
  let S : Finset (Tree k) := {beam false (Fin.last k),beam true (Fin.last k)}
  change ∑ x : Tree k, trial x*residual x = _
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by
    rw [support_residual x hx,mul_zero])]
  dsimp only [S]
  rw [Finset.sum_insert (by simp [beam]),Finset.sum_singleton]
  simp only [trial,beam_residual,sign,phase,wave,Fin.val_last,↓reduceIte]
  norm_num
  ring

end Caterpillar

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
