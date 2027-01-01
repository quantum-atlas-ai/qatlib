/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Turn
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.TrialBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic forms for a weight vector specified by its first n+1 entries
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Real Matrix Finset BushGap Tunneling Coherent

variable {n : ℕ} {d s : ℝ}

/-- Restriction of a sequence to the symmetric weight sector. -/
def clip (n : ℕ) (x : ℕ → ℝ) (i : Fin (n+1)) := x i.val

/-- The finite sector dot product as a sum over the first n+1 terms. -/
theorem clip_dot (n : ℕ) (x y : ℕ → ℝ) :
    clip n x ⬝ᵥ clip n y = ∑ j ∈ range (n+1), x j*y j :=
  Fin.sum_univ_eq_sum_range (fun j => x j*y j) (n+1)

/-- Squared norm unaffected by the convention outside the sector. -/
theorem clip_mass (n : ℕ) (x : ℕ → ℝ) :
    clip n x ⬝ᵥ clip n x = mass n x := by
  simp only [clip_dot,mass,sq]

/-- Longitudinal expectation before rotation. -/
theorem clip_polar (n : ℕ) (x : ℕ → ℝ) :
    clip n x ⬝ᵥ polar (clip n x) =
      ∑ j ∈ range (n+1), ((n:ℝ)-2*j)*(x j)^2 := by
  rw [← Fin.sum_univ_eq_sum_range,dotProduct]
  exact sum_congr rfl fun i _ => by unfold clip polar; ring

/-- Transverse expectation before rotation. -/
theorem clip_hop (n : ℕ) (x : ℕ → ℝ) :
    clip n x ⬝ᵥ hop (clip n x) = 2*∑ j ∈ range n, edge n j*x j*x (j+1) := by
  rw [hop,dotProduct_smul,smul_eq_mul]
  change 2*mean (clip n x) (spinSx n) = _
  rw [Inertia.transverse,← Fin.sum_univ_eq_sum_range]
  rfl

namespace Frame
variable (F : Frame d s)

/-- Range for the ordinary-bit rotation. -/
theorem leaf_axis : F.P ∈ Set.Icc (0:ℝ) 1 := ⟨F.P_nonneg,F.p_lt.le⟩

/-- Range for the distinguished-bit rotation. -/
theorem root_axis : F.Q ∈ Set.Icc (0:ℝ) 1 := ⟨F.q_nonneg,F.ordered.trans F.p_lt.le⟩

/-- One physical leaf branch formed from the excitation sequence. -/
def leafVec (n : ℕ) (x : ℕ → ℝ) := turn F.P (clip n x)

/-- Rotated branch dot product. -/
theorem leaf_dot (n : ℕ) (x y : ℕ → ℝ) :
    F.leafVec n x ⬝ᵥ F.leafVec n y = ∑ j ∈ range (n+1), x j*y j :=
  (turn_dot F.leaf_axis _ _).trans (clip_dot n x y)

/-- Rotated branch mass. -/
theorem leaf_mass (n : ℕ) (x : ℕ → ℝ) :
    Inertia.mass (F.leafVec n x) = mass n x := by
  simpa only [leafVec,Inertia.mass,dotProduct,sq] using
    (turn_dot F.leaf_axis (clip n x) (clip n x)).trans (clip_mass n x)

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
