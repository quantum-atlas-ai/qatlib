/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Orbits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical full-space rows and their transposition differences
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open Annealing WeightSector
variable {x y : Bits n → ℝ} {z w : Bits n} {d E₀ μ g : ℝ}

/-- Entrywise equation for an eigenstate of the full cubic path. -/
def CubeRow (q n : ℕ) (s μ : ℝ) (x : Bits n → ℝ) :=
  ∀ z, (Tunneling.onsite q n (hammingWeight z) s-μ)*x z =
    field n s/2*∑ i, x (Annealing.flip i z)

/-- The full unscaled matrix gives exactly these equations. -/
theorem cube_rows (hx : matrix q n s *ᵥ x = μ • x) : CubeRow q n s μ x := by
  intro z
  have he := congrFun hx z
  simp only [matrix,full,driver,diagonalCost,add_mulVec,smul_mulVec,sub_mulVec,one_mulVec,
    mulVec_diagonal,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,transverse_apply] at he
  unfold Tunneling.onsite field
  linarith only [he]

private theorem relabel_flip (e : Equiv.Perm (Fin n)) (i : Fin n) (z : Bits n) :
    Annealing.flip (e i) z ∘ e = Annealing.flip i (z ∘ e) := by
  funext j
  rw [Function.comp_apply]
  by_cases hj : j = i
  · subst j
    rw [flip_here,flip_here]
    rfl
  rw [flip_else (e.injective.ne hj),flip_else hj]
  rfl

/-- Simultaneous relabeling of all spin indices preserves the full eigen-equation. -/
theorem CubeRow.permute (h : CubeRow q n s μ x) (e : Equiv.Perm (Fin n)) :
    CubeRow q n s μ (fun z => x (z ∘ e)) := by
  intro z
  have he := h (z ∘ e)
  have hw : hammingWeight (z ∘ e) = hammingWeight z :=
    Equiv.sum_comp e (fun i => bitToNat (z i))
  rw [hw] at he
  rw [he,← Equiv.sum_comp e (fun i => x (Annealing.flip i z ∘ e))]
  simp only [relabel_flip]

/-- Difference under an elementary coordinate transposition. -/
def skew (x : Bits n → ℝ) (i j : Fin n) (z : Bits n) := x (z ∘ Equiv.swap i j)-x z

/-- Each skew part satisfies the very same eigen-equation. -/
theorem CubeRow.skew (h : CubeRow q n s μ x) (i j : Fin n) :
    CubeRow q n s μ (Detuning.skew x i j) := by
  intro z
  simp only [Detuning.skew,sum_sub_distrib]
  linarith only [h z,h.permute (Equiv.swap i j) z]

/-- A coordinate transposition difference vanishes wherever the two bits agree. -/
theorem skew_zero (x : Bits n → ℝ) {i j : Fin n} (hz : z i = z j) : skew x i j z = 0 := by
  have hh : z ∘ Equiv.swap i j = z := by
    funext k
    by_cases h : k = i
    · simp [h,hz]
    by_cases h' : k = j
    · simp [h',hz]
    simp [Equiv.swap_apply_of_ne_of_ne h h']
  rw [skew,hh,sub_self]

/-- At a nonzero site of the skew part, one specific neighbor has zero amplitude. -/
theorem skew_neighbor {i j : Fin n} (hne : i ≠ j) (hz : skew x i j z ≠ 0) :
    0 < hammingWeight z ∧ skew x i j (Annealing.flip i z) = 0 := by
  have he : z i ≠ z j := fun e => hz (skew_zero _ e)
  constructor
  · apply Nat.pos_of_ne_zero
    intro hw
    rw [(weight_zero z).mp hw] at he
    exact he rfl
  apply skew_zero
  rw [flip_here,flip_else hne.symm]
  cases hi : z i <;> cases hj : z j <;> simp [hi,hj] at he ⊢

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
