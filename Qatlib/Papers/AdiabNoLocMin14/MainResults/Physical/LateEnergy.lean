/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounds at the diagonal end of the interpolation

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


/-- The kinetic term has nonnegative quadratic form. -/
theorem kinetic_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) :
    0 ≤ qform (G.lapMatrix ℝ) u := by
  have e := (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg u
  simpa only [star_trivial,qform] using! e

/-- Energy separates into the Laplacian and diagonal contributions. -/
theorem path_form (G : SimpleGraph V) [DecidableRel G.Adj] (W u : V → ℝ) (s : ℝ) :
    qform (pathOp G W s) u =
      (1-s)*qform (G.lapMatrix ℝ) u + s*∑ i, W i*(u i)^2 := by
  simp only [pathOp,qform,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  congr 2
  simp only [dotProduct,mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The energy at a single vertex is computed with its actual degree. -/
theorem path_diagonal (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (s : ℝ)
    (x : V) : pathOp G W s x x = (1-s)*G.degree x+s*W x := by
  have hi : G.lapMatrix ℝ x x = (G.degree x:ℝ) := by
    simpa [hamiltonian] using hamiltonian_apply G (fun _ => 0) x x
  rw [pathOp,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    hi,diagonal_apply_eq]

/-- A localized trial gives an upper bound for the ground energy, even at s=1. -/
theorem path_trial [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (s : ℝ) (x : V) :
    low (path_real G W s) ≤ (1-s)*G.degree x+s*W x := by
  have hh := trial (path_real G W s) (Pi.single x 1)
  simpa only [qform,single_dotProduct,Pi.single_eq_same,one_mul,mul_one,mulVec_single_one,
    Matrix.col_apply,path_diagonal] using hh

/-- The lower bound on the potential outside a designated site controls the second level. -/
theorem late_second [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hs : s ∈ Icc (0:ℝ) 1) (hx : ∀ i, i ≠ x → b ≤ W i) :
    s*b ≤ second (path_real G W s) := by
  apply second_site (path_real G W s) x
  intro u hu
  rw [path_form,mul_assoc]
  refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr hs.2)
    (kinetic_nonneg G u)) (mul_le_mul_of_nonneg_left ?_ hs.1)
  rw [dotProduct,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = x
  · simp [hi,hu]
  rw [← sq]
  exact mul_le_mul_of_nonneg_right (hx i hi) (sq_nonneg _)

/-- A direct endpoint estimate that only costs a single copy of the kinetic term. -/
theorem late_bound [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hs : s ∈ Icc (0:ℝ) 1) (hx : ∀ i, i ≠ x → W x+d ≤ W i) :
    s*d-(1-s)*(G.degree x:ℝ) ≤ pathGap G W s := by
  unfold pathGap
  linarith [late_second G hs hx,path_trial G W s x]

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
