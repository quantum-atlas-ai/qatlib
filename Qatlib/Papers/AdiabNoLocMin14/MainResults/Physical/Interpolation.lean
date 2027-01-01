/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Rescale
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.PeakCorollaries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full path of equation (5), including both endpoints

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


/-- Interpolate between the graph Laplacian and the diagonal potential. -/
def pathOp (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (s : ℝ) :=
  (1-s) • G.lapMatrix ℝ + s • diagonal W

/-- The operator along the path is real and symmetric. -/
theorem path_real (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (s : ℝ) :
    (pathOp G W s).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have h : G.lapMatrix ℝ j i = G.lapMatrix ℝ i j := by
    simpa [hamiltonian] using hamiltonian_symm G (fun _ => 0) j i
  simp only [pathOp,star_trivial,Matrix.add_apply,Matrix.smul_apply,h,diagonal_apply]
  by_cases he : i = j
  · subst j
    rfl
  simp [he,Ne.symm he]

/-- Potential of the rescaled path in equation (73). -/
def rescaled (W : V → ℝ) (s : ℝ) : V → ℝ := fun i => s/(1-s)*W i

/-- Multiplication by the kinetic coefficient recovers the input operator. -/
theorem path_scale (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (hs : s < 1) :
    pathOp G W s = (1-s) • hamiltonian G (rescaled W s) := by
  rw [pathOp,hamiltonian,smul_add]
  congr 1
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,diagonal_apply,rescaled]
  split
  · rw [← mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr hs).ne']
  · ring

/-- Instantaneous physical spectral gap along (5). -/
def pathGap [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (s : ℝ) :=
  second (path_real G W s) - low (path_real G W s)

/-- Equation (74) uses the same ordering with both multiplicities intact. -/
theorem rescaled_gap [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → ℝ) (hs : s < 1) :
    pathGap G W s = (1-s)*separation G (rescaled W s) := by
  refine gap_affine (path_real G W s) (graph_real G (rescaled W s)) (a := 0)
    (sub_pos.mpr hs).le ?_
  intro u
  simp only [qform,path_scale G W hs,smul_mulVec,dotProduct_smul,smul_eq_mul,zero_mul,add_zero]

/-- A positive ground eigenstate of the interpolated operator is a positive
eigenstate of the rescaled problem with the same peak set. -/
theorem rescaled_state (hs : s < 1) (he : pathOp G W s *ᵥ ψ = E • ψ) :
    IsEigenstate G (rescaled W s) ψ (E/(1-s)) := by
  rw [path_scale G W hs,smul_mulVec] at he
  unfold IsEigenstate
  funext i
  have h := congrFun he i
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at h
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr hs).ne',mul_comm]
  exact h

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
