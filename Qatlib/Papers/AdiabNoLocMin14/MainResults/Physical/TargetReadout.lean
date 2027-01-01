/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.GraphTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Measurement at the unique minimum and leakage out of the final ground space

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


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

/-- Complexification of the final diagonal acts by coordinatewise multiplication. -/
theorem diagonal_action (W : V → ℝ) (u : EuclideanSpace ℂ V) (i : V) :
    lift (diagonal W) u i = (W i:ℂ)*u i := by
  change (Complex.ofRealHom.mapMatrix (diagonal W) *ᵥ u.ofLp) i = _
  have he : Complex.ofRealHom.mapMatrix (diagonal W) = diagonal (fun j => (W j:ℂ)) := by
    ext j k
    by_cases h : j = k <;> simp [h]
  rw [he,mulVec_diagonal]

/-- Every vector killed by the translated potential is supported just at the optimum. -/
theorem support {v : EuclideanSpace ℂ V} (hd : 0 < d) (hx : AtLeast W x d)
    (hv : lift (diagonal (relative W x)) v = 0) (hi : y ≠ x) : v y = 0 := by
  have h := congrArg (fun w : EuclideanSpace ℂ V => w y) hv
  change lift (diagonal (relative W x)) v y = 0 at h
  rw [diagonal_action] at h
  have hy : 0 < relative W x y := sub_pos.mpr (by linarith [hx y hi])
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hy.ne')

omit [DecidableEq V] in
/-- A distance estimate to any vector supported on the optimizer implies a Born bound. -/
theorem probability {u v : EuclideanSpace ℂ V} (hu : ‖u‖ = 1)
    (hv : ∀ i, i ≠ x → v i = 0) (he : ‖v-u‖ ≤ ε) : 1-ε^2 ≤ ‖u x‖^2 := by
  classical
  have ht : ∑ i, ‖u i‖^2 ≤ ‖u x‖^2 + ∑ i, ‖(v-u) i‖^2 := by
    have h : ∑ i, ‖u i‖^2 ≤ ∑ i, ((if i=x then ‖u x‖^2 else 0)+‖(v-u) i‖^2) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i=x
      · subst i
        simp
      · simp [hi,hv i hi]
    simpa [Finset.sum_add_distrib] using h
  have hw := pow_le_pow_left₀ (norm_nonneg _) he 2
  have hi := congrArg (fun z : ℝ => z^2) hu
  rw [EuclideanSpace.norm_sq_eq,one_pow] at hi
  rw [EuclideanSpace.norm_sq_eq] at hw
  linarith only [hw,hi,ht]

variable [Nontrivial V]

/-- Agreement with the affine data at every normalized time. -/
theorem linear_eq (hg : 0 < g) (h : ∀ s ∈ Icc (0:ℝ) 1, g ≤ pathGap G W s) (s : ℝ) :
    (linear G W hg h).H s = operator G W s := affine _ _ _

/-- The initial spectral projection fixes the specified uniform input. -/
theorem starts (hg : 0 < g) (h : ∀ s ∈ Icc (0:ℝ) 1, g ≤ pathGap G W s) :
    (linear G W hg h).P 0 (uniform V) = uniform V := by
  let D := linear G W hg h
  have he : D.H 0 = lift (G.lapMatrix ℝ) := by
    rw [Data.H,zero_smul,add_zero]
    rfl
  have hi := D.isolated 0 (left_mem_Icc.mpr zero_le_one)
  change Isolated (D.H 0) (groundEnergy (D.H 0)) D.g at hi
  apply (hi.fixes_iff _).mpr
  rw [he,driver_ground,uniform_kernel,zero_smul]

/-- The final spectral projection vanishes at every more expensive site. -/
theorem ends (hg : 0 < g) (hd : 0 < d) (hx : AtLeast W x d)
    (h : ∀ s ∈ Icc (0:ℝ) 1, g ≤ pathGap G (relative W x) s)
    (v : EuclideanSpace ℂ V) (i : V) (hi : i ≠ x) :
    (linear G (relative W x) hg h).P 1 v i = 0 := by
  let D := linear G (relative W x) hg h
  have he : D.H 1 = lift (diagonal (relative W x)) := by
    unfold D
    rw [linear_eq,operator]
    simp [pathOp]
  have ht : Isolated (D.H 1) (groundEnergy (D.H 1)) D.g :=
    D.isolated 1 (right_mem_Icc.mpr zero_le_one)
  have hz : D.H 1 * D.P 1 = groundEnergy (D.H 1) • D.P 1 := ht.mul_proj
  rw [he,problem_ground hd.le hx,zero_smul] at hz
  exact support hd hx (v := D.P 1 v) (DFunLike.congr_fun hz v) hi

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
