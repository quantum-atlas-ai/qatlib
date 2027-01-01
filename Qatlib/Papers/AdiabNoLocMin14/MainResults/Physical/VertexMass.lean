/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.EdgeForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tests perpendicular to a positive eigenvector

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


omit [Fintype V] [DecidableEq V] in
/-- Dividing by a positive vector is an exact change of coordinates. -/
theorem reweight (hp : ∀ i, 0 < ψ i) (u : V → ℝ) : ψ*(u/ψ) = u := by
  funext i
  exact mul_div_cancel₀ (u i) (hp i).ne'

/-- The form identity for an arbitrary vertex vector. -/
theorem reweighted (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i) (u : V → ℝ) :
    edgeForm G ψ (u/ψ) = qform (hamiltonian G W) u - E*(u ⬝ᵥ u) := by
  rw [transform he,reweight hp]

omit [DecidableEq V] in
/-- A mean-zero test vector minimizes the squared distance among its scalar translates. -/
theorem distance_min (hu : u ⬝ᵥ ψ = 0) (m : ℝ) :
    u ⬝ᵥ u ≤ (u - m • ψ) ⬝ᵥ (u - m • ψ) := by
  rw [dotProduct_sub,sub_dotProduct,sub_dotProduct,dotProduct_smul,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,dotProduct_comm ψ u,hu]
  simp only [smul_eq_mul,mul_zero,sub_zero,zero_sub,sub_neg_eq_add]
  exact le_add_of_nonneg_right (by rw [← mul_assoc];exact mul_nonneg (mul_self_nonneg _) (sq_mass ψ))

omit [DecidableEq V] in
/-- Control of the mass by differences from one fixed vertex. -/
theorem anchored (hp : ∀ i, 0 < ψ i) (hu : u ⬝ᵥ ψ = 0) (r : V) :
    u ⬝ᵥ u ≤ ∑ i, ψ i^2*((u/ψ) i - (u/ψ) r)^2 := by
  refine (distance_min hu ((u/ψ) r)).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← sq,← mul_pow,mul_sub]
  have h := congrFun (reweight hp u) i
  change ψ i*(u/ψ) i = u i at h
  rw [h,mul_comm (ψ i)]

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
