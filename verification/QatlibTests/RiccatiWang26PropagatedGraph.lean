/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.RiccatiWang26.SolutionEnc.PropagatedGraph
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Concrete propagated Riccati graph consumers

The initial column is the graph of the identity in one dimension. Both branches
are nonzero. The forward lift expands the upper component and contracts the lower one.
-/

open Matrix NormedSpace
open Qatlib.Papers.RiccatiWang26.SolutionEnc
open Qatlib.Papers.RiccatiWang26.SolutionEnc.Graph
open Qatlib.Papers.RiccatiWang26.SolutionEnc
open scoped Matrix.Norms.L2Operator

noncomputable section

private abbrev N := Fin 1
private abbrev M := Sum N N

/-- The diagonal lift with eigenvalues `a` and `b` on the two coordinates. -/
private def diagonalLift (a b : ℂ) : Sq M := diagonal (Sum.elim (fun _ => a) (fun _ => b))

local notation "branch" => diagonalLift 1 0
local notation "R" => graph (1 : Sq N)
local notation "J" => E1 N
local notation "S" => diagonalLift 2 (1 / 2)
local notation "T" => diagonalLift (1 / 2) 2

/-- Diagonal lifts compose by multiplying the two eigenvalues separately. -/
private theorem diagonalLift_mul (a b c d : ℂ) :
    diagonalLift a b * diagonalLift c d = diagonalLift (a * c) (b * d) := by
  rw [diagonalLift, diagonalLift, diagonal_mul_diagonal]
  congr 1
  funext i
  cases i <;> rfl

/-- The unit eigenvalues give the identity lift. -/
private theorem diagonalLift_one : diagonalLift 1 1 = 1 := by
  rw [← (diagonal_one : diagonal (1 : M → ℂ) = 1), diagonalLift]
  congr 1
  funext i
  cases i <;> rfl

/-- Powers act separately on the two diagonal branches. -/
private theorem diagonalLift_pow (a b : ℂ) (k : ℕ) :
    diagonalLift a b ^ k = diagonalLift (a ^ k) (b ^ k) := by
  induction k with
  | zero => simp [diagonalLift_one]
  | succ k ih => rw [pow_succ, ih, diagonalLift_mul, pow_succ, pow_succ]

/-- Projection of the initial graph is exactly the first coordinate inclusion. -/
private theorem project_seed : branch * R = J := by
  ext i j
  cases i <;> simp [diagonalLift, E1, graph, blockCol, diagonal_mul]

/-- The branch projector is the product of the coordinate inclusion and its adjoint. -/
private theorem coordinate_projector : J * Jᴴ = branch := by
  have hz (i : N) : i = 0 := Subsingleton.elim _ _
  ext i j
  cases i <;> cases j <;>
    simp [E1, blockCol, diagonalLift, mul_apply, conjTranspose_apply, hz]

/-- The first-coordinate projector is idempotent. -/
private theorem branch_idempotent : branch * branch = branch := by
  rw [diagonalLift_mul, one_mul, zero_mul]

/-- The projected initial column has full column rank and spans the selected branch. -/
private theorem seed_geometry :
    FullColumnRank (branch * R) ∧
      LinearMap.range (branch * R).mulVecLin = LinearMap.range (branch).mulVecLin ∧
      IsMPPseudoinverse (branch * R) Jᴴ := by
  rw [project_seed]
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    have heq := congrArg (fun v => Jᴴ *ᵥ v) h
    simpa [mulVec_mulVec, E1_adj_mul_E1, one_mulVec] using heq
  · apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨J *ᵥ v, ?_⟩
      change branch *ᵥ (J *ᵥ v) = J *ᵥ v
      rw [← coordinate_projector, mulVec_mulVec, Matrix.mul_assoc, E1_adj_mul_E1, Matrix.mul_one]
    · rintro _ ⟨v, rfl⟩
      refine ⟨Jᴴ *ᵥ v, ?_⟩
      change J *ᵥ (Jᴴ *ᵥ v) = branch *ᵥ v
      rw [mulVec_mulVec, coordinate_projector]
  · exact ⟨by rw [Matrix.mul_assoc, E1_adj_mul_E1, Matrix.mul_one],
      by rw [E1_adj_mul_E1, Matrix.one_mul],
      by simp, by rw [E1_adj_mul_E1, conjTranspose_one]⟩

/-- In one dimension the lifted column with entries `a,b` spans the graph of `b/a`
when the upper entry is nonzero. -/
private theorem propagated_seed_range (a b : ℂ) (ha : a ≠ 0) :
    LinearMap.range (diagonalLift a b * R).mulVecLin =
      LinearMap.range (graph ((b / a) • (1 : Sq N))).mulVecLin := by
  have heq : diagonalLift a b * R = a • graph ((b / a) • (1 : Sq N)) := by
    have hab : a * (b / a) = b := by rw [mul_comm a, div_mul_cancel₀ _ ha]
    ext i j
    change (diagonal (Sum.elim (fun _ : N => a) (fun _ : N => b)) * R) i j = _
    rw [diagonal_mul]
    cases i with
    | inl i => rfl
    | inr i =>
      change b * (1 : Sq N) i j = a * ((b / a) * (1 : Sq N) i j)
      rw [← mul_assoc, hab]
  have hs : (a • graph ((b / a) • (1 : Sq N))).mulVecLin =
      a • (graph ((b / a) • (1 : Sq N))).mulVecLin := by
    apply LinearMap.ext
    intro v
    change (a • graph ((b / a) • (1 : Sq N))) *ᵥ v =
      a • (graph ((b / a) • (1 : Sq N)) *ᵥ v)
    exact smul_mulVec _ _ _
  rw [heq, hs, LinearMap.range_smul _ _ ha]

/-- The discrete formula at step one projects onto the slope `1/4`. -/
example :
    let E := propagatedProjector branch R Jᴴ S T
    E * E = E ∧
      LinearMap.range E.mulVecLin = LinearMap.range (graph ((1 / 4 : ℂ) • (1 : Sq N))).mulVecLin ∧
      LinearMap.ker E.mulVecLin = LinearMap.range (1 - branch).mulVecLin := by
  obtain ⟨hrank, hspan, hMP⟩ := seed_geometry
  have hST : S * T = 1 := by rw [diagonalLift_mul]; norm_num [diagonalLift_one]
  have hTS : T * S = 1 := by rw [diagonalLift_mul]; norm_num [diagonalLift_one]
  have hcomm : Commute branch S := by change branch * S = S * branch; rw [diagonalLift_mul, diagonalLift_mul]; simp
  have hgraph := propagated_seed_range 2 (1 / 2) (by norm_num)
  have hratio : (1 / 2 : ℂ) / 2 = 1 / 4 := by norm_num
  rw [hratio] at hgraph
  simpa only [pow_one] using
    power_graph_projector S T branch 1 R Jᴴ _ branch_idempotent hST hTS hcomm hrank hspan hMP
      (by simpa only [pow_one] using hgraph)

/-- The same discrete witness exercises the common factorization on the propagated column. -/
example : (propagatedProjector branch R Jᴴ S T) ^ 2 = propagatedProjector branch R Jᴴ S T := by
  obtain ⟨hrank, hspan, hMP⟩ := seed_geometry
  have hST : S * T = 1 := by rw [diagonalLift_mul]; norm_num [diagonalLift_one]
  have hTS : T * S = 1 := by rw [diagonalLift_mul]; norm_num [diagonalLift_one]
  have hcomm : Commute branch S := by change branch * S = S * branch; rw [diagonalLift_mul, diagonalLift_mul]; simp
  simpa only [pow_two] using
    (propagated_projector_properties branch S T R Jᴴ branch_idempotent hST hTS hcomm hrank hspan hMP).1

/-- At time one the generator with eigenvalues `1,-1` gives a nonconstant graph. -/
example :
    let H := diagonalLift 1 (-1)
    let E := propagatedProjector branch R Jᴴ (exp H) (exp (-H))
    LinearMap.range E.mulVecLin =
      LinearMap.range (graph ((exp (-1 : ℂ) / exp (1 : ℂ)) • (1 : Sq N))).mulVecLin := by
  obtain ⟨hrank, hspan, hMP⟩ := seed_geometry
  let H := diagonalLift 1 (-1)
  have hcomm : Commute branch H := by
    change branch * diagonalLift 1 (-1) = diagonalLift 1 (-1) * branch
    rw [diagonalLift_mul, diagonalLift_mul]
    simp
  have hexp : exp H = diagonalLift (exp (1 : ℂ)) (exp (-1 : ℂ)) := by
    change exp (diagonalLift 1 (-1)) = _
    rw [diagonalLift, exp_diagonal, diagonalLift]
    congr 1
    funext i
    rw [Pi.coe_exp]
    cases i <;> rfl
  have ha : exp (1 : ℂ) ≠ 0 := (NormedSpace.isUnit_exp _).ne_zero
  have hgraph := propagated_seed_range (exp (1 : ℂ)) (exp (-1 : ℂ)) ha
  rw [← hexp] at hgraph
  have h := exponential_graph_projector H branch 1 R Jᴴ _ branch_idempotent hcomm hrank hspan hMP
    (by simpa only [Complex.ofReal_one, one_smul] using hgraph)
  simpa only [Complex.ofReal_one, one_smul] using h.2.1

/-- The initial oblique graph projector recovers a nonzero slope and bounds its upper-row
pseudoinverse in the spectral norm. -/
example : ‖J‖ ≤ Real.sqrt (1 + ‖(1 : Sq N)‖ ^ 2) := by
  let E := R * Jᴴ
  have hrow : Jᴴ * E = Jᴴ := by
    change Jᴴ * (R * Jᴴ) = Jᴴ
    rw [← Matrix.mul_assoc, E1_adj_mul_graph, Matrix.one_mul]
  have hidem : E * E = E := by
    change (R * Jᴴ) * E = E
    rw [Matrix.mul_assoc, hrow]
  have hrange : LinearMap.range E.mulVecLin = LinearMap.range (R).mulVecLin := by
    change LinearMap.range (R * Jᴴ).mulVecLin = _
    rw [mulVecLin_mul, LinearMap.range_comp]
    have hs : Function.Surjective (Jᴴ).mulVecLin := by
      intro v
      refine ⟨R *ᵥ v, ?_⟩
      change Jᴴ *ᵥ (R *ᵥ v) = v
      rw [mulVec_mulVec, E1_adj_mul_graph, one_mulVec]
    rw [LinearMap.range_eq_top.mpr hs, Submodule.map_top]
  have hMP : IsMPPseudoinverse (Jᴴ * E) J := by
    rw [hrow]
    exact ⟨by rw [E1_adj_mul_E1, Matrix.one_mul], by rw [Matrix.mul_assoc, E1_adj_mul_E1, Matrix.mul_one],
      by rw [E1_adj_mul_E1, conjTranspose_one], by simp⟩
  exact (graph_projector_recovery_norm 1 E J hidem hrange hMP).2.2.2.2

/-- A two-branch family uses the same spectral norm constant at every power. -/
example : ∀ k : ℕ, ‖propagatedProjector branch R Jᴴ (S ^ k) (T ^ k) - branch‖ ≤
    ‖R‖ * ‖Jᴴ‖ * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by
  have hcomp : 1 - branch = diagonalLift 0 1 := by
    rw [← diagonalLift_one, diagonalLift, diagonalLift, diagonal_sub, diagonalLift]
    congr 1
    funext i
    cases i <;> simp
  have hnorm (a b : ℂ) (r : ℝ) (hr : 0 ≤ r) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
      ‖diagonalLift a b‖ ≤ r := by
    rw [diagonalLift, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hr).2 fun i => by cases i <;> assumption
  have ha (k : ℕ) : ‖S ^ k * (1 - branch)‖ ≤ (1 / 2 : ℝ) ^ k := by
    rw [hcomp, diagonalLift_pow, diagonalLift_mul, mul_zero, mul_one]
    apply hnorm _ _ _ (by positivity)
    · simpa only [norm_zero] using (show 0 ≤ (1 / 2 : ℝ) ^ k by positivity)
    · rw [norm_pow, norm_div, norm_one]
      norm_num
  have hb (k : ℕ) : ‖T ^ k * branch‖ ≤ (1 / 2 : ℝ) ^ k := by
    rw [diagonalLift_pow, diagonalLift_mul, mul_one, mul_zero]
    apply hnorm _ _ _ (by positivity)
    · rw [norm_pow, norm_div, norm_one]
      norm_num
    · simpa only [norm_zero] using (show 0 ≤ (1 / 2 : ℝ) ^ k by positivity)
  simpa only [one_mul] using
    propagated_projector_error_bound branch R Jᴴ (fun k : ℕ => S ^ k) (fun k => T ^ k)
      (fun k => (1 / 2 : ℝ) ^ k) (fun k => (1 / 2 : ℝ) ^ k)
      1 1 (by simpa only [one_mul] using ha) (by simpa only [one_mul] using hb)

#print axioms propagated_projector_properties
#print axioms exponential_graph_projector
#print axioms power_graph_projector
#print axioms propagated_projector_error_bound
#print axioms graph_projector_recovery_norm
