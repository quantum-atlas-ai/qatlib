/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.RobustVerify.FreshMajority
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlled compute, phase and uncompute

Each candidate controls a reversible test on its record register. The ideal phase and the
coherent majority implementation are compared on the initialized record subspace in Euclidean
norm. The hybrid uses approximate isometries on the full space, so leakage on the approximate
trajectory need not satisfy the clean-register promise.
-/

open scoped BigOperators Matrix

namespace Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

/-- The matrix of a one-copy check applied in each fresh register. -/
noncomputable def parallelCheck (n : ℕ) (M : Matrix Ω Ω ℂ) :
    Matrix (Fin n → Ω) (Fin n → Ω) ℂ :=
  Matrix.of fun x y => ∏ i, M (x i) (y i)

/-- Products of fresh registers implement independent coherent calls to the one-copy check. -/
theorem parallel_check_apply [DecidableEq Ω] (n : ℕ) (M : Matrix Ω Ω ℂ)
    (v : EuclideanSpace ℂ Ω) :
    (parallelCheck n M).toEuclideanLin (freshState v) =
      freshState (M.toEuclideanLin v) := by
  classical
  apply PiLp.ext
  intro x
  change (∑ y : Fin n → Ω, (∏ i, M (x i) (y i)) * (∏ i, v (y i))) =
    ∏ i, ∑ y, M (x i) y * v y
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => M (x i) y * v y)).symm

/-- The repeated check remains unitary on the entire joint record register. -/
theorem parallel_check_unitary [DecidableEq Ω] (n : ℕ) (M : Matrix Ω Ω ℂ)
    (hM : M ∈ Matrix.unitaryGroup Ω ℂ) :
    parallelCheck n M ∈ Matrix.unitaryGroup (Fin n → Ω) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hM ⊢
  apply Matrix.ext
  intro x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, parallelCheck, Matrix.of_apply,
    star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => M (x i) z * star (M (y i) z))]
  have h (i : Fin n) : ∑ z, M (x i) z * star (M (y i) z) =
      (1 : Matrix Ω Ω ℂ) (x i) (y i) := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun hM (x i)) (y i)
  simp_rw [h, Matrix.one_apply]
  by_cases hxy : x = y
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact hxy (funext hn)
    rw [ite_eq_right hxy]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

/-- A unitary record matrix as a reversible Euclidean operation. -/
noncomputable def reversibleCheck [DecidableEq Ω] (M : Matrix Ω Ω ℂ)
    (hM : M ∈ Matrix.unitaryGroup Ω ℂ) :
    EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := M.toEuclideanLin
      norm_map' := fun v => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        simp only [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq]
        exact Qatlib.Foundations.PureStateMath.sum_normSq_mulVec_of_mem_unitaryGroup hM v }
    (by
      intro v
      refine ⟨(star M).toEuclideanLin v, ?_⟩
      apply PiLp.ext
      intro i
      change (M *ᵥ star M *ᵥ (fun j => v j)) i = v i
      rw [Matrix.mulVec_mulVec, (Matrix.mem_unitaryGroup_iff.mp hM), Matrix.one_mulVec])

/-- The Euclidean direct sum of record spaces indexed by the candidate register. -/
abbrev SearchSpace (I Ω : Type*) := PiLp 2 (fun _ : I => EuclideanSpace ℂ Ω)

/-- Simultaneously apply a family of reversible operations, controlled by the candidate. -/
noncomputable def controlled (U : I → EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω) :
    SearchSpace I Ω ≃ₗᵢ[ℂ] SearchSpace I Ω :=
  LinearIsometryEquiv.piLpCongrRight 2 U

/-- The reversible diagonal sign in a record basis. -/
noncomputable def recordPhase (read : Ω → Bool) :
    EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω :=
  LinearIsometryEquiv.piLpCongrRight 2 fun y =>
    if read y then LinearIsometryEquiv.neg ℂ else LinearIsometryEquiv.refl ℂ ℂ

/-- The diagonal sign scales each record amplitude by the corresponding real sign. -/
theorem record_phase_apply (read : Ω → Bool) (v : EuclideanSpace ℂ Ω) (y : Ω) :
    recordPhase read v y = bitSign (read y) * v y := by
  unfold recordPhase
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  rw [PiLp.toLp_apply]
  cases read y <;> simp [bitSign]

/-- The ideal oracle applies the true sign throughout each candidate block. -/
noncomputable def idealPhase (mark : I → Bool) :
    SearchSpace I Ω ≃ₗᵢ[ℂ] SearchSpace I Ω :=
  controlled fun i =>
    if mark i then LinearIsometryEquiv.neg ℂ
    else LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Ω)

/-- The implemented phase computes a record, phases its readout, and uncomputes the record. -/
noncomputable def checkedPhase
    (U : I → EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω) (read : Ω → Bool) :
    SearchSpace I Ω ≃ₗᵢ[ℂ] SearchSpace I Ω :=
  controlled fun i => (U i).trans ((recordPhase read).trans (U i).symm)

/-- Attach the same workspace seed to every candidate amplitude. -/
noncomputable def withSeed (seed : EuclideanSpace ℂ Ω) (v : EuclideanSpace ℂ I) :
    SearchSpace I Ω :=
  WithLp.toLp 2 fun i => v i • seed

/-- Attaching a unit workspace seed preserves the candidate norm. -/
theorem with_seed_norm (seed : EuclideanSpace ℂ Ω) (hseed : ‖seed‖ = 1)
    (v : EuclideanSpace ℂ I) : ‖withSeed seed v‖ = ‖v‖ := by
  have hs : ‖withSeed seed v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
    simp [withSeed, hseed, norm_smul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hs

/-- The squared distance from an ideal sign on one computed record is four times the
probability mass of the wrongly signed part. -/
theorem record_phase_error_sq (read : Ω → Bool) (b : Bool) (v : EuclideanSpace ℂ Ω) :
    ‖recordPhase read v - bitSign b • v‖ ^ 2 =
      4 * ∑ y, (if read y ≠ b then ‖v y‖ ^ 2 else 0) := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, record_phase_apply]
  cases b <;> cases read y <;>
    simp [bitSign, show ∀ z : ℂ, z - -z = (2 : ℂ) * z by intro z; ring,
      show ∀ z : ℂ, -z - z = -(2 : ℂ) * z by intro z; ring] <;> ring

/-- Uniformly bounded record error gives a dimension-independent phase error on every clean
superposition, even when the reversible test leaves garbage in its record workspace. -/
theorem checked_phase_error_sq
    (U : I → EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω)
    (read : Ω → Bool) (mark : I → Bool) (seed : EuclideanSpace ℂ Ω) (δ : ℝ)
    (herr : ∀ i, ∑ y, (if read y ≠ mark i then ‖U i seed y‖ ^ 2 else 0) ≤ δ)
    (v : EuclideanSpace ℂ I) :
    ‖checkedPhase U read (withSeed seed v) - idealPhase mark (withSeed seed v)‖ ^ 2
      ≤ 4 * δ * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [checkedPhase, idealPhase, controlled, withSeed, PiLp.sub_apply,
    LinearIsometryEquiv.piLpCongrRight_apply,
    LinearIsometryEquiv.trans_apply]
  have hsign : (if mark i then LinearIsometryEquiv.neg ℂ
      else LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Ω)) (v i • seed) =
      v i • (bitSign (mark i) • seed) := by
    cases mark i <;> simp [bitSign]
  rw [hsign, map_smul, map_smul, map_smul, ← smul_sub, norm_smul, mul_pow]
  have heq : ‖(U i).symm (recordPhase read (U i seed)) - bitSign (mark i) • seed‖ =
      ‖recordPhase read (U i seed) - bitSign (mark i) • U i seed‖ := by
    rw [← (U i).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul]
  rw [heq, record_phase_error_sq]
  calc
    _ ≤ ‖v i‖ ^ 2 * (4 * δ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (herr i) (by norm_num)) (sq_nonneg _)
    _ = _ := by ring

/-- If the supplied reversible preparation implements a fresh tensor of the one-copy test on
its seed, a compute-majority-uncompute step has squared error at most
4 · (2/3)(8/9)^r times the squared norm of the candidate superposition. -/
theorem majority_phase_error_sq {r : ℕ}
    (U : I → EuclideanSpace ℂ (Fin (2 * r + 1) → Ω) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (2 * r + 1) → Ω))
    (test : I → EuclideanSpace ℂ Ω) (read : Ω → Bool) (mark : I → Bool)
    (seed : EuclideanSpace ℂ (Fin (2 * r + 1) → Ω))
    (hprep : ∀ i, U i seed = freshState (test i))
    (hnorm : ∀ i, ‖test i‖ = 1)
    (herr : ∀ i, ∑ y, (if read y ≠ mark i then ‖test i y‖ ^ 2 else 0) ≤ (1 : ℝ) / 3)
    (v : EuclideanSpace ℂ I) :
    ‖checkedPhase U (majority read) (withSeed seed v) -
        idealPhase mark (withSeed seed v)‖ ^ 2 ≤
      4 * ((2 : ℝ) / 3 * (8 / 9) ^ r) * ‖v‖ ^ 2 := by
  apply checked_phase_error_sq
  intro i
  rw [hprep]
  exact fresh_majority_error r read (mark i) (test i) (hnorm i) (herr i)

/-- A chronological sequence of approximate isometries on a fixed space. -/
def evolve {H : Type*} (step : ℕ → H → H) (start : H) : ℕ → H
  | 0 => start
  | k + 1 => step k (evolve step start k)

/-- A coherent hybrid accumulates local Euclidean error linearly. Local promises are required
only on the ideal input of each step. -/
theorem evolve_dist_le {H : Type*} [PseudoMetricSpace H] (step : ℕ → H → H)
    (ideal : ℕ → H) (ε : ℝ) (hs : ∀ j, Isometry (step j))
    (herr : ∀ j, dist (step j (ideal j)) (ideal (j + 1)) ≤ ε) (k : ℕ) :
    dist (evolve step (ideal 0) k) (ideal k) ≤ k * ε := by
  induction k with
  | zero => simp [evolve]
  | succ k ih =>
    rw [evolve]
    calc
      dist (step k (evolve step (ideal 0) k)) (ideal (k + 1)) ≤
          dist (step k (evolve step (ideal 0) k)) (step k (ideal k)) +
            dist (step k (ideal k)) (ideal (k + 1)) := dist_triangle _ _ _
      _ ≤ (k : ℝ) * ε + ε := by rw [(hs k).dist_eq]; exact add_le_add ih (herr k)
      _ = (↑(k + 1) : ℝ) * ε := by push_cast; ring

end Qatlib.Concepts.AmplitudeSearch.RobustVerify
