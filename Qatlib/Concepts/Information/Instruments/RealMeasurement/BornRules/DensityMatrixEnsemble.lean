/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Instruments.RealMeasurement.BornRules.MixedStateMeasurement
public import Qatlib.Concepts.Information.Instruments.RealMeasurement.BornRules.PovmAxioms
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Density matrices of finite real ensembles

The weighted sum of real rank-one outer products gives an explicit ensemble
matrix. Its symmetry, quadratic-form nonnegativity, trace and POVM trace
pairing follow directly from the corresponding vector formulas.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators
open Qatlib.Concepts.RealMeasurement
open Matrix
namespace Qatlib.Concepts.RealMeasurement

namespace DensityMatrixEnsemble

open ProjectiveMeasurementAxioms
open PovmAxioms
open MixedStateMeasurement

/-- The rank-one outer matrix of a real vector with itself. -/
def outer {n : Nat} (ψ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => ψ i * ψ j)

/-- The weighted sum of rank-one matrices of a finite pure-vector ensemble. -/
noncomputable def ensDensity {m n : Nat} (w : Fin m → ℝ)
    (ψ : Fin m → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k, w k • outer (ψ k)

/-- The real outer product of a vector with itself is symmetric. -/
lemma outer_transpose {n} (ψ : Fin n → ℝ) : (outer ψ)ᵀ = outer ψ := by
  ext i j
  simp [outer, mul_comm]

/-- Applying a rank-one outer matrix multiplies its generating vector by a scalar pairing. -/
lemma outer_mulVec {n} (ψ x : Fin n → ℝ) :
    (outer ψ).mulVec x = fun i => ψ i * qinner ψ x := by
  ext i
  simp [outer, Matrix.mulVec, dotProduct, qinner, Finset.mul_sum, mul_comm, mul_left_comm]

/-- The rank-one quadratic form is the square of a vector pairing. -/
lemma outer_qinner {n} (x ψ : Fin n → ℝ) :
    qinner x ((outer ψ).mulVec x) = (qinner ψ x) ^ 2 := by
  calc
    qinner x ((outer ψ).mulVec x)
        = ∑ i, x i * (ψ i * qinner ψ x) := by
      simp [qinner, Matrix.mulVec, dotProduct, outer, Finset.mul_sum,
        mul_comm, mul_left_comm]
    _ = (∑ i, x i * ψ i) * qinner ψ x := by
      rw [show (∑ i, x i * (ψ i * qinner ψ x)) =
          ∑ i, (x i * ψ i) * qinner ψ x by
        apply Finset.sum_congr rfl
        intro i _
        ring]
      rw [Finset.sum_mul]
    _ = (qinner ψ x) * qinner ψ x := by
      congr 1
      rw [qinner]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (qinner ψ x) ^ 2 := by ring

/-- The trace of a real rank-one outer matrix is the squared norm of its vector. -/
lemma outer_trace {n} (ψ : Fin n → ℝ) : (outer ψ).trace = normSq ψ := by
  simp [outer, Matrix.trace, normSq, qinner]

/-- The rank-one trace pairing recovers the vector quadratic form. -/
lemma outer_trace_mul {n} (ψ : Fin n → ℝ) (E : Matrix (Fin n) (Fin n) ℝ) :
    (outer ψ * E).trace = qinner ψ (E.mulVec ψ) := by
  unfold Matrix.trace Matrix.diag qinner Matrix.mulVec dotProduct
  simp only [Matrix.mul_apply, outer, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A real ensemble matrix is symmetric. -/
lemma ensDensity_transpose {m n} (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ) :
    (ensDensity w ψ)ᵀ = ensDensity w ψ := by
  simp [ensDensity, Matrix.transpose_sum, outer_transpose]

/-- The real coordinate pairing is homogeneous in its second argument. -/
lemma qinner_smul {n} (x v : Fin n → ℝ) (a : ℝ) :
    qinner x (a • v) = a * qinner x v := by
  simp only [qinner, Pi.smul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Nonnegative weights give a PSD ensemble matrix. -/
lemma ensDensity_psd {m n} (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (hw : ∀ k, 0 ≤ w k) (x : Fin n → ℝ) :
    0 ≤ qinner x ((ensDensity w ψ).mulVec x) := by
  unfold ensDensity
  rw [Matrix.sum_mulVec]
  rw [PovmAxioms.qinner_sum]
  apply Finset.sum_nonneg
  intro k _
  rw [Matrix.smul_mulVec, qinner_smul, outer_qinner]
  exact mul_nonneg (hw k) (sq_nonneg _)

/-- The ensemble trace is the weighted sum of squared vector norms. -/
lemma trace_ensDensity {m n} (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ) :
    (ensDensity w ψ).trace = ∑ k, w k * normSq (ψ k) := by
  unfold ensDensity
  calc
    (∑ k, w k • outer (ψ k)).trace = ∑ k, (w k • outer (ψ k)).trace := by
      simp
    _ = ∑ k, w k * normSq (ψ k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.trace_smul, outer_trace]
      rfl

/-- The ensemble trace pairing equals the weighted vector effect statistic. -/
lemma trace_ensDensity_mul {m n} (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) :
    (ensDensity w ψ * E).trace = ensembleWeight w ψ E := by
  unfold ensDensity ensembleWeight
  rw [show (∑ k, w k • outer (ψ k)) * E =
      ∑ k, (w k • outer (ψ k)) * E by
    simpa using Matrix.sum_mul Finset.univ (fun k => w k • outer (ψ k)) E]
  rw [show (∑ k, (w k • outer (ψ k)) * E).trace =
      ∑ k, ((w k • outer (ψ k)) * E).trace by
    simp]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_mul, Matrix.trace_smul, outer_trace_mul]
  rfl

/-- A normalized ensemble matrix gives a normalized distribution over complete effects. -/
theorem density_born_distribution {m n k : Nat}
    (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (E : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : (∑ k, w k) = 1)
    (hψ : ∀ k, normSq (ψ k) = 1)
    (hPSD : ∀ i, IsPSD (E i))
    (hEsum : (∑ i, E i) = 1) :
    (∀ i, 0 ≤ (ensDensity w ψ * E i).trace) ∧
      (∑ i, (ensDensity w ψ * E i).trace) = 1 := by
  constructor
  · intro i
    rw [trace_ensDensity_mul]
    exact ensembleWeight_nonneg w ψ (E i) hw0 (hPSD i)
  · calc
      (∑ i, (ensDensity w ψ * E i).trace) = ∑ i, ensembleWeight w ψ (E i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [trace_ensDensity_mul]
      _ = 1 := ensembleWeight_completeness w ψ E hw1 hψ hEsum

end DensityMatrixEnsemble

end Qatlib.Concepts.RealMeasurement
