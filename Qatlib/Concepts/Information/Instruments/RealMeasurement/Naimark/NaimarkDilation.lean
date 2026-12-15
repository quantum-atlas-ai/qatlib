/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Instruments.RealMeasurement.BornRules.PovmAxioms

@[expose] public section

/-!
# Finite-dimensional real Naimark dilation from Kraus factors

Given matrices `A i : Matrix (Fin n) (Fin n) ℝ` satisfying the Kraus
completeness condition

`∑ i, (A i)ᵀ * (A i) = 1`,

define the dilation vector

`V ψ : Fin m × Fin n → ℝ`, `(V ψ) (i,j) = (A i ψ) j`.

This file proves:

* `V` is an isometry: `∑ i j, ((V ψ) (i,j))^2 = ∑ k, (ψ k)^2`;
* the block projection `projI i` has outcome weight
  `⟨Vψ, (projI i) Vψ⟩ = ∑ j, ((A i ψ) j)^2`;
* the Gram identity
  `∑ j, ((A i ψ) j)^2 = ⟨ψ, (A i)ᵀ (A i) ψ⟩`;
* hence the projection statistics realize the POVM elements
  `E i = (A i)ᵀ (A i)`.

The dilation assumes a complete family of finite real Kraus matrices.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Concepts.RealMeasurement

namespace NaimarkDilation

open ProjectiveMeasurementAxioms

/-- Amplification of `ψ` by the Kraus family `A`: the `i`-th block is `A_i ψ`. -/
def naimarkVec {n m : Nat}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℝ) :
    Fin m × Fin n → ℝ :=
  fun p => (A p.1).mulVec ψ p.2

/-- Each block of the dilation is the corresponding Kraus image. -/
@[simp] lemma naimarkVec_apply {n m : Nat}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    naimarkVec A ψ (i, j) = (A i).mulVec ψ j := rfl

/-- Projection onto the `i`-th block of the dilation space. -/
def projI {n m : Nat} (i : Fin m) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  fun p q => if p.1 = i ∧ p = q then 1 else 0

/-- The block projection retains exactly the coordinates in its outcome block. -/
lemma projI_mulVec_apply {n m : Nat} (i : Fin m)
    (V : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    (projI (n:=n) i).mulVec V p = if p.1 = i then V p else 0 := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single p]
  · by_cases hp : p.1 = i <;> simp [projI, hp]
  · intro q _ hqp
    by_cases hq : p.1 = i
    · have hpq : ¬ p = q := fun h => hqp h.symm
      simp [projI, hq, hpq]
    · simp [projI, hq]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ p))

/-- The block projection weight is the sum of the squares in its outcome block. -/
lemma projI_weight {n m : Nat} (i : Fin m) (V : Fin m × Fin n → ℝ) :
    V ⬝ᵥ ((projI (n:=n) i).mulVec V) = ∑ j, (V (i, j)) ^ 2 := by
  change (∑ p, V p * (projI (n:=n) i).mulVec V p) = ∑ j, (V (i, j)) ^ 2
  simp_rw [projI_mulVec_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [Finset.sum_eq_single i]
  · simp [pow_two]
  · intro i' _ hne
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

/-- The squared norm of a matrix image is the quadratic form of its Gram matrix. -/
lemma gram_identity {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℝ) :
    (∑ j, (A.mulVec ψ j) ^ 2) =
      qinner ψ ((A.transpose * A).mulVec ψ) := by
  have hdot : ψ ⬝ᵥ ((A.transpose * A).mulVec ψ) =
      (A.mulVec ψ) ⬝ᵥ (A.mulVec ψ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rw [← Matrix.mulVec_transpose (A := A.transpose)]
    simp
  calc
    (∑ j, (A.mulVec ψ j) ^ 2) = (A.mulVec ψ) ⬝ᵥ (A.mulVec ψ) := by
      simp [dotProduct, pow_two]
    _ = ψ ⬝ᵥ ((A.transpose * A).mulVec ψ) := hdot.symm
    _ = qinner ψ ((A.transpose * A).mulVec ψ) := rfl

/-- A complete Kraus family gives a norm-preserving block map. -/
lemma naimark_normSq {n m : Nat}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hA : (∑ i, (A i).transpose * (A i)) = 1) (ψ : Fin n → ℝ) :
    (∑ i, ∑ j, (naimarkVec A ψ (i, j)) ^ 2) = ∑ k, ψ k ^ 2 := by
  have hsumVec : (∑ i, (A i).transpose * (A i)).mulVec ψ =
      ∑ i, ((A i).transpose * (A i)).mulVec ψ := by
    simpa using Matrix.sum_mulVec (Finset.univ) (fun i => (A i).transpose * (A i)) ψ
  calc
    (∑ i, ∑ j, (naimarkVec A ψ (i, j)) ^ 2)
        = ∑ i, ∑ j, ((A i).mulVec ψ j) ^ 2 := by rfl
    _ = ∑ i, qinner ψ (((A i).transpose * (A i)).mulVec ψ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact gram_identity (A i) ψ
    _ = qinner ψ (∑ i, ((A i).transpose * (A i)).mulVec ψ) := by
      exact (PovmAxioms.qinner_sum ψ
        (fun i => ((A i).transpose * (A i)).mulVec ψ)).symm
    _ = qinner ψ ((∑ i, (A i).transpose * (A i)).mulVec ψ) := by
      rw [hsumVec]
    _ = qinner ψ ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec ψ) := by rw [hA]
    _ = qinner ψ ψ := by rw [Matrix.one_mulVec]
    _ = ∑ k, ψ k ^ 2 := by
      simp [qinner, pow_two]

/-- The weight of a projected dilation block is the squared norm of that Kraus image. -/
lemma naimark_projection_stat {n m : Nat}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℝ) (i : Fin m) :
    (naimarkVec A ψ) ⬝ᵥ
        ((projI (n:=n) i).mulVec (naimarkVec A ψ)) =
      ∑ j, ((A i).mulVec ψ j) ^ 2 := by
  rw [projI_weight]
  rfl

/-- The projected dilation weight is the quadratic form of the corresponding Gram matrix. -/
lemma naimark_projection_stat_qinner {n m : Nat}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℝ) (i : Fin m) :
    (naimarkVec A ψ) ⬝ᵥ
        ((projI (n:=n) i).mulVec (naimarkVec A ψ)) =
      qinner ψ (((A i).transpose * (A i)).mulVec ψ) := by
  rw [naimark_projection_stat]
  exact gram_identity (A i) ψ

/-- The block dilation preserves norm and realizes the Kraus Gram statistics. -/
theorem naimark_povm_statistics {n m : Nat}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hA : (∑ i, (A i).transpose * (A i)) = 1) (ψ : Fin n → ℝ) :
    (∑ i, ∑ j, (naimarkVec A ψ (i, j)) ^ 2) = ∑ k, ψ k ^ 2 ∧
      ∀ i, (naimarkVec A ψ) ⬝ᵥ
          ((projI (n:=n) i).mulVec (naimarkVec A ψ)) =
        qinner ψ (((A i).transpose * (A i)).mulVec ψ) := by
  refine ⟨naimark_normSq A hA ψ, ?_⟩
  intro i
  exact naimark_projection_stat_qinner A ψ i

end NaimarkDilation

end Qatlib.Concepts.RealMeasurement
