/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Instruments.RealMeasurement.BornRules.ProjectiveMeasurementAxioms

@[expose] public section

/-!
# Finite-dimensional real POVM completeness

For a finite family of real matrices `E i` with
`IsPSD (E i)` and `∑ i, E i = 1`, this file proves the POVM completeness
identity

`⟨ψ,ψ⟩ = ∑ i, ⟨ψ, E i ψ⟩`

and the nonnegativity of each outcome weight.  When `normSq ψ = 1`, the
weights sum to one.

This is only the finite-dimensional real completeness/nonnegativity part of
POVM theory.  It does not prove Naimark dilation, density matrices, mixed
states, tensor products, or continuous POVMs.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Concepts.RealMeasurement

namespace PovmAxioms

open ProjectiveMeasurementAxioms

/-- A real matrix is positive semidefinite when its quadratic form is
nonnegative on every vector. -/
def IsPSD {n : Nat} (E : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, 0 ≤ qinner x (E.mulVec x)

/-- The coordinate inner product distributes over a finite sum in its right argument. -/
lemma qinner_sum {n m : Nat} (ψ : Fin n → ℝ) (v : Fin m → Fin n → ℝ) :
    qinner ψ (∑ i, v i) = ∑ i, qinner ψ (v i) := by
  unfold qinner
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A finite POVM's outcome weights sum to the squared norm of the state. -/
theorem povm_completeness {n m : Nat}
    (E : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hsum : (∑ i, E i) = 1) (ψ : Fin n → ℝ) :
    qinner ψ ψ = ∑ i, qinner ψ ((E i).mulVec ψ) := by
  have hsumVec : (∑ i, E i).mulVec ψ = ∑ i, (E i).mulVec ψ := by
    simpa using Matrix.sum_mulVec (Finset.univ) E ψ
  calc
    qinner ψ ψ = qinner ψ ((∑ i, E i).mulVec ψ) := by
      rw [hsum, Matrix.one_mulVec]
    _ = qinner ψ (∑ i, (E i).mulVec ψ) := by rw [hsumVec]
    _ = ∑ i, qinner ψ ((E i).mulVec ψ) := by
      exact qinner_sum ψ (fun i => (E i).mulVec ψ)

/-- Each POVM outcome weight is nonnegative. -/
theorem povm_weight_nonneg {n m : Nat}
    (E : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hPSD : ∀ i, IsPSD (E i)) (ψ : Fin n → ℝ) (i : Fin m) :
    0 ≤ qinner ψ ((E i).mulVec ψ) :=
  hPSD i ψ

/-- The normalized outcome weights form a probability distribution. -/
theorem povm_weights_form_distribution {n m : Nat}
    (E : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hPSD : ∀ i, IsPSD (E i))
    (hsum : (∑ i, E i) = 1) (ψ : Fin n → ℝ) :
    (∀ i, 0 ≤ qinner ψ ((E i).mulVec ψ)) ∧
      (∑ i, qinner ψ ((E i).mulVec ψ)) = qinner ψ ψ := by
  exact ⟨fun i => povm_weight_nonneg E hPSD ψ i,
    (povm_completeness E hsum ψ).symm⟩

/-- If the state has squared norm one, the POVM weights sum to one. -/
theorem povm_weights_normalized {n m : Nat}
    (E : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hPSD : ∀ i, IsPSD (E i))
    (hsum : (∑ i, E i) = 1) (ψ : Fin n → ℝ)
    (hψ : normSq ψ = 1) :
    (∀ i, 0 ≤ qinner ψ ((E i).mulVec ψ)) ∧
      (∑ i, qinner ψ ((E i).mulVec ψ)) = 1 := by
  rw [← hψ]
  exact povm_weights_form_distribution E hPSD hsum ψ

end PovmAxioms

end Qatlib.Concepts.RealMeasurement
