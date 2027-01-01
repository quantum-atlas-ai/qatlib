/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.MinimumNorm
public import Qatlib.Papers.QImagTime19.MainResults.RealFit

@[expose] public section

/-!
# Computing the real QITE fit

Run the dense solver on the symmetrized Gram matrix and the real
right-hand side of the objective. The operation bound starts from
the entries of that system. It includes pivot selection and a
minimum-norm choice for dependent generator families. The sign is
the one obtained from the squared loss in Equation (8).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.ComputedFit

open Matrix DenseElimination RealFit

variable {I J : Type} [Fintype I] [Fintype J]

/-- Relabel the given coefficient system with consecutive indices,
run the solver and return to the supplied labels. -/
def compute (A : Matrix J J ℝ) (b : J → ℝ) : Run (J → ℝ) :=
  let e := Fintype.equivFin J
  let r := minimum (A.submatrix e.symm e.symm) (b ∘ e.symm)
  ⟨r.value ∘ e,r.work⟩

private theorem transfer (A : Matrix J J ℝ) (b : J → ℝ) (x : J → ℝ) :
    let e := Fintype.equivFin J
    (A.submatrix e.symm e.symm *ᵥ (x ∘ e.symm) = b ∘ e.symm) ↔ A *ᵥ x = b := by
  intro e
  have h (i : Fin (Fintype.card J)) :
      (A.submatrix e.symm e.symm *ᵥ (x ∘ e.symm)) i = (A *ᵥ x) (e.symm i) :=
    e.symm.sum_comp fun j => A (e.symm i) j * x j
  constructor
  · intro hg
    funext j
    simpa using (h (e j)).symm.trans (congrFun hg (e j))
  · intro hg
    exact funext fun i => (h i).trans (congrFun hg _)

/-- All rows are satisfied on a consistent system, and no other
solution can have a smaller sum of squared coefficients. -/
theorem specification {A : Matrix J J ℝ} {b : J → ℝ} (h : ∃ x, A *ᵥ x = b) :
    A *ᵥ (compute A b).value = b ∧
    ∀ y, A *ᵥ y = b → ∑ i, ((compute A b).value i)^2 ≤ ∑ i, (y i)^2 := by
  let e := Fintype.equivFin J
  let r := minimum (A.submatrix e.symm e.symm) (b ∘ e.symm)
  have hr : (compute A b).value ∘ e.symm = r.value := by
    change (r.value ∘ e) ∘ e.symm = _
    funext i
    simp
  constructor
  · apply (transfer A b _).mp
    rw [hr]
    obtain ⟨x,hx⟩ := h
    exact solves ⟨_,(transfer A b x).mpr hx⟩
  · intro y hy
    rw [← e.symm.sum_comp (fun i => ((compute A b).value i)^2),
      ← e.symm.sum_comp (fun i => (y i)^2)]
    change ∑ i, (((compute A b).value ∘ e.symm) i)^2 ≤ _
    rw [hr]
    exact least ((transfer A b y).mpr hy)

/-- This evaluation is charged for the complete real arithmetic solve.
The input to the solver is the matrix and right-hand side. -/
theorem cost (A : Matrix J J ℝ) (b : J → ℝ) :
    (compute A b).work ≤ 14 * Fintype.card J ^ 3 :=
  minimum_cubic _ _

/-- Actual result of evaluating the solver on the QITE normal system. -/
def coefficients (P : J → Matrix I I ℂ) (ψ Δ : State I) : J → ℝ :=
  (compute (system P ψ) (rhs P ψ Δ)).value

theorem normal (P : J → Matrix I I ℂ) (ψ Δ : State I) :
    system P ψ *ᵥ coefficients P ψ Δ = rhs P ψ Δ :=
  (specification (solvable P ψ Δ)).1

/-- The returned real coefficients minimize the original loss, then
the coefficient norm among all minimizers, with no rank assumption. -/
theorem optimal (P : J → Matrix I I ℂ) (ψ Δ : State I) :
    let a := coefficients P ψ Δ
    (∀ y, loss P ψ Δ a ≤ loss P ψ Δ y) ∧
    ∀ y, (∀ x, loss P ψ Δ y ≤ loss P ψ Δ x) → ∑ i, (a i)^2 ≤ ∑ i, (y i)^2 := by
  intro a
  have h := specification (solvable P ψ Δ)
  exact ⟨(minimizer_iff P ψ Δ _).mpr h.1,
    fun y hy => h.2 y ((minimizer_iff P ψ Δ y).mp hy)⟩

end Qatlib.Papers.QImagTime19.MainResults.Resource.ComputedFit
