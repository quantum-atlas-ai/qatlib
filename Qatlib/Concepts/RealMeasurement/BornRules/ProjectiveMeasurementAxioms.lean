/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-dimensional real projective-measurement axioms

This file formalizes the elementary algebraic core of a finite-dimensional
real projection measurement on `Fin n → ℝ`.

For a matrix `P`, the standard projection `P` is assumed to be symmetric and
idempotent (`Pᵀ = P`, `P * P = P`) when needed.  The results are:

* completeness of the two-outcome decomposition `P` and `1 - P`;
* deterministic repetition `P (P ψ) = P ψ`;
* nonnegative Born weight `⟨ψ, Pψ⟩ ≥ 0`;
* the fixed-state complement identity `⟨ψ, (1-P)ψ⟩ = 0` when `Pψ = ψ`.

The model uses pure vectors and real finite-coordinate projection matrices.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Concepts.RealMeasurement

namespace ProjectiveMeasurementAxioms

/-- Real inner product on `Fin n → ℝ`. -/
def qinner {n : Nat} (v w : Fin n → ℝ) : ℝ :=
  ∑ i, v i * w i

/-- Squared norm induced by `qinner`. -/
def normSq {n : Nat} (v : Fin n → ℝ) : ℝ :=
  qinner v v

/-- Completeness of a two-outcome projection decomposition: the weights of
`P` and `1 - P` add to the unmeasured norm. -/
theorem qinner_completeness {n : Nat}
    (P : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℝ) :
    qinner ψ ψ = qinner ψ (P.mulVec ψ) + qinner ψ ((1 - P).mulVec ψ) := by
  have hsub : (1 - P).mulVec ψ = ψ - P.mulVec ψ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  unfold qinner
  rw [hsub, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

/-- Idempotence gives deterministic repetition of a projective measurement. -/
theorem projective_repeat_deterministic {n : Nat}
    (P : Matrix (Fin n) (Fin n) ℝ) (hPidem : P * P = P)
    (ψ : Fin n → ℝ) :
    P.mulVec (P.mulVec ψ) = P.mulVec ψ := by
  rw [Matrix.mulVec_mulVec, hPidem]

/-- The squared norm is nonnegative. -/
lemma normSq_nonneg {n : Nat} (v : Fin n → ℝ) : 0 ≤ normSq v := by
  unfold normSq qinner
  exact Finset.sum_nonneg (fun i _ => by nlinarith [sq_nonneg (v i)])

/-- For a symmetric idempotent matrix, the Born weight equals the squared norm
of the projected vector. -/
lemma qinner_project_eq_normSq {n : Nat}
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hPsym : P.transpose = P) (hPidem : P * P = P)
    (ψ : Fin n → ℝ) :
    qinner ψ (P.mulVec ψ) = normSq (P.mulVec ψ) := by
  have hPTP : P.transpose * P = P := by
    rw [hPsym, hPidem]
  have hdot : ψ ⬝ᵥ ((P.transpose * P).mulVec ψ) =
      (P.mulVec ψ) ⬝ᵥ (P.mulVec ψ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rw [← Matrix.mulVec_transpose (A := P.transpose)]
    simp
  have hleft : qinner ψ (P.mulVec ψ) =
      ψ ⬝ᵥ ((P.transpose * P).mulVec ψ) := by
    rw [hPTP]
    rfl
  rw [hleft, hdot]
  rfl

/-- A symmetric idempotent real matrix has nonnegative Born weight on every
vector. -/
theorem projective_weight_nonneg {n : Nat}
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hPsym : P.transpose = P) (hPidem : P * P = P)
    (ψ : Fin n → ℝ) :
    0 ≤ qinner ψ (P.mulVec ψ) := by
  rw [qinner_project_eq_normSq P hPsym hPidem ψ]
  exact normSq_nonneg (P.mulVec ψ)

/-- If `ψ` is fixed by `P`, the complementary outcome has zero weight. -/
theorem projective_fixed_complement_zero {n : Nat}
    (P : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℝ)
    (hfix : P.mulVec ψ = ψ) :
    qinner ψ ((1 - P).mulVec ψ) = 0 := by
  have hcomp := qinner_completeness P ψ
  rw [hfix] at hcomp
  linarith

end ProjectiveMeasurementAxioms

end Qatlib.Concepts.RealMeasurement
