/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.BirthdayModel
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section


/-! # Concrete domain and measure diagnostics for the birthday source

The zero-photon strict-bound counterexample refutes the unrestricted old
target, not the positive-integer theorem in the fixed paper. Independently,
the historical law even accepts a point mass at a nonunitary matrix.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace QatlibTests.Papers.LinearOptics10.BirthdayRows
open Qatlib.Papers.LinearOptics10.StockmeyerSrc.BirthdayModel
open Qatlib.Concepts.BosonFock.BosonOperators
open Qatlib.Concepts.BosonFock.BosonOperators

/-- The actual old law accepts the point mass at the zero matrix in every mode dimension. -/
theorem zeroDiracLaw (m : ℕ) : HaarLaw m (Measure.dirac 0) := by
  refine ⟨inferInstance, ?_⟩
  intro σ
  rw [Measure.map_dirac]
  rfl

/-- In positive dimension this admitted point mass is supported at a genuinely nonunitary matrix. -/
theorem zeroNonunitary : (0 : Matrix (Fin 1) (Fin 1) ℂ) ∉ Matrix.unitaryGroup (Fin 1) ℂ := by
  intro h
  have he := Pigeonhole.columnMass (0 : Matrix (Fin 1) (Fin 1) ℂ) h 0
  simp at he

/-- The actual zero-photon collision integral is zero for every measure and every mode count. -/
theorem zeroParticles (m : ℕ) (μ : Measure (Fin m → Fin m → ℂ)) :
    (∫ U : Fin m → Fin m → ℂ,
      (∑ S : FockOccupation m 0,
        if ∀ i : Fin m, (S.1 i : ℕ) ≤ 1 then (0 : ℝ) else bosonWeight (colMat U (Nat.zero_le m)) S)
      ∂μ) = 0 := by
  simp

/-- The full historical strict birthday target is false on its admitted zero-photon domain. -/
theorem oldBoundFalse : ¬ (∀ (m n : ℕ) (hn : n ≤ m)
    (μ : Measure (Fin m → Fin m → ℂ)), HaarLaw m μ →
    (∫ U : Fin m → Fin m → ℂ,
      (∑ S : FockOccupation m n,
        if ∀ i : Fin m, (S.1 i : ℕ) ≤ 1 then (0 : ℝ) else bosonWeight (colMat U hn) S)
      ∂μ) < 2 * (n : ℝ)^2 / (m : ℝ)) := by
  intro h
  have he := h 1 0 (Nat.zero_le 1) (Measure.dirac 0) (zeroDiracLaw 1)
  rw [zeroParticles] at he
  norm_num at he

/-- A genuine identity transition has exactly zero mass crossing between distinct singleton sets. -/
theorem identityCross :
    (∑ x ∈ ({0} : Finset (Fin 2)), ∑ y ∈ ({1} : Finset (Fin 2)),
      Complex.normSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) x y)) = 0 := by
  norm_num [Matrix.one_apply]

end QatlibTests.Papers.LinearOptics10.BirthdayRows
