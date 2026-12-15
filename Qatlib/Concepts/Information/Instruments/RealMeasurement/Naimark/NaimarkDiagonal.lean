/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Qatlib.Concepts.Information.Instruments.RealMeasurement.Naimark.NaimarkDilation
public import Qatlib.Concepts.Information.Instruments.RealMeasurement.BornRules.PovmAxioms

@[expose] public section

/-!
# Diagonal POVM realization by Naimark dilation

For a diagonal positive semidefinite POVM element
`E_i = diagonal (e_i)` with `e_i j ≥ 0`, this file constructs the Kraus
factor

`A_i = diagonal (fun j => Real.sqrt (e_i j))`.

It proves `A_iᵀ A_i = E_i`, that the family satisfies the Kraus completeness
condition `∑ i, A_iᵀ A_i = 1`, and hence that the finite Naimark dilation of
the block dilation realizes the diagonal POVM statistics.

The construction uses entrywise real square roots of nonnegative diagonal entries.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Concepts.RealMeasurement

namespace NaimarkDiagonal

open ProjectiveMeasurementAxioms

/-- Diagonal square root of a real diagonal family. -/
noncomputable def diagSqrt {n : Nat} (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun j => Real.sqrt (d j))

/-- The diagonal matrix with nonnegative entries is recovered from its
diagonal square root. -/
theorem diagSqrt_transpose_mul_self {n : Nat} (d : Fin n → ℝ)
    (hd : ∀ j, 0 ≤ d j) :
    (diagSqrt d).transpose * diagSqrt d = Matrix.diagonal d := by
  unfold diagSqrt
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  exact Matrix.diagonal_eq_diagonal_iff.mpr (fun j => by
    simpa [pow_two] using Real.sq_sqrt (hd j))

/-- Summing diagonal matrices is the same as taking the diagonal of the
pointwise sum. -/
lemma diagonal_sum {n m : Nat} (e : Fin m → Fin n → ℝ) :
    (∑ i, Matrix.diagonal (e i)) =
      Matrix.diagonal (fun j => ∑ i, e i j) := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : a = b
  · subst h
    simp
  · simp [h]

/-- A diagonal POVM with nonnegative entries has a diagonal Kraus family
whose completeness sum is the identity. -/
theorem diagonal_povm_kraus_completeness {n m : Nat}
    (e : Fin m → Fin n → ℝ)
    (hpos : ∀ i j, 0 ≤ e i j)
    (hsum : (∑ i, Matrix.diagonal (e i)) = 1) :
    (∑ i, (diagSqrt (e i)).transpose * diagSqrt (e i)) = 1 := by
  calc
    (∑ i, (diagSqrt (e i)).transpose * diagSqrt (e i))
        = ∑ i, Matrix.diagonal (e i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact diagSqrt_transpose_mul_self (e i) (hpos i)
    _ = Matrix.diagonal (fun j => ∑ i, e i j) := diagonal_sum e
    _ = 1 := by
      simpa [diagonal_sum] using hsum

/-- Version stated with an explicit diagonal POVM family `E`. -/
theorem diagonal_povm_kraus_completeness_of_E {n m : Nat}
    (E : Fin m → Matrix (Fin n) (Fin n) ℝ) (e : Fin m → Fin n → ℝ)
    (hE : ∀ i, E i = Matrix.diagonal (e i))
    (hpos : ∀ i j, 0 ≤ e i j)
    (hsum : (∑ i, E i) = 1) :
    (∑ i, (diagSqrt (e i)).transpose * diagSqrt (e i)) = 1 := by
  apply diagonal_povm_kraus_completeness e hpos
  simpa [hE] using hsum

/-- The diagonal Naimark construction realizes the given diagonal POVM
statistics: the dilation is an isometry and the `i`-th block projection has
weight `⟨ψ, E_i ψ⟩`. -/
theorem naimark_diagonal_povm_realization {n m : Nat}
    (E : Fin m → Matrix (Fin n) (Fin n) ℝ) (e : Fin m → Fin n → ℝ)
    (hE : ∀ i, E i = Matrix.diagonal (e i))
    (hpos : ∀ i j, 0 ≤ e i j)
    (hsum : (∑ i, E i) = 1) (ψ : Fin n → ℝ) :
    (∑ i, ∑ j,
        (NaimarkDilation.naimarkVec (fun i => diagSqrt (e i)) ψ (i, j)) ^ 2) =
        ∑ k, ψ k ^ 2 ∧
      ∀ i,
        (NaimarkDilation.naimarkVec (fun i => diagSqrt (e i)) ψ) ⬝ᵥ
            ((NaimarkDilation.projI (n := n) i).mulVec
              (NaimarkDilation.naimarkVec (fun i => diagSqrt (e i)) ψ)) =
          qinner ψ ((E i).mulVec ψ) := by
  let A : Fin m → Matrix (Fin n) (Fin n) ℝ := fun i => diagSqrt (e i)
  have hA : (∑ i, (A i).transpose * A i) = 1 := by
    simpa [A] using diagonal_povm_kraus_completeness_of_E E e hE hpos hsum
  have hstat := NaimarkDilation.naimark_povm_statistics A hA ψ
  have hsq : ∀ i, (A i).transpose * A i = E i := by
    intro i
    change (diagSqrt (e i)).transpose * diagSqrt (e i) = E i
    rw [diagSqrt_transpose_mul_self (e i) (hpos i), ← hE i]
  refine ⟨?_, ?_⟩
  · simpa [A] using hstat.1
  · intro i
    rw [hstat.2 i, hsq i]

end NaimarkDiagonal

end Qatlib.Concepts.RealMeasurement
