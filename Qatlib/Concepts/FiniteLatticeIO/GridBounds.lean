/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Readout bounds for a discretized lattice oracle

A collision on a good grid fibre certifies coordinatewise proximity to a
period. Rounding a scaled dual frequency transfers to inverse-grid error.
Lower bounds for primal and dual lattice counts combine with a per-frequency
mass bound when the determinants are reciprocal. The matrix identity for
dual coordinates uses the inverse transpose of the primal basis.
-/

@[expose] public section

namespace Qatlib.Concepts.FiniteLatticeIO.GridBounds

open scoped Matrix BigOperators

/-- An exact lattice oracle has fibres equal to translates of its periods. -/
def Hides {V S : Type*} [AddCommGroup V] (f : V → S) (periods : AddSubgroup V) : Prop :=
  ∀ x y, f x = f y ↔ x - y ∈ periods

/-- At a good grid point the discretized fibre matches translations up to
one grid unit per coordinate within the chosen finite box. -/
def GoodFibre {r : ℕ} {S : Type*} (f : (Fin r → ℤ) → S)
    (L : AddSubgroup (Fin r → ℝ)) (box : Finset (Fin r → ℤ)) (N : ℝ) (x : Fin r → ℤ) : Prop :=
  ∀ y ∈ box, f x = f y ↔ ∃ v ∈ L,
    ∀ i, |((x i : ℝ) - y i) / N - v i| ≤ 1 / N

/-- A frequency within one integer grid unit of `k*q*w` estimates `w`
to precision `1/q` when the oversampling factor is at least one. -/
theorem frequency_error (k q i w : ℝ) (hk : 1 ≤ k) (hq : 0 < q)
    (hr : |i - k * q * w| ≤ 1) :
    |i / (k * q) - w| ≤ 1 / q := by
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hp : 0 < k * q := mul_pos hk' hq
  have hrewrite : i / (k * q) - w = (i - k * q * w) / (k * q) := by
    field_simp
  rw [hrewrite, abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right hr hp.le).trans
    (one_div_le_one_div_of_le hq (by simpa using mul_le_mul_of_nonneg_right hk hq.le))

/-- Product of the two lattice count estimates in the retained frequency
window. The caller supplies the lattice-count bounds and the mass bound from
the discrete Fourier argument. -/
theorem probability_from_counts (r : ℕ) (q N n k D D' : ℝ) (primal dual : ℕ)
    (hq : 0 < q) (hN : 0 < N) (hn : 0 < n) (hk : 0 < k)
    (hD' : 0 < D') (hdet : D * D' = 1)
    (hp : q ^ r / (2 * D) ≤ primal) (hd : (N / n) ^ r / (2 * D') ≤ dual) :
    1 / (8 * (n * k) ^ r) ≤ (primal : ℝ) * dual / (2 * (q * N * k) ^ r) := by
  have hprod := mul_le_mul hp hd (by positivity) (Nat.cast_nonneg primal)
  apply le_trans ?_ (div_le_div_of_nonneg_right hprod (by positivity))
  have hden : (2 * D) * (2 * D') = 4 := calc
    _ = 4 * (D * D') := by ring
    _ = _ := by rw [hdet, mul_one]
  rw [div_mul_div_comm, hden]
  simp only [div_pow, mul_pow]
  field_simp
  ring_nf
  exact le_rfl

/-- The integer combinations of the columns of a real matrix. -/
def ColumnLattice {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) : Prop :=
  ∃ z : Fin r → ℤ, B.mulVec (fun j => (z j : ℝ)) = x

/-- Pairing with every basis column is integral exactly on the columns of
the inverse transpose with integer coordinates. -/
theorem integral_pairing_iff {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ)
    (hB : IsUnit B.det) (x : Fin r → ℝ) :
    (∃ z : Fin r → ℤ, Bᵀ.mulVec x = fun j => (z j : ℝ)) ↔ ColumnLattice B⁻¹ᵀ x := by
  have hdet : IsUnit (Bᵀ).det := by simpa using hB
  rw [Matrix.transpose_nonsing_inv]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← hz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Absolute determinants of a nonsingular basis and its dual multiply to one. -/
theorem dual_det {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (hB : IsUnit B.det) :
    |B.det| * |(B⁻¹ᵀ).det| = 1 := by
  rw [Matrix.det_transpose, ← abs_mul, mul_comm B.det, Matrix.det_nonsing_inv_mul_det _ hB, abs_one]

end Qatlib.Concepts.FiniteLatticeIO.GridBounds
