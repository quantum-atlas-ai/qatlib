/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Qatlib.Concepts.Information.Instruments.RealMeasurement.Naimark.NaimarkDilation
public import Qatlib.Concepts.Information.Instruments.RealMeasurement.Naimark.NaimarkDiagonal
public import Qatlib.Concepts.Information.Instruments.RealMeasurement.BornRules.PovmAxioms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Closed-form square root of a real `2 x 2` PSD matrix

For a symmetric real `2 x 2` matrix with entries `a,b,b,c`, the file defines
the closed-form PSD square root

`sqrt2 E = (1 / t) • (E + s • 1)`,
`s = sqrt (a*c - b*b)`, `t = sqrt (a + c + 2*s)`.

It proves symmetry and `(sqrt2 E)ᵀ * sqrt2 E = E` for every real symmetric PSD
`E`, then applies the construction to a finite `2 x 2` POVM and obtains the
Naimark block-projection statistics.

The formula applies to real symmetric PSD matrices of order two.
-/

open Matrix
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators
open Qatlib.Concepts.RealMeasurement
open Qatlib.Concepts.RealMeasurement.ProjectiveMeasurementAxioms

namespace Qatlib.Concepts.RealMeasurement

namespace NaimarkTwoByTwo

/-- A real two-by-two matrix in the standard coordinates. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

/-- Quadratic-form nonnegativity on real two-dimensional input vectors. -/
def IsPSD2 (E : M2) : Prop := ∀ x : Fin 2 → ℝ, 0 ≤ qinner x (E.mulVec x)

/-- The closed-form square root, with the zero matrix mapped to zero. -/
noncomputable def sqrt2 (E : M2) : M2 :=
  let a := E 0 0
  let b := E 0 1
  let c := E 1 1
  let s := Real.sqrt (a*c - b*b)
  let t := Real.sqrt (a + c + 2*s)
  (1/t) • (E + s • (1 : M2))

/-- The two-by-two Cayley–Hamilton identity for a symmetric real matrix. -/
lemma ch2 (E : M2) (hSym : Eᵀ = E) :
    E * E = (E 0 0 + E 1 1) • E - (E 0 0 * E 1 1 - E 0 1 * E 0 1) • (1 : M2) := by
  have h10 : E 1 0 = E 0 1 := by
    have h := congrFun (congrFun hSym 0) 1
    simpa [Matrix.transpose_apply] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10] <;> ring

/-- A symmetric real two-by-two matrix with nonnegative quadratic form has nonnegative determinant. -/
lemma psd_det_nonneg (E : M2) (hSym : Eᵀ = E) (hPSD : IsPSD2 E) :
    0 ≤ E 0 0 * E 1 1 - E 0 1 * E 0 1 := by
  have h10 : E 1 0 = E 0 1 := by
    have h := congrFun (congrFun hSym 0) 1
    simpa [Matrix.transpose_apply] using h
  have hHerm : E.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h10]
  have hpos : E.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, ?_⟩
    intro x
    simpa [IsPSD2, qinner, dotProduct, Pi.star_apply] using hPSD x
  have hdet := hpos.det_nonneg
  simpa [Matrix.det_fin_two, h10] using hdet

/-- The explicit square root of a symmetric matrix is symmetric. -/
lemma sqrt2_transpose (E : M2) (hSym : Eᵀ = E) : (sqrt2 E)ᵀ = sqrt2 E := by
  have h10 : E 1 0 = E 0 1 := by
    have h := congrFun (congrFun hSym 0) 1
    simpa [Matrix.transpose_apply] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sqrt2, Matrix.transpose_apply, h10]

/-- Quadratic-form nonnegativity forces both diagonal entries to be nonnegative. -/
lemma psd_diag_nonneg (E : M2) (hPSD : IsPSD2 E) :
    0 ≤ E 0 0 ∧ 0 ≤ E 1 1 := by
  constructor
  · have h := hPSD (![1, 0] : Fin 2 → ℝ)
    simpa [IsPSD2, qinner, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  · have h := hPSD (![0, 1] : Fin 2 → ℝ)
    simpa [IsPSD2, qinner, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h

/-- Real scalar factors multiply under matrix multiplication. -/
lemma ft_smul_mul_smul (a b : ℝ) (M N : M2) :
    (a • M) * (b • N) = (a * b) • (M * N) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- For a symmetric PSD two-by-two matrix, the square-root Gram matrix equals the input. -/
lemma sqrt2_mul_self (E : M2) (hSym : Eᵀ = E) (hPSD : IsPSD2 E) :
    (sqrt2 E)ᵀ * sqrt2 E = E := by
  by_cases hE0 : E = 0
  · subst E
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sqrt2]
  · let a := E 0 0
    let b := E 0 1
    let c := E 1 1
    let s := Real.sqrt (a * c - b * b)
    let t := Real.sqrt (a + c + 2 * s)
    have ha : 0 ≤ a := by simpa [a] using (psd_diag_nonneg E hPSD).1
    have hc : 0 ≤ c := by simpa [c] using (psd_diag_nonneg E hPSD).2
    have hdet : 0 ≤ a * c - b * b := by
      simpa [a, b, c] using psd_det_nonneg E hSym hPSD
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = a * c - b * b := by
      simp [s, Real.sq_sqrt hdet]
    have hinner : 0 ≤ a + c + 2 * s := by nlinarith
    have ht2 : t ^ 2 = a + c + 2 * s := by
      simp [t, Real.sq_sqrt hinner]
    have htpos : 0 < t := by
      apply Real.sqrt_pos.mpr
      by_contra hnot
      have hle : a + c + 2 * s ≤ 0 := le_of_not_gt hnot
      have hzero : a + c + 2 * s = 0 := le_antisymm hle hinner
      have ha0 : a = 0 := by nlinarith
      have hc0 : c = 0 := by nlinarith
      have hs0 : s = 0 := by nlinarith
      have hdet0 : a * c - b * b = 0 := by rw [← hs2, hs0]; ring
      have hb0 : b = 0 := by nlinarith [sq_nonneg b]
      have h10 : E 1 0 = E 0 1 := by
        have h := congrFun (congrFun hSym 0) 1
        simpa [Matrix.transpose_apply] using h
      apply hE0
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [a, b, c, ha0, hb0, hc0, h10]
    have hA : sqrt2 E = (1 / t) • (E + s • (1 : M2)) := by
      simp [sqrt2, a, b, c, s, t]
    have hch : E * E = (a + c) • E - (a * c - b * b) • (1 : M2) := by
      simpa [a, b, c] using ch2 E hSym
    have hM : (E + s • (1 : M2)) * (E + s • (1 : M2)) = t ^ 2 • E := by
      calc
        (E + s • (1 : M2)) * (E + s • (1 : M2))
            = E * E + s • E + s • E + (s * s) • (1 : M2) := by
          simp [add_mul, mul_add, smul_smul, add_assoc, add_comm, add_left_comm]
        _ = (a + c) • E - (a * c - b * b) • (1 : M2) + s • E + s • E +
              (s * s) • (1 : M2) := by rw [hch]
        _ = t ^ 2 • E := by
          rw [show s * s = s ^ 2 by ring, hs2, ht2]
          module
    calc
      (sqrt2 E)ᵀ * sqrt2 E = (sqrt2 E) * sqrt2 E := by
        rw [sqrt2_transpose E hSym]
      _ = ((1 / t) • (E + s • (1 : M2))) *
            ((1 / t) • (E + s • (1 : M2))) := by rw [hA]
      _ = ((1 / t) * (1 / t)) •
            ((E + s • (1 : M2)) * (E + s • (1 : M2))) := by
        rw [ft_smul_mul_smul]
      _ = ((1 / t) * (1 / t)) • (t ^ 2 • E) := by rw [hM]
      _ = E := by
        rw [smul_smul]
        have hcoef : (1 / t) * (1 / t) * t ^ 2 = 1 := by
          field_simp [ne_of_gt htpos]
        rw [hcoef, one_smul]

/-- The explicit square-root Kraus family realizes the original two-by-two POVM statistics. -/
theorem naimark_2x2_povm_realization {m : Nat}
    (E : Fin m → M2) (hSym : ∀ i, (E i)ᵀ = E i)
    (hPSD : ∀ i, IsPSD2 (E i)) (hsum : (∑ i, E i) = 1)
    (ψ : Fin 2 → ℝ) :
    (∑ i, ∑ j,
        (NaimarkDilation.naimarkVec (fun i => sqrt2 (E i)) ψ (i, j)) ^ 2) =
        ∑ k, ψ k ^ 2 ∧
      ∀ i,
        (NaimarkDilation.naimarkVec (fun i => sqrt2 (E i)) ψ) ⬝ᵥ
            ((NaimarkDilation.projI (n := 2) i).mulVec
              (NaimarkDilation.naimarkVec (fun i => sqrt2 (E i)) ψ)) =
          qinner ψ ((E i).mulVec ψ) := by
  let A : Fin m → M2 := fun i => sqrt2 (E i)
  have hA : (∑ i, (A i)ᵀ * A i) = 1 := by
    calc
      (∑ i, (A i)ᵀ * A i) = ∑ i, E i := by
        apply Finset.sum_congr rfl
        intro i _
        exact sqrt2_mul_self (E i) (hSym i) (hPSD i)
      _ = 1 := hsum
  have hstat := NaimarkDilation.naimark_povm_statistics A hA ψ
  refine ⟨?_, ?_⟩
  · simpa [A] using hstat.1
  · intro i
    rw [hstat.2 i]
    rw [show (A i)ᵀ * A i = E i by
      exact sqrt2_mul_self (E i) (hSym i) (hPSD i)]

end NaimarkTwoByTwo

end Qatlib.Concepts.RealMeasurement
