/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearGuarantee
public import Qatlib.Papers.AdiabVsAnn02.MainResults.OrderedSeparation
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Real ordered spectral data and the complex quantum Hamiltonian

The matrices of the spin reductions are real. Their complex
Schrödinger dynamics use the Hilbert operator norm. The comparison
of spectral sets follows by exact extension of the determinant.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Matrix Set
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- Complex Hilbert-space operator associated with the real matrix. -/
def lift (A : Matrix ι ι ℝ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (Complex.ofRealHom.mapMatrix A)

/-- Addition of Hamiltonians is preserved. -/
theorem lift_add (A B : Matrix ι ι ℝ) : lift (A+B) = lift A+lift B := by
  simp only [lift,map_add]

/-- Subtraction of Hamiltonians is preserved. -/
theorem lift_sub (A B : Matrix ι ι ℝ) : lift (A-B) = lift A-lift B := by
  simp only [lift,map_sub]

/-- Multiplication by a real energy scale is preserved. -/
theorem lift_scale (A : Matrix ι ι ℝ) (t : ℝ) : lift (t • A) = t • lift A := by
  have he : Complex.ofRealHom.mapMatrix (t • A) = (t:ℂ) • Complex.ofRealHom.mapMatrix A := by
    ext i j
    simp [Matrix.smul_apply]
  rw [lift,he,map_smul]
  exact Complex.coe_smul t (lift A)

/-- The real Hermitian matrix acts self-adjointly on complex states. -/
theorem lift_self (ha : A.IsHermitian) : IsSelfAdjoint (lift A) := by
  have he : star (Complex.ofRealHom.mapMatrix A) = Complex.ofRealHom.mapMatrix A := by
    ext i j
    have h : A j i = A i j := by simpa using ha.apply i j
    simp [h]
  exact (show star (lift A) = lift A by rw [lift,← map_star,he])

/-- Complexification and passage to the continuous operator preserve
exactly the real spectral set, with no appeal to a numerical solver. -/
theorem lift_spectrum (A : Matrix ι ι ℝ) : spectrum ℝ (lift A) = spectrum ℝ A := by
  ext x
  rw [← spectrum.algebraMap_mem_iff ℂ,lift,AlgEquiv.spectrum_eq]
  have he : algebraMap ℂ (Matrix ι ι ℂ) (algebraMap ℝ ℂ x) -
      Complex.ofRealHom.mapMatrix A =
      Complex.ofRealHom.mapMatrix (algebraMap ℝ (Matrix ι ι ℝ) x-A) := by
    rw [map_sub]
    ext i j
    by_cases h : i=j <;> simp [Matrix.algebraMap_eq_diagonal,h,Pi.algebraMap_def]
  rw [spectrum.mem_iff,spectrum.mem_iff,he,Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det,← RingHom.map_det]
  simp

/-- The ordered list of real matrix eigenvalues therefore enumerates
the exact real spectrum of the quantum Hamiltonian. -/
theorem lift_ordered (ha : A.IsHermitian) :
    spectrum ℝ (lift A) = Set.range ha.eigenvalues₀ := by
  rw [lift_spectrum,ha.spectrum_real_eq_range_eigenvalues]
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) :
    Fin (Fintype.card ι) ≃ ι)
  change Set.range (ha.eigenvalues₀ ∘ e.symm) = _
  rw [Set.range_comp,e.symm.surjective.range_eq,Set.image_univ]

end Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
