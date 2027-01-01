/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.ReducedDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The untruncated four-state characteristic equation

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Spectrum

open Matrix CubicSpectrum
variable {n γ x z s t : ℝ}

/-- Three products of principal minors, with the off-diagonal signs
canceling in pairs. -/
def continuant (a b c d p q r : ℝ) :=
  (a*b-p)*(c*d-r) - a*d*q

/-- The four-by-four tridiagonal determinant without any division by
a principal minor, including at a resonance. -/
theorem determinant (a b c d u v w : ℝ) :
    (!![a,u,0,0;u,b,v,0;0,v,c,w;0,0,w,d] : Matrix (Fin 4) (Fin 4) ℝ).det =
      continuant a b c d (u^2) (v^2) (w^2) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,continuant]
  ring

/-- Characteristic polynomial of the physical restriction (6), evaluated at x. -/
def char (n γ x : ℝ) : ℝ :=
  continuant (x+1) (x+γ*(n-2)) (x+2*γ*(n-4)) (x+3*γ*(n-6))
    (3*γ^2*(n-3)) (8*γ^2*(n-4)) (9*γ^2*(n-5))

/-- Entrywise form of the exact spectral pencil. -/
theorem pencil (n γ x : ℝ) :
    Matrix.scalar (Fin 4) x - FourDefs.hamiltonian γ n =
    !![x+1,γ*Real.sqrt (3*(n-3)),0,0;
       γ*Real.sqrt (3*(n-3)),x+γ*(n-2),2*γ*Real.sqrt (2*(n-4)),0;
       0,2*γ*Real.sqrt (2*(n-4)),x+2*γ*(n-4),3*γ*Real.sqrt (n-5);
       0,0,3*γ*Real.sqrt (n-5),x+3*γ*(n-6)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FourDefs.hamiltonian,FourDefs.adjacency,FourDefs.oracle,Matrix.scalar_apply] <;> ring

/-- Exact secular equation for the full four-dimensional search. -/
theorem char_eq (hn : 6 ≤ n) (γ x : ℝ) :
    (Matrix.scalar (Fin 4) x - FourDefs.hamiltonian γ n).det = char n γ x := by
  rw [pencil,determinant,char]
  have hu : (γ * Real.sqrt (3*(n-3)))^2 = 3*γ^2*(n-3) := by
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    ring
  have hv : (2*γ * Real.sqrt (2*(n-4)))^2 = 8*γ^2*(n-4) := by
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    ring
  have hw : (3*γ * Real.sqrt (n-5))^2 = 9*γ^2*(n-5) := by
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    ring
  rw [hu,hv,hw]

/-- Every root of the exact scalar equation is witnessed by a real eigenvector. -/
theorem native (hn : 6 ≤ n) (h : char n γ x = 0) :
    ∃ v : Fin 4 → ℝ, Module.End.HasEigenvector (FourDefs.hamiltonian γ n).toLin' x v := by
  have hd : (Matrix.scalar (Fin 4) x - FourDefs.hamiltonian γ n).det = 0 :=
    (char_eq hn _ _).trans h
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨v,?_⟩
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
  refine ⟨?_,hv⟩
  have he' : x • v - (FourDefs.hamiltonian γ n).mulVec v = 0 := by
    ext i
    simpa only [Matrix.sub_mulVec,Pi.sub_apply,Matrix.scalar_apply,Matrix.mulVec_diagonal,
      Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun he i
  exact (sub_eq_zero.mp he').symm

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
