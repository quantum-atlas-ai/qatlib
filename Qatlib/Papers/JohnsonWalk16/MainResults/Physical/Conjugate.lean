/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.ReducedDefs
public import Qatlib.Papers.JohnsonWalk16.MainResults.BasisChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact matrix in the second coordinate system of Section 2.4

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

/-- Adjacency with independent names for the radicals of the three couplings. -/
def layer (n u a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,c,0,0;
     c,n-2,2*u*a,0;
     0,2*u*a,2*(n-4),3*b;
     0,0,3*b,3*(n-6)]

/-- The full transformed adjacency, including the small r to r'' entry.
Diagonal corrections are displayed as rational remainders. -/
def transformed (n u a b c v w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,3*u*c/w,0,c*a*v/w;
     3*u*c/w,3*n-9-18/w^2,0,-3*u*a*v/w^2;
     0,0,2*n-17+36/v^2,-2*u*b*w/v^2;
     c*a*v/w,-3*u*a*v/w^2,-2*u*b*w/v^2,n-2-36/v^2+18/w^2]

/-- Exact column transport before left multiplication by the transpose.
Only the squares of the independent radical parameters enter. -/
theorem product (n u a b c v w : ℝ)
    (hu : u^2 = 2) (ha : a^2 = n-4) (hb : b^2 = n-5)
    (hv : v^2 = n+4) (hw : w^2 = n^2+2) (hv₀ : v ≠ 0) (hw₀ : w ≠ 0) :
    layer n u a b c * basisMatrix u a b v w =
      basisMatrix u a b v w * transformed n u a b c v w := by
  have hv₄ : v^4 = (n+4)^2 := by rw [← hv]; ring
  have hw₄ : w^4 = (n^2+2)^2 := by rw [← hw]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [layer,transformed,basisMatrix,Matrix.mul_apply,Fin.sum_univ_four]
  all_goals field_simp [hv₀,hw₀]
  all_goals ring_nf
  all_goals simp only [hu,ha,hb,hv,hw,hv₄,hw₄]
  all_goals ring

/-- The marked projector is unchanged by this basis transformation. -/
theorem mark_basis (n : ℝ) :
    FourDefs.oracle * sourceBasis n = sourceBasis n * FourDefs.oracle := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sourceBasis,basisMatrix,FourDefs.oracle,
    Matrix.mul_apply,Matrix.diagonal_apply]

/-- Specialization of the exact entries to the radicals of the fixed source. -/
def full (n : ℝ) :=
  transformed n (Real.sqrt 2) (Real.sqrt (n-4)) (Real.sqrt (n-5)) (Real.sqrt (3*(n-3)))
    (Real.sqrt (n+4)) (Real.sqrt (n^2+2))

/-- The actual adjacency acts in the displayed second basis by this transformed matrix. -/
theorem transport (hn : 6 ≤ n) :
    FourDefs.adjacency n * sourceBasis n = sourceBasis n * full n := by
  have h : FourDefs.adjacency n =
      layer n (Real.sqrt 2) (Real.sqrt (n-4)) (Real.sqrt (n-5)) (Real.sqrt (3*(n-3))) := by
    rw [FourDefs.adjacency,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),← mul_assoc]
    rfl
  rw [h,sourceBasis,full]
  apply product
  · exact Real.sq_sqrt (by norm_num)
  · exact Real.sq_sqrt (by linarith)
  · exact Real.sq_sqrt (by linarith)
  · exact Real.sq_sqrt (by positivity)
  · exact Real.sq_sqrt (by positivity)
  · exact (Real.sqrt_pos.mpr (by positivity)).ne'
  · exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- The exact conjugated Hamiltonian. No term of order one over n has
been dropped in the inner matrix. -/
theorem changed_eq (hn : 6 ≤ n) (γ : ℝ) :
    changed γ n = (-γ) • full n - FourDefs.oracle := by
  rw [changed,Matrix.mul_assoc,FourDefs.hamiltonian,Matrix.sub_mul,Matrix.smul_mul,
    transport hn,mark_basis,Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,sourceBasis_orthogonal hn,Matrix.one_mul,Matrix.one_mul]

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
