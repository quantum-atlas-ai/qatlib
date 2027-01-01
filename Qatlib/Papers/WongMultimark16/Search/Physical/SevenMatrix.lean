/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Reversible
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact matrix and two colors in the order of Appendix B.3

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}
variable {a b c t σ : ℝ} {j : Fin 2}

namespace Seven

/-- Positive magnitude of the off-diagonal entry. -/
def edge (m : ℕ) (γ : ℝ) := γ * Real.sqrt (2*((m:ℝ)-2))

/-- The color Hamiltonian in the paper, with the diagonal oracle added. -/
def matrix (m : ℕ) (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((-2*γ-1:ℝ):ℂ), -(edge m γ:ℂ);
     -(edge m γ:ℂ), ((-γ*((m:ℝ)-2):ℝ):ℂ)]

/-- The exact physical quotient has these four entries. -/
theorem exact_matrix (hm : 3 ≤ m) (γ : ℝ) :
    (Undirected.data m 2).reduced γ = matrix m γ := by
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  have h₂ : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hₘ : (Real.sqrt ((m:ℝ)-2):ℂ)*(Real.sqrt ((m:ℝ)-2):ℂ) = (m:ℂ)-2 := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hn)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Diagram.reduced,Diagram.matrix,Diagram.block,Undirected.data,oracle,flag,
      Matrix.smul_apply,matrix,edge,Nat.cast_sub (by omega : 2 ≤ m),
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),h₂,hₘ]
  all_goals first | ring1 | left; ring

/-- Reduced vector with red amplitude r and blue amplitude one. -/
def column (a : ℝ) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(a:ℂ),1]

/-- Check the two real equations instead of expanding a complex exponential. -/
theorem column_iff (m : ℕ) (γ a b : ℝ) :
    op (matrix m γ) (column a) = (b:ℂ) • column a ↔
    (-2*γ-1)*a - edge m γ = b*a ∧ -edge m γ*a - γ*((m:ℝ)-2) = b := by
  have he : op (matrix m γ) (column a) 0 = (((-2*γ-1)*a - edge m γ:ℝ):ℂ) := by
    rw [at_vertex,mulVec,dotProduct,Fin.sum_univ_two]
    simp [matrix,column]
    ring
  have hf : op (matrix m γ) (column a) 1 = ((-edge m γ*a - γ*((m:ℝ)-2):ℝ):ℂ) := by
    rw [at_vertex,mulVec,dotProduct,Fin.sum_univ_two]
    simp [matrix,column]
    ring
  constructor
  · intro h
    rw [h,PiLp.smul_apply,smul_eq_mul] at he hf
    change (b:ℂ) * a = _ at he
    change (b:ℂ) * 1 = _ at hf
    rw [mul_one] at hf
    exact ⟨by exact_mod_cast he.symm,by exact_mod_cast hf.symm⟩
  · rintro ⟨h₀,h₁⟩
    ext1 i
    fin_cases i
    · rw [h₀,Complex.ofReal_mul] at he
      exact he
    · rw [h₁] at hf
      rw [PiLp.smul_apply,smul_eq_mul]
      change op (matrix m γ) (column a) 1 = (b:ℂ)*1
      rwa [mul_one]

end Seven

end Qatlib.Papers.WongMultimark16.Search.Physical
