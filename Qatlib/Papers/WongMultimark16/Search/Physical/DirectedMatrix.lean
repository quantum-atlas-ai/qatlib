/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CycleDirections
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The complete three-color matrix of Figures 6a and 7b

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

namespace Directed

/-- Full adjacency including the bridge between the first and last
colors and the within-color yellow degree. -/
def three (m k : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let w := (Real.sqrt ((k:ℝ)*(m-2*k:ℕ)):ℂ)
  !![(k:ℂ)-1,w,(k:ℂ)+1; w,((m-2*k:ℕ):ℂ),w; (k:ℂ)+1,w,(k:ℂ)-1]

/-- The formula specializes at k=1 and k=2. Widths are natural
cardinalities, so it applies at every size with nonempty colors. -/
theorem exact_three (m k : ℕ) : (data m k).matrix = three m k := by
  have h₁ : (Real.sqrt k:ℂ)*(Real.sqrt k:ℂ) = k := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) k)
  have h₂ : (Real.sqrt (m-2*k:ℕ):ℂ)*(Real.sqrt (m-2*k:ℕ):ℂ) = ((m-2*k:ℕ):ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (m-2*k))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Diagram.matrix,Diagram.block,data,three,
      Real.sqrt_mul (Nat.cast_nonneg (α := ℝ) k),h₁,h₂]
  all_goals ring

/-- Figure 15a omits a yellow self-loop of weight one. The displayed
matrix has the correct entry. -/
theorem yellow (m : ℕ) :
    (data m 1).matrix 2 2 = 0 ∧ (data m 2).matrix 2 2 = 1 ∧
    (data m 2).matrix 0 2 = 3 := by
  rw [exact_three,exact_three]
  norm_num [three]

/-- At rate β/M retain only the order-one entries. -/
def primary (β : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![-1,-(β:ℂ),0]

/-- Each color is an eigenvector of the retained diagonal. -/
theorem primary_mode (β : ℝ) (j : Fin 3) :
    op (primary β) (ket j) = (![-1,-(β:ℂ),0] j) • ket j := by
  ext1 i
  rw [at_vertex,primary,mulVec_diagonal]
  by_cases h : i = j
  · subst i
    simp [ket_at]
  simp [ket_at,h]
end Directed

end Qatlib.Papers.WongMultimark16.Search.Physical
