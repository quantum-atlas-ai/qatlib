/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Prior
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Tetrahedral
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transporting the marked experiment to the exact changed basis

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Basis

open BasisExact CubicSpectrum
variable {n : ℕ} {w : JohnsonVertex n 3} {γ t : ℝ}

/-- Real matrices acting on the complex four-coordinate space. -/
def cx (A : Matrix (Fin 4) (Fin 4) ℝ) := A.map Complex.ofReal

/-- Complexification respects composition, entry by entry. -/
theorem cx_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) : cx (A*B) = cx A * cx B := by
  ext i j
  simp [cx,mul_apply,Complex.ofReal_sum]

/-- Identity is preserved in the change of scalars. -/
theorem cx_one : cx 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [cx,Matrix.one_apply,h]

/-- Synthesis in the distance basis from coordinates in the basis of Section 2.4. -/
def frame (n : ℝ) := op (cx (sourceBasis n))

/-- The old and new marked coordinates agree. -/
theorem frame_zero (n : ℝ) (x : EuclideanSpace ℂ (Fin 4)) : frame n x 0 = x 0 := by
  rw [frame,at_vertex,mulVec,dotProduct,Fin.sum_univ_four]
  simp [cx,sourceBasis,basisMatrix]

/-- Exact input coefficients in the changed basis, obtained by the transpose. -/
def prepared (w : JohnsonVertex n 3) :=
  op (cx (sourceBasis n).transpose) (Layers.input w)

/-- Synthesis reconstructs the true uniform input, including its marked amplitude. -/
theorem synthesis (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    frame n (prepared w) = Layers.input w := by
  have h : cx (sourceBasis n) * cx (sourceBasis n).transpose = 1 := by
    rw [← cx_mul, sourceBasis_mul_transpose (by exact_mod_cast hn),cx_one]
  have he := congrArg (fun M => op M (Layers.input w)) h
  rw [map_mul,map_one] at he
  exact he

/-- The true Hamiltonian in Figure 6a acts via the full matrix of Section 2.4. -/
theorem changed_action (hn : 6 ≤ n) (γ : ℝ) (x : EuclideanSpace ℂ (Fin 4)) :
    op (cx (FourDefs.hamiltonian γ n)) (frame n x) =
      frame n (op (cx (changed γ n)) x) := by
  have h := congrArg cx (BasisExact.intertwines (n:=n) (by exact_mod_cast hn) γ)
  rw [cx_mul,cx_mul] at h
  have he := congrArg (fun M => op M x) h
  rw [map_mul,map_mul] at he
  exact he

/-- The probability of observing the actual target is precisely the same
in the changed basis, with no perturbative truncation or spectral assumption. -/
theorem changed_hit (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) :
    hit w γ t = ‖walk (cx (changed γ n)) t (prepared w) 0‖^2 := by
  rw [Layers.exact_hit hn]
  change ‖walk (cx (FourDefs.hamiltonian γ n)) t (Layers.input w) 0‖^2 = _
  rw [← synthesis hn w,restricted_walk (changed_action hn γ),frame_zero]

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
