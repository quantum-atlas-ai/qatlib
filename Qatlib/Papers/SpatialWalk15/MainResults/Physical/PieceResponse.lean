/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LocalPieces
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact difference of the triangle and square responses

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

namespace Decoration

variable {δ₀ D : ℝ} {i j : V}
variable {q l : ℕ} {γ : ℝ}

/-- Common denominator of the two local inverse responses. -/
def denominator (D : ℝ) := (D+1)*(D^2-4)

/-- A zero-sum column supported on one triangle and square,
before division by the common denominator. -/
def column (D : ℝ) : Label → ℂ
  | .inl i => (if i = 0 then D*(D^2-4:ℂ) else 0) + D*(D+2:ℂ)
  | .inr (false,i) => -(if i = 0 then (denominator D:ℂ) else 0) - 2*(D+1:ℂ)
  | .inr (true,_) => -D*(D+1:ℂ)

/-- Nonvanishing and a simple cubic majorant. -/
theorem denominator_bounds (hd : 2 < D) :
    0 < denominator D ∧ denominator D ≤ 2*D^3 := by
  have hp : 0 < D^2-4 := by nlinarith
  have hu : 0 < D := by linarith
  refine ⟨mul_pos (by linarith) hp,?_⟩
  exact (mul_le_mul (show D+1 ≤ 2*D by linarith) (show D^2-4 ≤ D^2 by linarith)
    hp.le (by positivity)).trans_eq (by ring)

/-- Orthogonality to every vector constant on the seven labels. -/
theorem column_sum (D : ℝ) : ∑ i, column D i = 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [column,Fin.sum_univ_succ,denominator]
  ring

/-- Local source dipole, multiplied by D times the denominator. -/
theorem column_action (D : ℝ) (i : Label) :
    (D:ℂ)*column D i-internal (column D) i =
      (D:ℂ)*(denominator D:ℂ)*((if i = first then 1 else 0)-(if i = second then 1 else 0)) := by
  rcases i with i|⟨b,i⟩
  · rw [internal_triangle]
    by_cases h : i = 0 <;> simp [column,Fin.sum_univ_succ,denominator,first,second,h] <;> ring
  rw [internal_square]
  cases b <;> by_cases h : i = 0 <;>
    simp [column,denominator,first,second,h] <;> ring

/-- Both diagonal responses differ already at third order. -/
theorem column_value (D : ℝ) : column D first + column D second = 2 := by
  simp [column,first,second,denominator]
  ring

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
