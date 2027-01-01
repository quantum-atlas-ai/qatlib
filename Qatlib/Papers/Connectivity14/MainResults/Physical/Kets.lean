/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Computational basis and marked-vertex projection

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

/-- Computational basis vector at one physical vertex. -/
def ket (i : ι) : EuclideanSpace ℂ ι := EuclideanSpace.single i 1

/-- The marked projector is the diagonal indicator of a single vertex. -/
def mark (i : ι) : Matrix ι ι ℂ := diagonal (fun j => if j = i then 1 else 0)

omit [Fintype ι] in
/-- Coordinates of the computational basis vector. -/
theorem ket_at (i j : ι) : ket i j = if j = i then 1 else 0 :=
  PiLp.single_apply 2 ℂ i 1 j

/-- A computational basis vector is normalized in the full Hilbert space. -/
theorem ket_norm (i : ι) : ‖ket i‖ = 1 := by
  unfold ket EuclideanSpace.single
  rw [PiLp.norm_single,norm_one]

omit [Fintype ι] in
/-- The oracle projection is Hermitian. -/
theorem mark_hermitian (i : ι) : (mark i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro j k
  by_cases hj : j = k
  · subst k
    simp [mark]
  simp [mark,hj,Ne.symm hj]

/-- The marked projection reads exactly one original coordinate. -/
theorem mark_value (i : ι) (u : EuclideanSpace ℂ ι) : op (mark i) u = u i • ket i := by
  ext j
  rw [at_vertex,mark,mulVec_diagonal,PiLp.smul_apply,ket_at]
  by_cases h : j = i <;> simp [h]

/-- A marked query on its own state is exact. -/
theorem mark_ket (i : ι) : op (mark i) (ket i) = ket i := by
  rw [mark_value,ket_at,ite_eq_left rfl,one_smul]

omit [DecidableEq ι] in
/-- For a normalized actual state, a nearby vector with the specified
coordinate magnitude gives a probability estimate on the physical vertex. -/
theorem probability (i : ι) (hu : ‖u‖ = 1) (hx : ‖v i‖ = x) (hb : x ≤ 1)
    (he : ‖u-v‖ ≤ ε) : |‖u i‖^2 - x^2| ≤ 2*ε := by
  have ha := (PiLp.norm_apply_le u i).trans_eq hu
  have hn := (abs_norm_sub_norm_le (u i) (v i)).trans ((vertex_error u v i).trans he)
  rw [hx] at hn
  have hp := (norm_nonneg (v i)).trans_eq hx
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) hp)]
  exact mul_le_mul (by linarith) hn (abs_nonneg _) (by norm_num)

end Qatlib.Papers.Connectivity14.MainResults.Physical
