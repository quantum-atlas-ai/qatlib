/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.TwoLevel
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full-vertex time evolution and probability tests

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

open Qatlib.Foundations.PureStateMath.BornBridge

/-- The matrix acts on the Euclidean space of *all* vertices. -/
abbrev op := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)

/-- The physical action over a real time t, with the oracle sign
included in its Hamiltonian. -/
def walk (H : Matrix ι ι ℂ) (t : ℝ) := op (HamiltonianEvolution H t)

/-- Time phase of a level with energy E. -/
def phase (E t : ℝ) := Complex.exp ((-Complex.I * (t:ℂ)) * E)

/-- Vertex amplitudes coincide with the original matrix action. -/
theorem at_vertex (H : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) (i : ι) :
    op H u i = (H *ᵥ u.ofLp) i := by
  rw [Matrix.ofLp_toEuclideanCLM]

/-- The physical action of a Hermitian Hamiltonian preserves norms. -/
theorem walk_norm (hh : H.IsHermitian) (t : ℝ) (v : EuclideanSpace ℂ ι) :
    ‖walk H t v‖ = ‖v‖ :=
  norm_toEuclideanCLM_of_mem_unitaryGroup (hamiltonianEvolution_unitary hh t) v

/-- The chosen scalar phase has unit magnitude. -/
theorem phase_norm (E t : ℝ) : ‖phase E t‖ = 1 := by
  unfold phase
  rw [show -Complex.I*(t:ℂ)*E = ((-(t*E):ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq ι] in
/-- A phase factor therefore costs no norm. -/
theorem phase_action (E t : ℝ) (v : EuclideanSpace ℂ ι) :
    ‖phase E t • v‖ = ‖v‖ := by rw [norm_smul,phase_norm,one_mul]

omit [DecidableEq ι] in
/-- Vertex amplitudes are controlled by the full state error. -/
theorem vertex_error (v w : EuclideanSpace ℂ ι) (i : ι) :
    ‖v i - w i‖ ≤ ‖v - w‖ :=
  PiLp.norm_apply_le (v-w) i

/-- The walk on an eigenvector contributes exactly the phase
prescribed by its eigenvalue. -/
theorem eigen (h : op H v = (E:ℂ) • v) (t : ℝ) :
    walk H t v = phase E t • v := by
  have hw : H *ᵥ v.ofLp = (E:ℂ) • v.ofLp := by
    funext i
    rw [← at_vertex,h]
    rfl
  apply WithLp.ofLp_injective 2
  rw [walk,Matrix.ofLp_toEuclideanCLM]
  exact hamiltonianEvolution_eigenvector H v.ofLp E t hw

end Qatlib.Papers.Connectivity14.MainResults.Physical
