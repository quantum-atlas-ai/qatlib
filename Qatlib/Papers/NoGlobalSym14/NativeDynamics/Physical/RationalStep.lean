/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.QuadraticTest
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rational coordinates for a polynomial applied to a graph state

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Envelope

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t a b c D : ℝ}

/-- Per-vertex amplitudes in a real three-cell test vector. -/
def state (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (v : Fin 3 → ℝ) :
    EuclideanSpace ℂ V := WithLp.toLp 2 (embed G w (fun i => (v i:ℂ)))

/-- The count-weighted squared norm. -/
def mass (n k : ℕ) (v : Fin 3 → ℝ) : ℝ :=
  (v 0)^2 + k*(v 1)^2 + ((n-k-1:ℕ):ℝ)*(v 2)^2

/-- Exact correspondence with the norm in the original graph. -/
theorem norm_sq (h : G.IsSRGWith n k l m) (w : V) (v : Fin 3 → ℝ) :
    ‖state G w v‖^2 = mass n k v := by
  simp only [state,embed_norm_sq G w h,Complex.norm_real,Real.norm_eq_abs,sq_abs,mass]

/-- One application of the three-cell Hamiltonian in per-vertex coordinates. -/
def step (k l m : ℕ) (γ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 0 - γ*k*x 1,
    -γ*(x 0 + l*x 1 + (k-(l:ℝ)-1)*x 2),
    -γ*(m*x 1 + (k-(m:ℝ))*x 2)]

/-- Real arithmetic for a complex matrix action on these inputs. -/
theorem explicit_step (k l m : ℕ) (γ : ℝ) (x : Fin 3 → ℝ) :
    reduced k l m γ *ᵥ (fun i => (x i:ℂ)) = fun i => (step k l m γ x i:ℂ) := by
  funext i
  fin_cases i <;>
    simp [reduced,quotient,step,markProjector,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

/-- The original Hamiltonian realizes the step exactly. -/
theorem step_state (h : G.IsSRGWith n k l m) (w : V) (γ : ℝ) (x : Fin 3 → ℝ) :
    op (hamiltonian G w γ) (state G w x) = state G w (step k l m γ x) := by
  ext i
  rw [at_vertex,state,WithLp.ofLp_toLp,hamiltonian_intertwines G w h γ,explicit_step]
  rfl

omit [Fintype V] in
/-- Linear combination of three test states. -/
theorem combine (w : V) (x y z : Fin 3 → ℝ) (a b c : ℝ) :
    (a:ℂ) • state G w x + (b:ℂ) • state G w y + (c:ℂ) • state G w z =
    state G w (a • x + b • y + c • z) := by
  ext i
  simp only [state,embed,PiLp.add_apply,PiLp.smul_apply,PiLp.toLp_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]
  ring

end Envelope

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
