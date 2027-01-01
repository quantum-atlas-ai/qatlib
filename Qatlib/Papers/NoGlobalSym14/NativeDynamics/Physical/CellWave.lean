/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.EveryCell
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From three scalar amplitudes to the full wave function

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Cells

open Qatlib.Foundations.PureStateMath
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t : ℝ}

/-- The linear map assigning a common amplitude to vertices of each cell. -/
def place (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    (Fin 3 → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun := embed G w
  map_add' := by
    intro x y
    simp only [embed,Pi.add_apply,add_smul]
    abel
  map_smul' := by
    intro a x
    simp only [embed,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_add,smul_smul]

/-- Three per-vertex amplitudes. The multiplicities enter when taking
probabilities of whole cells. -/
def wave (n k l m : ℕ) (γ t : ℝ) : Fin 3 → ℂ :=
  HamiltonianEvolution (reduced k l m γ) t *ᵥ (fun _ => (ρ n:ℂ))

/-- Equality at every vertex at every time, even when one class is empty. -/
theorem full (h : G.IsSRGWith n k l m) (w : V) (γ t : ℝ) :
    (walk (hamiltonian G w γ) t (initial V)).ofLp = embed G w (wave n k l m γ t) := by
  have ht := exponential (H := hamiltonian G w γ) (K := reduced k l m γ)
    (place G w) (hamiltonian_intertwines G w h γ) (fun _ => (ρ n:ℂ)) t
  have hu : (initial V).ofLp = place G w (fun _ => (ρ n:ℂ)) := by
    exact (funext (initial_at h)).trans (uniform_embedding G w (ρ n:ℂ)).symm
  rw [walk,Matrix.ofLp_toEuclideanCLM,hu]
  exact ht

/-- Each vertex probability, in the coordinates of the three curves. -/
theorem probability_at (h : G.IsSRGWith n k l m) (w v : V) (γ t : ℝ) :
    let z := wave n k l m γ t
    ‖walk (hamiltonian G w γ) t (initial V) v‖^2 =
      (if v = w then ‖z 0‖^2 else 0) +
      (if G.Adj v w then ‖z 1‖^2 else 0) +
      (if v ≠ w ∧ ¬ G.Adj v w then ‖z 2‖^2 else 0) := by
  rw [show walk (hamiltonian G w γ) t (initial V) v = _ from congrFun (full h w γ t) v]
  exact embed_mass_point G w _ v

/-- The marked curve is independent of the graph and chosen vertex
once the four strongly regular parameters are fixed. -/
theorem marked_curve (h : G.IsSRGWith n k l m) (w : V) (γ t : ℝ) :
    success G w γ t = ‖wave n k l m γ t 0‖^2 := by
  unfold success
  rw [show walk (hamiltonian G w γ) t (initial V) w = _ from congrFun (full h w γ t) w,
    embed_at_marked]

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
