/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.CellWave
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The three plotted probabilities as actual cell masses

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

/-- Record the measured weights of the mark, its neighbors and the rest. -/
def measuredMass (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (γ t : ℝ) : Fin 3 → ℝ :=
  let p := fun v => ‖walk (hamiltonian G w γ) t (initial V) v‖^2
  ![p w,∑ v, if G.Adj v w then p v else 0,
    ∑ v, if v ≠ w ∧ ¬ G.Adj v w then p v else 0]

/-- The three scalar curves include the cell multiplicities. -/
def curves (n k l m : ℕ) (γ t : ℝ) : Fin 3 → ℝ :=
  let z := wave n k l m γ t
  ![‖z 0‖^2,k*‖z 1‖^2,((n-k-1:ℕ):ℝ)*‖z 2‖^2]

/-- Both unmarked curves and the success curve agree with full evolution. -/
theorem measure (h : G.IsSRGWith n k l m) (w : V) (γ t : ℝ) :
    measuredMass G w γ t = curves n k l m γ t := by
  let z := wave n k l m γ t
  let p := fun v => ‖walk (hamiltonian G w γ) t (initial V) v‖^2
  have hp (v : V) := probability_at h w v γ t
  apply funext
  intro i
  fin_cases i
  · exact marked_curve h w γ t
  · change (∑ v, if G.Adj v w then p v else 0) = k*‖z 1‖^2
    rw [← sum_near G w h]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : G.Adj v w
    · simpa [p,z,hv,hv.ne] using hp v
    · simp [hv]
  · change (∑ v, if v ≠ w ∧ ¬ G.Adj v w then p v else 0) = ((n-k-1:ℕ):ℝ)*‖z 2‖^2
    rw [← sum_far G w h]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ≠ w ∧ ¬G.Adj v w
    · simpa [p,z,hv.1,hv.2] using hp v
    · simp [hv]

/-- The plotted triple has total mass one. -/
theorem curves_sum (h : G.IsSRGWith n k l m) (hn : 0 < n) (w : V) (γ t : ℝ) :
    ∑ i, curves n k l m γ t i = 1 := by
  have hp := embed_norm_sq G w h (wave n k l m γ t)
  rw [← full h w γ t,WithLp.toLp_ofLp,walk_norm (hamiltonian_hermitian G w γ),
    initial_norm h hn,one_pow] at hp
  rw [Fin.sum_univ_three]
  exact hp.symm

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
