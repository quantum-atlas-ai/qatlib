/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Matrix
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact compressed evolution for every real stopping time

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Layers

variable {n k : ℕ} {v w : JohnsonVertex n k} {i j : Fin (k+1)}

/-- Equation (3) compressed to k+1 normalized shells. -/
def generator (w : JohnsonVertex n k) (γ : ℝ) :=
  (-(γ:ℂ)) • reduced w - mark (0:Fin (k+1))

/-- The normalized input in the shell basis of Section 3. -/
def input (w : JohnsonVertex n k) :=
  groupedInput (size w) (ρ (n.choose k))

/-- Each basis column of the embedding is exactly the earlier shell state. -/
theorem shell (w v : JohnsonVertex n k) (i : Fin (k+1)) :
    lift w (ket i) v = (shellState w i v:ℂ) := by
  rw [column]
  rfl

/-- Equation (5) and its generalization use the actual shell counts. -/
theorem coefficient (w : JohnsonVertex n k) (i : Fin (k+1)) :
    input w i = (Real.sqrt ((k.choose i:ℝ) * ((n-k).choose i : ℝ)):ℂ) *
      (ρ (n.choose k):ℂ) := by
  rw [← multiplicity w i]
  rfl

/-- The shell generator is Hermitian. -/
theorem reduced_hermitian (hn : 2*k ≤ n) (w : JohnsonVertex n k) (γ : ℝ) :
    (generator w γ).IsHermitian := by
  have ha : (reduced w).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [reduced,symmetric hn w j i]
  have h : IsSelfAdjoint (-(γ:ℂ)) := by simp [IsSelfAdjoint,RCLike.star_def]
  exact (ha.smul h).sub (mark_hermitian _)

/-- Adjacency and the oracle both commute with the embedding. -/
theorem drive (hn : 2*k ≤ n) (w : JohnsonVertex n k) (γ : ℝ)
    (x : EuclideanSpace ℂ (Fin (k+1))) :
    op (search w γ) (lift w x) = lift w (op (generator w γ) x) :=
  sector (-(γ:ℂ)) (intertwines hn w)
    (mark_sector (d:=size w) (marked w) (size_zero w)) x

/-- The exact evolution stays in the shell subspace for every rate and time. -/
theorem evolves (hn : 2*k ≤ n) (w : JohnsonVertex n k) (γ t : ℝ) :
    walk (search w γ) t (start n k) = lift w (walk (generator w γ) t (input w)) := by
  rw [← uniform hn w]
  exact restricted_walk (drive hn w γ) t _

/-- The amplitude measured on the graph equals the zeroth reduced coordinate. -/
theorem measured (hn : 2*k ≤ n) (w : JohnsonVertex n k) (γ t : ℝ) :
    hit w γ t = ‖walk (generator w γ) t (input w) 0‖^2 := by
  rw [hit,evolves hn]
  exact congrArg (fun z : ℂ => ‖z‖^2)
    (singleton_at ((marked w w).mpr rfl) (size_zero w) _)

/-- The uniform input in the reduced space is normalized without approximation. -/
theorem unit_input (hn : 2*k ≤ n) (w : JohnsonVertex n k) : ‖input w‖ = 1 := by
  rw [← norm_lift hn w,input,uniform hn,start_norm (by omega)]

end Layers

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
