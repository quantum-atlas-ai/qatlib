/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Rates
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Distance
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Energy
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Exchange
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Scale
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Marked evolution on the entire Johnson graph

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n k d : ℕ} {v w : JohnsonVertex n k} {t γ E β δ ε a b : ℝ}

/-- States have one complex coordinate per actual subset. -/
abbrev Vec (n k : ℕ) := EuclideanSpace ℂ (JohnsonVertex n k)

/-- Degree in the one-exchange graph. -/
def valency (n k : ℕ) : ℝ := k*((n:ℝ)-k)

/-- The off-diagonal, unweighted adjacency matrix of the original graph. -/
def links (n k : ℕ) : Matrix (JohnsonVertex n k) (JohnsonVertex n k) ℂ :=
  Matrix.of fun v w => if exchangeDistance v w = 1 then 1 else 0

/-- Both arguments of the exchange distance play symmetric roles. -/
theorem reverse (v w : JohnsonVertex n k) : exchangeDistance v w = exchangeDistance w v := by
  rw [← (distance v w).2,← (distance w v).2,SimpleGraph.dist_comm]

/-- The adjacency used in the Hamiltonian tests actual graph adjacency. -/
theorem adjacent (v w : JohnsonVertex n k) :
    links n k v w = 1 ↔ (johnsonGraph n k).Adj v w := by
  change (if exchangeDistance v w = 1 then (1:ℂ) else 0) = 1 ↔ exchangeDistance v w = 1
  simp

/-- The physical adjacency is Hermitian. -/
theorem links_hermitian (n k : ℕ) : (links n k).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro v w
  simp [links,reverse w v]

/-- Real amplitudes specified by distance from an arbitrary mark. -/
def profile (w : JohnsonVertex n k) (f : ℕ → ℝ) : Vec n k :=
  WithLp.toLp 2 fun v => (f (exchangeDistance v w) : ℂ)

/-- The real radial sum yields the exact complex action. -/
theorem act (v w : JohnsonVertex n k) (f : ℕ → ℝ) :
    op (links n k) (profile w f) v = (radial v w f:ℂ) := by
  rw [at_vertex, Matrix.mulVec, dotProduct, radial, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : exchangeDistance v x = 1
  · simp only [links,of_apply,h,ite_true,one_mul]
    rfl
  simp [links,h]

/-- Every vertex has the same degree, independent of the mark. -/
theorem degree (hn : 2*k ≤ n) (v w : JohnsonVertex n k) :
    radial v w (fun _ => 1) = valency n k := by
  rw [row hn, valency]
  ring

/-- Equation (3), with the rank-one oracle and an arbitrary marked subset. -/
def search (w : JohnsonVertex n k) (γ : ℝ) :=
  (-(γ:ℂ)) • links n k - mark w

/-- The marked walk has a Hermitian generator for every real rate. -/
theorem hermitian (w : JohnsonVertex n k) (γ : ℝ) : (search w γ).IsHermitian := by
  have h : IsSelfAdjoint (-(γ:ℂ)) := by simp [IsSelfAdjoint,RCLike.star_def]
  exact ((links_hermitian n k).smul h).sub (mark_hermitian w)

/-- Separate out the common energy of the regular adjacency walk. -/
def refEnergy (n k : ℕ) (γ : ℝ) := -γ * valency n k

/-- Removing the common energy gives exactly the positive graph Laplacian
times the walking rate, minus the marked projector. -/
theorem laplacian (w : JohnsonVertex n k) (γ : ℝ) :
    shifted (search w γ) (refEnergy n k γ) =
      (γ:ℂ) • ((valency n k:ℂ) • (1 : Matrix (JohnsonVertex n k) (JohnsonVertex n k) ℂ) - links n k) - mark w := by
  rw [shifted,search,refEnergy,Complex.ofReal_mul,Complex.ofReal_neg]
  module

/-- Equation (1) on the full vertex set. -/
def start (n k : ℕ) : Vec n k := WithLp.toLp 2 fun _ => (ρ (n.choose k):ℂ)

/-- The Born probability of observing the actual mark after evolution (4). -/
def hit (w : JohnsonVertex n k) (γ t : ℝ) :=
  ‖walk (search w γ) t (start n k) w‖^2

/-- Switching from the adjacency form to the regular Laplacian form
does not alter the measured probability. -/
theorem laplacian_result (w : JohnsonVertex n k) (γ t : ℝ) :
    ‖walk ((γ:ℂ) • ((valency n k:ℂ) • (1 : Matrix (JohnsonVertex n k) (JohnsonVertex n k) ℂ) -
      links n k) - mark w) t (start n k) w‖^2 = hit w γ t := by
  rw [← laplacian,hit,shift_phase (search w γ) (refEnergy n k γ),PiLp.smul_apply,
    norm_smul,phase_norm,one_mul]

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
