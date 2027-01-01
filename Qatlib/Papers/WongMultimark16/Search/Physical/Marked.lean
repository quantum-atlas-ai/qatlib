/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Kets
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Exchange
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A marked set in the full vertex Hilbert space

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y : EuclideanSpace ℂ V}
variable {a b c E t γ δ ε : ℝ} {H : Matrix V V ℂ}

/-- The membership indicator of the marked set. -/
def flag (F : Finset V) (v : V) : ℂ := if v ∈ F then 1 else 0

/-- Orthogonal projection onto all the marked coordinates. -/
def oracle (F : Finset V) : Matrix V V ℂ := diagonal (flag F)

/-- Total probability of observing any of the accepted vertices. -/
def chance (F : Finset V) (x : EuclideanSpace ℂ V) : ℝ := ∑ v ∈ F, ‖x v‖^2

/-- Read the action of the oracle on one vertex. -/
theorem oracle_at (F : Finset V) (x : EuclideanSpace ℂ V) (v : V) :
    op (oracle F) x v = if v ∈ F then x v else 0 := by
  rw [at_vertex,oracle,mulVec_diagonal]
  simp [flag,ite_mul]

omit [Fintype V] in
/-- The marked potential is Hermitian. -/
theorem oracle_hermitian (F : Finset V) : (oracle F).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro u v
  by_cases he : u = v
  · subst v
    simp [oracle,flag]
  simp [oracle,he,Ne.symm he]

/-- Reading the whole marked event equals the squared norm of the projection. -/
theorem chance_eq (F : Finset V) (x : EuclideanSpace ℂ V) :
    chance F x = ‖op (oracle F) x‖^2 := by
  rw [chance,EuclideanSpace.norm_sq_eq]
  simp only [oracle_at,apply_ite norm,norm_zero,ite_pow,show (0:ℝ)^2=0 from by norm_num]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

/-- The projector cannot increase vector norm. -/
theorem contract (F : Finset V) (x : EuclideanSpace ℂ V) : ‖op (oracle F) x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← chance_eq,chance,EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)

/-- Every normalized output has probability at most one. -/
theorem chance_le (F : Finset V) (hx : ‖x‖ = 1) : chance F x ≤ 1 := by
  rw [chance_eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((contract F x).trans_eq hx) 2).trans_eq (one_pow 2)

/-- A global phase changes no measured probabilities. -/
theorem chance_phase (F : Finset V) (x : EuclideanSpace ℂ V) {z : ℂ} (hz : ‖z‖ = 1) :
    chance F (z • x) = chance F x := by
  rw [chance_eq,chance_eq,map_smul,norm_smul,hz,one_mul]

/-- Convert a bound on the whole state into the error for the marked event. -/
theorem chance_error (F : Finset V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : ‖x-y‖ ≤ ε) : |chance F x - chance F y| ≤ 2*ε := by
  have hd := abs_norm_sub_norm_le (op (oracle F) x) (op (oracle F) y)
  rw [← map_sub] at hd
  have hp := hd.trans ((contract F _).trans he)
  rw [chance_eq,chance_eq,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith [contract F x,contract F y]) hp (abs_nonneg _) (by norm_num)

end Qatlib.Papers.WongMultimark16.Search.Physical
