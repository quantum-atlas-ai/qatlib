/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalRows
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalMesh
public import Qatlib.Papers.LindbladSim16.MainResults.FlowPerturbation.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Aggregating the spectral errors with the public operator budgets

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.SlotDevice (Input)
open Padding
variable {Ω I J : Type} {D n d m q l b a k h g : ℕ} {t ε S : ℝ}


namespace LocalSimulation

variable {M : Option (Fin m) → ℝ} {T : Family Ω D m d}
variable (v : Fin D ≃ Reg n) (l : ℕ) (P : Bound M T) (ω : Ω)


/-- The operator error uses the same public bound as the reversible value format. -/
theorem row_error (T : Family Ω D m d) (j : Option (Fin m)) (M : ℝ) (hp : 0 < M) :
    ‖DyadicValue.matrix M l (T ω j).matrix - (T ω j).matrix‖ ≤ relative d l * M :=
  (TwoSides.precision hp l (TwoSides.from_slots (T ω j).slots)).trans_eq
    (by rw [relative,DyadicValue.step]; ring)

theorem energy_error :
    ‖(rounded l P ω).ham - (target P ω).ham‖ ≤ relative d l * M none :=
  row_error l ω T none _ (P.pos _)

/-- Each jump contributes an error linear in the mesh and quadratic in its public norm. -/
theorem jump_error (hl : relative d l ≤ 1) (i : Fin m) :
    FlowPerturbation.term ((rounded l P ω).jump i) ((target P ω).jump i) ≤
      3*relative d l*M (some i)^2 := by
  let A := (rounded l P ω).jump i
  let B := (target P ω).jump i
  have he : ‖A-B‖ ≤ relative d l*M (some i) :=
    row_error l ω T (some i) _ (P.pos _)
  have hn : ‖B‖ ≤ M (some i) := P.bound ω (some i)
  have hm := P.pos (some i)
  have h₀ : ‖A-B‖ ≤ M (some i) := he.trans (mul_le_of_le_one_left hm.le hl)
  have h₁ : ‖A‖ + ‖B‖ ≤ 3*M (some i) := by
    linarith only [hn,h₀,norm_sub_norm_le A B]
  exact (mul_le_mul h₁ he (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The physical budget multiplies the relative error, including all m jumps. -/
theorem total_distance (hl : relative d l ≤ 1) :
    FlowPerturbation.distance (rounded l P ω) (target P ω) ≤ 6*relative d l*budget M := by
  have hj := Finset.sum_le_sum (s:=Finset.univ) fun i _ => jump_error l P ω hl i
  rw [←Finset.mul_sum] at hj
  unfold FlowPerturbation.distance FlowPerturbation.jumps budget
  linarith only [hj,energy_error l P ω,mul_nonneg (relative_nonneg d l) (P.pos none).le]

/-- The error resulting from the finite-valued queries is at most ε/2. -/
theorem flow_error (ht : 0 ≤ t) (he : 0 < ε) :
    let l := depth d (t*budget M) ε
    finiteDiamondNorm ((rounded l P ω).flow t ht - (target P ω).flow t ht) ≤
      ENNReal.ofReal (ε/2) := by
  intro l
  refine (FlowPerturbation.flow_diamond _ _ ht).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left (total_distance l P ω (small _ _ _)) ht).trans ?_
  exact (show t * (6*relative d l * budget M) =
    t*budget M * (6*relative d l) by ring).trans_le (allocation d (t*budget M) he)

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
