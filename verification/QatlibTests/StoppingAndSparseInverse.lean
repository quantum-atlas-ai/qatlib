/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ExactSimon97.MainResults.CertifiedStopping
import Qatlib.Papers.PrecondQLSA13.MainResults.SparseInverseSolve
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Prod

/-!
# Consumer checks for rank-free stopping and sparse inverse iteration

The Boolean oracle hides a line in two dimensions. The sparse inverse fixture
has off-diagonal entries, so a single iteration leaves a nonzero residual.
-/

set_option autoImplicit false

open Qatlib.Papers.ExactSimon97.CertifiedStopping
open Qatlib.Papers.PrecondQLSA13.SparseInverseSolve
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Concepts.WalkFind.UniformThree
open Qatlib.Foundations.PureStateMath
open scoped BigOperators Classical

/-- The oracle returns the first bit and hides the second coordinate. -/
private def firstBit (v : BooleanVec 2) : ZMod 2 := v 0

/-- A zero row followed by a row extracting the first bit. -/
private def observations : List (Reg 2) := [fun _ => false, fun i => decide (i = 0)]

/-- The subgroup of vectors whose first coordinate vanishes. -/
private def hiddenLine : AddSubgroup (BooleanVec 2) :=
  AddMonoidHom.ker
    { toFun := firstBit
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-- Comparing the measured first bits is equivalent to testing their difference. -/
private theorem firstBit_hides_line : HidesSubgroup firstBit hiddenLine := by
  intro x y
  change x 0 = y 0 ↔ x 0 - y 0 = 0
  exact sub_eq_zero.symm

/-- The zero row alone is insufficient to certify the hidden line. -/
example : certifiedStop firstBit (observations.take 1) = none := by decide

/-- The second sample triggers the first successful check and returns a one-vector basis. -/
example : certifiedStop firstBit observations = some 2 ∧
    (candidateBasis observations).length = 1 ∧ verificationQueries observations 2 = 8 := by
  decide

/-- A later sample leaves the already certified stopping time unchanged. -/
example : certifiedStop firstBit (observations ++ [fun _ => false]) = some 2 :=
  certifiedStop_append firstBit observations [fun _ => false] (by decide)

/-- A supported observed row recovers exactly the hidden line, of cardinality two. -/
example : booleanRowsSpan (candidateBasis observations) = hiddenLine ∧
    Fintype.card hiddenLine = 2 := by
  classical
  have hs : ∀ row ∈ observations, regBooleanEquiv 2 row ∈ booleanOrthogonal hiddenLine := by
    intro row hrow
    simp only [observations, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rw [mem_booleanOrthogonal]
    intro x
    have hx : (x : BooleanVec 2) 0 = 0 := x.property
    rcases hrow with rfl | rfl
    · simp [booleanDot, regBooleanEquiv_apply, boolZModEquiv_false]
    · simp [booleanDot, Fin.sum_univ_two, regBooleanEquiv_apply, hx,
        boolZModEquiv_false]
  simpa only [show (candidateBasis observations).length = 1 by decide, pow_one] using
    certified_rank_recovery firstBit hiddenLine firstBit_hides_line observations hs (by decide)

/-- A sparse two-by-two system with diagonal entries two and off-diagonal entries one. -/
private def system {𝕜 : Type} [Field 𝕜] : SparseMap 𝕜 (𝕜 × 𝕜) :=
  ⟨Bool, [false, true], fun cross =>
    if cross then (LinearMap.snd 𝕜 𝕜 𝕜).prod (LinearMap.fst 𝕜 𝕜 𝕜)
    else (2 : 𝕜) • LinearMap.id⟩

/-- Read the diagonal approximate inverse of the coupled system. -/
private def preconditioner {𝕜 : Type} [Field 𝕜] : SparseMap 𝕜 (𝕜 × 𝕜) :=
  diagonalSPAI [false, true]
    (fun i => if i then (0 : 𝕜 × 𝕜 →ₗ[𝕜] 𝕜).prod (LinearMap.snd 𝕜 𝕜 𝕜)
      else (LinearMap.fst 𝕜 𝕜 𝕜).prod 0)
    (fun i j => if i = j then 2 else 1)

/-- The computed diagonal coefficient improves the residual over the identity preconditioner. -/
example :
    (∑ j : Bool, (diagonalCoefficient (fun i : Bool => if i then 1 else (2 : ℝ)) false *
      (if j then 1 else 2) - if j = false then 1 else 0) ^ 2) ≤
      ∑ j : Bool, ((1 : ℝ) * (if j then 1 else 2) - if j = false then 1 else 0) ^ 2 :=
  diagonal_coefficient_minimizes (fun i : Bool => if i then 1 else 2)
    false (by norm_num [Fintype.sum_bool]) 1

/-- The first exact rational iteration reads four matrix entries and two diagonal
preconditioner coefficients, and leaves a nonzero residual. -/
example :
    let entry := fun i j : Bool => if i = j then (2 : ℚ) else 1
    let a := matrixEntryMap [(false, false), (false, true), (true, false), (true, true)] entry
    let m := diagonalSPAI [false, true] (fun i =>
      (LinearMap.single ℚ (fun _ : Bool => ℚ) i).comp (LinearMap.proj i)) entry
    let result := solve a m (fun i => if i then 1 else 2) 1
    (result.1 false, result.1 true, result.2) = (4/5, 2/5, 6) := by
  simp only [solve, SparseMap.apply, matrixEntryMap, diagonalSPAI, diagonalCoefficient,
    Fintype.sum_bool, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    LinearMap.comp_apply, LinearMap.single_apply, LinearMap.proj_apply, LinearMap.smul_apply,
    Pi.zero_apply, Pi.sub_apply]
  norm_num [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]

/-- The concrete sparse approximate inverse is contractive in the product norm. -/
private theorem fixture_contracts (v : ℝ × ℝ) :
    ‖v - preconditioner.linear (system.linear v)‖ ≤ (3/5 : ℝ) * ‖v‖ := by
  have h₁ : |v.1| ≤ ‖v‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have h₂ : |v.2| ≤ ‖v‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hres : v - preconditioner.linear (system.linear v) =
      ((1/5 : ℝ) * v.1 + (-2/5 : ℝ) * v.2, (-2/5 : ℝ) * v.1 + (1/5 : ℝ) * v.2) := by
    apply Prod.ext <;> simp [preconditioner, diagonalSPAI, diagonalCoefficient, system,
      SparseMap.linear] <;> ring
  rw [hres, Prod.norm_def]
  apply max_le
  · simp only [Real.norm_eq_abs]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul]
    norm_num
    linarith
  · simp only [Real.norm_eq_abs]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul]
    norm_num
    linarith

/-- Four iterations of the coupled system give a unit vector with the explicit
state error bound and at most sixteen sparse reads. -/
example :
    ‖unitVector (solve system preconditioner ((2, 1) : ℝ × ℝ) 4).1‖ = 1 ∧
    ‖unitVector (solve system preconditioner ((2, 1) : ℝ × ℝ) 4).1 -
      unitVector ((1, 0) : ℝ × ℝ)‖ ≤ 2 * (3/5 : ℝ)^4 ∧
    (solve system preconditioner ((2, 1) : ℝ × ℝ) 4).2 ≤ 16 := by
  exact state_error_and_query_cost system preconditioner (2, 1) (1, 0)
    (3/5) (by norm_num)
    (by apply Prod.ext <;>
        simp only [SparseMap.linear, system, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, LinearMap.add_apply] <;>
        norm_num)
    (by norm_num [Prod.norm_def, Real.norm_eq_abs]) fixture_contracts
    4 2 2 (by norm_num) (by decide) (by decide)

#print axioms born_stop_recovers_rank
#print axioms born_stop_tail_le
#print axioms stopping_cost_le
#print axioms diagonal_coefficient_excess
#print axioms diagonal_coefficient_minimizes
#print axioms state_error_and_query_cost
