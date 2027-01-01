/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagDiamond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering the original evolution after a zero-sector extension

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
open Padding
variable {Ω I J : Type} {D n d m q l b a k h g : ℕ} {t ε S : ℝ}


namespace LocalSimulation

/-- Extension by zero on the unoccupied flag, for both energy and jumps. -/
def extend (R : Spec D m) : Spec (2*D) m where
  ham := sector 0 R.ham
  hermitian := by
    rw [IsHermitian,adjoint,R.hermitian.eq]
  jump j := sector 0 (R.jump j)

/-- The off-sector completion of each individual word disappears in the total operator. -/
theorem generator (R : Spec D m) (X : Operator D) :
    (extend R).generator (sector 0 X) = sector 0 (R.generator X) := by
  simp only [Spec.generator_apply,Spec.drift,extend,gram,gain_apply,
    adjoint,sector_mul,sector_smul,sector_sum,sector_add,sector_sub]

/-- The intertwining holds for every term of the semigroup series. -/
theorem powers (R : Spec D m) (X : Operator D) (k : ℕ) :
    ((extend R).generator^[k]) (sector 0 X) = sector 0 ((R.generator^[k]) X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,generator,Function.iterate_succ_apply']

/-- Evolution on the initialized sector agrees with evolution on the smaller system. -/
theorem evolution (R : Spec D m) (ht : 0 ≤ t) (X : Operator D) :
    (extend R).flow t ht (sector 0 X) = sector 0 (R.flow t ht X) := by
  let V := (includeMap 0 D).toContinuousLinearMap
  have hv := V.hasSum (lindbladSemigroup_hasSum R.model t X)
  apply (lindbladSemigroup_hasSum (extend R).model t (sector 0 X)).unique
  refine hv.congr_fun fun i => ?_
  change ((t:ℂ)^i / i.factorial) • ((extend R).generator^[i]) (sector 0 X) =
    sector 0 (((t:ℂ)^i / i.factorial) • (R.generator^[i]) X)
  rw [powers,sector_smul]

/-- No projection or postselection is needed at readout. -/
theorem readout (R : Spec D m) (ht : 0 ≤ t) :
    (decode ((extend R).channel t ht)).map = R.flow t ht := by
  ext X : 1
  change (leave D).map ((extend R).flow t ht ((enter D).map X)) = _
  rw [enter_apply,evolution,leave_sector]

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
