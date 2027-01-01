/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.ActiveState
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Expansion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A source boundary at the intermediate inequality preceding Eq. (13)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


namespace Rotation

/-- In the active-only reading of the height, y is β₁. It takes the
value 1/√2 along this entire exact orbit. -/
theorem active_max {t : ℝ} (ht : 0 ≤ t) :
    beta active input t 0 = ‖seed‖⁻¹ := by
  obtain ⟨w,⟨hw,hm⟩,s,_,he⟩ := mem_iUnion₂.mp
    (beta_attained active input 0 (by decide) ht)
  cases w with
  | nil => simp at hw
  | cons X xs =>
    have hx : X ∈ active := hm _ List.mem_cons_self
    have hnil := List.length_eq_zero_iff.mp (Nat.succ.inj hw)
    subst xs
    exact he.symm.trans (active_action s X hx)

/-- The larger closing-family maximum is exactly one. -/
theorem full_max {t : ℝ} (ht : 0 ≤ t) :
    heightMax active family input t = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i,s,_,he⟩ := heightMax_attained active family input ht
    rw [← he]
    have hA := active_action s A (by simp [active])
    have hB := active_action s B (by simp [active])
    have hle : ‖seed‖⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ seed_gt).le
    fin_cases i
    · exact hA.trans_le hle
    · exact hB.trans_le hle
    change ‖onState (orbit active.sum input s) C‖ ≤ 1
    rw [orbit_fixed,closing_action]
  have h := heightMax_bound active family input t 0 ⟨le_rfl,ht⟩ 2
  rw [orbit_fixed] at h
  exact closing_action.symm.trans_le h

/-- A bracket appearing inside the range of (4) for p = 1
returns the negative of the closing generator. -/
theorem triple : pfNestedCommList [B,A,A,A] = -C := by
  change pfComm A (pfComm A (pfComm A B)) = -C
  rw [comm_AB,comm_AC,← comm_AB,pfComm,pfComm,Matrix.mul_neg,
    Matrix.neg_mul,neg_sub_neg,neg_sub]

/-- At subscript four the sampled maximum reaches one. -/
theorem fourth {t : ℝ} (ht : 0 ≤ t) : beta active input t 3 = 1 := by
  have hu := relations.beta_le input ht 3
  rw [row_max,full_max ht,one_pow,one_mul] at hu
  refine le_antisymm hu ?_
  have hb := beta_profile active input t 0 ⟨le_rfl,ht⟩ B (by simp [active])
    [A,A,A] (by simp [active])
  rw [orbit_fixed,triple,map_neg,norm_neg,closing_action] at hb
  exact hb

/-- Counterexample to the intermediate bound β_{j+1} ≤ β^j y before
Eq. (13) if the maximum y ranges only over the active summands.
The family is a genuine three-dimensional skew-Hermitian basis for
its span. This conclusion concerns the profile estimate alone. -/
theorem active_only_fails {t : ℝ} (ht : 0 ≤ t) :
    Relations active family structureRows ∧ LinearIndependent ℝ family ∧
      (∀ i, (family i)ᴴ = -family i) ∧ ‖input‖ = 1 ∧
      (rowMax structureRows)^3 * beta active input t 0 < beta active input t 3 := by
  refine ⟨relations,independent,skew,normalized,?_⟩
  rw [active_max ht,fourth ht,row_max,one_pow,one_mul]
  exact inv_lt_one_of_one_lt₀ seed_gt

end Rotation

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
