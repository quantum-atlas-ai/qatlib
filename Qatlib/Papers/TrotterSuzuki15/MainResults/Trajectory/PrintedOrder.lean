/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.OrderFactor
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The corrected optimized bound and its precise scope for Eq. (15)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


open SourceTermCount

/-- Rounding (14) upward never decreases the pre-ceiling length. -/
theorem count_lower {p : ℕ} (hp : 0 < p) {L B y t ε : ℝ} (hL : 0 < L) (hB : 0 ≤ B) :
    10 * eq5Bound p L B y t ε ≤ sourceNumTerms p L B y t ε := by
  rw [← sourceSegmentReal_mul_macro hp hL hB,sourceNumTerms]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by unfold sourceMacroCount; positivity)

/-- For unit time and precision, the actual recursive list already
contains at least the factor whose asymptotics are at issue. -/
theorem fixed_lower {p : ℕ} (hp : 0 < p) (M : ℕ) :
    orderFactor p M ≤ ((physical p M 1 1).length:ℝ) := by
  rw [physical_length p M (by norm_num) (by norm_num)
    (by linarith [(Nat.cast_nonneg M : 0 ≤ (M:ℝ))])]
  refine le_trans ?_ (count_lower hp (by norm_num) (by norm_num))
  have h2 : (1:ℝ) ≤ (2:ℝ)^(2+1/(p:ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have hy : (M:ℝ)^(1/(2*(p:ℝ))) ≤ ((M:ℝ)+3)^(1/(2*(p:ℝ))) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  simp only [eq5Bound,Real.one_rpow,mul_one,div_one,orderFactor]
  calc
    _ ≤ (5:ℝ)^(2*p) * ((M:ℝ)+3)^(1/(2*(p:ℝ))) := by gcongr
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right h2 (by positivity :
        0 ≤ (5:ℝ)^(2*p) * ((M:ℝ)+3)^(1/(2*(p:ℝ))))
      nlinarith only [hh, show 0 ≤ (5:ℝ)^(2*p) * ((M:ℝ)+3)^(1/(2*(p:ℝ))) by positivity]

/-- The suggested optimized asymptotic with coefficient one fails
for the explicit count chosen in (14) even at t=ε=1, uniformly in
the integer order. This does not exclude shorter implementations. -/
theorem printed_order_fails (C : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ p : ℕ, 0 < p →
      C * Real.exp (Real.sqrt (Real.log M)) < ((physical p M 1 1).length:ℝ) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (factor_obstruction C)]
    with M hm p hp
  exact (hm p hp).trans_le (fixed_lower hp M)

/-- An explicit optimized upper bound with a uniform leading
constant. The additive 100 in the multiplier covers the ceiling at
small positive durations. -/
theorem corrected_order {M : ℕ} (hM : 0 < M) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hR : 1 ≤ (M:ℝ)*t/ε) :
    ((chosen M t ε).length:ℝ) ≤
      (16000*t+100) * Real.exp (2*Real.sqrt (Real.log ((M:ℝ)*t/ε)*Real.log 5)) := by
  let p := qhoOptimalOrder M t ε
  have hp : 0 < p := by unfold p qhoOptimalOrder; omega
  let R := (M:ℝ)*t/ε
  have hyt : ε ≤ ((M:ℝ)+3)*t := by linarith [(one_le_div hε).mp hR]
  have hcost := (eq_fifteen hp hM ht hε hyt).1
  rw [shape_eq _ (by positivity) ht hε] at hcost
  have hu : orderFactor p R ≤ 25 * Real.exp (2*Real.sqrt (Real.log R * Real.log 5)) :=
    integer_upper hR
  have hm : sourceMacroCount 2 p ≤ 4 * orderFactor p R := by
    have hx := Real.one_le_rpow hR (by positivity : (0:ℝ) ≤ 1/(2*(p:ℝ)))
    rw [sourceMacroCount,orderFactor,show (2:ℝ)*2 = 4 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5)
      (show p-1 ≤ 2*p by omega)).trans (le_mul_of_one_le_right (by positivity) hx)
  refine hcost.trans ?_
  calc
    _ ≤ (640*t+4) * orderFactor p R := by unfold R at *; linarith
    _ ≤ (640*t+4) * (25 * Real.exp (2 * Real.sqrt (Real.log R * Real.log 5))) := by gcongr
    _ = _ := by unfold R; ring

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
