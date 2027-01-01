/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Degenerate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The author's bounded-generator comparison in note [25]
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


open SourceTermCount

/-- A uniform profile on all input vectors of norm at most one,
using only the unit-norm premise from the author's note [25]. -/
theorem bounded_profile (hs : List (Matrix I I ℂ)) (v : Space I)
    (hskew : ∀ X ∈ hs, Xᴴ = -X) (hm : ∀ X ∈ hs, ‖X‖ ≤ 1)
    (hn : ‖v‖ ≤ 1) (t : ℝ) (j : ℕ) : beta hs v t j ≤ (2:ℝ)^j * 1 := by
  refine Profile.beta_le (b := fun n => (2:ℝ)^n * 1) ?_ j (by positivity)
  intro s _ B hb w hw
  have he : ‖orbit hs.sum v s‖ ≤ 1 := (contract v
    (general_trotter_exp_unitary _ _ (SourceMainTheorem.source_sum_antiHermitian hs hskew))).trans hn
  refine (norm_state _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans ?_)
  have hh := nested_bound w B (M := 1) fun Y hy => hm Y (hw Y hy)
  rw [mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hm _ hb) (by positivity))

/-- The L-dependent scale in note [25], independent of any chosen
Lie basis or its structure constants. -/
def boundedScale (p : ℕ) (L : ℝ) := (5:ℝ)^(2*p) * L^(2+1/(p:ℝ))

/-- A single additional block fits within twice the bounded scale. -/
theorem macro_scale (p : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    sourceMacroCount L p ≤ 2 * boundedScale p L := by
  rw [sourceMacroCount,boundedScale,mul_assoc,mul_comm L]
  have hl : L ≤ L^(2+1/(p:ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le hL
      (show 1 ≤ 2+1/(p:ℝ) by linarith [(show (0:ℝ) ≤ 1/(p:ℝ) by positivity)])
    simpa using h
  have hL' : 0 < L := by linarith
  have h5 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) (show p-1 ≤ 2*p by omega)
  gcongr

/-- The real-power dependence on t and ε can be absorbed into a
constant uniform over all positive orders and all list lengths. -/
theorem bounded_cost {p : ℕ} (hp : 0 < p) {L t η : ℝ}
    (hL : 1 ≤ L) (ht : 0 < t) (he : 0 < η) (het : η ≤ t) :
    sourceNumTerms p L 2 1 t η ≤ (20*t*(t/η)+2) * boundedScale p L := by
  have hL' : 0 < L := by linarith
  have h := cost_rounded hp hL' (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 1) ht.le he
  have hc : eq5Bound p L 2 1 t η =
      2*t*(t/η)^(1/(2*(p:ℝ))) * boundedScale p L := by
    rw [eq5Bound,boundedScale,Real.one_rpow,Real.rpow_add ht,Real.rpow_one,
      Real.div_rpow ht.le he.le]
    ring
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hr : (t/η)^(1/(2*(p:ℝ))) ≤ t/η := by
    have hh := Real.rpow_le_rpow_of_exponent_le ((one_le_div he).mpr het)
      (show 1/(2*(p:ℝ)) ≤ 1 from (div_le_one₀ (by positivity)).mpr (by linarith))
    simpa using hh
  have hb : 0 ≤ boundedScale p L := by unfold boundedScale; positivity
  rw [hc] at h
  refine h.trans ?_
  calc
    _ ≤ 10*(2*t*(t/η) * boundedScale p L) + 2*boundedScale p L :=
      add_le_add (by gcongr) (macro_scale p hL)
    _ = _ := by ring

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
