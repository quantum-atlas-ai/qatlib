/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentObstruction

@[expose] public section

/-!
# Failure of the proposed uniform iteration budgets under centering alone

The parameters in Eqs. (16), (26)–(28) are fixed once the model is fixed.
The witnesses vary only the number of interactions or the target accuracy.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- The physical strength entering Eq. (16) for the sole collision. -/
def strength : Fin 1 → ℝ := fun _ => gamma ‖generator.ham‖ ‖pauliZ‖ ‖coupling‖

/-- Joint failure of Eqs. (16) and (28), even allowing arbitrary fixed constants. -/
theorem budget_failure (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧
      C * theorem2Budget (by decide) generator strength (1 / 16) n < error n ∧
      C * secondBudget generator.ham generator 1 n (1 / 16) < truncatedError n := by
  let a := C * theorem2Budget (by decide) generator strength (1 / 16) 1
  let b := C * secondBudget generator.ham generator 1 1 (1 / 16)
  obtain ⟨n,hn,h1,h2⟩ := exceeds (max a b) N
  refine ⟨n,hn,lt_of_le_of_lt ?_ h1,lt_of_le_of_lt ?_ h2⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left a b) (Nat.cast_nonneg n))
    unfold a theorem2Budget
    exact le_of_eq (by ring)
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right a b) (Nat.cast_nonneg n))
    unfold b secondBudget
    push_cast
    exact le_of_eq (by ring)

private theorem small_accuracy (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∀ n : ℕ, 0 < n → error n ≤ ε → A / ε < n := by
  let ε := min (δ / 2) (1 / (65536 * (|A| + 1)))
  have hp : 0 < ε := by unfold ε; positivity
  have hle : ε ≤ δ / 2 := min_le_left _ _
  refine ⟨ε,hp,by linarith,?_⟩
  intro n hn he
  have h := (le_div_iff₀ (show 0 < 65536 * (|A| + 1) by positivity)).mp
    (show ε ≤ 1 / (65536 * (|A| + 1)) from min_le_right _ _)
  rw [div_lt_iff₀ hp]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 65536 * ε by positivity)
  have hx : 65536 * ε * A < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self A) hp.le]
  exact hx.trans_le (by linarith [steps_required n hn he])

/-- No choice of fixed big-O multiplier in Corollary 2.1 covers small errors.
Here `m = 1`, so the full map count equals the iteration count. -/
theorem iteration_budget_failure (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∀ n : ℕ, 0 < n → error n ≤ ε →
      C * iterBudget (by decide) generator strength (1 / 16) ε < n ∧
      C * mapBudget (by decide) generator strength (1 / 16) ε < n := by
  obtain ⟨ε,hp,hd,h⟩ := small_accuracy
    (C * iterBudget (by decide) generator strength (1 / 16) 1) hδ
  refine ⟨ε,hp,hd,?_⟩
  intro n hn he
  constructor
  · convert h n hn he using 1
    unfold iterBudget
    ring
  · convert h n hn he using 1
    unfold mapBudget iterBudget
    push_cast
    ring

end Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
