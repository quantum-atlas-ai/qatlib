/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalBudget
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm

@[expose] public section

/-!
# Linking the thermal estimate to the strength convention of Eq. (16)

For one interaction per pass a dimension-free constant suffices when the
strength is at least one. For arbitrary strengths the lower powers are
retained explicitly.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D : ℕ}

theorem free_norm (H : Operator D) (ω : ℝ) :
    ‖free H ω‖ ≤ ‖H‖ + ‖energy ω‖ := by
  unfold free
  refine (norm_add_le _ _).trans ?_
  rw [l2_norm_kronecker, l2_norm_kronecker]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (l2_norm_unitary_le_one (one_mem _)))
    (mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one (one_mem _)))

/-- Physical strength parameter following Eq. (22). -/
def strength (H V : Operator D) (ω : ℝ) := gamma ‖H‖ ‖energy ω‖ ‖interaction V‖

theorem physical_tail (H V : Operator D) (ω : ℝ) :
    tailRate H V ω ≤ 54 * strength H V ω ^ 4 + 72 * strength H V ω ^ 3 := by
  let g := strength H V ω
  have hh : ‖H‖ ≤ g := le_max_left _ _
  have he : ‖energy ω‖ ≤ g := le_trans (le_max_left _ _) (le_max_right _ _)
  have hi : ‖interaction V‖ ≤ g := le_trans (le_max_right _ _) (le_max_right _ _)
  have hg := (norm_nonneg H).trans hh
  have hf : ‖free H ω‖ ≤ 2 * g := by linarith [free_norm H ω]
  have hk : size H V ω 1 ≤ 6 * g := by unfold size; rw [abs_one]; linarith
  have hn := size_nonneg H V ω 1
  refine (add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ hn hk 4)
    (by norm_num : (0 : ℝ) ≤ 24)) (mul_le_mul hf (pow_le_pow_left₀ hn hk 2)
      (sq_nonneg _) (by positivity))).trans ?_
  unfold g
  exact le_of_eq (by ring)

theorem single_coefficient (G : GKSL D) (V : Fin 1 → Operator D) (ω : Fin 1 → ℝ)
    (hg : 1 ≤ strength G.ham (V 0) (ω 0)) :
    cost (by decide) G V ω ≤
      128 * (lindbladOneNorm G ^ 2 + strength G.ham (V 0) (ω 0) ^ 4) := by
  let g := strength G.ham (V 0) (ω 0)
  have h : maxTail (by decide) G.ham V ω ≤ tailRate G.ham (V 0) (ω 0) := by
    unfold maxTail peak
    apply Finset.sup'_le
    intro i _
    rw [Subsingleton.elim i 0]
    simp [share]
  unfold cost coefficient passCost bend
  simp only [Nat.cast_one, one_mul, sub_self, zero_div, zero_mul, add_zero, div_one]
  have hc : ‖G.ham‖ ≤ g := le_max_left _ _
  have h₁ : ‖G.ham‖ ^ 2 ≤ g ^ 4 := (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans
    (pow_le_pow_right₀ hg (by decide))
  have h₂ : g ^ 3 ≤ g ^ 4 := pow_le_pow_right₀ hg (by decide)
  unfold g at h₁ h₂
  linarith [physical_tail G.ham (V 0) (ω 0), sq_nonneg (lindbladOneNorm G)]

/-- A concrete regime of Eq. (16), using the original budget function. -/
theorem single_full {G : GKSL D} {V : Fin 1 → Operator D} {p : Fin 1 → ℝ}
    (h : Matches G V p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Fin 1 → ℝ) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (hs : t / n ≤ 1)
    (hg : 1 ≤ strength G.ham (V 0) (ω 0)) :
    correspondenceError G (baths G.ham V ω t n) (fun i => state (p i)) t n ≤
      128 * theorem2Budget (by decide) G (fun i => strength G.ham (V i) (ω i)) t n := by
  have he : strength G.ham (V 0) (ω 0) ^ 4 ≤
      maxGamma4 (by decide) (fun i => strength G.ham (V i) (ω i)) :=
    Finset.le_sup' (fun i => strength G.ham (V i) (ω i) ^ 4) (Finset.mem_univ 0)
  refine (limiting_bounds (by decide) h hp ω hn ht hs).1.trans
    ((mul_le_mul_of_nonneg_left (single_coefficient G V ω hg) (by positivity)).trans ?_)
  rw [theorem2Budget, Nat.cast_one, one_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl he) (by positivity)) (by norm_num)

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
