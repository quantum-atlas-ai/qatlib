/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.LieSchedule

@[expose] public section

/-!
# Continuous and rounded counts in the first-order schedule

Eq. (63) sums over all ordered system pairs. The word uses each pair once
in the local error estimate. The final charge includes every bath label,
every pass and the minimum positive number of segments.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TrotterFormula.LieStrang

variable {D L m n : ℕ}

/-- Scalar contribution of one label to the maximum in Eq. (63). -/
def firstDisplay (commHI commEI commH0 t ε ν m : ℝ) :=
    Real.sqrt ν * t ^ (3 / 2 : ℝ) / (2 * ε) * (commHI + m * commEI) +
    ν * t ^ 2 / (2 * m * ε) * commH0

/-- All ordered pairs of system summands, including the diagonal. -/
def fullPairs (H : Fin L → Operator D) :=
  ∑ i, ∑ j, ‖pfComm (H i) (H j)‖

theorem ordered_pairs (H : Fin L → Operator D) : fullPairs H = 2 * systemCost H := by
  let f := fun i j : Fin L => if i < j then ‖pfComm (H i) (H j)‖ else 0
  have h (i j : Fin L) : ‖pfComm (H i) (H j)‖ = f i j + f j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [f,hij,hij.not_gt]
    · simp [f,pfComm]
    · simp [f,hji,hji.not_gt,pfComm,norm_sub_rev (H j * H i) (H i * H j)]
  unfold fullPairs
  simp only [h,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i), two_mul]
  rfl

theorem charge_identity (hm : 0 < m) (hn : 0 < n) (H : Fin L → Operator D)
    (V : Operator D) (ω : ℝ) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    let τ := t / n
    n * (τ ^ 2 * commCost (family m H V ω τ) / tolerance m n ε) =
      4 * Real.sqrt n * t ^ (3 / 2 : ℝ) / ε * (couplingCost H V + m * bathCost V ω) +
      2 * t ^ 2 / (m * ε) * fullPairs H := by
  intro τ
  have ht' : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
    rw [show (3 / 2 : ℝ) = 1 + 1/2 by norm_num,Real.rpow_add ht,Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [family_cost, ht', ordered_pairs, tolerance, Nat.cast_mul]
  unfold τ
  rw [Real.sqrt_div ht.le]
  field_simp
  linear_combination -(4 * Real.sqrt n * m * (couplingCost H V + m * bathCost V ω)) *
    Real.sq_sqrt ht.le

theorem rounded_label (hm : 0 < m) (hn : 0 < n) (H : Fin L → Operator D)
    (V : Operator D) (ω : ℝ) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    let τ := t / n
    n * (segments (family m H V ω τ) τ (tolerance m n ε) : ℝ) ≤
      n + 8 * firstDisplay (couplingCost H V) (bathCost V ω) (fullPairs H) t ε n m := by
  intro τ
  refine (mul_le_mul_of_nonneg_left
    (segments_bounds _ _ (tolerance_pos hm hn he)).2.2 (Nat.cast_nonneg n)).trans ?_
  rw [mul_add,mul_one]
  have h := charge_identity hm hn H V ω ht he
  dsimp only at h
  unfold τ
  rw [h,firstDisplay]
  have hs : 0 ≤ fullPairs H := by unfold fullPairs; positivity
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hu := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 4 * n by linarith)
    (show 0 ≤ t^2 / ((m : ℝ)*ε) * fullPairs H by positivity)
  field_simp at hu ⊢
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
