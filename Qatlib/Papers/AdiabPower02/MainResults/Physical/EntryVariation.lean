/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CornerGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlling ordered levels of continuous real symmetric paths

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}
open Crossing
variable {V : Type} [Fintype V] {A B : Matrix V V ℝ}


namespace Erasure

/-- An entrywise upper bound on the discrepancy of two quadratic forms. -/
def variation (A B : Matrix V V ℝ) := ∑ i, ∑ j, |A i j - B i j|

/-- Comparing real forms with the entrywise absolute sum requires no eigenbasis choice. -/
theorem compare_forms (A B : Matrix V V ℝ) (x : V → ℝ) :
    qform A x ≤ qform B x + variation A B * (x ⬝ᵥ x) := by
  have sub (i : V) : x i * x i ≤ x ⬝ᵥ x :=
    Finset.single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [add_comm, ← sub_le_iff_le_add]
  simp only [variation, Finset.sum_mul]
  conv_lhs => simp only [qform, dotProduct, mulVec_apply_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [show x i * (A i j * x j) - x i * (B i j * x j) =
    (A i j - B i j) * (x i * x j) by ring]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (abs_nonneg _)
  constructor <;> nlinarith [sub i, sub j, sq_nonneg (x i+x j), sq_nonneg (x i-x j)]

/-- The sum of the first two levels is continuous even at a level crossing. -/
theorem continuous_sum [DecidableEq V] [Nontrivial V] {L : ℝ → Matrix V V ℝ}
    (h : ∀ t, (L t).IsHermitian) {S : Set ℝ}
    (hc : ∀ i j, ContinuousOn (fun t => L t i j) S) :
    ContinuousOn (fun t => low (h t) + second (h t)) S := by
  have bound (s t : ℝ) : low (h s) + second (h s) ≤
      low (h t) + second (h t) + 2 * variation (L s) (L t) := by
    linarith [low_compare (h s) (h t) _ (compare_forms _ _),
      second_compare (h s) (h t) _ (compare_forms _ _)]
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have he : ContinuousOn (fun s => 2 * variation (L s) (L t)) S := by
    unfold variation
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => ((hc i j).sub continuousOn_const).abs)
  have hl := he t ht
  rw [ContinuousWithinAt] at hl
  have hz : 2 * variation (L t) (L t) = 0 := by simp [variation]
  rw [hz] at hl
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) hl
  have eq : variation (L t) (L s) = variation (L s) (L t) := by
    unfold variation
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
  have ht' := bound t s
  rw [eq] at ht'
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [bound s t]

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
