/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SeparatedPurity

@[expose] public section

/-!
# An explicit cutoff for separated impure sites

The two sources of error are the product purity and the cost of
approximating a fixed number of entries. Set each budget to one
quarter of the purity lower bound supplied by Equation (24).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SeparationScale

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport.EntryProduct
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SeparatedPurity

/-- A quarter of the dimension-independent purity floor. -/
def allowance (C : ℝ) : ℝ := (1 - Real.exp (-1 / C)) / 4

/-- Number of separated sites needed to force a contradiction. -/
def count (C η : ℝ) : ℕ := ⌈Real.log (allowance C)⁻¹ / η⌉₊

/-- A separation large enough to pay for all entries on count C η sites. -/
def distance (C η : ℝ) : ℝ :=
  C * Real.log (max 1 (scale (count C η) / allowance C))

variable {C η : ℝ}

/-- The choice is nontrivial because distinct sites are at least one
lattice unit apart. -/
theorem positive (hC : 0 < C) : 0 < allowance C := by
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (by norm_num) hC))) (by norm_num)

/-- The product contribution fits the prescribed allowance. -/
theorem product (hC : 0 < C) (hη : 0 < η) (ht : η ≤ 1) :
    (1 - η)^count C η ≤ allowance C := by
  have h := (div_le_iff₀ hη).mp (Nat.le_ceil (Real.log (allowance C)⁻¹ / η))
  have hp : 0 < (allowance C)⁻¹ := inv_pos.mpr (positive hC)
  calc
    _ ≤ Real.exp (-η) ^ count C η :=
      pow_le_pow_left₀ (sub_nonneg.mpr ht) (by linarith [Real.add_one_le_exp (-η)]) _
    _ = Real.exp ((count C η : ℝ) * -η) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-Real.log (allowance C)⁻¹) := Real.exp_le_exp.mpr (by unfold count; linarith)
    _ = _ := by rw [Real.exp_neg,Real.exp_log hp,inv_inv]

/-- The required physical separation is a nonnegative real number. -/
theorem nonneg (hC : 0 < C) : 0 ≤ distance C η :=
  mul_nonneg hC.le (Real.log_nonneg (le_max_left _ _))

/-- The error in approximating all matrix entries also fits. -/
theorem entries (hC : 0 < C) :
    scale (count C η) * Real.exp (-distance C η / C) ≤ allowance C := by
  let a := scale (count C η) / allowance C
  have h : distance C η / C = Real.log (max 1 a) :=
    mul_div_cancel_left₀ _ hC.ne'
  have hp : 0 < max 1 a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [neg_div,h,Real.exp_neg,Real.exp_log hp,← div_eq_mul_inv,div_le_iff₀ hp,mul_comm]
  exact (div_le_iff₀ (positive hC)).mp (le_max_right _ _)

variable {N d : ℕ} {S : Finset (Fin N)} {ψ : State (Bits N)} {p : Fin N ↪ (Fin d → ℤ)}

/-- A separated set of bad sites contains strictly fewer than the
cutoff. This conclusion has no dependence on the total lattice size. -/
theorem small (hC : 0 < C) (hη : 0 < η) (ht : η ≤ 1)
    (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hs : Separated p (distance C η) S) (hb : ∀ i ∈ S, ¬ PureEnough η ψ i) :
    S.card < count C η := by
  by_contra! h
  obtain ⟨T,hT,hn⟩ := Finset.exists_subset_card_eq h
  have hd : Separated p (distance C η) T := fun i hi j hj => hs i (hT hi) j (hT hj)
  have ho := obstruction hψ hc (nonneg hC) hd (fun i hi => hb i (hT hi))
  rw [hn] at ho
  have hq := ho.trans (add_le_add (product hC hη ht) (entries hC))
  have hp := positive hC
  unfold allowance at hq hp
  linarith

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SeparationScale
