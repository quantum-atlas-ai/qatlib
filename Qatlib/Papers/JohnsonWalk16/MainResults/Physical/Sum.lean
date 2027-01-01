/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Model
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Summation on the actual distance shells

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n k d : ℕ} {v w : JohnsonVertex n k} {t γ E β δ ε a b : ℝ}

/-- The vertex sum of a radial function counts each nonempty shell exactly once. -/
theorem sum_shells (w : JohnsonVertex n k) (f : ℕ → ℝ) :
    (∑ v : JohnsonVertex n k, f (exchangeDistance v w)) =
      ∑ i : Fin (k+1), (shellCount w i:ℝ) * f i := by
  have col (i : Fin (k+1)) :
      (shellCount w i:ℝ) * f i =
        ∑ v : JohnsonVertex n k, if exchangeDistance v w = i then f i else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    simp only [shellCount,Fintype.card_subtype]
  simp_rw [col]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  let j : Fin (k+1) := ⟨exchangeDistance x w,Nat.lt_succ_of_le (distance_le x w)⟩
  rw [Finset.sum_eq_single j]
  · exact (ite_eq_left (show exchangeDistance x w = j.val from rfl)).symm
  · intro i _ h
    exact ite_eq_right (fun e => h (Fin.ext e.symm))
  · simp

/-- The full complex norm of a radial state is its weighted layer norm. -/
theorem profile_norm (w : JohnsonVertex n k) (f : ℕ → ℝ) :
    ‖profile w f‖^2 = ∑ i : Fin (k+1), (shellCount w i:ℝ) * (f i)^2 := by
  rw [EuclideanSpace.norm_sq_eq,← sum_shells w (fun i => (f i)^2)]
  refine Finset.sum_congr rfl fun v _ => ?_
  change ‖(f (exchangeDistance v w):ℂ)‖^2 = (f (exchangeDistance v w))^2
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- Distance zero is exactly the singleton marked cell. -/
theorem zero_iff (v w : JohnsonVertex n k) : exchangeDistance v w = 0 ↔ v = w := by
  constructor
  · intro h
    exact Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h))
      (le_of_eq (w.property.trans v.property.symm)) |> Subtype.ext
  rintro rfl
  simp [exchangeDistance]

/-- Subtract the marked ket before summing errors over the layers. -/
theorem remove_mark (w : JohnsonVertex n k) (f : ℕ → ℝ) :
    profile w f - ket w = profile w (fun i => f i - if i = 0 then 1 else 0) := by
  ext v
  rw [PiLp.sub_apply,ket_at]
  change (f (exchangeDistance v w):ℂ) - _ =
    ((f (exchangeDistance v w) - if exchangeDistance v w = 0 then 1 else 0:ℝ):ℂ)
  by_cases h : v = w <;> simp [zero_iff,h]

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
