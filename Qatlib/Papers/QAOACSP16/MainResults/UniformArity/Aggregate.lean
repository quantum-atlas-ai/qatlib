/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Ensemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Total gain and the root-degree sum in the grid

Averaging over a large auxiliary fiber makes its aggregate contribution
small compared with the number of centers. The actual measured
quantity here is the centered classical score in (6.19).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.GridExample

open PredicateFour.CSPFamily Dependence
variable {h s d m : ℕ} (e : Fin m ≃ Center h s × Fin d)

include e in
/-- Number of labels in the grid. -/
theorem labels : m = Fintype.card (Center h s) * d := by
  simpa using Fintype.card_congr e

/-- Total incidence upper bound for the auxiliary part, including the
isolated addresses which have zero degree. -/
theorem auxiliary_count :
    (∑ a : Aux h s d, (atVertex (scope e) (Sum.inr a)).card) ≤ m * (h+1) := by
  have hx (v : Site h s d) : (atVertex (scope e) v).card =
      ∑ i, if v ∈ scope e i then (1:ℕ) else 0 := by simp [atVertex]
  have hm : (∑ v : Site h s d, (atVertex (scope e) v).card) = m * (h+1) := by
    simp_rw [hx]
    rw [Finset.sum_comm]
    simp [arity]
  rw [Fintype.sum_sum_type] at hm
  exact (Nat.le_add_left _ _).trans_eq hm

/-- Every center contributes at least one unit to the sum of root degrees. -/
theorem roots (hd : 0 < d) :
    (Fintype.card (Center h s):ℝ) ≤ ∑ v, Real.sqrt (atVertex (scope e) v).card := by
  rw [Fintype.sum_sum_type]
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
  simp only [center_degree,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hd))

variable (hm : 0 < m) (hh : 3 ≤ h) (b : Site h s d → Bool)

/-- Aggregated effect of the auxiliary sites, charged by incidence. -/
theorem auxiliary (hs : 0 < s) :
    (∑ v : Aux h s d, MeanRule.gain (family e hm hh) (Sum.inr v) b) ≤
      m * ((h:ℝ)+1) / Real.sqrt s := by
  have he (v : Aux h s d) : MeanRule.gain (family e hm hh) (Sum.inr v) b ≤
      (atVertex (scope e) (Sum.inr v)).card / Real.sqrt s :=
    Arity.shared _ _ _ (typical e hm hh) (boolean e hm hh) hs
      ((aux_degree e v).imp_right Eq.ge)
  refine le_trans (Finset.sum_le_sum fun v _ => he v) ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast auxiliary_count e) (Real.sqrt_nonneg _)

/-- Upper bound on the complete expectation, with the dependence on
the fiber size and on the arity displayed separately. -/
theorem total (hs : 0 < s) (hc : 2*(d:ℝ) = Holes.size h * Holes.size h) :
    Centered.average (family e hm hh) b ≤
      Fintype.card (Center h s) * (d * (2*Real.exp (-Holes.size h/1024) +
        ((h:ℝ)+1)/Real.sqrt s)) := by
  rw [MeanRule.total _ _ (typical e hm hh),Fintype.sum_sum_type]
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun c _ => marked_gain e hm hh c b hc
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h₁
  refine (add_le_add h₁ (auxiliary e hm hh b hs)).trans_eq ?_
  have he : (m:ℝ) = Fintype.card (Center h s) * (d:ℝ) := by exact_mod_cast labels e
  rw [he]
  ring

end Qatlib.Papers.QAOACSP16.MainResults.GridExample
