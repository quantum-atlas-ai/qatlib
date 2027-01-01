/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Cost
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Two-pass success and cost on the same set of physical histories
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}


open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend

/-- Bound the second precision also on the low-probability bad histories. -/
theorem worst {c : ℝ} (hN : 0 < N) (hc : 14 ≤ c) (z : Fin (first N c)) :
    (queries N c z : ℝ) < 4*c*N := by
  have hs : 1 ≤ sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have ha : sqrt (estimate N z) ≤ sqrt N := by
    apply Real.sqrt_le_sqrt
    rw [estimate,aeEstimate]
    exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)
  refine (budget hN hc z hs ha).trans_le ?_
  have hp : 0 ≤ c := by linarith
  nlinarith only [mul_nonneg hp (sub_nonneg.mpr
    (show sqrt N ≤ (N:ℝ) by nlinarith only [hs,Real.sq_sqrt (by positivity : 0 ≤ (N:ℝ))])),
    congrArg (c * ·) (Real.sq_sqrt (by positivity : 0 ≤ (N:ℝ)))]

/-- Jointly certify the rounded answer, the strict half-unit bound before
rounding, and a query budget depending on the true count only in the
analysis. No prior estimate of that count is supplied to the algorithm. -/
def exactEvent (N t : ℕ) (c : ℝ) : Finset (Pair N c) :=
  Finset.univ.filter fun p =>
    rounded N p.2 = t ∧ |estimate N p.2 - t| < 1/2 ∧
      (queries N c p.1 : ℝ) < 5*c*sqrt N*max 1 (sqrt t)

/-- Two conditional constant-probability windows suffice for the actual
adaptive run. -/
theorem exact_mass (hN : 0 < N) (S : Finset (Fin N)) {c : ℝ} (hc : 14 ≤ c) :
    (8/pi^2)^2 ≤ ∑ p ∈ exactEvent N S.card c, (pairLaw hN S c).prob p := by
  have ht : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  refine (pair_mass hN S c).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => (pairLaw hN S c).nonneg _))
  intro p hp
  obtain ⟨hz,hw⟩ := Finset.mem_sigma.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, round_eq hN ht hc hz hw,
    half hN ht hc hz hw, good_cost hN ht hc hz⟩

/-- The success and cost guarantee holds with probability greater than
65 percent without repetition, also at either endpoint. -/
theorem two_pass (hN : 0 < N) (S : Finset (Fin N)) {c : ℝ} (hc : 14 ≤ c) :
    65/100 < ∑ p ∈ exactEvent N S.card c, (pairLaw hN S c).prob p := by
  refine lt_of_lt_of_le ?_ (exact_mass hN S hc)
  have hi : 65/100 < ((8:ℝ)/(3.142)^2)^2 := by norm_num
  refine hi.trans_le ?_
  gcongr
  linarith [Real.pi_lt_d4]

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
