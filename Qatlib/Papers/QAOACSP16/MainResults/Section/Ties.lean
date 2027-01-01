/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.SignedStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# What the printed rule does to a unary signed literal

Every greedy unary site ties because its derivative is constant.
A fallback independent of the draw has exactly zero expected gain.
The binary part of the star contributes at most half its size.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Unary

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open PredicateFour.FamilySupport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {m D : ℕ} (hm : 0 < m) (r x b : Site m → Bool) (i : Fin m)

/-- A unary derivative is independent of the initial register. -/
theorem derivative (hi : ¬ i.val < D) (p : Bool) :
    Greedy.slope ((family D hm).pred i p) (some i) x = sgn p / 2 := by
  change Greedy.slope (xorPredicate (scope D i) (sgn p)) (some i) x = _
  simp [Greedy.slope,scope,hi,xorPredicate,charFun]
  ring

/-- The threshold agrees with the observed response on every input. -/
theorem tie (hi : ¬ i.val < D) (ω : Fin m → Bool) :
    Centered.delta (family D hm) r x (some i) ω = 0 := by
  have he (y : Site m → Bool) : Greedy.response (family D hm) r y (some i) ω =
      Greedy.response (family D hm) r x (some i) ω := by
    unfold Greedy.response Greedy.subtotal
    refine Finset.sum_congr rfl fun t ht => ?_
    have hi' : some i ∈ scope D t := Greedy.site _ ht
    have hh : i = t := (leaf D i t).mp hi'
    subst t
    exact (derivative hm y i hi (ω i)).trans (derivative hm x i hi (ω i)).symm
  unfold Centered.delta Centered.threshold
  rw [funext he,uniformExpect_const,sub_self]

/-- The bit is the specified fallback on a greedy unary site,
and the original random bit when the site is fixed. -/
theorem chosen (hi : ¬ i.val < D) (ω : Fin m → Bool) :
    Centered.output (family D hm) r x b ω (some i) =
      if r (some i) then b (some i) else x (some i) := by
  unfold Centered.output
  rw [tie hm r x i hi,Centered.at_zero]

/-- Averaging the printed score over the input sign. -/
theorem zero (hi : ¬ i.val < D) :
    (family D hm).instanceLaw.expect (Centered.improvement (family D hm) r x b i) = 0 := by
  let y : Site m → Bool := fun v => if r v then b v else x v
  have he (ω : Fin m → Bool) : Centered.improvement (family D hm) r x b i ω =
      ((family D hm).pred i (ω i)).val y - constraintMean ((family D hm).pred i (ω i)) := by
    unfold Centered.improvement
    congr 1
    apply Predicate.locality
    intro v hv
    change v ∈ scope D i at hv
    simp only [scope,ite_eq_right hi,Finset.mem_singleton] at hv
    subst v
    exact chosen hm r x b i hi ω
  rw [funext he]
  exact (independentSampleLaw_expect_coord (fun _ : Fin m => uniformBool) i
    (fun p => ((family D hm).pred i p).val y - constraintMean ((family D hm).pred i p))).trans
      (typical hm D i y)

/-- Uniform upper bound for every realized table. -/
theorem half (D : ℕ) (ω : Fin m → Bool) :
    Centered.improvement (family D hm) r x b i ω ≤ 1/2 := by
  let y := Centered.output (family D hm) r x b ω
  change (xorPredicate (scope D i) (sgn (ω i))).val y -
    constraintMean (xorPredicate (scope D i) (sgn (ω i))) ≤ _
  rw [constraintMean_xor (nonempty D i)]
  linarith only [(xorPredicate_mem (scope D i) (ω i) y).2]

/-- Only the D binary labels can improve on the baseline. -/
theorem fixed (hd : D ≤ m) :
    (family D hm).instanceLaw.expect (Centered.gain (family D hm) r x b) ≤ (D:ℝ)/2 := by
  let F := family D hm
  rw [funext (Centered.score_sum F r x b),Greedy.Avg.collect]
  have h (t : Fin m) : F.instanceLaw.expect (Centered.improvement F r x b t) ≤
      (if t.val < D then 1 else 0:ℝ) / 2 := by
    split
    · exact (Greedy.Avg.mono F.instanceLaw (half hm r x b t D)).trans_eq
        (Greedy.Avg.constant F.instanceLaw _)
    · next ht => exact (zero hm r x b t ht).le.trans_eq (zero_div _).symm
  refine le_trans (Finset.sum_le_sum (fun t _ => h t)) (le_of_eq ?_)
  rw [← Finset.sum_div,Finset.sum_boole,Fin.card_filter_val_lt,min_eq_right (show D ≤ F.m from hd)]

end Qatlib.Papers.QAOACSP16.MainResults.Unary
