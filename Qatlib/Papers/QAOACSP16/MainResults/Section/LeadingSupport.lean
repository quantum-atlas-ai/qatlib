/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.SelectedSize
public import Qatlib.Papers.QAOACSP16.MainResults.Section.IntegerFloor
public import Qatlib.Papers.QAOACSP16.MainResults.Performance.MeanGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-sided order bounds for the last paragraph of Appendix A

A fixed selection that stays nonzero on all possible tables has a
uniform positive variance floor. At sufficiently large degree the
retained term is bounded above and below by positive multiples of
1/√D. The total omitted harmonics are of order at most 1/D.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Selection

open Readout Estimate PredicateFour.CSPFamily Filter Greedy

section Local

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} (T : Selection F) {D k : ℕ}
variable (hb : ∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1)
variable (hw : F.BoundedArity k)
variable (hn : ∀ i p, T.coefficient i p ≠ 0)
include hb hw hn

/-- Any a priori choice that stays nonzero has a second moment at least 4⁻ᵏ. -/
theorem leading_floor (i : Fin F.m) : 1/(4:ℝ)^k ≤ T.drive.second i := by
  refine (Avg.constant F.law _).symm.le.trans (Avg.mono F.law fun p => ?_)
  exact Walsh.square_floor (F.pred i p) (hb i p)
    (by rw [F.pred_scope];exact hw i) (T := T.pick i) (hn i p)

/-- A finite quantitative form of both order assertions, with
the degree condition given by the same uniform threshold as for
the full objective. -/
theorem leading_terms (ht : F.Typical) (hd : F.BoundedDegree (D+1)) (hD : 0 < D)
    (hs : slack k ≤ rate k (1/4^k) * Real.sqrt D) (i : Fin F.m) :
    rate k (1/4^k)/Real.sqrt D ≤ T.retained (angle k) D i ∧
    |T.retained (angle k) D i| ≤ ((2:ℝ)^k + Estimate.error k)/Real.sqrt D ∧
    |F.instanceLaw.expect (T.increment (angle k) (phaseAngle D) i) -
      T.retained (angle k) D i| ≤ slack k / D := by
  have hb' : F.BooleanValues := by
    intro j p x
    rcases hb j p x with h|h <;> rw [h] <;> norm_num
  refine ⟨?_,T.retained_upper ht hb' hw hd hD _ _,T.remainder_size ht hb' hw hd hD _ _⟩
  have he : Estimate.error k ≤ slack k :=
    le_mul_of_one_le_left (error_pos k).le (one_le_pow₀ (by norm_num))
  have ht' : Estimate.error k / D ≤ rate k (1/4^k) / Real.sqrt D := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right (he.trans hs) (Real.sqrt_nonneg _)).trans_eq
      (by rw [mul_assoc,← sq,Real.sq_sqrt (by positivity)])
  refine le_trans ?_ (T.selected_term ht hb' hw hd hD i)
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (T.leading_floor hb hw hn i)
    (gain_pos k).le) (Real.sqrt_nonneg D)
  unfold rate at *
  simp only [div_eq_mul_inv] at ht' h ⊢
  linarith only [ht',h]

end Local

/-- A degree threshold uniform over all registers, laws, table
families and nonvanishing selections at fixed maximum arity. -/
theorem leading_eventually (k : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
      {F : CSPFamily V P} (T : Selection F),
      (∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1) →
      F.BoundedArity k → (∀ i p, T.coefficient i p ≠ 0) →
      F.Typical → F.BoundedDegree (D+1) → ∀ i,
      rate k (1/4^k)/Real.sqrt D ≤ T.retained (angle k) D i ∧
      |T.retained (angle k) D i| ≤ ((2:ℝ)^k + Estimate.error k)/Real.sqrt D ∧
      |F.instanceLaw.expect (T.increment (angle k) (phaseAngle D) i) -
        T.retained (angle k) D i| ≤ slack k / D := by
  filter_upwards [eventually_large k (by positivity : (0:ℝ) < 1/4^k)] with D h
  intro V P _ _ _ _ F T hb hw hn ht hd
  exact T.leading_terms hb hw hn ht hd h.1 h.2

end Qatlib.Papers.QAOACSP16.MainResults.Selection
