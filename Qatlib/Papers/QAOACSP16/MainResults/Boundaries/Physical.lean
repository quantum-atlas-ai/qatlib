/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Retained
public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Residual
public import Qatlib.Papers.QAOACSP16.MainResults.Generalized.Observations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A deterministic estimate for every actual single-layer readout

Evaluate the complete phase before removing one term, then restore its
effect to first order. The only unestimated summand is the centered
residual whose second moment has already been bounded.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Readout Estimate PredicateFour.Typicality PredicateFour.CSPModel Greedy

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] {m k D : ℕ}
  (A : Drive V P m) (γ : ℝ) (ω : Fin m → P)

/-- Expand the measured readout as the sum over complete phase subsets. -/
theorem complete (β : ℝ) (i : Fin m) :
    born (A.cost ω) β γ (charFun (A.support i)) =
      ∑ F ∈ (A.support i).powerset,
        response A γ (A.crossed F) ω (A.support i) (weight β (A.support i) F) := by
  have e := congrArg Complex.re (expansion (A.cost ω) β γ (A.support i))
  simp only [Complex.ofReal_re,Complex.re_sum,term,A.phase] at e
  simpa only [response_mean,plane] using e

/-- Restore one marked term in the physical phase. -/
theorem restored (ha : A.bounded) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (k : ℕ) (i : Fin m) (F : Finset V) :
    principal A γ ω k i F ≤
      A.amplitude i (ω i) *
        (response A γ (A.crossed F) ω (A.support i) (weight (angle k) (A.support i) F) -
         response A γ (A.rest i F) ω (A.support i) (weight (angle k) (A.support i) F))
      + γ^2 := by
  by_cases hi : i ∈ A.crossed F
  · have e := change_one A γ (A.crossed F) ω ha hγ hg (A.support i)
      (weight_unit (angle k) (A.support i) F) hi
    have he := (mul_le_of_le_one_left (abs_nonneg _)
      ((ha i (ω i)).trans (show (1/2:ℝ) ≤ 1 by norm_num))).trans e
    rw [← abs_mul] at he
    rw [principal, ite_eq_left hi, Drive.rest]
    linarith only [(abs_le.mp he).1]
  rw [principal, ite_eq_right hi, Drive.rest, Finset.erase_eq_of_notMem hi,
    sub_self,mul_zero,zero_add]
  exact sq_nonneg _

/-- The exact measured mean on a single monomial consists of a lower
bound proportional to its realized squared weight and a deleted response. -/
theorem term_lower (ha : A.bounded) (hi : Function.Injective A.support)
    (hd : A.degree D) (hs : D*γ^2 ≤ 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    {i : Fin m} (hw : (A.support i).card ≤ k) :
    gain k * (γ*A.amplitude i (ω i)^2) - (2:ℝ)^k * γ^2 +
      A.amplitude i (ω i) * deleted A (angle k) γ i ω ≤
        Generalized.observed A (angle k) γ i ω := by
  have e := (retain A γ ω ha hi hd hs hγ hw).trans (Finset.sum_le_sum
    (fun F _ => restored A γ ω ha hγ hg k i F))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul] at e
  have he := mul_le_mul_of_nonneg_right (branches A hw) (sq_nonneg γ)
  rw [deleted, Generalized.observed, complete]
  linarith only [e,he]

/-- Sum of the realized squared coefficients. -/
def energy := ∑ i, (A.amplitude i (ω i))^2

/-- The inequality holds separately on each realized coefficient list. -/
theorem realized (ha : A.bounded) (hi : Function.Injective A.support)
    (hd : A.degree D) (hs : D*γ^2 ≤ 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hw : ∀ i, (A.support i).card ≤ k) :
    gain k * γ * energy A ω - m * ((2:ℝ)^k * γ^2) +
      residual A (angle k) γ ω ≤ Generalized.value A (angle k) γ ω := by
  rw [Generalized.value_sum]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
    term_lower A γ ω ha hi hd hs hγ hg (hw i))
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold residual energy
  ring

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
