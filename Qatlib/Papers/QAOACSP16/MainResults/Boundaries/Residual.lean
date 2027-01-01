/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Deleted
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The total deleted phase has a degree-independent second moment

The angle normalization pays for all intersecting terms. Distinct
supports are used only in the Walsh square sum.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Readout Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- A scalar sum across mixer branches can be squared before summing
over the affected input coordinates. -/
theorem rows_sum {ι J : Type} [Fintype J] (s : Finset ι) (f : ι → J → ℝ) {v : ℝ}
    (h : ∀ i ∈ s, ∑ j, f i j ^ 2 ≤ v) :
    ∑ j, (∑ i ∈ s, f i j)^2 ≤ (s.card : ℝ)^2 * v := by
  have e := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => f i j)
  apply e.trans
  rw [← Finset.mul_sum, Finset.sum_comm, sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

/-- Coefficient accounting for all mixer subsets in one row. -/
def sensitivity (k : ℕ) := ((2:ℝ)^k)^2 * (2*(1+(k:ℝ)))

/-- Combined multiplier for the diagonal terms and the cross terms. -/
def residualFactor (k : ℕ) := bias k ^ 2 + 2*sensitivity k

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
  {m k D : ℕ} (A : Drive V P m) (β γ : ℝ)

/-- One-coordinate sensitivities of the deleted mixer readout have
a common deterministic square bound. -/
theorem sensitivity_bound (ha : A.bounded) (hi : Function.Injective A.support)
    (hd : A.degree D) (hs : D * γ^2 ≤ 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    {i : Fin m} (hw : (A.support i).card ≤ k) (ω : Fin m → P) :
    ∑ j, (deleted A β γ i ω - twice A β γ i j ω)^2 ≤ sensitivity k * γ^2 := by
  let S := A.support i
  let g (F : Finset V) (j : Fin m) :=
    response A γ (A.rest i F) ω S (weight β S F) -
      response A γ ((A.rest i F).erase j) ω S (weight β S F)
  have h (F) (hF : F ∈ S.powerset) :
      ∑ j, g F j ^ 2 ≤ 2*(1+(k:ℝ))*γ^2 :=
    row_small A γ _ ω ha hi hγ hg (rest_bound A γ hd hs hw hF) S
      (Estimate.weight_unit _ _ _)
  simp only [deleted,twice,← Finset.sum_sub_distrib]
  apply (rows_sum S.powerset g h).trans
  rw [sensitivity, mul_assoc (((2:ℝ)^k)^2)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (branches A hw) 2) (by positivity : 0 ≤ 2*(1+(k:ℝ))*γ^2)

/-- The signed contribution in which each weight is evaluated against
all the other factors of that mixer branch. -/
def residual (ω : Fin m → P) := ∑ i, A.amplitude i (ω i) * deleted A β γ i ω

variable [DecidableEq P]

/-- The total second moment is proportional to mγ², without any factor
counting adjacent pairs or pairs of overlapping neighborhoods. -/
theorem residual_bound (ha : A.bounded) (hc : A.centered)
    (hi : Function.Injective A.support) (hd : A.degree D) (hs : D * γ^2 ≤ 1)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hw : ∀ i, (A.support i).card ≤ k) :
    A.samples.expect (fun ω => (residual A β γ ω)^2) ≤
      m * (residualFactor k * γ^2) := by
  have e := noise A.law A.amplitude (deleted A β γ) (twice A β γ)
    hc (fun i z => (ha i z).trans (by norm_num)) (deleted_free A β γ)
    (twice_free A β γ) (fun i => bias_bound A β γ ha hc hd hs hγ hg (hw i))
    (fun i => sensitivity_bound A β γ ha hi hd hs hγ hg (hw i))
  exact e.trans_eq (by unfold residualFactor; ring)

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
