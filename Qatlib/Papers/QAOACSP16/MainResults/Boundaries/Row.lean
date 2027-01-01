/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Difference
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# One deletion row has bounded square mass

The frequencies are distinct, so only one Bessel bound is needed for
all linear changes. The remaining quadratic errors are summed at the
actual number of potentially contributing indices.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Readout PredicateFour.Typicality PredicateFour.CSPModel Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype P] {m k D : ℕ}
variable (A : Drive V P m) (γ : ℝ) (I : Finset (Fin m)) (ω : Fin m → P)

private theorem square_change {d c a γ : ℝ} (hc : |c| ≤ γ)
    (he : |d - c*a| ≤ γ^2) : d^2 ≤ 2 * γ^2 * a^2 + 2 * γ^4 := by
  have h₁ : c^2 ≤ γ^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h₂
  nlinarith only [h₂, mul_le_mul_of_nonneg_right h₁ (sq_nonneg a),
    sq_nonneg (d - 2*c*a)]

variable [Fintype V] [DecidableEq V]

/-- Every response at one fixed subset of mixer flips has the stated
sum of squared one-coordinate differences. -/
theorem row (ha : A.bounded) (hi : Function.Injective A.support)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (S : Finset V) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∑ j, (response A γ I ω S z - response A γ (I.erase j) ω S z)^2 ≤
      2*γ^2 + I.card * (2*γ^4) := by
  let f := tangent A γ I ω S z
  have h (j : Fin m) (hj : j ∈ I) :
      (response A γ I ω S z - response A γ (I.erase j) ω S z)^2 ≤
        2*γ^2 * (Walsh.coeff f (A.support j))^2 + 2*γ^4 := by
    apply square_change _ (change_one A γ I ω ha hγ hg S hz hj)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*γ)]
    linarith [mul_le_mul_of_nonneg_left (ha j (ω j)) hγ]
  rw [← Finset.sum_subset (Finset.subset_univ I) (by
    intro j _ hj
    rw [Finset.erase_eq_of_notMem hj, sub_self, zero_pow (by decide : 2 ≠ 0)])]
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  exact add_le_add_left (mul_le_of_le_one_right (by positivity)
    (bessel A I hi f (fun x => (tangent_le A γ I ω S z x).trans hz))) _

/-- Simplified row bound at the degree-scaled phase. -/
theorem row_small (ha : A.bounded) (hi : Function.Injective A.support)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hs : (I.card:ℝ)*γ^2 ≤ k)
    (S : Finset V) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∑ j, (response A γ I ω S z - response A γ (I.erase j) ω S z)^2 ≤
      2*(1+(k:ℝ))*γ^2 := by
  apply (row A γ I ω ha hi hγ hg S hz).trans
  nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg γ)]

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
