/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.DoublingEstimate
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

/-!
# Remainder after subtracting the harmonic part of the squared coefficients

For the central-binomial coefficients of [ChildsLee2008], Corollary 5, Wallis
bounds make the tail of the regularized sum at most the reciprocal of the
truncation index. Abel's theorem identifies that finite-part limit from the
generating function.
-/

set_option autoImplicit false

open Filter Finset
open scoped BigOperators Topology
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.AdversarySdp

namespace Qatlib.Papers.AdversarySrch07.MainResults.LandauTail

/-- Subtract the harmonic coefficient, taking the inverse of zero to be zero. -/
noncomputable def regularizedCoefficient (i : ℕ) : ℝ :=
  Real.pi * xi i ^ 2 - (i : ℝ)⁻¹

/-- Finite sum of the regularized coefficients up to, but excluding, `m`. -/
noncomputable def regularizedSum (m : ℕ) : ℝ := ∑ i ∈ range m, regularizedCoefficient i

/-- Between positive truncation indices the regularized sums decrease by at most
the telescoping difference of the two reciprocal indices. -/
theorem regularized_tail_bounds {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    0 ≤ regularizedSum m - regularizedSum n ∧
      regularizedSum m - regularizedSum n ≤ (m : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h := pi_mul_xi_sq_bounds n (hm.trans_le hmn)
    have step : regularizedSum (n+1) = regularizedSum n + regularizedCoefficient n :=
      sum_range_succ _ _
    rw [step, regularizedCoefficient, Nat.cast_add_one]
    constructor <;> linarith [ih.1, ih.2, h.1, h.2]

/-- The finite constant obtained after removing the logarithmic singularity. -/
noncomputable def finitePart : ℝ := ⨅ k : ℕ, regularizedSum (k+1)

private theorem decreasing : Antitone (fun k => regularizedSum (k+1)) := by
  intro i j hij
  exact sub_nonneg.mp (regularized_tail_bounds (by omega : 0 < i+1) (by omega : i+1 ≤ j+1)).1

private theorem bounded_below : BddBelow (Set.range (fun k => regularizedSum (k+1))) := by
  refine ⟨regularizedSum 1 - 1, ?_⟩
  rintro _ ⟨k,rfl⟩
  have h := (regularized_tail_bounds (by decide : 0 < 1) (by omega : 1 ≤ k+1)).2
  simp only [Nat.cast_one, inv_one] at h
  linarith [inv_nonneg.mpr (show 0 ≤ ((k+1 : ℕ) : ℝ) by positivity)]

/-- The raw partial sums converge to their finite part. -/
theorem tendsto_regularized_sum : Tendsto regularizedSum atTop (𝓝 finitePart) :=
  (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf decreasing bounded_below)

/-- At each positive index the distance to the finite part is at most the reciprocal
of the index. -/
theorem regularized_error {m : ℕ} (hm : 0 < m) :
    0 ≤ regularizedSum m - finitePart ∧ regularizedSum m - finitePart ≤ (m : ℝ)⁻¹ := by
  have ht : Tendsto (fun n => regularizedSum m - regularizedSum n) atTop
      (𝓝 (regularizedSum m - finitePart)) := tendsto_const_nhds.sub tendsto_regularized_sum
  constructor
  · apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (regularized_tail_bounds hm hn).1
  · apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (regularized_tail_bounds hm hn).2.trans (sub_le_self _ (by positivity))

/-- The regularized generating function tends to the same finite part at the Abel
endpoint. No Tauberian converse is needed. -/
theorem tendsto_regularized_series :
    Tendsto (fun z : ℝ => ∑' i : ℕ, regularizedCoefficient i * z ^ i)
      (𝓝[<] (1 : ℝ)) (𝓝 finitePart) :=
  Real.tendsto_tsum_powerSeries_nhdsWithin_lt tendsto_regularized_sum

end Qatlib.Papers.AdversarySrch07.MainResults.LandauTail
