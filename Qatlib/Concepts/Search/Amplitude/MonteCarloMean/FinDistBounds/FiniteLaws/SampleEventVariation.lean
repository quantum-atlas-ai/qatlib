/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteDistributionVariation
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Total variation for sample events

Total variation between independent sample records grows by at most the record length. The event
bound `event_distance` and transport result `risk_transfer` convert approximation of a
single-observation law into risk bounds for arbitrary decidable record events. For the
connection with statistical distinguishability, see [Watrous2018].

## Main statements

* `record_tv`: record total variation is at most `n` times single-observation total variation.
* `event_distance`: sample-event probabilities differ by at most the same quantity.
* `risk_transfer`: risk bounds transfer with additive error n·eps.

## References

* [Watrous, 2018][Watrous2018]
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds.SampleEventVariation

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FiniteInformationDivergence
open scoped BigOperators

variable {X : Type} [Fintype X]

/-- The L1 distance between two product laws is at most the sum of the L1 distances between
their respective factors. -/
theorem product_l1 {Y : Type} [Fintype Y] (p q : FinDist X) (r s : FinDist Y) :
    (∑ x, ∑ y, |p.prob x * r.prob y - q.prob x * s.prob y|) ≤
      (∑ x, |p.prob x - q.prob x|) + ∑ y, |r.prob y - s.prob y| := by
  calc
    _ ≤ ∑ x, ∑ y, (|p.prob x - q.prob x| * r.prob y +
        q.prob x * |r.prob y - s.prob y|) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      have he : p.prob x * r.prob y - q.prob x * s.prob y =
          (p.prob x - q.prob x) * r.prob y + q.prob x * (r.prob y - s.prob y) := by ring
      rw [he]
      simpa only [abs_mul, abs_of_nonneg (r.nonneg y), abs_of_nonneg (q.nonneg x)] using
        abs_add_le ((p.prob x - q.prob x) * r.prob y)
          (q.prob x * (r.prob y - s.prob y))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, r.sum_one, mul_one]
      rw [← Finset.sum_mul, q.sum_one, one_mul]

/-- The L1 distance for records of length `n + 1` equals the double sum obtained by separating
the first observation from the remaining record. -/
theorem record_l1_succ (p q : FinDist X) (n : ℕ) :
    (∑ w : Fin (n + 1) → X, |p.probOf w - q.probOf w|) =
      ∑ x : X, ∑ w : Fin n → X,
        |p.prob x * p.probOf w - q.prob x * q.probOf w| := by
  symm
  calc
    _ = ∑ z : X × (Fin n → X),
        |p.prob z.1 * p.probOf z.2 - q.prob z.1 * q.probOf z.2| :=
      (Fintype.sum_prod_type _).symm
    _ = _ := by
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => X))
      intro z
      simp [FinDist.probOf, Fin.prod_univ_succ, Fin.consEquiv]

variable [DecidableEq X]

/-- The L1 distance between length-`n` independent record laws is at most `n` times the
single-observation L1 distance. -/
theorem record_l1 (p q : FinDist X) (n : ℕ) :
    (∑ w : Fin n → X, |p.probOf w - q.probOf w|) ≤
      (n : ℝ) * ∑ x, |p.prob x - q.prob x| := by
  induction n with
  | zero => simp [FinDist.probOf]
  | succ n ih =>
    rw [record_l1_succ]
    have h := product_l1 p q (records p n) (records q n)
    change (∑ x, ∑ w : Fin n → X,
      |p.prob x * p.probOf w - q.prob x * q.probOf w|) ≤ _ at h
    have h' := h.trans (add_le_add_right ih _)
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using h'

/-- The total variation distance between `n`-observation record laws is at most `n` times the
total variation distance of their underlying laws. -/
theorem record_tv (p q : FinDist X) (n : ℕ) :
    tv (records p n) (records q n) ≤ (n : ℝ) * tv p q := by
  have h := div_le_div_of_nonneg_right (record_l1 p q n) (by norm_num : (0 : ℝ) ≤ 2)
  change (∑ w : Fin n → X, |p.probOf w - q.probOf w|) / 2 ≤
    (n : ℝ) * ((∑ x, |p.prob x - q.prob x|) / 2)
  simpa only [mul_div_assoc] using h

/-- The probabilities of any decidable event on `n` observations differ by at most `n` times the
single-observation total variation distance. -/
theorem event_distance (p q : FinDist X) (n : ℕ)
    (E : (Fin n → X) → Prop) [DecidablePred E] :
    |p.probEvent E - q.probEvent E| ≤ (n : ℝ) * tv p q := by
  have h := FiniteDistributionVariation.event_distance (records p n) (records q n)
    (Finset.univ.filter E)
  exact h.trans (record_tv p q n)

/-- An event risk bound under `q` transfers to `p` with additive error n·eps when their
single-observation total variation is at most `eps`. -/
theorem risk_transfer (p q : FinDist X) (n : ℕ)
    (E : (Fin n → X) → Prop) [DecidablePred E] (risk eps : ℝ)
    (hrisk : q.probEvent E ≤ risk) (happrox : tv p q ≤ eps) :
    p.probEvent E ≤ risk + (n : ℝ) * eps := by
  have he := (le_abs_self (p.probEvent E - q.probEvent E)).trans (event_distance p q n E)
  have hm := mul_le_mul_of_nonneg_left happrox (Nat.cast_nonneg n)
  linarith

end Qatlib.Concepts.MonteCarloMean.FinDistBounds.SampleEventVariation
