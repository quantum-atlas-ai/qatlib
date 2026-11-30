/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Memory cutoff for a finite influence-functional path sum

[WaltersWang2024], Eqs. (2.5)–(2.6) and (3.2)–(3.5), use paired forward
and backward paths with a triangular interaction in time. This module
splits the exponent at a lag cutoff and propagates pointwise influence
error through the endpoint-conditioned sum. A separate bound accounts for
error in the quantum encoding of the truncated sum.

[Paper](https://doi.org/10.1103/PhysRevResearch.6.013135)
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.PathIntegral24

/-- The forward and backward indices along a path of `steps` transitions. -/
abbrev Path (S : Type*) (steps : ℕ) := Fin (steps + 1) → S × S

/-- The exponent contribution of one ordered time pair in Eq. (2.6). -/
noncomputable def interaction {S : Type*} {steps : ℕ} (position : S → ℂ)
    (bath : Fin (steps + 1) → Fin (steps + 1) → ℂ)
    (hbar : ℂ) (path : Path S steps) (t s : Fin (steps + 1)) : ℂ :=
  -(position (path t).1 - position (path t).2) *
    (bath t s * position (path s).1 - star (bath t s) * position (path s).2) / hbar

/-- The part of the influence exponent with lag at most `memory`. -/
noncomputable def exponent {steps : ℕ} (memory : ℕ)
    (term : Fin (steps + 1) → Fin (steps + 1) → ℂ) : ℂ :=
  ∑ t, ∑ s, if s ≤ t ∧ t.val - s.val ≤ memory then term t s else 0

/-- The omitted triangular exponent with lag greater than `memory`. -/
noncomputable def tailExponent {steps : ℕ} (memory : ℕ)
    (term : Fin (steps + 1) → Fin (steps + 1) → ℂ) : ℂ :=
  ∑ t, ∑ s, if s ≤ t ∧ memory < t.val - s.val then term t s else 0

/-- The full exponent is the sum of retained and omitted interactions. -/
theorem exponent_eq_add_tail {steps : ℕ} (memory : ℕ)
    (term : Fin (steps + 1) → Fin (steps + 1) → ℂ) :
    exponent steps term = exponent memory term + tailExponent memory term := by
  unfold exponent tailExponent
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  have hlag : t.val - s.val ≤ steps := by omega
  by_cases hst : s ≤ t
  · by_cases hm : t.val - s.val ≤ memory
    · simp [hst, hlag, hm, Nat.not_lt_of_le hm]
    · simp [hst, hlag, hm, Nat.lt_of_not_ge hm]
  · simp [hst]

/-- The influence functional from the retained triangular exponent. -/
noncomputable def influence {steps : ℕ} (memory : ℕ)
    (term : Fin (steps + 1) → Fin (steps + 1) → ℂ) : ℂ :=
  Complex.exp (exponent memory term)

/-- Restoring the memory tail multiplies the truncated influence factor by its exponential. -/
theorem influence_eq_mul_tail {steps : ℕ} (memory : ℕ)
    (term : Fin (steps + 1) → Fin (steps + 1) → ℂ) :
    influence steps term = influence memory term * Complex.exp (tailExponent memory term) := by
  simp only [influence, exponent_eq_add_tail memory term, Complex.exp_add]

/-- Initial density entry and the ordered forward/backward propagator factors of a path. -/
noncomputable def bareWeight {S : Type*} {steps : ℕ} (initial propagator : S → S → ℂ)
    (path : Path S steps) : ℂ :=
  initial (path 0).1 (path 0).2 *
    ∏ t : Fin steps, propagator (path t.succ).1 (path t.castSucc).1 *
      star (propagator (path t.succ).2 (path t.castSucc).2)

/-- Finite path integral at one density-matrix entry, Eq. (2.5), for an input influence factor. -/
noncomputable def endpointSum {S : Type*} [Fintype S] [DecidableEq S] {steps : ℕ}
    (finish : S × S) (weight factor : Path S steps → ℂ) : ℂ :=
  ∑ p, if p (Fin.last steps) = finish then weight p * factor p else 0

/-- A per-path bound on the influence error gives a weighted bound for the endpoint entry. -/
theorem endpoint_error_le {S : Type*} [Fintype S] [DecidableEq S] {steps : ℕ}
    (finish : S × S) (weight full truncated : Path S steps → ℂ) (ε : ℝ)
    (h : ∀ p, ‖full p - truncated p‖ ≤ ε) :
    ‖endpointSum finish weight full - endpointSum finish weight truncated‖ ≤
      (∑ p, if p (Fin.last steps) = finish then ‖weight p‖ else 0) * ε := by
  unfold endpointSum
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  split_ifs with hp
  · rw [← mul_sub, Complex.norm_mul]
    exact mul_le_mul_of_nonneg_left (h p) (norm_nonneg _)
  · simp

/-- Memory omission and the separately supplied quantum encoding error add at the endpoint. -/
theorem encoded_endpoint_error_le {S : Type*} [Fintype S] [DecidableEq S]
    {steps : ℕ} (finish : S × S) (weight : Path S steps → ℂ)
    (term : Path S steps → Fin (steps + 1) → Fin (steps + 1) → ℂ)
    (memory : ℕ) (readout : ℂ) (εmemory εencoding : ℝ)
    (htail : ∀ p, ‖influence memory (term p)‖ *
      ‖Complex.exp (tailExponent memory (term p)) - 1‖ ≤ εmemory)
    (hencoding : ‖endpointSum finish weight (fun p => influence memory (term p)) -
      readout‖ ≤ εencoding) :
    ‖endpointSum finish weight (fun p => influence steps (term p)) - readout‖ ≤
      (∑ p, if p (Fin.last steps) = finish then ‖weight p‖ else 0) *
        εmemory + εencoding := by
  have hmem := endpoint_error_le finish weight (fun p => influence steps (term p))
    (fun p => influence memory (term p)) εmemory (by
      intro p
      rw [influence_eq_mul_tail memory (term p), ← mul_sub_one, Complex.norm_mul]
      exact htail p)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (endpointSum finish weight
    (fun p => influence memory (term p))) _).trans
    (add_le_add hmem hencoding)

/-- In Eq. (2.5), the adjoint propagator has the earlier backward index
as its row and the later backward index as its column. The forward branch
uses the opposite order. -/
theorem bare_weight_adjoint_entries {S : Type*} {steps : ℕ} (initial propagator : S → S → ℂ)
    (path : Path S steps) :
    let adjoint : S → S → ℂ := fun row col => star (propagator col row)
    bareWeight initial propagator path =
      initial (path 0).1 (path 0).2 *
        ∏ t : Fin steps, propagator (path t.succ).1 (path t.castSucc).1 *
          adjoint (path t.castSucc).2 (path t.succ).2 := rfl

end Qatlib.Papers.PathIntegral24
