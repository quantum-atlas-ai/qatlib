/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Threshold.Filter

@[expose] public section

/-!
# The sharp threshold order for actual bit-query words on a two-layer promise
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Threshold

open Finset
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator

variable {N t : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Number of true addresses of a Boolean oracle. -/
def countOnes (x : Fin N → Bool) : ℕ := (univ.filter (fun i => x i = true)).card

/-- The adversary's oracle labels are honest Boolean inputs of the promised weights. -/
theorem boundary_count (t : ℕ) (p s : Finset (Fin N)) :
    countOnes (boundaryInput t p s) = (promiseIndex t p s).card := by
  unfold countOnes
  congr 1
  ext i
  simp [boundaryInput]

private theorem entry_zero (p r s : Finset (Fin N))
    (he : decide ((promiseIndex t p r).card = t) =
      decide ((promiseIndex t p s).card = t)) :
    boundaryMatrix N t r s = 0 := by
  by_cases h : s ∈ adjacent t r
  · have hw := adjacent_weights h
    have hr : r.card = t ∨ r.card = t + 1 := by omega
    have hs : s.card = t ∨ s.card = t + 1 := by omega
    simp only [promiseIndex, ite_eq_left hr, ite_eq_left hs, decide_eq_decide] at he
    omega
  exact ite_eq_right h

/-- The threshold lower bound needs only the two adjacent layers. A fixed word may
use arbitrary oracle-independent gates and an arbitrary finite workspace. The error allowance
`5/12` leaves room to truncate a variable-time procedure of error at most `1/3`. -/
theorem bit_word (ht : t < N) (C : Circuit ((Fin N × Bool) × W))
    (ψ : QState ((Fin N × Bool) × W)) (E : Finset ((Fin N × Bool) × W))
    (hC : IsUnitaryCircuit C) (hψ : Normalized ψ)
    (hyes : ∀ x, countOnes x = t →
      7 / 12 ≤ MeasureProb (Run (workspaceBitOracle x) C ψ) E)
    (hno : ∀ x, countOnes x = t + 1 →
      MeasureProb (Run (workspaceBitOracle x) C ψ) E ≤ 5 / 12) :
    Real.sqrt (N - t : ℕ) * Real.sqrt (t + 1 : ℕ) ≤ 200 * QueryCount C := by
  obtain ⟨p, _, hp⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin N))) (n := t) (by simpa using ht.le)
  let answer := fun s => decide ((promiseIndex t p s).card = t)
  have hs : ∀ s, 1 - (5 / 12 : ℝ) ≤ MeasureProb (Run
      (workspaceBitOracle (boundaryInput t p s)) C ψ) (if answer s then E else Eᶜ) := by
    intro s
    have hw : (promiseIndex t p s).card = t ∨ (promiseIndex t p s).card = t + 1 := by
      unfold promiseIndex
      split
      · assumption
      exact Or.inl hp
    rcases hw with h | h
    · simp only [answer, h, decide_true, ite_true]
      exact le_trans (by norm_num) (hyes _ ((boundary_count t p s).trans h))
    simp [answer, h]
    have hbad := hno _ ((boundary_count t p s).trans h)
    have hnorm := hC.normalized_run (workspaceBitOracle_unitary (boundaryInput t p s)) hψ
    have had : MeasureProb (Run (workspaceBitOracle (boundaryInput t p s)) C ψ) E +
        MeasureProb (Run (workspaceBitOracle (boundaryInput t p s)) C ψ) Eᶜ = 1 :=
      (sum_add_sum_compl E _).trans hnorm
    linarith
  have hm := negative_adversary_actual_bounded_error_circuit_lower_bound _ W N
    (boundaryInput t p) (boundaryMatrix N t) answer C ψ E (5 / 12)
    (boundary_hermitian N t) (entry_zero p) hC hψ (by norm_num) (by norm_num) hs
  have hf := mul_le_mul_of_nonneg_left (query_norm t p) (by positivity : 0 ≤ 2 * (QueryCount C : ℝ))
  have hsqrt : Real.sqrt (5 / 12 * (1 - 5 / 12)) ≤ 99 / 200 :=
    Real.sqrt_le_iff.mpr (by norm_num)
  have hlo := mul_le_mul_of_nonneg_right hsqrt (norm_nonneg (boundaryMatrix N t))
  linarith [lower_norm ht]

end Qatlib.Papers.QCounting98.MainResults.Threshold
