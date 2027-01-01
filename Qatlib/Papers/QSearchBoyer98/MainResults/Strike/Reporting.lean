/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Strike.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# From the enumeration law to exact counting with arbitrary confidence
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Strike

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount


variable (A : Finset (Fin N)) (B : ℕ)

theorem block_add (r : ℕ) (F G : Pay N) :
    block A B r (fun o d => F o d + G o d) = block A B r F + block A B r G := by
  induction r generalizing F G with
  | zero => rfl
  | succ r ih =>
    simp only [block,ih (fun o d => F o (B+d)) (fun o d => G o (B+d)),mul_add,
      Finset.sum_add_distrib]
    ring

theorem walk_add (k : ℕ) (M : Finset (Fin N)) (F G : Reward N) :
    walk A B k M (fun R d => F R d + G R d) = walk A B k M F + walk A B k M G := by
  induction k generalizing M F G with
  | zero => rfl
  | succ k ih =>
    rw [walk,walk,walk,← block_add]
    congr 1
    funext o d
    cases o with
    | none => rfl
    | some i => exact ih _ (fun R n => F R (d+n)) (fun R n => G R (d+n))

/-- Successful enumeration includes the actual time limit. -/
def found (q : ℝ) (R : Finset (Fin N)) (d : ℕ) : ℝ :=
  if R = A ∧ (d:ℝ) ≤ q*scale N A.card q then 1 else 0

/-- The computed answer is the cardinality of the stored solution set. -/
def accurate (q : ℝ) (R : Finset (Fin N)) (d : ℕ) : ℝ :=
  if R.card = A.card ∧ (d:ℝ) ≤ q*scale N A.card q then 1 else 0

/-- An equivalent lower bound on simultaneous success. -/
theorem success (hN : 0 < N) {q : ℝ} (hq : 1 ≤ q) :
    1 - (2/q^4 + 1/q) ≤ enumerate A (budget N q) (found A q) := by
  have h : (fun R d => found A q R d + bad A q R d) = fun _ _ => (1:ℝ) := by
    funext R d
    unfold found bad
    split <;> norm_num
  have hw := walk_add A (budget N q) (N+1) ∅ (found A q) (bad A q)
  rw [h,normalized] at hw
  have he := high hN A hq
  unfold enumerate at he ⊢
  linarith only [he,hw]

/-- Given any fixed target error δ, use a constant q independent of A
and N. With probability at least 1−δ, the stored count is exact and the
total number of lookups is at most a constant times √N max(1,√t). -/
theorem all_tables {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℝ, 1 ≤ q ∧ ∀ (N : ℕ), 0 < N → ∀ S : Finset (Fin N),
      1-δ ≤ enumerate S (budget N q) (accurate S q) := by
  let q := max 1 (3/δ)
  have hq : 1 ≤ q := le_max_left _ _
  have hq' : 0 < q := zero_lt_one.trans_le hq
  refine ⟨q,hq,?_⟩
  intro M hM S
  have hp : (3:ℝ)/q ≤ δ := by
    rw [div_le_iff₀ hq',mul_comm]
    exact (div_le_iff₀ hδ).mp (le_max_right _ _)
  have hl : (2:ℝ)/q^4 ≤ 2/q := by
    have hx : q ≤ q^4 := le_self_pow₀ hq (by decide)
    gcongr
  have he : 2/q^4 + 1/q ≤ δ := by
    linarith only [hp,hl,show (3:ℝ)/q = 2/q + 1/q by ring]
  refine (sub_le_sub_left he 1).trans ((success S hM hq).trans ?_)
  refine compare hM S (budget M q) (M+1) (Finset.empty_subset _) ?_
  intro R _ _ d
  unfold found accurate
  by_cases hr : R = S
  · subst R;simp
  · simp only [hr,false_and,ite_false]
    split <;> norm_num

end Qatlib.Papers.QSearchBoyer98.MainResults.Strike
