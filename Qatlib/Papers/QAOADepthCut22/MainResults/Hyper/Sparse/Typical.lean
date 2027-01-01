/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One typicality test for cardinality collisions and degree overloads

The test does not refer to the signs, quantum angles, optimization
values or overlap gaps. Its error is explicit for the independent
uniform tuple law.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators Classical

/-- A union bound for failure of either of two tests. -/
theorem failure_pair {I : Type} [Fintype I] (P Q : I → Prop) :
    chance (fun i => ¬ (P i ∧ Q i)) ≤ chance (fun i => ¬ P i) + chance (fun i => ¬ Q i) := by
  rw [chance,chance,chance,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun i _ => ?_
  by_cases hp : P i <;> by_cases hq : Q i <;> simp [flag,hp,hq]

/-- Maximum number of edge labels in one processed light cone. -/
def radius (k D p : ℕ) := ((k+1)*(D+1))^p

/-- Size-independent constant in the finite probability bound. -/
def allowance (k t p : ℕ) :=
  (∑ s ∈ Finset.range (radius k (cutoff t) p + 1), price k (t^4) s) + 2

open scoped BigOperators Classical

variable {V E : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {k R d : ℕ}

variable {t p : ℕ} (T : E → Fin (k+1) → V)

/-- Two purely classical tests on an original sample. -/
def typical (t p : ℕ) : Prop :=
  (clusters T (radius k (cutoff t) p)).card ≤ Fintype.card V ∧
  fluctuation (Function.uncurry T) ≤ Fintype.card (E × Fin (k+1))

omit [Nonempty V] in
/-- Typical tuples have at most n exceptional centers after trimming. -/
theorem typical_faults (h : typical T t p) :
    (Regular.faults (trim T (cutoff t)) p).card ≤ Fintype.card V :=
  (Finset.card_le_card (faults_subset _ _ _)).trans h.1

/-- With mean degree t^4, typical tuples lose at most (2t+1)n clauses. -/
theorem typical_discards (ht : 0 < t)
    (hm : Fintype.card E * (k+1) = t^4 * Fintype.card V) (h : typical T t p) :
    ((discarded T (cutoff t)).card : ℝ) ≤ (2*(t:ℝ)+1) * Fintype.card V := by
  have hr : 1 ≤ radius k (cutoff t) p := by
    apply Nat.succ_le_of_lt
    unfold radius
    positivity
  have hd : (degenerate T).card ≤ Fintype.card V :=
    (Finset.card_le_card (repeated_subset T hr)).trans h.1
  have hc := Nat.cast_le (α := ℝ) |>.mpr (discard_bound T (cutoff t))
  rw [Nat.cast_add,Nat.cast_sum] at hc
  have hd' : ((degenerate T).card : ℝ) ≤ Fintype.card V := by exact_mod_cast hd
  linarith only [hc,hd',rejected_total T ht hm h.2]

/-- Flattening the tuple array preserves the law on individual slots. -/
theorem tuple_fluctuation [Nonempty E] (k : ℕ) :
    chance (fun T : E → Fin (k+1) → V =>
      ¬ fluctuation (Function.uncurry T) ≤ Fintype.card (E × Fin (k+1))) ≤
        2 / (Fintype.card V : ℝ) := by
  refine le_trans (le_of_eq ?_) (fluctuation_tail (E × Fin (k+1)) V)
  apply Fintype.expect_equiv (Equiv.curry E (Fin (k+1)) V).symm
  intro T
  simp only [not_le]
  rfl

/-- A one-sample defect probability of at most allowance/n. -/
theorem typical_failure [Nonempty E]
    (hn : radius k (cutoff t) p * k ≤ Fintype.card V)
    (hm : Fintype.card E * (k+1) = t^4 * Fintype.card V) :
    (Fintype.card V : ℝ) * chance (fun T : E → Fin (k+1) → V => ¬ typical T t p) ≤
      allowance k t p := by
  have he : Fintype.card E ≤ t^4 * Fintype.card V := by
    rw [← hm]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hn' : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let P (T : E → Fin (k+1) → V) := (clusters T (radius k (cutoff t) p)).card ≤ Fintype.card V
  let Q (T : E → Fin (k+1) → V) :=
    fluctuation (Function.uncurry T) ≤ Fintype.card (E × Fin (k+1))
  refine (mul_le_mul_of_nonneg_left (failure_pair P Q) hn'.le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (markov _ _ (fun T => Nat.cast_nonneg (α := ℝ)
        (clusters T (radius k (cutoff t) p)).card) ?_).trans
      (expected_clusters _ _ hn he)
    intro T h
    exact Nat.cast_le.mpr (le_of_not_ge h)
  · exact (mul_le_mul_of_nonneg_left (tuple_fluctuation (E := E) k) hn'.le).trans_eq
      (by rw [mul_div_cancel₀ _ hn'.ne'])

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
