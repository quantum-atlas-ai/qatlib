/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Reduction

@[expose] public section

/-!
# Existence and uniqueness of the SK weights

Compute representatives in increasing level, equivalent to the
reverse triangular evaluation in Eq. (6.28). No index with equal
level is needed in an update. The other weights are fixed by the
sign and symmetry conditions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.SK

open Definitions Message

variable {p : ℕ}


variable (β γ : Fin p → ℝ)

/-- The predecessors of a word in the triangular evaluation. -/
def earlier (u : Edges p) :=
  (representatives p).filter (fun v => level v < level u)

def row (u : Edges p) (W : Edges p → ℂ) :=
  X β γ u * Complex.exp (∑ v ∈ earlier u, W v * delta γ v u)

/-- One evaluation of each representative at its own level. -/
def evaluate : ℕ → Edges p → ℂ
  | 0 => fun _ => 0
  | t+1 =>
    let V := evaluate t
    fun u => if u ∈ representatives p ∧ level u = t+1 then row β γ u V else V u

theorem row_congr {u : Edges p} {V W : Edges p → ℂ}
    (h : ∀ v ∈ representatives p, level v < level u → V v = W v) :
    row β γ u V = row β γ u W := by
  unfold row
  congr 2
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨hv',hl⟩ := Finset.mem_filter.mp hv
  rw [h v hv' hl]

theorem evaluate_eq (t : ℕ) {u : Edges p} (hu : u ∈ representatives p) (h : level u ≤ t) :
    evaluate β γ t u = R β γ p u := by
  induction t generalizing u with
  | zero => exact False.elim (((represents _).mp hu).1 (Nat.eq_zero_of_le_zero h))
  | succ t ih =>
    rw [evaluate]
    by_cases hs : level u = t+1
    · simp only [hu,hs,and_self,ite_true]
      refine Eq.trans (row_congr β γ (W := R β γ p) ?_) (triangular_fixed β γ u).symm
      exact fun v hv hl => ih hv (by omega)
    · simp only [hs,and_false,ite_false]
      exact ih hu (by omega)

/-- Extend the table from D by the signs specified after Eq. (6.28). -/
def W (u : Edges p) :=
  if level u = 0 then Q β u
  else if u ∈ representatives p then evaluate β γ p u
  else -evaluate β γ p (bar u)

/-- Eq. (6.29) for every word, also at depth zero. -/
theorem W_eq (u : Edges p) : W β γ u = R β γ p u := by
  unfold W
  split
  next h => exact (R_symmetric β γ p h).symm
  next h =>
    split
    next hu => exact evaluate_eq β γ p hu (depth_bound _)
    next hu =>
      rw [evaluate_eq β γ p ((exactly_one h).mpr hu) (depth_bound _),R_bar β γ p h,neg_neg]

/-- The evaluation has the triangular, symmetric and reflected outputs. -/
def solves (V : Edges p → ℂ) : Prop :=
  (∀ u, level u = 0 → V u = Q β u) ∧
  (∀ u ∈ representatives p, V u = row β γ u V) ∧
  ∀ u, level u ≠ 0 → V (bar u) = - V u

theorem W_solves : solves β γ (W β γ) := by
  rw [show W β γ = R β γ p from funext (W_eq β γ)]
  exact ⟨fun _ h => R_symmetric β γ p h,fun u _ => triangular_fixed β γ u,
    fun _ h => R_bar β γ p h⟩

end Qatlib.Papers.QAOADepthCut22.MainResults.SK
