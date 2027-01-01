/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Winner

@[expose] public section

/-!
# Selecting angles and an observed string using integer scores

Each row contains the same number of shots. Maximizing the integer row
total therefore maximizes the empirical mean. The returned string belongs
to that very row. Ties are decided by the order of the finite enumeration.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection

open Optimization

variable {V I : Type} [Fintype I] {p N r : ℕ}

/-- Scan a list from the end, preferring the earlier item on equal scores. -/
def scan {A : Type} (f : A → ℕ) (seed : A) : List A → A
  | [] => seed
  | a :: xs =>
    let b := scan f seed xs
    if f b ≤ f a then a else b

/-- Every listed score is bounded by the result of the scan. -/
theorem le_scan {A : Type} (f : A → ℕ) (seed : A) (xs : List A) (a : A) (ha : a ∈ xs) :
    f a ≤ f (scan f seed xs) := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    rw [List.mem_cons] at ha
    rw [scan]
    split
    · next h =>
      rcases ha with rfl | h'
      · exact le_rfl
      · exact (ih h').trans h
    · next h =>
      rcases ha with rfl | h'
      · exact (lt_of_not_ge h).le
      · exact ih h'

/-- Deterministic maximizer of a nonempty array of natural numbers. -/
def bestIndex {l : ℕ} (hl : 0 < l) (f : Fin l → ℕ) : Fin l :=
  scan f ⟨0,hl⟩ (List.finRange l)

/-- The chosen index attains the largest score. -/
theorem le_bestIndex {l : ℕ} (hl : 0 < l) (f : Fin l → ℕ) (i : Fin l) :
    f i ≤ f (bestIndex hl f) := le_scan _ _ _ _ (List.mem_finRange i)

/-- The angle grid has a row even for zero depth or zero subdivisions. -/
theorem row_pos (p N : ℕ) : 0 < Fintype.card (Grid p N) := by
  rw [grid_count]
  positivity

variable (C : Clauses V I)

/-- Evaluate the measured string by counting true predicates. -/
def hits (x : V → Bool) : ℕ := ∑ i, if C.sat i x then 1 else 0

/-- The executable score evaluates the original clause objective. -/
theorem hits_eq (x : V → Bool) : (hits C x : ℝ) = C.cost x := by
  simp [hits,Clauses.cost,Clauses.score]

/-- Total observed cost of one row of circuit executions. -/
def total (ω : Data V p N r) (i : Row p N) : ℕ := ∑ j, hits C (ω i j)

/-- Select a row using only the measured strings and the Boolean predicates. -/
def row (ω : Data V p N r) : Row p N := bestIndex (row_pos p N) (total C ω)

/-- Select the best observed shot from the selected row. -/
def shot (hr : 0 < r) (ω : Data V p N r) : Fin r :=
  bestIndex hr fun j => hits C (ω (row C ω) j)

/-- The actual string returned together with the selected grid row. -/
def observed (hr : 0 < r) (ω : Data V p N r) : V → Bool :=
  ω (row C ω) (shot C hr ω)

/-- Both returned indices and the corresponding measurement are obtained
without evaluating any exact quantum expectation. -/
def answer (hr : 0 < r) (ω : Data V p N r) : Row p N × Fin r × (V → Bool) :=
  (row C ω,shot C hr ω,observed C hr ω)

/-- The output measurement really comes from the reported row and shot. -/
theorem answer_entry (hr : 0 < r) (ω : Data V p N r) :
    (answer C hr ω).2.2 = ω (answer C hr ω).1 (answer C hr ω).2.1 := rfl

end Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection
