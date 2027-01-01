/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Totals

@[expose] public section

/-!
# Compute the winning record index without real comparisons

A scan over the measurement indices evaluates each integer pair
once. It carries the index, the currently best score and the number
of comparisons.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Quadratic

variable {r m K N : ℕ} {B : ℝ} {V : Type}

/-- Cached best integer pair and its location. -/
def scan (f : Fin r → Pair) (seed : Fin r) : List (Fin r) → Fin r × Pair × ℕ
  | [] => (seed,f seed,0)
  | i :: is =>
    let w := scan f seed is
    let g := f i
    if le w.2.1 g then (i,g,w.2.2+1) else (w.1,w.2.1,w.2.2+1)

/-- Correctness and cost of one scan. -/
theorem scan_spec (f : Fin r → Pair) (seed : Fin r) (L : List (Fin r)) :
    let w := scan f seed L
    w.2.1 = f w.1 ∧ w.2.2 = L.length ∧ ∀ i ∈ seed :: L, value (f i) ≤ value w.2.1 := by
  induction L with
  | nil => simp [scan]
  | cons i is ih =>
    obtain ⟨he,hc,hb⟩ := ih
    rw [scan]
    dsimp only
    split
    · next h =>
      have hi := (le_iff _ _).mp h
      refine ⟨rfl,by rw [hc];rfl,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact (hb _ List.mem_cons_self).trans hi
      rcases List.mem_cons.mp hj with rfl|hj
      · exact le_rfl
      · exact (hb _ (List.mem_cons_of_mem _ hj)).trans hi
    · next h =>
      have hi := (lt_of_not_ge (mt (le_iff _ _).mpr h)).le
      refine ⟨he,by rw [hc];rfl,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hb _ List.mem_cons_self
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hi
      · exact hb _ (List.mem_cons_of_mem _ hj)

variable (p : Pattern m) (K : ℕ) (H : Fin m → Finset V) (hr : 0 < r)

/-- A nonempty list obtained from the measurement budget. -/
theorem present (hr : 0 < r) : List.finRange r ≠ [] :=
  List.ne_nil_of_mem (List.mem_finRange ⟨0,hr⟩)

/-- Evaluate the integer pair at each of the r recorded measurements. -/
def tournament (z : Fin m → Fin (N+1)) (y : Fin r → V → Bool) :=
  scan (fun i => score p K H z (y i))
    ((List.finRange r).head (present hr)) (List.finRange r).tail

/-- The selector has no input for a distribution, true real number
or exact real comparator. -/
def select : Terms.Selector V m N r :=
  fun z y => (tournament p K H hr z y).1

/-- Exactly r−1 comparisons and one evaluation per measurement. -/
theorem budget (z : Fin m → Fin (N+1)) (y : Fin r → V → Bool) :
    (tournament p K H hr z y).2.2 + 1 = r := by
  rw [tournament,(scan_spec _ _ _).2.1,
    ← List.length_cons (a := (List.finRange r).head (present hr)),List.cons_head_tail,
    List.length_finRange]

/-- The resulting index is an actual maximizer of the rounded cost. -/
theorem maximal {A : Terms V m} (hp : describes p K A) (hB : 0 < B) (hN : 0 < N) :
    A.maximal B (select p K A.support (N := N) hr) := by
  intro z y i
  let f (j : Fin r) := score p K A.support z (y j)
  obtain ⟨he,_,h⟩ := scan_spec f ((List.finRange r).head (present hr)) (List.finRange r).tail
  rw [List.cons_head_tail] at h
  rw [← compare p hp hB hN,le_iff]
  exact (h i (List.mem_finRange i)).trans_eq (congrArg value he)

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Quadratic
