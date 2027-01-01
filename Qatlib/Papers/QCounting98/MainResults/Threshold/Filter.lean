/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Threshold.Norm
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.NegativeAdversary

@[expose] public section

/-!
# Each query coordinate cuts a matching of the two threshold layers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Threshold

open Finset
open Qatlib.Concepts.GraphConnect.LowerReduct
open scoped Matrix.Norms.L2Operator

variable {N t : ℕ} {s r : Finset (Fin N)}

open Qatlib.Concepts.QueryWordCore.QueryMachinery

/-- On isolated rows use a fixed promise input `p`. This permits an algorithm that is
only correct at the two adjacent Hamming weights. -/
def promiseIndex (t : ℕ) (p s : Finset (Fin N)) : Finset (Fin N) :=
  if s.card = t ∨ s.card = t + 1 then s else p

/-- Characteristic function used by the actual bit oracle for each adversary row. -/
def boundaryInput (t : ℕ) (p s : Finset (Fin N)) (i : Fin N) : Bool :=
  decide (i ∈ promiseIndex t p s)

/-- A nonzero matrix entry compares actual inputs that differ at exactly one index. -/
theorem unique_change (p : Finset (Fin N)) (h : r ∈ adjacent t s) (i : Fin N)
    (hd : boundaryInput t p s i ≠ boundaryInput t p r i) (j : Fin N) :
    j ∈ r ↔ if j = i then j ∉ s else j ∈ s := by
  have hw := adjacent_weights h
  have hs : s.card = t ∨ s.card = t + 1 := by omega
  have hr : r.card = t ∨ r.card = t + 1 := by omega
  simp only [boundaryInput, promiseIndex, ite_eq_left hs, ite_eq_left hr] at hd
  rcases mem_adjacent.mp h with ⟨_, k, hk, rfl⟩ | ⟨_, k, hk, rfl⟩
  · have e : i = k := by
      by_contra hn
      simp [hn] at hd
    subst k
    by_cases eq : j = i
    · subst j; simp [hk]
    simp [eq]
  have e : i = k := by
    by_contra hn
    simp [hn] at hd
  subst k
  by_cases eq : j = i
  · subst j; simp [hk]
  simp [eq]

private def crossing (t : ℕ) (p : Finset (Fin N)) (i : Fin N) (s : Finset (Fin N)) :=
  (adjacent t s).filter (fun r => boundaryInput t p s i ≠ boundaryInput t p r i)

private theorem crossing_bound (p : Finset (Fin N)) (i : Fin N) :
    (crossing t p i s).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha, hia⟩ := mem_filter.mp ha
  obtain ⟨hb, hib⟩ := mem_filter.mp hb
  ext j
  exact (unique_change p ha i hia j).trans (unique_change p hb i hib j).symm

/-- Every coordinate filter is the adjacency matrix of a partial matching. -/
theorem filtered_norm (t : ℕ) (p : Finset (Fin N)) (i : Fin N) :
    ‖advFilter (boundaryInput t p) (boundaryMatrix N t) i‖ ≤ 1 := by
  have he : advFilter (boundaryInput t p) (boundaryMatrix N t) i =
      relationMatrix (crossing t p i) := by
    ext a b
    by_cases h : boundaryInput t p a i = boundaryInput t p b i <;>
      simp [advFilter, boundaryMatrix, relationMatrix, crossing, h]
  rw [he]
  have hs : ∀ a b, b ∈ crossing t p i a ↔ a ∈ crossing t p i b := by
    intro a b
    simp only [crossing, mem_filter]
    exact and_congr adjacent_symm ne_comm
  have hh := relation_norm_le_sqrt_load (crossing t p i) 1 hs (fun a b _ => by
    simpa only [one_mul] using Nat.mul_le_mul
      (crossing_bound (s := a) (t := t) p i) (crossing_bound (s := b) (t := t) p i))
  simpa using hh

/-- The maximum operator norm charged to a bit query is at most one. -/
theorem query_norm (t : ℕ) (p : Finset (Fin N)) :
    advFilterBound (boundaryInput t p) (boundaryMatrix N t) ≤ 1 := by
  have hf : ∀ (l : List ℝ) (x : ℝ), x ≤ 1 → (∀ y ∈ l, y ≤ 1) → l.foldl max x ≤ 1 := by
    intro l
    induction l with
    | nil => intro x hx _; exact hx
    | cons a l ih =>
      intro x hx h
      exact ih _ (max_le hx (h a (by simp))) (fun y hy => h y (List.mem_cons_of_mem _ hy))
  apply hf _ _ zero_le_one
  intro y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  exact filtered_norm t p i

end Qatlib.Papers.QCounting98.MainResults.Threshold
