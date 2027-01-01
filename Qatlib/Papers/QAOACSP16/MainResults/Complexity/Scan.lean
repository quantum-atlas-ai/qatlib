/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.LocalProgram
public import Mathlib.Data.List.ProdSigma

@[expose] public section

/-!
# A counted tournament over the measured assignments

The classical scan carries the winning index and its integer
score. Each new observation uses a single fresh score evaluation
and a single integer comparison.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Table

open Trial PredicateFour.CSPModel PredicateFour.CSPFamily

variable {X : Type} (f : X → ℕ)

/-- Scan with a cached winning score. The last field records the
number of comparisons after evaluating the seed. -/
def scan (seed : X) : List X → X × ℕ × ℕ
  | [] => (seed,f seed,0)
  | a :: as =>
    let b := scan seed as
    let z := f a
    if b.2.1 ≤ z then (a,z,b.2.2+1) else (b.1,b.2.1,b.2.2+1)

/-- The score is current, the comparison count is exact, and
the winner dominates every input in the supplied sequence. -/
theorem scan_spec (seed : X) (w : List X) :
    let b := scan f seed w
    b.2.1 = f b.1 ∧ b.2.2 = w.length ∧ ∀ x ∈ seed :: w, f x ≤ b.2.1 := by
  induction w with
  | nil => simp [scan]
  | cons a as ih =>
    obtain ⟨he,hc,hb⟩ := ih
    rw [scan]
    dsimp only
    split
    · next ha =>
      refine ⟨rfl,by rw [hc];rfl,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact (hb _ List.mem_cons_self).trans ha
      rcases List.mem_cons.mp hx with rfl|hx
      · exact le_rfl
      · exact (hb _ (List.mem_cons_of_mem _ hx)).trans ha
    · next ha =>
      refine ⟨he,by rw [hc];rfl,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hb _ List.mem_cons_self
      rcases List.mem_cons.mp hx with rfl|hx
      · exact (lt_of_not_ge ha).le
      · exact hb _ (List.mem_cons_of_mem _ hx)

variable {V : Type} {m l r : ℕ} (H : Fin m → Finset V) (q : Tables H)

/-- Test every realized table at the corresponding local address. -/
def hits (x : V → Bool) : ℕ := ∑ i, if q i (address (H i) x) then 1 else 0

/-- All observations in row order. -/
def indices (l r : ℕ) := (List.finRange l) ×ˢ (List.finRange r)

/-- The record is nonempty for positive row and shot counts. -/
theorem indices_ne (hl : 0 < l) (hr : 0 < r) : indices l r ≠ [] := by
  have h : (⟨0,hl⟩,⟨0,hr⟩) ∈ indices l r := by simp [indices]
  exact List.ne_nil_of_mem h

/-- Choose a recorded pair of indices by comparing stored integer scores. -/
def tournament (hl : 0 < l) (hr : 0 < r) (y : Fin l → Fin r → V → Bool) :=
  scan (fun i : Fin l × Fin r => hits H q (y i.1 i.2))
    ((indices l r).head (indices_ne hl hr)) (indices l r).tail

/-- Return the stored measurement at the winning index. -/
def winner (hl : 0 < l) (hr : 0 < r) (y : Fin l → Fin r → V → Bool) :=
  let a := tournament H q hl hr y
  y a.1.1 a.1.2

/-- The tournament evaluates lr scores using lr−1 comparisons
and attains the largest hit count over the observed samples. -/
theorem tournament_spec (hl : 0 < l) (hr : 0 < r) (y : Fin l → Fin r → V → Bool) :
    (tournament H q hl hr y).2.2 + 1 = l*r ∧
    ∀ t i, hits H q (y t i) ≤ hits H q (winner H q hl hr y) := by
  let g (i : Fin l × Fin r) := hits H q (y i.1 i.2)
  have he := List.cons_head_tail (indices_ne hl hr)
  obtain ⟨hs,hc,hb⟩ := scan_spec g ((indices l r).head (indices_ne hl hr)) (indices l r).tail
  rw [he] at hb
  constructor
  · change (scan g _ _).2.2 + 1 = _
    rw [hc,← List.length_cons (a := (indices l r).head (indices_ne hl hr)),he]
    simp [indices,List.length_product]
  · intro t i
    exact (hb (t,i) (by simp [indices])).trans_eq hs

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Table
