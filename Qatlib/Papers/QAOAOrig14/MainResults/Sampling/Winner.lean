/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Sweep
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Selecting the largest measured score

An explicit finite search over the record suffices. The row close to
the optimal value enters only the proof of the success probability.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist

namespace Sampling
open Optimization

variable (C : Clauses V I) {N r : ℕ}

omit [DecidableEq V] [Fintype V] in
/-- A nonempty finite measurement table has a largest observed score. -/
theorem exists_winner (hr : 0 < r) (ω : Data V p N r) :
    ∃ u : Row p N × Fin r, ∀ i j, C.cost (ω i j) ≤ C.cost (ω u.1 u.2) := by
  let g : Grid p N := (fun _ => 0, fun _ => 0)
  let a : Row p N × Fin r := (Fintype.equivFin _ g,⟨0,hr⟩)
  obtain ⟨u,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun q : Row p N × Fin r => C.cost (ω q.1 q.2)) ⟨a,Finset.mem_univ _⟩
  exact ⟨u,fun i j => h (i,j) (Finset.mem_univ _)⟩

/-- Row and repetition of a highest scoring observed string, with
arbitrary tie breaking. -/
def winner (hr : 0 < r) (ω : Data V p N r) : Row p N × Fin r :=
  (exists_winner C hr ω).choose

/-- Return an actual string in the record. -/
def output (hr : 0 < r) (ω : Data V p N r) :=
  ω (winner C hr ω).1 (winner C hr ω).2

omit [DecidableEq V] [Fintype V] in
/-- Every observed score is bounded by the returned score. -/
theorem le_output (hr : 0 < r) (ω : Data V p N r) (i : Row p N) (j : Fin r) :
    C.cost (ω i j) ≤ C.cost (output C hr ω) :=
  (exists_winner C hr ω).choose_spec i j

/-- If one good row exists, the winner is at least as likely to meet
its target. No knowledge of that row is required to select the output. -/
theorem row_le_output (hr : 0 < r) (i : Row p N) {x y : ℝ} (hxy : x ≤ y) :
    (law C (setting i).1 (setting i).2).probEvent (fun v : Fin r → V → Bool =>
      ∃ j, y ≤ C.cost (v j)) ≤
      (sweep C p N r).expect (fun ω => if x ≤ C.cost (output C hr ω) then 1 else 0) := by
  rw [← row_event]
  unfold expect
  refine Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left ?_ ((sweep C p N r).nonneg ω)
  dsimp only
  by_cases h : ∃ j, y ≤ C.cost (ω i j)
  · rw [ite_eq_left h]
    obtain ⟨j,hj⟩ := h
    rw [ite_eq_left (hxy.trans (hj.trans (le_output C hr ω i j)))]
  · rw [ite_eq_right h]
    split <;> simp

/-- Grid search on page 3 with separate discretization and sampling
errors. The target holds for the actual winner, not merely in mean. -/
theorem grid_output (p : ℕ) {ε δ s : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs : 0 < s) (hN : 0 < N) (hr : 0 < r)
    (hmesh : scale (Fintype.card I) (Fintype.card V) p / ε ≤ N)
    (hreps : Real.log s * (Fintype.card I + δ) / δ ≤ r) :
    1 - 1/s ≤ (sweep C p N r).expect (fun ω =>
      if maximum C p - (ε + δ) ≤ C.cost (output C hr ω) then 1 else 0) := by
  obtain ⟨g,hg⟩ := near_maximum C p hε hN hmesh
  let i : Row p N := Fintype.equivFin _ g
  have he : setting i = angles g := by simp [i,setting]
  refine (success C (setting i).1 (setting i).2 hδ hs hreps).trans
    (row_le_output C hr i ?_)
  rw [he]
  unfold objective at hg
  linarith only [hg]

end Sampling

end Qatlib.Papers.QAOAOrig14.MainResults
