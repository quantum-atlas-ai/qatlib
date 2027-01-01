/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic.Theorem6

@[expose] public section

/-!
# Uniform seed trials and the positive-support condition in Section 3
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Heuristic

open Filter
open Real (sqrt)
open scoped ENNReal Topology
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt
open Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic

variable {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]

/-- Search the seed space using the Fourier column indexed by zero. -/
def index (G : (X → Bool) → R → X) (F : X → Bool) (i : Fin (Fintype.card R)) :=
  G F ((Fintype.equivFin R).symm i)

omit [Fintype X] [DecidableEq X] [Nonempty R] in
/-- Reindexing the finite seed space preserves the number of successful choices. -/
theorem hits (F : X → Bool) (G : (X → Bool) → R → X) :
    (goodSeeds F (index G)).card = (goodSeeds F G).card := by
  refine Finset.card_bij (fun i _ => (Fintype.equivFin R).symm i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ he => (Fintype.equivFin R).symm.injective he
  · intro r hr
    refine ⟨(Fintype.equivFin R) r, ?_, Equiv.symm_apply_apply _ _⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa only [index, Equiv.symm_apply_apply] using (Finset.mem_filter.mp hr).2

omit [Fintype X] [DecidableEq X] in
/-- The geometric trial mean is infinite on an empty good-seed set. A positive
count gives exactly the reciprocal success probability. -/
theorem trial_mean (F : X → Bool) (G : (X → Bool) → R → X) :
    let m := (goodSeeds F G).card
    trials Fintype.card_pos F (index G) =
      if m = 0 then ⊤ else ENNReal.ofReal ((Fintype.card R : ℝ) / m) := by
  intro m
  split
  · next he => exact no_seed _ F _ ((hits F G).trans he)
  · next he =>
    rw [hit_trials _ F _ (by rw [hits]; exact Nat.pos_of_ne_zero he), ratio, hits]

/-- For a finite family, finite classical expectation is equivalent to the
existence of a successful seed on every input with nonzero probability. -/
theorem support_iff (D : PMF (X → Bool)) (G : (X → Bool) → R → X) :
    classicalTime Fintype.card_pos D (index G) ≠ ⊤ ↔
      ∀ F ∈ D.support, 0 < (goodSeeds F G).card := by
  constructor
  · intro h F hf
    exact (hits F G) ▸ finite_support_hits _ D (index G) h F hf
  · intro h
    refine ENNReal.sum_ne_top.mpr fun F _ => ?_
    by_cases hf : F ∈ D.support
    · rw [trial_mean, ite_eq_right (h F hf).ne']
      exact ENNReal.mul_ne_top (D.apply_ne_top F) ENNReal.ofReal_ne_top
    · rw [PMF.mem_support_iff] at hf
      simp [not_not.mp hf]

/-- The printed average is the mean of actual classical trial counts. -/
theorem classical_mean (D : PMF (X → Bool)) (G : (X → Bool) → R → X)
    (h : ∀ F ∈ D.support, 0 < (goodSeeds F G).card) :
    (classicalTime Fintype.card_pos D (index G)).toReal =
      ∑ F, (D F).toReal * ((Fintype.card R : ℝ) / (goodSeeds F G).card) := by
  rw [classical_identity _ D _ ((support_iff D G).mpr h)]
  simp only [ratio, hits]

end Qatlib.Papers.QCounting98.MainResults.Heuristic
