/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Repetitions
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Accuracy
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator

@[expose] public section

/-!
# Joint law for the exhaustive quantum grid search

Enumerate every grid point and execute r independent copies at each.
This procedure does not need the exact value of any objective.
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

/-- Row indices for the whole angle grid. -/
abbrev Row (p N : ℕ) := Fin (Fintype.card (Grid p N))

/-- The complete data collected by the search. -/
abbrev Data (V : Type) (p N r : ℕ) := Row p N → Fin r → V → Bool

/-- Convert an integer row to the corresponding two angle vectors. -/
def setting (i : Row p N) : Angles p :=
  angles ((Fintype.equivFin (Grid p N)).symm i)

/-- The number of circuit executions is a polynomial in the resolution
at fixed depth, times the number of repetitions per grid point. -/
theorem sweep_size : Fintype.card (Row p N × Fin r) = (N+1)^(2*p) * r := by
  rw [Fintype.card_prod,Fintype.card_fin r]
  unfold Row
  rw [Fintype.card_fin,grid_count]

/-- Independently prepare and measure the same QAOA state r times. -/
def record (r : ℕ) (a : Angles p) : FinDist (Fin r → V → Bool) where
  prob := (law C a.1 a.2).probOf
  nonneg := fun _ => Finset.prod_nonneg fun _ _ => (law C a.1 a.2).nonneg _
  sum_one := (law C a.1 a.2).sum_probOf r

/-- Joint law on all the samples, independent between and within rows. -/
def sweep (p N r : ℕ) : FinDist (Data V p N r) :=
  independentSampleLaw fun i : Row p N => record C r (setting i)

/-- Probability of a specified table of strings, expressed directly in
terms of the physical Born probabilities for the prescribed angles. -/
theorem sweep_prob (ω : Data V p N r) :
    (sweep C p N r).prob ω = ∏ i, ∏ j,
      probability (setting i).1 (setting i).2 C.cost (ω i j) := rfl

/-- Testing one specified row under the joint law gives the ordinary
independent-record event probability at the corresponding angles. -/
theorem row_event (i : Row p N) (E : (Fin r → V → Bool) → Prop) [DecidablePred E] :
    (sweep C p N r).expect (fun ω => if E (ω i) then 1 else 0) =
      (law C (setting i).1 (setting i).2).probEvent E := by
  have h := independentSampleLaw_expect_coord (fun j : Row p N => record C r (setting j))
    i (fun v => if E v then 1 else 0)
  refine h.trans ?_
  simp [expect,probEvent,record,Finset.sum_filter]

end Sampling

end Qatlib.Papers.QAOAOrig14.MainResults
