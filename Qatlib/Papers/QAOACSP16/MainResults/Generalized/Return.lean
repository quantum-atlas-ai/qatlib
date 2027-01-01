/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Generalized.Gain
public import Qatlib.Papers.QAOACSP16.MainResults.Sampling.Nondegenerate
public import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Selecting an assignment by comparing its real signed scores

The selection only compares outcomes of the experiment. The
result presumes an exact order comparison on the input scores.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Generalized

open Readout Dependence Estimate Trial
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {X : Type} {r : ℕ}

/-- Compare the scores in the record, with ties decided by order. -/
def best (f : X → ℝ) (hr : 0 < r) (y : Fin r → X) :=
  y (((List.finRange r).argmax (fun i => f (y i))).getD ⟨0,hr⟩)

/-- The selected observed string attains the largest observed score. -/
theorem best_ge (f : X → ℝ) (hr : 0 < r) (y : Fin r → X) (i : Fin r) :
    f (y i) ≤ f (best f hr y) := by
  refine List.le_of_mem_argmax (f := fun i => f (y i)) (List.mem_finRange i) ?_
  cases h : (List.finRange r).argmax (fun i => f (y i)) with
  | none =>
    have h' := List.argmax_eq_none.mp h
    have hi := List.mem_finRange i
    simp [h'] at hi
  | some j => simp

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {m k D : ℕ} {v s : ℝ} {A : Drive V P m}

/-- A fixed-angle measurement followed by real-score comparisons
gives a high-probability assignment for the center of Lemma 4.
The baseline µ is restored by adding it to both sides. -/
theorem typical (hb : A.bounded) (hc : A.centered) (hw : ∀ i, (A.support i).card ≤ k)
    (hd : A.degree (D+1)) (hm : 0 < m) (hk : 0 < k) (hD : 0 < D) (hv : 0 < v)
    (hmass : v * m ≤ mass A) (hl : Selection.slack k ≤ Selection.rate k v * Real.sqrt D)
    (hs : 0 < s) :
    1 - (32*(k:ℝ)^2 / Selection.rate k v ^ 2)*((D:ℝ)^3/m) ≤
      eventMass A.samples (fun ω =>
        1 - 1/s ≤ (shots (A.cost ω) (angle k) (phaseAngle D)).probEvent
          (fun y => gap k D v * m ≤ A.cost ω (best (A.cost ω) (rounds_pos k D v s) y))) := by
  refine (sub_le_sub_left (failure_le hk hD m (Selection.rate k v)) _).trans ?_
  refine (instance_bound hb hc hw hd hD hv hmass hl hm hk).trans (eventMass_mono _ _ _ ?_)
  intro ω h
  let L := shots (A.cost ω) (angle k) (phaseAngle D)
  have hp := gap_pos k hD hv
  have hm' : 0 < (m:ℝ) := by positivity
  have he : gap k D v * m + gap k D v * m ≤ L.expect (A.cost ω) := by
    refine le_trans (le_of_eq ?_) h
    unfold gap
    ring
  exact (confidence hs hp (rounds_ge k D v s)).trans
    (selected L _ (mul_pos hp hm').le hm' (cap A hb ω) he _ (best_ge _ (rounds_pos _ _ _ _)))

end Qatlib.Papers.QAOACSP16.MainResults.Generalized
