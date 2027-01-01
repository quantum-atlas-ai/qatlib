/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Sampling.Repetition
public import Qatlib.Papers.QAOACSP16.MainResults.Variance.Measured
public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Selector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Returning a string from the quantum samples

The outer probability is over the predicate draw and the inner
probability is over repeated measurements of that very instance.
The selector uses just the ordinary Boolean clause test on each
candidate, not exact expected scores or an optimization oracle.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Trial

open PredicateFour.CSPFamily PredicateFour.CSPModel Estimate Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection (bestIndex le_bestIndex)

variable {V P : Type} {m r k D : ℕ} {s v : ℝ}

/-- Count binary predicates directly from the outcome string. -/
def count (test : Fin m → P → (V → Bool) → Bool) (ω : Fin m → P) (x : V → Bool) : ℕ :=
  ∑ i, if test i (ω i) x then 1 else 0

/-- Select an actual measurement of maximum observed count. -/
def answer (test : Fin m → P → (V → Bool) → Bool) (ω : Fin m → P) (hr : 0 < r)
    (y : Fin r → V → Bool) : V → Bool :=
  y (bestIndex hr fun i => count test ω (y i))

variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] {F : CSPFamily V P}
variable {test : Fin F.m → P → (V → Bool) → Bool}

/-- Faithful Boolean implementation of the sampled predicate tables. -/
def implements (F : CSPFamily V P) (test : Fin F.m → P → (V → Bool) → Bool) : Prop :=
  ∀ i p z, (if test i p z then (1:ℝ) else 0) = (F.pred i p).val z

omit [DecidableEq V] in
/-- Faithful Boolean tests give the required range. -/
theorem boolean (he : implements F test) : F.BooleanValues := by
  intro i p z
  rw [← he]
  split <;> norm_num

omit [DecidableEq V] in
/-- Integer evaluation is the actual CSP score. -/
theorem count_eq (he : implements F test) (ω : Fin F.m → P) (z : V → Bool) :
    (count test ω z : ℝ) = satValue (F.instance ω) z := by
  rw [count,satValue,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (F.pred i (ω i)).val z
  rw [← he]
  split <;> simp

omit [DecidableEq V] in
/-- The returned string dominates every shot of the record. -/
theorem maximal (he : implements F test) (ω : Fin F.m → P) (hr : 0 < r)
    (y : Fin r → V → Bool) (i : Fin r) :
    satValue (F.instance ω) (y i) ≤ satValue (F.instance ω) (answer test ω hr y) := by
  rw [← count_eq he,← count_eq he,answer]
  exact Nat.cast_le.mpr (le_bestIndex hr (fun j => count test ω (y j)) i)

/-- Gain retained in the returned assignment, after a second factor
of two of slack for converting the expected score to a sample. -/
def gap (k D : ℕ) (v : ℝ) := Selection.rate k v / (4*Real.sqrt D)

/-- Positive margin under a nondegenerate selection. -/
theorem gap_pos (k : ℕ) (hD : 0 < D) (hv : 0 < v) : 0 < gap k D v :=
  div_pos (Selection.rate_pos k hv) (by positivity)

variable (T : Selection F) (he : implements F test) (hD : 0 < D) (hv : 0 < v)
variable (hr : 0 < r) (hs : 0 < s) (hc : Real.log s / gap k D v ≤ r)
include he hD hv hr hs hc

/-- Conditional success on each instance meeting the expected-score
threshold of Eq. (4.35). -/
theorem on_instance (ω : Fin F.m → P)
    (hw : Selection.rate k v * F.m / (2 * Real.sqrt D) ≤
      T.advantage (angle k) (phaseAngle D) ω) :
    1 - 1/s ≤ (shots (T.drive.cost ω) (angle k) (phaseAngle D)).probEvent
      (fun y => mu (F.instance ω) + gap k D v ≤
        satFraction (F.instance ω) (answer test ω hr y)) := by
  let X := F.instance ω
  let L := shots (T.drive.cost ω) (angle k) (phaseAngle D)
  have hm : 0 < (F.m:ℝ) := Nat.cast_pos.mpr F.hm
  have hp := gap_pos k hD hv
  have ht : 0 ≤ mu X + gap k D v :=
    add_nonneg (mu_nonneg X (fun i z => (boolean he i (ω i) z).1)) hp.le
  have hf (z) : satValue X z ≤ F.m :=
    satValue_le_m X z (fun i x => (boolean he i (ω i) x).2)
  have hm' : (mu X + gap k D v)*F.m + gap k D v*F.m ≤ L.expect (satValue X) := by
    have hi : Selection.rate k v * F.m / (2 * Real.sqrt D) = 2 * gap k D v * F.m := by
      unfold gap
      ring
    rw [hi,Selection.advantage] at hw
    change _ ≤ T.output (angle k) (phaseAngle D) ω
    unfold X
    linarith
  have good := selected L _ (mul_nonneg ht hm.le) hm hf hm' (answer test ω hr)
    (maximal he ω hr)
  have step (z : V → Bool) :
      mu X + gap k D v ≤ satFraction X z ↔ (mu X + gap k D v)*F.m ≤ satValue X z :=
    le_div_iff₀ hm
  refine (confidence hs hp hc).trans ?_
  simpa only [X,step] using good

/-- The corrected typical-instance assertion with separate input and
measurement error probabilities, for any predetermined selection
whose total second moment is at least v times the number of clauses. -/
theorem typical (ht : F.Typical) (hw : F.BoundedArity k) (hd : F.BoundedDegree (D+1))
    (hk : 0 < k) (hm : v * F.m ≤ T.mass)
    (hl : Selection.slack k ≤ Selection.rate k v * Real.sqrt D) :
    1 - failure k D F.m (Selection.rate k v) ≤
      eventMass F.instanceLaw (fun ω =>
        1 - 1/s ≤ (shots (T.drive.cost ω) (angle k) (phaseAngle D)).probEvent
          (fun y => mu (F.instance ω) + gap k D v ≤
            satFraction (F.instance ω) (answer test ω hr y))) :=
  (T.instance_tail (boolean he) hw hd hk ht hD hv hm hl).trans
    (eventMass_mono _ _ _ fun ω h => on_instance T he hD hv hr hs hc ω h)

end Qatlib.Papers.QAOACSP16.MainResults.Trial
