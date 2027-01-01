/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Generalized.Weighted
public import Qatlib.Papers.QAOACSP16.TypicalQaoa.XorSupport

@[expose] public section

/-!
# The common-law model of generalized Max-XOR

The old variance upper bound does not ensure positive variance.
The additional assumptions give an amplitude cap and a floor on
the average variance, uniformly in the size and degree.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Generalized

open Readout PredicateFour.CSPModel Estimate Trial TypicalQaoa.XorSupport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {V P : Type} [Fintype V] [Fintype P] [DecidableEq P] (F : XorFamily V P)

/-- The signed driver for the original common-law definition. -/
def ofFamily : Drive V P F.m where
  support := F.scope
  active := F.scope_nonempty
  law := fun _ => F.law
  amplitude := F.coeff

/-- Exact variance floor translated to the total second moment. -/
theorem total_variance :
    mass (ofFamily F) = ∑ i, F.law.variance (F.coeff i) := by
  simp only [mass,Drive.second,ofFamily,FinDist.variance,F.coeff_zero_mean,sub_zero]

variable [DecidableEq V] {k D : ℕ} {w B s : ℝ}

/-- Corrected Lemma 4 for the paper's objective with arbitrary
additive constant µ. The variance floor and coefficient cap
give a size-independent gain at fixed k. -/
theorem common_law (hB : 0 < B) (hb : ∀ i p, |F.coeff i p| ≤ B)
    (hw : F.toFamily.BoundedArity k) (hd : F.toFamily.BoundedDegree (D+1))
    (hk : 0 < k) (hD : 0 < D) (hw' : 0 < w)
    (hmass : w * F.m ≤ ∑ i, F.law.variance (F.coeff i))
    (hl : Selection.slack k ≤ Selection.rate k (w/(2*B)^2) * Real.sqrt D)
    (hs : 0 < s) (μ : ℝ) :
    let v := w/(2*B)^2
    1 - (32*(k:ℝ)^2 / Selection.rate k v ^ 2)*((D:ℝ)^3/F.m) ≤
      eventMass F.toFamily.instanceLaw (fun ω =>
        1 - 1/s ≤ (shots (satValue (F.toFamily.instance ω)) (angle k)
          (phaseAngle D / (2*B))).probEvent (fun y =>
          μ + 2*B * gap k D v ≤ μ + satFraction (F.toFamily.instance ω)
            (best (satValue (F.toFamily.instance ω)) (rounds_pos k D v s) y))) := by
  intro v
  rw [← total_variance] at hmass
  have h := weighted (A := ofFamily F) hB hb F.coeff_zero_mean hw hd F.hm hk hD hw'
    hmass hl hs
  refine h.trans (eventMass_mono _ _ _ ?_)
  intro ω hω
  refine hω.trans (record_mono _ _ _ ?_)
  intro y hy
  exact add_le_add_right ((le_div_iff₀ (Nat.cast_pos.mpr F.hm)).mpr hy) μ

end Qatlib.Papers.QAOACSP16.MainResults.Generalized
