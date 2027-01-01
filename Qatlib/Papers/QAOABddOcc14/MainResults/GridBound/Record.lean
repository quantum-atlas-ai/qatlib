/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Cap
public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Sweep

@[expose] public section

/-!
# Actual circuit samples at every point of the univariate search
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Real (log exp sqrt)

open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist Physical
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {n D d r : ℕ} {A : E3Instance n}

/-- All observed assignments, row by row, with r trials per setting. -/
abbrev Table (n d r : ℕ) := Fin (order d + 1) → Fin r → Basis n

/-- Prescribed single-layer angles for an indexed row. -/
def point (i : Fin (order d + 1)) : Optimization.Angles 1 :=
  (fun _ => Real.pi/4, fun _ => angle d (order d) i)

/-- Execute independent copies at each of the candidate angles. -/
def records (A : E3Instance n) (d r : ℕ) : FinDist (Table n d r) :=
  independentSampleLaw fun i : Fin (order d + 1) => Sampling.record (clauses A) r (point i)

/-- The joint law uses exactly the measured weights from the archived
amplitude model, including the shift of the physical cost operator. -/
theorem records_prob (ω : Table n d r) :
    (records A d r).prob ω = ∏ i : Fin (order d + 1), ∏ j : Fin r,
      measWeight A (angle d (order d) i) (Real.pi/4) (ω i j) := by
  change (∏ i : Fin (order d + 1), ∏ j : Fin r,
    probability (p := 1) (fun _ => Real.pi/4) (fun _ => angle d (order d) i)
      (clauses A).cost (ω i j)) = _
  simp_rw [weight]

/-- The probability of any single-row event under this full search. -/
theorem row (i : Fin (order d + 1)) (E : (Fin r → Basis n) → Prop) [DecidablePred E] :
    (records A d r).expect (fun ω => if E (ω i) then 1 else 0) =
      (Sampling.law (clauses A) (point i).1 (point i).2).probEvent E := by
  have h := independentSampleLaw_expect_coord (fun j : Fin (order d + 1) =>
    Sampling.record (clauses A) r (point j)) i (fun v => if E v then 1 else 0)
  refine h.trans ?_
  simp [expect,probEvent,Sampling.record,Finset.sum_filter]

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
