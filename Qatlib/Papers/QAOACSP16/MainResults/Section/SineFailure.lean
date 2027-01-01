/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.MergedBlock
public import Qatlib.Papers.QAOACSP16.MainResults.Section.PhaseLadder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The adaptive sine expectation is negative by a fixed amount

We use an unconditional sign second moment. This avoids replacing
the distribution of the marked bit by an independent draw when it
also participates in the merged coefficient.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Collision

open Estimate PredicateFour.CSPFamily
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {m D n : ℕ} (hm : 0 < m)

/-- Left hand side of (A.7) with the actual adaptive coefficients. -/
def sine (D : ℕ) (i : Fin m) :=
  (family D hm).instanceLaw.expect fun ω =>
    selected hm D i ω * Real.sin (2*phaseAngle D*merged hm D i ω)

variable (hd : D ≤ m) (hD : 0 < D) (hg : phaseAngle D ≤ 1/4)
variable (hl : 0 ≤ Real.sqrt D / 4 - trough n) (hu : Real.sqrt D / 4 - trough n ≤ 1/4)
include hd hD hg hl hu

/-- A pointwise upper bound under either choice of the marked bit. -/
theorem realization {i : Fin m} (hi : i.val < D) (ω : Fin m → Bool) :
    selected hm D i ω * Real.sin (2*phaseAngle D*merged hm D i ω) ≤
      1/4 * ((if ω i then -1 else 0) + 3/16 + (phaseAngle D/4)^2 * imbalance D ω ^ 2) := by
  rw [value]
  cases hw : ω i
  · rw [private_value hm _ _ _ hw,show 2*phaseAngle D*(1/4) = phaseAngle D/2 by ring]
    simp only [Bool.false_eq_true,ite_false,zero_add]
    have hs := Real.sin_le (half_pos (phase_scale hD).1).le
    linarith only [hg,hs,mul_nonneg (sq_nonneg (phaseAngle D/4)) (sq_nonneg (imbalance D ω))]
  · rw [shared_value hm hd hi _ hw,ite_eq_left rfl]
    linarith only [shared_phase hD hl hu (imbalance D ω)]

/-- Uniform negative result on all marked labels of the block. -/
theorem negative {i : Fin m} (hi : i.val < D) : sine hm D i ≤ -1/16 := by
  let L : FinDist (Fin m → Bool) := (family D hm).instanceLaw
  have hw : L.expect (fun ω => if ω i then -1 else 0) = -1/2 := by
    exact (independentSampleLaw_expect_coord (fun _ : Fin m => uniformBool) i
      (fun p => if p then -1 else 0)).trans (by norm_num [uniformBool_expect])
  have hz : L.expect (fun ω => imbalance D ω ^ 2) = D := moment hm hd
  have h := Greedy.Avg.mono L (realization hm hd hD hg hl hu hi)
  rw [Greedy.Avg.mul,Greedy.Avg.add,Greedy.Avg.add,Greedy.Avg.constant,
    Greedy.Avg.mul,hw,hz] at h
  refine h.trans ?_
  linarith only [(phase_scale hD).2.2.1]

end Qatlib.Papers.QAOACSP16.MainResults.Collision
