/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Generalized.Observations
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The generalized Max-XOR guarantee at fixed angles

The average second moment of the signed coefficients must be
bounded below by a positive constant to obtain a uniform gain.
Different finite laws and nonsymmetric laws are allowed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Generalized

open Readout Dependence Estimate
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {m k D : ℕ} {v : ℝ} {A : Drive V P m} (hb : A.bounded) (hc : A.centered)
variable (hw : ∀ i, (A.support i).card ≤ k) (hd : A.degree (D+1)) (hD : 0 < D)
include hb hc hw hd hD

/-- Finite expectation bound for the actual objective of (4.3). -/
theorem lower :
    gain k * mass A / Real.sqrt D - m * (Estimate.error k / D) ≤
      A.samples.expect (value A (angle k) (phaseAngle D)) := by
  rw [funext (value_sum A (angle k) (phaseAngle D)),expect_sum]
  have he (i : Fin m) :
      gain k * A.second i / Real.sqrt D - Estimate.error k / D ≤
        A.samples.expect (observed A (angle k) (phaseAngle D) i) :=
    selected_at_degree hb hc hd hD (hw i)
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => he i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_div,← Finset.mul_sum]
  rfl

variable (hv : 0 < v) (hmass : v * m ≤ mass A)
variable (hl : Selection.slack k ≤ Selection.rate k v * Real.sqrt D)
include hmass hl

/-- Positive mean improvement for the angles chosen before sampling. -/
theorem average :
    Selection.rate k v * m / Real.sqrt D ≤
      A.samples.expect (value A (angle k) (phaseAngle D)) := by
  have he : Estimate.error k ≤ Selection.slack k :=
    le_mul_of_one_le_left (error_pos k).le (one_le_pow₀ (by norm_num))
  have hq : Estimate.error k / D ≤ Selection.rate k v / Real.sqrt D := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right (he.trans hl) (Real.sqrt_nonneg _)).trans_eq
      (by rw [mul_assoc,← sq,Real.sq_sqrt (by positivity)])
  refine le_trans ?_ (lower hb hc hw hd hD)
  calc
    _ = gain k * (v * m) / Real.sqrt D - m * (Selection.rate k v / Real.sqrt D) := by
      unfold Selection.rate
      ring
    _ ≤ _ := sub_le_sub
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (gain_pos k).le)
        (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))

include hv in
/-- Instance probability of the lower bound on the expected
measured score at the specified fixed angles. -/
theorem instance_bound (hm : 0 < m) (hk : 0 < k) :
    1 - failure k D m (Selection.rate k v) ≤
      eventMass A.samples (fun ω => Selection.rate k v * m / (2 * Real.sqrt D) ≤
        value A (angle k) (phaseAngle D) ω) :=
  centered_tail A.support A.law (observed A _ _) (value A _ _) hw hd
    (observed_unit A _ _ hb) (observed_uses A _ _) (value_sum A _ _) hm hk hD
    (Selection.rate_pos k hv) (average hb hc hw hd hD hmass hl)

end Qatlib.Papers.QAOACSP16.MainResults.Generalized
