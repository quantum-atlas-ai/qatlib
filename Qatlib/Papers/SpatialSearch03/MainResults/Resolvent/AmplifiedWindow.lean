/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AmplifiedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The coherent O(√N log N) search in four dimensions

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.ExactAmplification
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact
open Qatlib.Foundations.PureStateMath
open scoped InnerProductSpace

open Real

/-- Footnote 5 throughout the full detuning window. A single program and a single
ancillary parameter work for every unknown mark. The cost includes reversible
evolution, one unit per instruction, and the controlled phase tests. The theorem
assumes exact coherent access and does not charge for synthesizing real angles. -/
theorem four_amplification (A : ℝ) (ha : 0 ≤ A) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ : ℝ,
      |γ - continuum 4| ≤ A * Real.sqrt (log ((n:ℝ)^4) / (n:ℝ)^4) →
      ∃ t : ℝ, 0 < t ∧
        let u := walkDesign n 4 γ t
        0 ≤ u.1 ∧ u.1 ≤ 1 ∧ (∀ w : V n 4, ExactReadout γ w t) ∧
        (ExactAmplification.calls u.2 : ℝ) ≤ K * Real.sqrt (log ((n:ℝ)^4)) ∧
        coherentCost n 4 γ t ≤ C * Real.sqrt ((n:ℝ)^4) * log ((n:ℝ)^4) := by
  have hd := zero_lt_one.trans_le (bound_ge 4)
  have hb : 0 ≤ windowCost 4 A := by
    unfold windowCost
    exact mul_nonneg (by linarith [budget_ge 4]) hd.le
  have hk := callFactor_pos hb hd
  have hc : 0 < coherentFactor (windowCost 4 A) (bound 4) := by
    unfold coherentFactor
    positivity
  obtain ⟨N,hN⟩ := four_window A ha
  obtain ⟨M,hM⟩ := exists_nat_gt (exp 1)
  refine ⟨_,_,hk,hc,max N M,?_⟩
  intro n hn inst γ hγ
  have ht : 1 ≤ log n := by
    apply (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (NeZero.pos n))).mpr
    exact hM.le.trans (Nat.cast_le.mpr (by omega : M ≤ n))
  have hg : 1 ≤ log ((n:ℝ)^4) := by rw [Real.log_pow,Nat.cast_ofNat];linarith
  exact (hN n (by omega) γ hγ).amplify hb hd hg

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
