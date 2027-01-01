/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Dense

@[expose] public section

/-!
# Remark 3 in the regime covered by explicit dense synthesis

The additional threshold is shown in the theorem. No cost for free
coherent table access or free rotations is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Native

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

/-- Time and accuracy factor in the gate bound of Remark 3. -/
def factor (τ ε : ℝ) := τ * Real.log (τ/ε)^2 / Real.log (Real.log (τ/ε))

theorem factor_lower {τ ε : ℝ} (ht : 0 ≤ τ) (hx : 1 < Real.log (τ/ε)) :
    τ * Real.log (τ/ε) ≤ factor τ ε := by
  have hp : 0 < Real.log (τ/ε) := zero_lt_one.trans hx
  apply (le_div_iff₀ (Real.log_pos hx)).mpr
  have h := (Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg ht hp.le)).trans_eq (by ring)

variable (d : Fin D ≃ Reg n)

/-- A concrete nonuniform gate count when the indicated time-precision
product dominates the exponential term. This gives the exact target
channel even for general coefficient lists. -/
theorem extreme (hn : 0 < n) (L : Lists D m q) {t ε : ℝ} (ht : 0 ≤ t) (_he : 0 < ε)
    (hx : 1 < Real.log (t*L.scale/ε))
    (hd : (4:ℝ)^(n+n+n) ≤ t*L.scale * Real.log (t*L.scale/ε)) :
    ∃ gs : List (ReflectionGate (n+n+n)), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      (GateCount (reflectionCompile gs):ℝ) ≤ 768*(3*(n:ℝ)+1)^3 * factor (t*L.scale) ε ∧
      discard (output d (n+n) gs) = L.spec.flow t ht := by
  obtain ⟨gs,hl,hq,hg,hr⟩ := flow_dense d hn L.spec ht
  refine ⟨gs,hl,hq,?_,hr⟩
  have hh := hd.trans (factor_lower (mul_nonneg ht L.scale_nonneg) hx)
  refine (Nat.cast_le.mpr hg).trans ?_
  rw [denseCost]
  push_cast
  rw [show (n:ℝ)+n+n = 3*n by ring]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Qatlib.Papers.LindbladSim16.MainResults.Native
