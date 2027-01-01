/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Growth
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Extreme

@[expose] public section

/-!
# Remark 3 when the time-precision ratio has a polynomial cap

The full gate list is used. The bound displays the square of the cap,
so this result alone does not give the unrestricted precision scaling.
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

variable {N : ℕ} {I J K : Type}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.Execution.WorkspaceCP

open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.Encoding

variable {r : ℕ}


/-- An ordinary gate bound scaling cubically with normalized time and
quadratically with inverse precision. -/
theorem uncompressed_price (n a : ℕ) {s t ε : ℝ} (ht : 1 ≤ t*s) (he : 0 < ε)
    (hx : 1 ≤ t*s/ε) :
    let k := segments s t
    let r := repetitions k ε
    (gates n a k r : ℝ) ≤ 2116*(overhead n a : ℝ)*(t*s)*(t*s/ε)^2 := by
  intro k r
  have hu : (k:ℝ) ≤ 4*(t*s) := segment_count ht
  have hv : (r:ℝ)+1 ≤ 23*(t*s/ε) := repetition_count ht he hx
  refine (Nat.cast_le.mpr (gate_bound n a k r)).trans ?_
  push_cast
  have hs : 0 ≤ t*s := zero_le_one.trans ht
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hu
    (pow_le_pow_left₀ (by positivity) hv 2) (by positivity) (by positivity))
    (Nat.cast_nonneg (overhead n a))).trans_eq ?_
  ring

/-- Explicit ordinary-circuit witness in the polynomial-ratio regime.
The free parameter p is the exponent in the additional cap. -/
theorem moderate (L : Lists D m q) (d : Fin D ≃ Reg n) (h : ProductLists d L)
    {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) (hs : 1 ≤ t*L.scale)
    (hx : 1 < Real.log (t*L.scale/ε)) (p : ℕ) (hc : t*L.scale/ε ≤ (n+1:ℝ)^p) :
    let k := segments L.scale t
    let w := workspace (labels m q) k (repetitions k ε)
    ∃ gs : List (ReflectionGate (w+n)), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      (GateCount (reflectionCompile gs):ℝ) ≤
        2116*(overhead n (labels m q) : ℝ)*((n+1:ℝ)^p)^2*factor (t*L.scale) ε ∧
      finiteDiamondNorm (Circuit.discard (output d w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro k w
  obtain ⟨gs,hl,hq,hg,_,ha⟩ := simulate L d h ht he
  refine ⟨gs,hl,hq,?_,ha⟩
  have hp := zero_lt_one.trans_le hs
  have hr : 1 ≤ t*L.scale/ε := by
    linarith only [hx,Real.log_le_sub_one_of_pos (div_pos hp he)]
  have hu := (mul_le_mul_of_nonneg_left hx.le hp.le).trans (factor_lower hp.le hx)
  rw [mul_one] at hu
  refine ((Nat.cast_le.mpr hg).trans (uncompressed_price _ _ hs he hr)).trans ?_
  rw [mul_right_comm _ (t*L.scale)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hr) hc 2) (by positivity)) hu hp.le (by positivity)

end Qatlib.Papers.LindbladSim16.MainResults.Native
