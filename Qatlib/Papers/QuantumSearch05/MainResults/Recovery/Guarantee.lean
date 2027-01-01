/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Conditional suppression of classical message error in Section 6.2

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open scoped Kronecker
namespace Parity
variable {n : ℕ}
variable {m : Reg n} {C : Matrix (Packet n) (Packet n) ℂ}

/-- The probabilities here are ordinary measurements of normalized states. -/
theorem transmission_norm (hc : C ∈ unitaryGroup (Packet n) ℂ) (m : Reg n) :
    Normalized (initial m C) ∧ Normalized (finalState m C) :=
  ⟨normalized_applyGate (forward_unitary m hc) (normalized_ket _),
    normalized_applyGate (protocol_unitary m hc) (normalized_ket _)⟩

/-- Under the support assumption, the only data errors in the first pass
have odd syndrome. A flipped check wire alone need not corrupt the data. -/
theorem initial_error (hc : C ∈ unitaryGroup (Packet n) ℂ) (h : OneFlip m C) :
    MeasureProb (initial m C) (wrong m) ≤ missed m C := by
  have hu := measureProb_le_one (transmission_norm hc m).1 (wrong m ∪ clean n)
  have hz : MeasureProb (initial m C) (wrong m ∩ clean n) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨hw,hh⟩ := mem_inter.mp hi
    simp [BornProb,h.no_false_accept hh hw]
  rw [missed,le_sub_iff_add_le]
  unfold MeasureProb at *
  rw [← sum_union_inter,hz,add_zero]
  exact hu

/-- Exact probability of a wrong classical message, summed over both values
of the ancillary bit. The distinction matters for errors on that bit alone. -/
theorem exact_error (hc : C ∈ unitaryGroup (Packet n) ℂ) (h : OneFlip m C) :
    MeasureProb (finalState m C) (wrong m) =
      (missed m C)^2*MeasureProb (initial m C) (wrong m) := by
  rw [MeasureProb,MeasureProb,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have ho : ‖piThird‖^2 = 1 := LCUFixedPoint.omega_norm_sq
  rw [BornProb,BornProb,wrong_amplitude hc h hi,norm_mul,mul_pow,norm_mul,mul_pow,ho,
    one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- Conditional cubic upper bound for the actual classical readout, without
an assumption that every wrong syndrome is a wrong message. -/
theorem message_bound (hc : C ∈ unitaryGroup (Packet n) ℂ) (h : OneFlip m C) :
    MeasureProb (finalState m C) (wrong m) ≤ (missed m C)^3 := by
  rw [exact_error hc h,pow_succ]
  exact mul_le_mul_of_nonneg_left (initial_error hc h) (sq_nonneg _)

/-- If the ancillary wire has no sole-flip component then the bound is attained. -/
theorem data_only (hc : C ∈ unitaryGroup (Packet n) ℂ) (h : OneFlip m C)
    (hz : initial m C (m,true) = 0) :
    MeasureProb (finalState m C) (wrong m) = (missed m C)^3 := by
  have ha : MeasureProb (initial m C) (wrong m) = missed m C := by
    refine le_antisymm (initial_error hc h) ?_
    rw [missed,sub_le_iff_le_add]
    have hm : MeasureProb (initial m C) (clean n ∪ wrong m) = 1 := by
      refine Eq.trans ?_ (measureProb_univ (transmission_norm hc m).1)
      apply Finset.sum_subset (Finset.subset_univ _)
      rintro ⟨i,b⟩ _ hi
      simp [clean,wrong] at hi
      have hb : b=true := by cases b <;> simp_all
      simp [BornProb,hi.2,hb,hz]
    have ht := measureProb_nonneg (initial m C) (clean n ∩ wrong m)
    unfold MeasureProb at *
    rw [add_comm,← sum_union_inter,hm]
    exact le_add_of_nonneg_right ht
  rw [exact_error hc h,ha,pow_succ _ 2]

end Parity

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
