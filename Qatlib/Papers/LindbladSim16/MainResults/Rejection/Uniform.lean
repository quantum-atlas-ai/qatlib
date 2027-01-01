/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Loads

@[expose] public section

/-!
# Uniform positions from independent fair qubits
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Rejection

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

open Qatlib.Papers.LindbladSim16.MainResults.Addressed
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles pair Realized)

variable {A : Type} {u v : ℕ}


open Qatlib.Papers.LindbladSim16.MainResults.Refinement (prob)
open scoped Classical

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {h a c : ℕ} {U : Matrix I I ℂ} {V : Matrix J J ℂ}

/-- Little-endian binary numbering of every point of a dyadic grid. -/
def timeBits (b : ℕ) : Fin (2^b) ≃ Reg b :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp [Reg]⟩
    intro i j hij
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < b
    · exact congrFun hij ⟨k,hk⟩
    · have hh : 2^b ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (le_of_not_gt hk)
      rw [Nat.testBit_lt_two_pow (i.isLt.trans_le hh),
        Nat.testBit_lt_two_pow (j.isLt.trans_le hh)])

theorem time_zero (b : ℕ) : timeBits b ⟨0,by positivity⟩ = fun _ => false := by
  funext i
  exact Nat.zero_testBit _

/-- The position code uses one physical wire per digit. -/
def timeCode (b : ℕ) :=
  (timeBits b).toEmbedding.trans (Native.many Native.digit b)

theorem time_read (i : Fin (2^b)) (j : Fin b) :
    timeCode b i (Native.offset 0 b j) = i.val.testBit j.val :=
  Native.offset_read Native.digit 0 (timeBits b i) j

/-- Every computational-basis time pattern is live. -/
def uniform (b : ℕ) : Matrix (Fin (2^b)) (Fin (2^b)) ℂ :=
  fun i j => ∏ k, load false (fun _ => 1/2) (timeBits b i k) (timeBits b j k)

theorem uniform_compiles (b : ℕ) :
    Compiles (timeCode b) (uniform b) (b * Native.denseCost 1) := by
  have hc := Native.dense Native.digit (by decide)
    (load_unitary false (p:=fun _ => 1/2) (by intros; norm_num)
      (by rw [Fintype.sum_bool]; norm_num))
  refine (repeat_compile hc b).relabel (timeBits b).symm ?_ ?_
  · intro i
    simp [timeCode]
  · intro i j
    simp [uniform,slots]

theorem uniform_unitary (b : ℕ) : uniform b ∈ Matrix.unitaryGroup _ ℂ :=
  Completion.compiled_unitary (uniform_compiles b)

theorem uniform_prob (i : Fin (2^b)) :
    prob (uniform b) ⟨0,by positivity⟩ i = 1/((2^b:ℕ):ℝ) := by
  change prob (slots (h:=b) (fun _ => load false (fun _ => 1/2)))
    (timeBits b ⟨0,by positivity⟩) (timeBits b i) = _
  rw [time_zero,slots_prob]
  simp only [load_prob false (p:=fun _ => 1/2) (by intros; norm_num),Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,div_pow,one_pow,Nat.cast_pow,Nat.cast_ofNat]

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
