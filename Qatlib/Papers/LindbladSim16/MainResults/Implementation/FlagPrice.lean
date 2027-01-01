/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounding the common address width and scaled duration without any row floors

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m q : ℕ} {A B : Operator D} {u t ε : ℝ}
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore
variable {γ B₀ : ℝ}


namespace Padding

/-- A single label width works for the whole padded instance. -/
theorem width (m d : ℕ) (hg : 0 < γ) (hu : γ ≤ 1) :
    (count d γ (m+1) : ℝ) ≤ 3*d^2*(m+1)/γ :=
  count_bound d hg (hu.trans (by simp))

/-- With exact phases the unit-weight representation uses at most d² times
the least even integer above or equal to m+1 labels per matrix. -/
theorem unit_width (m d : ℕ) : count d 1 (m+1) ≤ d^2*(m+2) := by
  have hb : copies 1 (m+1) ≤ (m+2)/2 := by
    rw [copies,Nat.ceil_le]
    have hm : m+1 ≤ (m+2)/2*2 := by omega
    rw [mul_one,div_le_iff₀ (by norm_num)]
    exact_mod_cast hm
  rw [count]
  calc
    _ ≤ 2*d^2*((m+2)/2) := Nat.mul_le_mul_left _ hb
    _ = d^2*((m+2)/2*2) := by ring
    _ ≤ d^2*(m+2) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- The list scale controls the actual time passed to the circuit compiler. -/
theorem scaled_cost (hD : 0 < D) (hb : 0 < B₀) {S : Spec D m} (hs : S.size ≤ B₀)
    (ht : 0 ≤ t) {L : Lists (2*D) m q}
    (hl : L.scale ≤ 9*d^4*(raised S (multiplier m B₀)).size) :
    t / multiplier m B₀ * L.scale ≤ 18*d^4*(t*B₀) := by
  have hu := multiplier_pos m hb
  refine (mul_le_mul_of_nonneg_left hl (div_nonneg ht hu.le)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (clock hD hb hs ht).2 (by positivity)).trans_eq ?_
  ring

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
