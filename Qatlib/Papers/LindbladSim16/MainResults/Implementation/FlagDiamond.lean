/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagChannel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# No loss in diamond accuracy when the auxiliary sector is discarded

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


namespace Padding

/-- Both outer channels are completely contractive. -/
theorem stable (V W : QuantumChannel (2*D) (2*D)) :
    finiteDiamondNorm ((decode V).map - (decode W).map) ≤
      finiteDiamondNorm (V.map - W.map) := by
  have h : (decode V).map - (decode W).map =
      (leave D).map.comp ((V.map - W.map).comp (enter D).map) := by
    ext X : 1
    change (leave D).map (V.map ((enter D).map X)) - (leave D).map (W.map ((enter D).map X)) =
      (leave D).map (V.map ((enter D).map X) - W.map ((enter D).map X))
    rw [map_sub]
  rw [h]
  have h₁ := (g1 _ _ (leave D)).2.1
  have h₂ := (g1 _ _ (enter D)).2.1
  apply le_trans (finiteDiamondNorm_algebra _ _ _ _ 0 _).2.1
  apply le_trans (mul_le_of_le_one_left bot_le h₁)
  exact (finiteDiamondNorm_algebra _ _ _ _ 0 _).2.1.trans
    (mul_le_of_le_one_right bot_le h₂)

/-- Compress any candidate simulation satisfying the promised error.
The estimate includes unrestricted finite reference systems. -/
theorem guarantee (S : Spec D m) (hu : 0 < u) (ht : 0 ≤ t)
    (V : QuantumChannel (2*D) (2*D)) (h : finiteDiamondNorm (V.map -
      (raised S u).flow (t/u) (div_nonneg ht hu.le)) ≤ ENNReal.ofReal ε) :
    finiteDiamondNorm ((decode V).map - S.flow t ht) ≤ ENNReal.ofReal ε := by
  have hb := stable V ((raised S u).channel (t/u) (div_nonneg ht hu.le))
  rw [exact_channel S hu ht] at hb
  exact hb.trans h

/-- The output error bound after tensoring the recovered simulation with any reference. -/
theorem reference (S : Spec D m) (hu : 0 < u) (ht : 0 ≤ t) (he : 0 ≤ ε)
    (V : QuantumChannel (2*D) (2*D)) (h : finiteDiamondNorm (V.map -
      (raised S u).flow (t/u) (div_nonneg ht hu.le)) ≤ ENNReal.ofReal ε)
    {r : ℕ} (X : Joint D r) :
    Matrix.traceNorm (tensorLeft ((decode V).map - S.flow t ht) X) ≤ ε * X.traceNorm :=
  (finiteDiamondNorm_le_iff_uniform _ _ _ _ he).mp (guarantee S hu ht V h) r X

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
