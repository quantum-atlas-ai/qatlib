/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SegmentProbe
public import Qatlib.Papers.LindbladSim16.MainResults.TableSplit.Lower
import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gate lower bound for the entire segment, with arbitrary finite workspace

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Filter
variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]


namespace SegmentPrice

/-- The desired unconditional channel at the duration used in Section 4.6. -/
def whole (f : Table n) := (input (family f)).spec.flow duration positive.le

/-- Two different tables cannot belong to the same rounded circuit description. -/
theorem separated (f f' : Table n) (U V : Module.End ℂ (Operator (dim (Sites n))))
    (hu : finiteDiamondNorm (U - whole f) ≤ ENNReal.ofReal (accuracy n))
    (hv : finiteDiamondNorm (V - whole f') ≤ ENNReal.ofReal (accuracy n))
    (hs : finiteDiamondNorm (U - V) ≤ ENNReal.ofReal (accuracy n)) : f = f' := by
  have ha := (accuracy_pos n).le
  have hh := Circuit.diamond_triangle _ _ _ ha ha (reverse_error ha hu) hs
  have he := Circuit.diamond_triangle _ _ _ (add_nonneg ha ha) ha hh hv
  by_contra hn
  obtain ⟨x,hx⟩ := walsh_gap hn
  have hb := bias_gap (s:=family f) (u:=family f') (by positivity) (query x)
    (add_nonneg (add_nonneg ha ha) ha) he
  rw [family_bias,family_bias,accuracy] at hb
  refine (not_lt_of_ge hx) (hb.trans_lt ?_)
  field_simp
  norm_num

/-- This lower bound is independent of how a candidate circuit implements the
multiplexed unitary, prepares its control records or combines the three traversals. -/
theorem hard (n : ℕ) :
    ∃ f : Table n, (input (family f)).scale = 1 ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (u : Program (Sites n) A g),
        finiteDiamondNorm ((realize u).map - whole f) ≤ ENNReal.ofReal (accuracy n) →
        2^n ≤ (548+66*n)*g := by
  have hw : Fintype.card (Sites n) ≤ 2^n := by
    rw [Fintype.card_option,Fintype.card_fin]
    exact Nat.lt_two_pow_self
  obtain ⟨f,hf⟩ := Selector.unavailable (W:=Sites n)
    (P:=fun f V => finiteDiamondNorm (V - whole f) ≤ ENNReal.ofReal (accuracy n))
    hw (TableSplit.below n) separated
  refine ⟨f,family_scale _,?_⟩
  intro A _ _ g u hu
  by_contra! h
  exact hf A g u (TableSplit.maximal h) hu

end SegmentPrice

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
