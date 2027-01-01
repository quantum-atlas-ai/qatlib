/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Recursion.Primitive

@[expose] public section

/-!
# Connecting every adaptive block oracle to a measured quantum word
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Recursion

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Concepts.OrderedOracle.TiSdpBridge Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {b n k : ℕ} [NeZero b]

private theorem probability {I : Type} [Fintype I] (v : QState I) (hv : Normalized v)
    (S : Finset I) : MeasureProb v S ≤ 1 := by
  rw [← measureProb_univ hv]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => bornProb_nonneg v i)

/-- Every threshold on the queried endpoints returns that block exactly,
including the padded right endpoint. The circuit and the threshold routine
use the same measured comparison algorithm. -/
theorem physical (h : PaperSDP b k) (o : Fin n → Bool) (f : Fin b → ℕ)
    (j : Fin b) (he : ∀ i, paddedComparisons o (f i) = decide (i < j)) :
    let c := Blocks.compile n f (machine h).circuit
    let v := TensorState (Ket (0 : Fin (n+1))) (machine h).start
    let w := Run (Blocks.oracle b o) c v
    IsUnitaryCircuit c ∧ QueryCount c = k ∧ GateCount c = 4*k+1 ∧ Normalized w ∧
      MeasureProb w (Finset.univ ×ˢ gapOutcomes (NeZero.pos b) j) = 1 ∧
      (procedure h).run (fun i => paddedComparisons o (f i)) = j := by
  intro c v w
  have hc : IsUnitaryCircuit c := Blocks.valid n f _ (machine h).unitary
  have hv : Normalized v := normalized_tensorState (normalized_ket _) (machine h).normalized
  have hw := hc.normalized_run (Blocks.legal o) hv
  have hf : (fun i => paddedComparisons o (f i)) = fun i => decide (i < j) := funext he
  obtain ⟨hq,hg,hs⟩ := specification h
  obtain ⟨h₁,h₂⟩ := Blocks.counts n f (machine h).circuit
  rw [hg,hq] at h₂
  refine ⟨hc,h₁.trans hq,h₂.trans (by omega),hw,le_antisymm (probability w hw _) ?_,?_⟩
  · dsimp only [w,c,v]
    rw [Blocks.readout,hf]
    simpa only [sub_zero] using hs j
  · rw [hf]
    exact (procedure h).exactness j

end Qatlib.Papers.OrderedSearch06.MainResults.Recursion
