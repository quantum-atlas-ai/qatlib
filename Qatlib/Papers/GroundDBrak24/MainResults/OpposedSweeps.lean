/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.ParityLayers
import Mathlib.Tactic.Ring

/-!
# Fusion of the middle sweeps in a symmetric step

Two first-order sweeps can be taken in opposite orders on a path or an
even cycle. At their interface the same matching evolves twice at half
time. Combining it gives the circuit of Eq. (50) of [GroundDBrak24] with
one segment. This argument requires the stated orders and does not
change the repeated ascending order of Eq. (49).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.OpposedSweeps

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open BondEdges SegmentProgram ChainProgram ParityLayers

variable {n m : ℕ}

/-- Two half-duration sweeps. The latter visits the matchings in reverse order. -/
def opposedPlan (E : Fin m → Edge n) (t : ℝ) : Plan n :=
  layer (oddLayer E) (t/2) ++ layer (evenLayer E) (t/2) ++
    layer (evenLayer E) (t/2) ++ layer (oddLayer E) (t/2)

/-- The two middle half-time exponentials have the same generator.
Their unmerged physical program already implements a symmetric step. -/
theorem opposed_execution (s : Synthesis) (E : Fin m → Edge n) (h : TwoLayers E) (Δ t : ℝ) :
    Realizes (compile s Δ (opposedPlan E t)) (2*m*s.cost)
      (strangStep (oddLayer E) (evenLayer E) Δ t 1) := by
  have ho := matching_execution s _ h.1 Δ (t/2)
  have he := matching_execution s _ h.2 Δ (t/2)
  have hc := ((ho.append he).append he).append ho
  rw [opposedPlan, compile_append, compile_append, compile_append]
  refine ⟨hc.1, hc.2.1.trans ?_, hc.2.2.trans ?_⟩
  · have hm : (m+1)/2 + m/2 = m := by omega
    calc
      _ = 2*((m+1)/2 + m/2)*s.cost := by ring
      _ = _ := by rw [hm]
  · rw [strangStep, Nat.cast_one, mul_one, div_one, ← mul_assoc
      (HamiltonianEvolution (hamiltonian (evenLayer E) Δ) (t/2)),
      ← hamiltonianEvolution_add, add_halves, mul_assoc]

/-- Merging the two matching half-layers leaves the operator unchanged.
One whole sweep of the even matching is removed. -/
theorem fuse_middle (s : Synthesis) (E : Fin m → Edge n) (h : TwoLayers E) (Δ t : ℝ) :
    let full := BondCZ.translate (compile s Δ (opposedPlan E t))
    let fused := BondCZ.translate (compile s Δ (secondPlan E t 1))
    BondCZ.program full = BondCZ.program fused ∧
      BondCZ.czCount full = BondCZ.czCount fused + (m/2) * s.cost := by
  intro full fused
  have hf := (opposed_execution s E h Δ t).cz
  have hg := (second_execution s E h Δ t 1).cz
  constructor
  · exact hf.2.2.trans (by rw [pow_one] at hg; exact hg.2.2.symm)
  · unfold full fused
    rw [hf.2.1, hg.2.1, one_mul, ← Nat.add_mul, show 2*((m+1)/2)+m/2+m/2 = 2*m by omega]

end Qatlib.Papers.GroundDBrak24.MainResults.OpposedSweeps
