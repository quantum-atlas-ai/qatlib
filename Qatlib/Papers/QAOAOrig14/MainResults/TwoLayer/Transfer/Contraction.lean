/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Combine

@[expose] public section

/-!
# Exact two-root contraction with arbitrary complex weights

At a fixed parent, the two isomorphic branches contribute the square
of the one-branch sum. The construction works at both levels.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

namespace Transfer

open Definitions
open Message (spin middle left right)
open scoped ComplexConjugate

variable {X : Type} [Fintype X] (w : X → ℂ) (k : X → X → ℂ) (o : X → ℂ)

/-- Weight of a terminal site after summation over its history. -/
def terminal (a : X) := ∑ b, w b * k a b

/-- Weight of a child and its two terminal neighbours. -/
def branchSum (a : X) := ∑ b, w b * k a b * (terminal w k b)^2

/-- The fully contracted arm at a fixed root index. -/
def rootTerm (a : X) := w a * o a * (branchSum w k a)^2

private theorem twins (F : X → ℂ) :
    (∑ r : Bool → X, ∏ i, F (r i)) = (∑ a, F a)^2 := by
  rw [← Fintype.prod_sum (κ := fun _ : Bool => X) (fun _ a => F a),
    Fintype.prod_bool,sq]

/-- Summing a whole outward branch at a fixed central history. -/
theorem sum_buds (a : X) :
    ∑ b : Bud X, budTerm w k a b = branchSum w k a := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [budTerm,← Finset.mul_sum]
  rw [twins (fun v => w v * k j v)]
  rfl

private theorem sum_arms (a : X) :
    ∑ b : Bool → Bud X, armTerm w k o (a,b) = rootTerm w k o a := by
  simp only [armTerm,← Finset.mul_sum]
  rw [twins (budTerm w k a),sum_buds]
  rfl

/-- Summing the physical data at the thirteen bonds reduces to a
two-site sum. Each site weight may already encode a full time history. -/
theorem contraction :
    (∑ r : Node → X,
      (∏ i, w (r i)) * ((∏ i, k (r (ends i).1) (r (ends i).2)) *
        (o (r (false,none)) * o (r (true,none))))) =
    ∑ a, ∑ b, rootTerm w k o a * rootTerm w k o b * k a b := by
  rw [← (layout X).sum_comp,Fintype.sum_prod_type]
  simp only [separate]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [← Finset.sum_mul,← Finset.mul_sum,sum_arms]

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
