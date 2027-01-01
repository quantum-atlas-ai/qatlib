/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Contraction

@[expose] public section

/-!
# From fourteen-qubit readout to two root histories

The diagonal readout is half of one minus the measured spin product.
The tree contraction uses the physical path phases and both layers of
mixing amplitudes.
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

open Graph

/-- The product of the two central spins on the measured bit string. -/
def signPair (w : Node → Bool) := spin (w (false,none)) * spin (w (true,none))

/-- The last bit of a site history supplies its measured spin. -/
def result (a : Bits 2) := spin (a (middle 2))

variable (β γ : Fin 2 → ℝ)

/-- The central parity in the actual tree experiment. -/
def correlation := expectation β γ (cut (tree id)) signPair

private theorem split_score (w : Node → Bool) :
    (score (center id) w : ℂ) = (1 - signPair w)/2 := by
  change (((1 - sgn (w (false,none)) (w (true,none)))/2 : ℝ) : ℂ) = _
  push_cast
  rw [signs]
  rfl

/-- The marked physical value is one half of one minus the central correlation. -/
theorem readout : response β γ = ((1 - correlation β γ)/2).re := by
  rw [← response_invariant β γ id Function.injective_id,value,correlation,
    expectation_born,expectation_born]
  congr 1
  have h : (∑ w, (probability β γ (cut (tree id)) w : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum,probability_total,Complex.ofReal_one]
  conv_rhs =>
    lhs
    lhs
    rw [← h]
  rw [← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [split_score]
  ring

/-- A two-root expression obtained by eliminating all twelve other sites
of the physical circuit. -/
theorem correlation_roots :
    correlation β γ =
      ∑ a, ∑ b, rootTerm (f β) (link γ) result a * rootTerm (f β) (link γ) result b *
        link γ a b := by
  rw [correlation,path_sum,← contraction]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [path_factors]
  rfl

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
