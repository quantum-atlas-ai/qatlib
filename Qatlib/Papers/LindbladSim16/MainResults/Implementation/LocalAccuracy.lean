/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalCoupling
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalError
public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Run
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A decoded channel with a single diamond error guarantee

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.SlotDevice (Input)
open Padding
variable {Ω I J : Type} {D n d m q l b a k h g : ℕ} {t ε S : ℝ}


namespace LocalSimulation

variable {M : Option (Fin m) → ℝ} {T : Family Ω D m d}
variable (v : Fin D ≃ Reg n) (l : ℕ) (P : Bound M T) (ω : Ω)


/-- Run the compressed dyadic construction on the doubled register, insert one
zero flag at the start and discard it unconditionally at the end. -/
def simulation (ht : 0 ≤ t) (ε : ℝ) : QuantumChannel D D :=
  decode (Refinement.dyadic (lists v (depth d (t*budget M) ε) P ω) ht (ε/2))

/-- The device never needs to supply the target channel. Each half of the error
is paid at its own stage and the comparison includes arbitrary entangled inputs. -/
theorem accuracy (ht : 0 ≤ t) (he : 0 < ε) :
    finiteDiamondNorm ((simulation v P ω ht ε).map - (target P ω).flow t ht) ≤
      ENNReal.ofReal ε := by
  let r := depth d (t*budget M) ε
  let L := lists v r P ω
  have h := stable (Refinement.dyadic L ht (ε/2)) (L.spec.channel t ht)
  have hs := h.trans (Refinement.dyadic_bound L ht (half_pos he))
  have htgt : (decode (L.spec.channel t ht)).map = (rounded r P ω).flow t ht := by
    rw [show L.spec = extend (rounded r P ω) from semantics v r P ω,readout]
  rw [htgt] at hs
  have hsum := Circuit.diamond_triangle _ _ _ (half_pos he).le (half_pos he).le hs
    (flow_error P ω ht he)
  rw [add_halves] at hsum
  exact hsum

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
