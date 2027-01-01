/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The quantized matrix is the original rounded row extended by zero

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


/-- Generator data agree if the energy and each original jump agree. -/
theorem same {R S : Spec D m} (hh : R.ham = S.ham)
    (hj : ∀ i, R.jump i = S.jump i) : R = S := by
  cases R
  cases S
  dsimp only at hh hj
  cases hh
  cases funext hj
  rfl

/-- The extra sector is zero in each weighted operator. -/
theorem semantics : (lists v l P ω).spec = extend (rounded l P ω) := by
  apply same
  · exact TwoSides.value v M l T none ω (P.pos none) (covers P ω none)
  · intro j
    exact TwoSides.value v M l T (some j) ω (P.pos (some j)) (covers P ω (some j))

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
