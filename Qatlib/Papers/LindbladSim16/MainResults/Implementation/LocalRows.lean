/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# System and flag semantics of the quantized list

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


/-- Quantization before the flag is introduced, including a separate scale per row. -/
def rounded : Spec D m where
  ham := DyadicValue.matrix (M none) l (T ω none).matrix
  hermitian := DyadicValue.hermitian _ _ (P.energy ω)
  jump j := DyadicValue.matrix (M (some j)) l (T ω (some j)).matrix

/-- The actual list has the same number of terms in every row. -/
def lists : Lists (2*D) m (TwoSides.count d l) where
  energy := TwoSides.row v M l T none ω
  hermitian := by
    rw [TwoSides.value v M l T none ω (P.pos none) (covers P ω none),
      Matrix.IsHermitian,adjoint,(DyadicValue.hermitian (M none) l (P.energy ω)).eq]
  jumps j := TwoSides.row v M l T (some j) ω

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
