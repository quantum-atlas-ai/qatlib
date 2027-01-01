/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.JumpFactor.Gram

@[expose] public section

/-!
# Preserving the exact Lindblad semigroup under a change of jump labels
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.JumpFactor

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.LocalPauli (combine)
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {D n k m p q r : ℕ}

open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore

variable {S : Spec D m} {T : Spec D p}

/-- The gain map determines the total rate, hence equality of
the Hamiltonian and the gain suffices for generator equality. -/
theorem generator_eq (hh : S.ham = T.ham) (hg : gain S.jump = gain T.jump) :
    S.generator = T.generator := by
  have hd : S.drift = T.drift := by
    rw [Spec.drift,Spec.drift,hh,gram_eq hg]
  apply LinearMap.ext
  intro X
  rw [S.generator_apply,T.generator_apply,hd,hg]

/-- The original dynamics and the reduced list evolve every
input operator identically, for all nonnegative times. -/
theorem flow_eq (hh : S.ham = T.ham) (hg : gain S.jump = gain T.jump)
    {t : ℝ} (ht : 0 ≤ t) : S.flow t ht = T.flow t ht := by
  apply LinearMap.ext
  intro X
  change lindbladSemigroup S.model t X = lindbladSemigroup T.model t X
  rw [lindbladSemigroup,lindbladSemigroup]
  refine tsum_congr fun i => ?_
  change ((t:ℂ)^i / i.factorial) • (S.generator^[i]) X =
    ((t:ℂ)^i / i.factorial) • (T.generator^[i]) X
  rw [generator_eq hh hg]

end Qatlib.Papers.LindbladSim16.MainResults.JumpFactor
