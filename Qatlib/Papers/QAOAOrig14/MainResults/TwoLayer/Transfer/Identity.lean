/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Expansion
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Witness

@[expose] public section

/-!
# The physical four-angle formula for the marked edge of (36)

The formula is derived from the actual 14-qubit expectation. This also
transfers the exact rational angle witness to the original tree problem.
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

open Real (sin cos)
variable (β γ : Fin 2 → ℝ)

private theorem identity_arm : effective β γ one = one := funext fun _ => dress_one _ _ _ _

private theorem diagonal_arm : effective β γ z =
    zy (cos (2*β 0)) ((sin (2*β 0):ℂ) * (cos (γ 0):ℂ)^2) :=
  funext fun _ => dress_z _ _ _ _

private theorem flip_arm : effective β γ x = ix
    (Numeric.xDiagonal (sin (2*β 0)) (sin (γ 0)) (cos (γ 0)) (cos (γ 1)) (sin (γ 1)))
    (Numeric.xOff (cos (2*β 0)) (sin (γ 0)) (cos (γ 0)) (cos (γ 1)) (sin (γ 1))) :=
  funext fun _ => pauli_x _ _ _ _

private theorem sign_arm : effective β γ y = zy
    (Numeric.yDiagonal (sin (2*β 0)) (sin (γ 0)) (cos (γ 0)) (cos (γ 1)) (sin (γ 1)))
    (Numeric.yOff (cos (2*β 0)) (sin (γ 0)) (cos (γ 0)) (cos (γ 1)) (sin (γ 1))) :=
  funext fun _ => pauli_y _ _ _ _

/-- Both endpoints diagonal in the last cost layer. -/
theorem diagonal_entry :
    coupled β γ z z = (Numeric.zz (cos (2*β 0)) (sin (2*β 0)) (sin (γ 0)) (cos (γ 0)) : ℂ) := by
  rw [coupled,diagonal_arm,core_zy,Numeric.zz]
  push_cast
  ring

/-- The contribution with exactly one flipped endpoint. -/
theorem cross_entry :
    (cos (γ 1):ℂ) * coupled β γ z y - (sin (γ 1):ℂ) * coupled β γ one x =
      (Numeric.zy (cos (2*β 0)) (sin (2*β 0)) (sin (γ 0)) (cos (γ 0))
        (cos (γ 1)) (sin (γ 1)) : ℂ) := by
  rw [coupled,coupled,diagonal_arm,sign_arm,identity_arm,flip_arm,core_zy,core_ix,Numeric.zy]
  push_cast
  ring

/-- Both endpoints flipped in the last cost layer. -/
theorem flip_entry :
    coupled β γ y y =
      (Numeric.yy (cos (2*β 0)) (sin (2*β 0)) (sin (γ 0)) (cos (γ 0))
        (cos (γ 1)) (sin (γ 1)) : ℂ) := by
  rw [coupled,sign_arm,core_zy,Numeric.yy]
  push_cast
  ring

/-- Identity between the 14-qubit response and the four-angle
trigonometric polynomial, valid on the entire real angle space. -/
theorem response_identity : response β γ = Numeric.atAngles β γ := by
  rw [readout,quadratic,diagonal_entry,cross_entry,flip_entry]
  have he : Numeric.atAngles β γ = ((Numeric.atAngles β γ : ℂ)).re :=
    (Complex.ofReal_re _).symm
  rw [he,Numeric.atAngles,Numeric.score]
  congr 1
  push_cast
  ring

/-- The precise tree optimum is strictly greater than the paper's
displayed four-digit value when the latter is read as an exact rational. -/
theorem strict_lower : 7559/10000 < optimum :=
  Numeric.lower_of_readout (response_identity _ _)

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
