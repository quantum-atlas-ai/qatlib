/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResidualPair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The three Gram identities behind the apparent normalization issue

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
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
variable {U P : Matrix H H ℂ} {V Y Z : Matrix H I ℂ} {c : ℝ} {n : ℕ}


namespace Indication

omit [Fintype I]

/-- Isometry of the entire measured-and-unmeasured output before the reflections. -/
theorem complete_frame (h : Prepared U V Z P) :
    (U*V)ᴴ * (U*V) = 1 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,
    show Uᴴ*U = 1 from h.unitary.1,Matrix.one_mul]
  exact h.initial

private theorem backwards (h : Prepared U V Z P) :
    (2:ℂ) • (Zᴴ * (U*V)) = Zᴴ * Z := by
  have he := congrArg Matrix.conjTranspose (doubled h.test h.half)
  simpa only [conjTranspose_smul,star_ofNat,conjTranspose_mul,
    conjTranspose_conjTranspose] using he

omit [DecidableEq H] [DecidableEq I] in
private theorem mix (Y Z : Matrix H I ℂ) :
    (3:ℂ) • ((leftover Y Z)ᴴ * leftover Y Z) =
      (4:ℂ) • (Yᴴ*Y) - (2:ℂ) • (Yᴴ*Z) - (2:ℂ) • (Zᴴ*Y) + Zᴴ*Z := by
  have hs : star root = root := by simp [root]
  have hr := congrArg (fun M : Matrix H I ℂ => Mᴴ * M) (clear Y Z)
  rw [conjTranspose_smul,hs,Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_sq] at hr
  rw [hr,conjTranspose_sub,conjTranspose_smul,star_ofNat]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul]
  module

/-- The rejected vector in (83) has Gram (4I−C)/3 for target Gram C. -/
theorem leftover_gram (h : Prepared U V Z P) :
    let B := leftover (U*V) Z
    (3:ℂ) • (Bᴴ * B) = (4:ℂ) • (1 : Matrix I I ℂ) - Zᴴ * Z := by
  dsimp only
  rw [mix,complete_frame h,doubled h.test h.half,backwards h]
  module

/-- The companion from (85) has Gram (I+2C)/3. -/
theorem companion_gram (h : Prepared U V Z P) :
    let W := companion U V Z
    (3:ℂ) • (Wᴴ * W) = (1 : Matrix I I ℂ) + (2:ℂ) • (Zᴴ * Z) := by
  dsimp only [companion]
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ←Matrix.mul_assoc U Uᴴ,show U*Uᴴ = 1 from h.unitary.2,Matrix.one_mul,
    mix,complete_frame h,doubled h.test h.half,backwards h]
  module

/-- Nonzero target Gram defect prevents exact orthogonality to the input. -/
theorem overlap (h : Prepared U V Z P) :
    root • (Vᴴ * companion U V Z) = Zᴴ * Z - 1 := by
  rw [companion,←Matrix.mul_assoc,←conjTranspose_mul,←Matrix.mul_smul,clear,
    Matrix.mul_sub,Matrix.mul_smul,doubled h.test h.half,complete_frame h]

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
