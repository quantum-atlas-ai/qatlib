/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.IdleBatch
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Discarding a full scalar-controlled unitary implements the identity channel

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
variable {D : ℕ} {A B : Type} {F G : Gate A D}


namespace Indication

variable [Fintype A] [DecidableEq A]

/-- Isometry plus a scalar in every block suffices on arbitrary matrices. -/
theorem discard_idle {z : A} (h : BlankIdle F z) (hu : F ∈ Matrix.unitaryGroup _ ℂ) :
    discard (F * encodingFiber (I := Fin D) z) = LinearMap.id := by
  let V := F * encodingFiber (I := Fin D) z
  have hV : Vᴴ * V = 1 := fiber_iso hu z
  have hc : ∑ i, (slice V i)ᴴ * slice V i = 1 := by
    rw [←columns_gram,columns_slice]
    exact hV
  have hs (i : A) : slice V i = entry F i z := by
    ext x y
    exact fiber_action F z (i,x) y
  apply LinearMap.ext
  intro X
  change MatrixMap.of_kraus (slice V) (slice V) X = X
  simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk]
  calc
    _ = X * ∑ i, (slice V i)ᴴ * slice V i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨k,hk⟩ := h i
      rw [hs,hk,conjTranspose_smul,conjTranspose_one]
      simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul,mul_comm k]
    _ = X := by rw [hc,Matrix.mul_one]

set_option synthInstance.maxSize 4096

/-- All system outputs are exact despite a nonzero probability of failing the indicator. -/
theorem identity_channel {t : ℝ} (ht : 0 ≤ t)
    (hw : (scalarLists.rows t).weight ^ n ≤ 4) :
    (segment scalarLists ht hw).map = LinearMap.id := by
  have h := idle_amplified (scalar_prepared ht hw) (ideal_scalar ht n) (blank_batch t n)
  exact discard_idle h (full_unitary (scalar_prepared ht hw).unitary _ _)

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
