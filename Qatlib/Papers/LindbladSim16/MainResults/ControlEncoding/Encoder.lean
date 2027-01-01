/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Vector
public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Canonical

@[expose] public section

/-!
# The joint encoding unitary and its prepared control amplitudes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Completion
variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- The same control unitary is used for initialization and for
both changes of basis at the amplifier reflections. -/
def encodeUnitary (R : Rows D J A) (i : J) (w : A) :=
  referenceB R w * referenceP R i

theorem purify_unitary (hp : 0 < R.weight) (i : J) :
    referenceP R i ∈ Matrix.unitaryGroup _ ℂ :=
  Matrix.kronecker_mem_unitary
    (nonnegativePrepare_unitary _ _ R.mu_nonneg (R.mu_sq hp)) (one_mem _)

theorem encoder_unitary (hp : 0 < R.weight) (i : J) (w : A) :
    encodeUnitary R i w ∈ Matrix.unitaryGroup _ ℂ :=
  mul_mem (select_unitary _ (Native.prep_unitary R w)) (purify_unitary R hp i)

theorem encoder_column (i : J) (w : A) (x : J × A) :
    encodeUnitary R i w x (i,w) = before R i w x := by
  rw [encodeUnitary,referenceB,referenceP,Matrix.mul_apply,Fintype.sum_prod_type,
    Finset.sum_eq_single x.1]
  · simp [select,Matrix.one_apply,mul_comm,before,Native.prep]
  · intro j _ hj
    simp [select,Ne.symm hj]
  · simp

/-- Encoding operator on the two low-weight address spaces. -/
def E (r h : ℕ) :=
  encodeUnitary (compressed R z r h) (vacant z.1 r h) (vacant z r h)

/-- Blank control for E. -/
def seed (z : J × A) (r h : ℕ) := (vacant z.1 r h,vacant z r h)

theorem E_unitary (hz : R.coeff z.1 z.2 = 1) (r h : ℕ) :
    E R z r h ∈ Matrix.unitaryGroup _ ℂ :=
  encoder_unitary _ (compressed_pos R z hz r h) _ _

theorem E_column (x : Small z.1 r h × Small z r h) :
    E R z r h x (seed z r h) = loaded R z r h x :=
  encoder_column _ _ _ _

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
