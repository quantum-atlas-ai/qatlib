/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
public import Qatlib.Concepts.Operator.Norms.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A Lindblad specification with any finite number of jumps

The channel implementation uses the original jump list. A separate
Choi representation fits its noise map to the library GKSL interface,
which uses a square number of labels. No input bound on m is required.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Euler

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

variable {D m k : ℕ}

/-- A Hamiltonian and an arbitrary list of jump matrices as in Eq. (4). -/
structure Spec (D m : ℕ) where
  /-- Hamiltonian part. -/
  ham : Operator D
  /-- Self-adjointness is required only for the Hamiltonian. -/
  hermitian : ham.IsHermitian
  /-- The m original jump operators, without a rank restriction. -/
  jump : Fin m → Operator D

/-- Total rate matrix of a list of jump operators. -/
def gram (L : Fin m → Operator D) := ∑ j, (L j)ᴴ * L j

/-- Completely positive gain part of the generator, with its original labels. -/
def gain (L : Fin m → Operator D) : Module.End ℂ (Operator D) :=
  MatrixMap.of_kraus L L

theorem gain_apply (L : Fin m → Operator D) (X : Operator D) :
    gain L X = ∑ j, L j * X * (L j)ᴴ := by
  simp only [gain,MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk]

/-- Equality of the gain maps determines the total rates, including
when the two Kraus families have different sizes. -/
theorem gram_eq {L : Fin m → Operator D} {M : Fin k → Operator D} (h : gain L = gain M) :
    gram L = gram M := by
  have he {n : ℕ} (K : Fin n → Operator D) (X : Operator D) :
      (gain K X).trace = (gram K * X).trace := by
    rw [gain_apply,gram,Finset.sum_mul,Matrix.trace_sum,Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_mul_comm,Matrix.mul_assoc]
  ext i j
  have hx := congrArg Matrix.trace (LinearMap.congr_fun h (single j i 1))
  rw [he,he] at hx
  simpa [Matrix.trace_mul_single] using hx

/-- Reindexing the Choi-factorization Kraus family gives D² operators
without changing the gain map or the drift. -/
theorem compress (L : Fin m → Operator D) :
    ∃ K : Fin (D*D) → Operator D, gain K = gain L := by
  obtain ⟨A,h⟩ := MatrixMap.IsCompletelyPositive.exists_kraus (gain L)
    (MatrixMap.of_kraus_CP L)
  let e : Fin (D*D) ≃ Fin D × Fin D := finProdFinEquiv.symm
  refine ⟨fun j => A (e j),?_⟩
  apply LinearMap.ext
  intro X
  rw [gain_apply,h]
  simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk]
  exact e.sum_comp (fun j => A j * X * (A j)ᴴ)

namespace Spec

variable (S : Spec D m)

/-- The specification size in Eq. (12). This uses operator norms of
the supplied jump list, independently of the Choi representation. -/
def size : ℝ := ‖S.ham‖ + ∑ j, ‖S.jump j‖^2

/-- The same generator expressed in the existing GKSL interface. -/
def model : GKSL D := ⟨S.ham,S.hermitian,(compress S.jump).choose⟩

theorem gain_model : gain S.model.jumps = gain S.jump := (compress S.jump).choose_spec

theorem gram_model : gram S.model.jumps = gram S.jump := gram_eq S.gain_model

/-- The true linear generator for the prescribed Hamiltonian and jumps. -/
def generator : Module.End ℂ (Operator D) := lindbladMap S.model

/-- The exact evolution as a complex-linear map, for nonnegative times. -/
def flow (t : ℝ) (ht : 0 ≤ t) : Module.End ℂ (Operator D) :=
  lindbladSemigroupMap S.model t ht

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
