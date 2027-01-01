/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalCases.Signs

@[expose] public section

/-!
# The single-site obstruction as an input to the positive simulation theorem
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalCases

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (Supported data Computes)
open Qatlib.Papers.LindbladSim16.MainResults.LocalBound (site localTarget)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.LocalLists (Data)

variable {W : Type} [Fintype W] [DecidableEq W] {n m k w g : ℕ} {t : ℝ}

variable {s : Fin m → SignCube W}

theorem empty_support :
    LocalPauli.Supported (data W) k (0 : Operator (dim W)) := by
  refine ⟨∅,by simp,0,?_⟩
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.zero_apply,partitionLift_apply,ite_self]

/-- Use one zero Hamiltonian term and the original normalized
jump list. The local support proofs refer to the same operator
matrices as the lower bound. -/
def model (hs : Small s k) : Data (data W) k 1 m where
  energy _ := 0
  hermitian := by simp [Matrix.IsHermitian]
  jump := (input s).spec.jump
  local_energy _ := empty_support
  local_jump j := by
    obtain ⟨S,hk,h⟩ := hs j
    rw [input_jump]
    exact locality h hk _

theorem model_eq (hs : Small s k) : (model hs).spec = (input s).spec := by
  refine LocalLists.spec_eq ?_ rfl
  rw [input_ham]
  simp [model,Data.spec]

theorem size (hs : Small s k) : (model hs).size = (input s).spec.size := by
  simp only [Data.size,model,Spec.size,input_ham,norm_zero,Finset.sum_const_zero]

/-- This is a one-local specification with p = 1, m = n and
local norm exactly one for every nonempty system. -/
theorem local_size (hn : 0 < n) : (model (sites n)).size = 1 :=
  (size _).trans (LocalBound.local_size hn)

theorem target (n : ℕ) : (model (sites n)).spec.flow 1 zero_le_one = localTarget n := by
  rw [model_eq]
  rfl

end Qatlib.Papers.LindbladSim16.MainResults.LocalCases
