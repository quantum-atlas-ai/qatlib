/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Continuity
public import Qatlib.Concepts.Linear.Sketches.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation

@[expose] public section

/-!
# A coherent query to a single indexed jump

Address labels are read on the incoming computational basis. All
columns outside a marked label agree with an input-independent unitary.
This allows arbitrary value encodings, controlled queries, and fixed
postprocessing at each call.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {m q : ℕ}

open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

variable {H : Type} [Fintype H] [DecidableEq H]

/-- One unitary access. An address may index the Hamiltonian (none)
or one jump, with different routings on different calls. -/
structure Access (m : ℕ) (H : Type) [Fintype H] [DecidableEq H] where
  /-- Which input row of the jump list this basis state addresses. -/
  label : H → Option (Fin m)
  /-- A common reference call with all jumps set to the identity. -/
  base : Matrix H H ℂ
  /-- Response on each hidden input. -/
  marked : Fin m → Bool → Matrix H H ℂ
  /-- Unitary reference dynamics. -/
  base_unitary : base ∈ Matrix.unitaryGroup _ ℂ
  /-- Unitary response on all inputs. -/
  marked_unitary : ∀ j b, marked j b ∈ Matrix.unitaryGroup _ ℂ
  /-- A call can depend on j,b only on basis columns addressing j. -/
  localize : ∀ j b x y, label y ≠ some j → marked j b x y = base x y

namespace Access

variable (Q : Access m H)

/-- Part of the incoming column matrix that can be affected by j. -/
def part (j : Fin m) (V : Matrix H (Fin 2) ℂ) : Matrix H (Fin 2) ℂ :=
  fun x i => if Q.label x = some j then V x i else 0

theorem part_identity (j : Fin m) (b : Bool) (V : Matrix H (Fin 2) ℂ) :
    (Q.marked j b - Q.base) * V = (Q.marked j b - Q.base) * Q.part j V := by
  ext x i
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : Q.label y = some j
  · simp [part,h]
  · rw [Matrix.sub_apply,Q.localize _ _ _ _ h,sub_self,zero_mul,zero_mul]

theorem change (j : Fin m) (b : Bool) (V : Matrix H (Fin 2) ℂ) :
    ‖(Q.marked j b - Q.base) * V‖ ≤ 2 * ‖Q.part j V‖ := by
  rw [part_identity]
  refine (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_sub_le _ _).trans ((add_le_add (l2_norm_unitary_le_one (Q.marked_unitary j b))
    (l2_norm_unitary_le_one Q.base_unitary)).trans_eq (by norm_num))

end Access

end Qatlib.Papers.LindbladSim16.MainResults.SparseBound
