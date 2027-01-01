/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBound.Lower

@[expose] public section

/-!
# Access by nonzero position and entry value

The one-sparse oracle returns the exact nonzero position and value of one
row or column at a supplied operator label. The static routing map also
allows arbitrary fixed unitary work after each query.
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

/-- The input to one position/value query. There is only one nonzero
in each line, so no nonzero-number field is needed. -/
structure Request (m : ℕ) where
  /-- Hamiltonian or the chosen jump. -/
  operator : Option (Fin m)
  /-- False denotes a row, true a column. -/
  column : Bool
  /-- Requested row or column number. -/
  line : Fin 2

/-- Exact position and value, allowing both to be read in the same call. -/
def reply (j : Fin m) (b : Bool) (a : Request m) : Fin 2 × ℝ :=
  (a.line,value j b a.operator a.line)

/-- Reconstructing any entry from the oracle answer, in either orientation. -/
theorem reply_correct (j : Fin m) (b : Bool) (a : Request m) (k : Fin 2) :
    (if a.column then operator j b a.operator k a.line
      else operator j b a.operator a.line k) =
      if k = (reply j b a).1 then ((reply j b a).2 : ℂ) else 0 := by
  by_cases h : k = a.line
  · subst k
    simp [sparse_entry,reply]
  · simp [sparse_entry,reply,h,Ne.symm h]

theorem reply_common (j : Fin m) (b : Bool) (a : Request m)
    (h : a.operator ≠ some j) :
    reply j b a = (a.line,1) := by simp [reply,value,h]

/-- Convert any unitary response determined columnwise by one addressed
position/value pair to the coherent access model. The encoding of the
answer and the fixed output unitary can both be chosen by the algorithm. -/
def query (a : H → Request m) (send : H → (Fin 2 × ℝ) → H → ℂ)
    (hu : (fun x y => send y ((a y).line,1) x : Matrix H H ℂ) ∈ Matrix.unitaryGroup _ ℂ)
    (hv : ∀ j b, (fun x y => send y (reply j b (a y)) x : Matrix H H ℂ) ∈
      Matrix.unitaryGroup _ ℂ) : Access m H where
  label y := (a y).operator
  base x y := send y ((a y).line,1) x
  marked j b x y := send y (reply j b (a y)) x
  base_unitary := hu
  marked_unitary := hv
  localize j b x y h := by rw [reply_common j b (a y) h]

/-- Any input-independent unitary after a coherent oracle call is free
in the lower-bound model. -/
def postprocess (Q : Access m H) (U : Matrix H H ℂ) (hu : U ∈ Matrix.unitaryGroup _ ℂ) :
    Access m H where
  label := Q.label
  base := U*Q.base
  marked j b := U*Q.marked j b
  base_unitary := mul_mem hu Q.base_unitary
  marked_unitary j b := mul_mem hu (Q.marked_unitary j b)
  localize j b x y h := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => by rw [Q.localize j b _ _ h]

end Qatlib.Papers.LindbladSim16.MainResults.SparseBound
