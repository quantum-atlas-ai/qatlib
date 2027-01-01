/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mirror.Column

@[expose] public section

/-!
# Exact vacuum transition of both conjugated reflections

For P₀ only the purifier-zero sector contributes in this input column.
For P₁ the joint zero mask is transported through the purifier and
conditional indicator preparations. All entries refer to the full words.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Mirror

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound hiding width
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {r h : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Preparation
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

variable {K : Type} [Fintype K] [DecidableEq K]

abbrev Word (n r : ℕ) := Fin r → Letter n

/-- All purifier and indicator registers initially zero. -/
def origin (n r : ℕ) : Word n r := fun _ => unit n

/-- P₀ tests all indicators. The P₁ mask additionally fixes the
purifiers before preparation of their μ states. -/
def accepts (b : Bool) (x : Word n r) : Bool :=
  decide ((∀ i, (x i).2 = zeroLabel (width n) 1) ∧
    (b = true → ∀ i, (x i).1 = none))

theorem accepts_origin (b : Bool) (n r : ℕ) : accepts b (origin n r) = true :=
  decide_eq_true ⟨fun _ => rfl,fun _ _ => rfl⟩

/-- The two source reflections transported to the post-B basis. -/
def mirror (b : Bool) (f : Table n) (r : ℕ) :=
  through (parallel r (load b f r)) (accepts b)

theorem mirror_unitary (b : Bool) (f : Table n) (r : ℕ) :
    mirror b f r ∈ Matrix.unitaryGroup _ ℂ :=
  through_unitary (parallel_unitary (load_unitary _ _ _) _) _

theorem outside (b : Bool) (f : Table n) (x : Word n r)
    (ha : accepts b x = true) (hx : x ≠ origin n r) :
    parallel r (load b f r) (origin n r) x = 0 := by
  have hh := of_decide_eq_true ha
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hp : (x i).1 ≠ none := by
    intro he
    exact hi (Prod.ext he (hh.1 i))
  cases b
  · rw [parallel,Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (unchanged f r _ _ (Ne.symm hp))
  · exact (hp (hh.2 rfl i)).elim

/-- A single nontrivial indicator in an otherwise blank history. -/
def signal (s : SignCube (Fin n)) (k : Fin r) : Word n r :=
  fun i => if i = k then quadratic s else unit n

theorem signal_ne (s : SignCube (Fin n)) (k : Fin r) :
    signal s k ≠ origin n r := by
  intro h
  have he := congrFun h k
  rw [signal,ite_eq_left rfl,origin] at he
  exact quadratic_ne s he

theorem transition (b : Bool) (f : Table n) (s : SignCube (Fin n)) (k : Fin r) :
    mirror b f r (signal s k) (origin n r) =
      -2 * parallel r (load b f r) (signal s k) (origin n r) *
      star (parallel r (load b f r) (origin n r) (origin n r)) :=
  through_entry (parallel_unitary (load_unitary _ _ _) _) (accepts_origin b n r)
    (outside b f) (signal_ne s k)

end Qatlib.Papers.LindbladSim16.MainResults.Mirror
