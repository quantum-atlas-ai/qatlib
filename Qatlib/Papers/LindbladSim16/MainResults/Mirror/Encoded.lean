/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mirror.Response

@[expose] public section

/-!
# Testing the reflected column on a compressed layout

Relabel the previously defined one-jump test as a one-indicator test.
The letter swap preserves Hamming weight and the all-bypass state, so
the same existing projection bounds apply without changing the layout.
-/

set_option autoImplicit false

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

/-- Exchange the two active letters at this address. -/
def swap (s : SignCube (Fin n)) := Equiv.swap (event s) (quadratic s)

theorem swap_unit (s : SignCube (Fin n)) : swap s (unit n) = unit n :=
  Equiv.swap_apply_of_ne_of_ne (by simp [unit,bypass,event]) (Ne.symm (quadratic_ne s))

theorem count_swap (s : SignCube (Fin n)) (x : Word n r) :
    count (unit n) (fun i => swap s (x i)) = count (unit n) x := by
  rw [count,count]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : swap s (x i) = unit n ↔ x i = unit n := by
    conv_rhs => rw [←(swap s).injective.eq_iff,swap_unit]
  simp only [bit,he]

/-- Relabel the tested positions without changing any unused slots. -/
def relabel (s : SignCube (Fin n)) : Small (unit n) r h ↪ Small (unit n) r h where
  toFun x := ⟨fun i => swap s (x.val i),by rw [count_swap]; exact x.property⟩
  inj' := by
    intro x y he
    exact Subtype.ext (funext fun i => (swap s).injective
      (congrFun (congrArg Subtype.val he) i))

theorem switch (hh : 1 ≤ h) (s : SignCube (Fin n)) (k : Fin r) :
    (relabel s (retained hh s k)).val = signal s k := by
  funext i
  change swap s (pulse s k i) = signal s k i
  by_cases hi : i = k
  · rw [pulse,signal,ite_eq_left hi,ite_eq_left hi,swap,Equiv.swap_apply_left]
  · rw [pulse,signal,ite_eq_right hi,ite_eq_right hi]
    exact swap_unit s

variable (hh : 1 ≤ h) (e : Encoding n r h W)

/-- The particular basis input corresponding to the encoded bypass. -/
def start := Reset.blank (e (vacant (unit n) r h))

theorem start_norm : (start e).traceNorm = 1 := by
  have hx := Reset.blank_density (e (vacant (unit n) r h))
  have he := hx.1.traceNorm_eq_trace
  rw [hx.2] at he
  exact congrArg Complex.re he

/-- The tested probability is the sum over all slots at which the
single quadratic indicator could occur. -/
def measure (s : SignCube (Fin n)) (U : Module.End ℂ (Operator (dim W))) :=
  observe hh ((relabel s).trans e) s (U (start e))

theorem measure_close (s : SignCube (Fin n)) (U V : Module.End ℂ (Operator (dim W)))
    (hu : finiteDiamondNorm (U-V) ≤ ENNReal.ofReal (accuracy n)) :
    |measure hh e s U - measure hh e s V| ≤ accuracy n := by
  have hx := Reset.test (accuracy_pos n).le hu (start e)
  rw [start_norm,mul_one,LinearMap.sub_apply] at hx
  exact (observe_error hh ((relabel s).trans e) s _ _).trans hx

end Qatlib.Papers.LindbladSim16.MainResults.Mirror
