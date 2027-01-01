/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Branch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Basis

@[expose] public section

/-!
# Classical control and reset after a basis measurement

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}

/-- Measure a basis label i and place the working register at y i.
This handles ordinary measurement and reset with the same operation. -/
def collapse (y : Fin d → Fin d) (i : Fin d) : Operator d := Matrix.single (y i) i 1

/-- The outcomes form a complete instrument on the entire register. -/
theorem complete (y : Fin d → Fin d) : ∑ i, (collapse y i)ᴴ * collapse y i = 1 := by
  simpa [collapse] using (Matrix.sum_single_one (m := Fin d) (α := ℂ))

/-- Readout retains the complex amplitude as the branch multiplier. -/
theorem projected (y : Fin d → Fin d) (i : Fin d) (φ : QState (Fin d)) :
    collapse y i *ᵥ φ = φ i • Ket (y i) := by
  rw [collapse,Matrix.single_mulVec_eq,one_mul]
  congr 1
  ext j
  rw [Pi.single_apply]
  rfl

/-- A fixed classical report without any calls. -/
def answer (y : Fin n) : Plan n d where
  tree := .halt false
  legal := trivial
  decoder := fun _ _ => y

/-- Decode a measurement record by running the selected continuation's
decoder on its own portion of the record. Malformed records use a default. -/
def after (fallback : Fin n) (next : Fin d → Plan n d) : Reader n
  | _, [] => fallback
  | b, (_,i)::w => if h : i<d then (next ⟨i,h⟩).decoder b w else fallback

/-- Decoding agrees exactly on every attainable history. -/
theorem after_record (fallback : Fin n) (next : Fin d → Plan n d) (i : Fin d) :
    record (after fallback next) i = (next i).decoder := by
  funext b w
  simp [record,after]

/-- A completed observation chooses which search tree to execute next. -/
def inspect (fallback : Fin n) (y : Fin d → Fin d) (next : Fin d → Plan n d) : Plan n d where
  tree := .instrument d (collapse y) (fun i => (next i).tree)
  legal := ⟨complete y,fun i => (next i).legal⟩
  decoder := after fallback next

/-- The continuations' rewards are weighted by the actual Born law,
and each starts from the corresponding post-measurement register. -/
theorem inspect_value {O : Operator d} (ho : O ∈ unitaryGroup (Fin d) ℂ)
    (fallback : Fin n) (y : Fin d → Fin d) (next : Fin d → Plan n d)
    (z : Fin d) (φ : QState (Fin d)) (x : Fin n) (u v : ℝ) :
    play O (inspect fallback y next) z φ x u v =
      ∑ i, BornProb φ i * play O (next i) z (Ket (y i)) x u v := by
  unfold play inspect
  rw [observed]
  refine sum_congr rfl (fun i _ => ?_)
  rw [after_record,column_step,projected]
  exact scaled ho (next i) z (Ket (y i)) x u v (φ i)

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
