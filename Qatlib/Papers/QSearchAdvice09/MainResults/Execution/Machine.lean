/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Finite
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.GeneralAdversaryUnboundedBinaryBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Zero-error search with no bound on the number of rounds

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

namespace Progress
variable {n d : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ENNReal Topology
open Filter


/-- A common stochastic program for all marked labels. The control type
can be infinite and the program may contain an unbounded loop. The
machine is allowed to inspect measurement outcomes after each query. -/
structure Search (O : Fin n → Operator d) where
  Control : Type
  machine : InstrumentMachine d Control
  valid : instrumentMachineWellFormed machine
  start : Control
  decode : Control → Reader n
  input : Operator d
  density : IsDensityOperator input
  correct : ∀ x, (1 : ℝ≥0∞) ≤ instrumentMachineInfiniteHaltMass machine (O x) start
    input (fun c b w => decide (decode c b w=x))

variable {O : Fin n → Operator d}

/-- The actual expectation of the number of membership queries. -/
def expense (a : Search O) (x : Fin n) :=
  instrumentMachineInfiniteExpectedQueries a.machine (O x) a.start a.input

/-- A finite unrolling simultaneously attains any positive error
tolerance for all promised inputs. Query expectations are dominated
pointwise by the infinite run, with no uniform cutoff hypothesis. -/
theorem approximate (S : Finset (Fin n)) (a : Search O) {t : ℝ} (ht : 0<t)
    {T : Fin n → ℝ} (hT : ∀ x, 0 ≤ T x)
    (hc : ∀ x ∈ S, expense a x ≤ ENNReal.ofReal (T x)) :
    ∃ (P : InstrumentCircuit d) (r : Reader n), instrumentCircuitWellFormed P ∧
      (∀ x, 1-t^2 ≤ instrumentCircuitEventMass (O x) P a.input
        (fun b w => decide (r b w=x))) ∧
      ∀ x ∈ S, instrumentCircuitExpectedQueries (O x) P a.input ≤ T x := by
  have hth (x) : ENNReal.ofReal (1-t^2) <
      instrumentMachineInfiniteHaltMass a.machine (O x) a.start a.input
        (fun c b w => decide (a.decode c b w=x)) := by
    apply lt_of_lt_of_le _ (a.correct x)
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by nlinarith only [ht])
  obtain ⟨j,hj⟩ := instrumentMachineHaltMass_finite_approx a.machine O a.start a.input
    a.density.1 (fun x c b w => decide (a.decode c b w=x))
    (fun _ => ENNReal.ofReal (1-t^2)) hth
  refine ⟨unrollInstrumentMachine a.machine j a.start,
    instrumentMachineOutputDecoder a.machine j a.start a.decode,
    unrollInstrumentMachine_wellFormed _ a.valid _ _,?_,?_⟩
  · intro x
    exact ((ENNReal.ofReal_lt_ofReal_iff'.mp (hj x)).1.le).trans
      (instrumentMachineHaltMass_le_decoded_unroll a.machine (O x)
        j a.start a.input a.density.1 a.decode x)
  · intro x hx
    rw [unrollInstrumentMachine_expected]
    exact (ENNReal.ofReal_le_ofReal_iff (hT x)).mp
      ((instrumentMachineExpectedQueries_le_infinite a.machine (O x) j a.start a.input).trans
        (hc x hx))

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
