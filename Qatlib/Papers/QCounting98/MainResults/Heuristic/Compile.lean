/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Heuristic.Seeds
public import Qatlib.Papers.QCounting98.MainResults.Search.Evaluations

@[expose] public section

/-!
# Replace seed polls by reversible heuristic calls and a Boolean evaluation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Heuristic

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt

variable {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

/-- The two additional gates of each poll are charged as forward and inverse
heuristic accesses. They may depend on the input predicate through `G`. -/
def expand (F : X → Bool) (G : (X → Bool) → R → X) (x₀ : X) :
    Circuit R → Circuit (R × X)
  | [] => []
  | .gate U :: C => .gate (TensorGate U 1) :: expand F G x₀ C
  | .query :: C =>
    .gate (computeMatrix F G x₀) :: .query ::
    .gate ((computeMatrix F G x₀)ᴴ) :: expand F G x₀ C

omit [Fintype X] [Fintype R] [DecidableEq R] in
/-- Clean workspace in tensor notation. -/
theorem clean (x₀ : X) (ψ : QState R) :
    cleanLift x₀ ψ = TensorState ψ (Ket x₀) := by
  funext z
  simp [cleanLift, TensorState, Qatlib.Foundations.PureStateMath.Ket]

/-- The simulated phase word acts correctly on every seed amplitude, not
only basis states. The inverse computation cleans the workspace at each poll. -/
theorem expand_action (F : X → Bool) (G : (X → Bool) → R → X)
    (x₀ : X) (C : Circuit R) (ψ : QState R) :
    Run (PhaseOracle (fun z : R × X => F z.2)) (expand F G x₀ C) (cleanLift x₀ ψ) =
      cleanLift x₀ (Run (preparedMark (goodSeeds F G)) C ψ) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | gate U =>
      rw [expand, run_gate, run_gate, clean, applyGate_tensorGate, applyGate_one, ← clean]
      exact ih _
    | query =>
      rw [expand, run_gate, run_query, run_gate, compute_phase_uncompute, good_phase_eq, run_query]
      exact ih _

/-- One bit evaluation per original query is enough for a whole seed word.
The answer wire and the image register are restored simultaneously. -/
theorem bit_action (F : X → Bool) (G : (X → Bool) → R → X)
    (x₀ : X) (C : Circuit R) (ψ : QState R) :
    Run (BitOracleOn (fun z : R × X => F z.2)) (LiftCircuit (expand F G x₀ C))
      (TensorState (cleanLift x₀ ψ) Minus) =
        TensorState (cleanLift x₀ (Run (preparedMark (goodSeeds F G)) C ψ)) Minus := by
  rw [run_liftCircuit_bitOracleOn, expand_action]

end Qatlib.Papers.QCounting98.MainResults.Heuristic
