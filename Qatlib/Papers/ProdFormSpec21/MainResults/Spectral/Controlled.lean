/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.OffGrid
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Unroll
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A product implementation of every controlled phase-estimation query
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LocalMachine.LocalTransport


/-- Controlled data gate on the flag register with the
Fourier register left unchanged. -/
def flagged (m : ℕ) (F : Matrix (Fin D) (Fin D) ℂ) :=
  TensorGate (1 : Matrix (Fin m) (Fin m) ℂ) (controlOracle F)

/-- A flagged identity acts trivially on all registers. -/
theorem flagged_one (m D : ℕ) :
    flagged m (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  rw [flagged,controlOracle_one,tensorGate_one]

/-- Composition of flagged steps preserves multiplication
order even on entangled register inputs. -/
theorem flagged_mul (m : ℕ) (F G : Matrix (Fin D) (Fin D) ℂ) :
    flagged m (F*G) = flagged m F * flagged m G := by
  rw [flagged,flagged,flagged,tensorGate_mul,controlOracle_mul,one_mul]

/-- One pass through the list uses one controlled gate for
each layer exponential in physical execution order. -/
def controlledPass (m : ℕ) (δ : ℝ) :
    List (Matrix (Fin D) (Fin D) ℂ) → Circuit (Fin m × Bool × Fin D)
  | [] => []
  | F :: ys => controlledPass m δ ys ++ [Step.gate (flagged m (HamiltonianEvolution F δ))]

/-- The controlled layer list realizes the controlled product
on every input and cleans any intermediate implementation
details without additional queries. -/
theorem controlled_pass (m : ℕ) (δ : ℝ) (xs : List (Matrix (Fin D) (Fin D) ℂ)) :
    GateCount (controlledPass m δ xs) = xs.length ∧
    QueryCount (controlledPass m δ xs) = 0 ∧
    ∀ v, Run 1 (controlledPass m δ xs) v = ApplyGate (flagged m (productStep δ xs)) v := by
  induction xs with
  | nil => simp [controlledPass,productStep,flagged_one,applyGate_one]
  | cons F xs ih =>
    have he : productStep δ (F::xs) = HamiltonianEvolution F δ * productStep δ xs := rfl
    simp only [controlledPass,gateCount_append,queryCount_append,ih.1,ih.2,gateCount_gate,
      queryCount_gate,gateCount_nil,queryCount_nil,he,flagged_mul,run_append,run_gate,run_nil,
      applyGate_mul,List.length_cons]
    simp

/-- Every fixed gate in the compiled layer pass is unitary. -/
theorem controlled_unitary (m : ℕ) (δ : ℝ) (hl : HermitianLayers xs) :
    IsUnitaryCircuit (controlledPass m δ xs) := by
  induction xs with
  | nil => exact isUnitaryCircuit_nil
  | cons F xs ih =>
    have hf := tensorGate_unitary (Submonoid.one_mem (unitaryGroup (Fin m) ℂ))
      (controlOracle_unitary (hamiltonianEvolution_unitary (hl F List.mem_cons_self) δ))
    rw [controlledPass,isUnitaryCircuit_append]
    exact ⟨ih (fun A ha => hl A (List.mem_cons_of_mem _ ha)),by simp [flagged,hf]⟩

/-- Repeating the controlled layer list realizes the flagged
power used by the threshold implementation of QPE. -/
theorem controlled_repeat (m : ℕ) (δ : ℝ) (xs : List (Matrix (Fin D) (Fin D) ℂ))
    (L : ℕ) (v : QState (Fin m × Bool × Fin D)) :
    Run 1 (RepeatCircuit (controlledPass m δ xs) L) v =
      ApplyGate (flagged m (productStep δ xs ^ L)) v := by
  induction L generalizing v with
  | zero => simp [RepeatCircuit,flagged_one,applyGate_one]
  | succ L ih =>
    rw [RepeatCircuit,run_append,ih,(controlled_pass _ _ _).2.2,pow_succ,flagged_mul,
      applyGate_mul]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
