/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.HostSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Composing a clean power implementation with the original Fourier circuit
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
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
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {τ : Type*} {N : ℕ} {J₀ : ℝ}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs : List (List τ)} {a₀ b₀ : τ}
variable {c₀ W₀ r₀ : ℕ}
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU
variable {σ : Fin D ≃ (Fin N → Bool)}
variable {d₁ d₂ g₁ g₂ : ℕ}
variable {R₁ R₂ : List (Circuit (ParallelData W₀ m D))}
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LocalMachine.LocalTransport

/-- The lift of an ordinary host gate changes the data component
exactly as in the original register, without using the work bits. -/
theorem lift_action (w : ℕ) (U : Matrix (PhaseData m D) (PhaseData m D) ℂ)
    (v : QState (PhaseData m D)) :
    ApplyGate (TensorGate (1 : Matrix (WorkBits w) (WorkBits w) ℂ) U) (encodeFlag ∅ v) =
      encodeFlag ∅ (ApplyGate U v) := by
  rw [encode_empty,encode_empty,applyGate_tensorGate,applyGate_one]

/-- Substituting a clean query schedule into any host preserves
the overall action, including on entangled inputs. -/
theorem host_action {U : Matrix (PhaseData m D) (PhaseData m D) ℂ}
    (h : ∀ v, Run 1 R₁.flatten (encodeFlag ∅ v) = encodeFlag ∅ (ApplyGate U v))
    (cs : Circuit (PhaseData m D)) (v : QState (PhaseData m D)) :
    Run 1 (expandHost R₁ cs).flatten (encodeFlag ∅ v) = encodeFlag ∅ (Run U cs v) := by
  induction cs generalizing v with
  | nil => rfl
  | cons a cs ih =>
    cases a with
    | gate V =>
      rw [expandHost,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
        run_append,run_gate,run_nil,lift_action,ih,run_gate]
    | query =>
      rw [expandHost,List.flatten_append,run_append,h,ih,run_query]

/-- Full parallel QPE schedule. The only host gates are those
of the original counted phase-estimation circuit. -/
def phaseRows (w m : ℕ) (op : τ → Matrix (Fin D) (Fin D) ℂ) (δ : ℝ)
    (gs : List (List τ)) (L : ℕ) :=
  expandHost (queryRows w m op δ gs L) (countedPhaseCircuit m)

/-- Total rounds for m Fourier labels, w work controls, L
segments per query and r local rounds per segment. Replacing r
by the number of local terms gives the individual gate count. -/
def parallelCost (m w L r : ℕ) := 2*(m-1)+2+(m-1)*(2*w+L*r)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
