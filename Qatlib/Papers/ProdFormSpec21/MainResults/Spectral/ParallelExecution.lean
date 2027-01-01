/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.HostAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fully scheduled phase-estimation circuit and its exact output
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
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout


/-- Exact gate count and depth, including preparation and cleanup of
the work controls in every actual phase-estimation query. -/
theorem phase_schedule (hm : 0 < m) (δ : ℝ) (L : ℕ)
    (hs : Supported op sites gs.flatten)
    (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian)
    (hx : ∀ a ∈ gs.flatten, LocalOn σ (sites a) (op a))
    (hd : DisjointGroups sites W₀ gs) :
    Schedule σ op sites δ (phaseRows W₀ m op δ gs L)
      (parallelCost m W₀ L gs.length) (parallelCost m W₀ L gs.flatten.length) := by
  obtain ⟨_,hq,hg,hu⟩ := counted_offgrid_qpe_clean_flag m hm
    (1 : Matrix (Fin D) (Fin D) ℂ) 0
  have hh := (query_schedule m δ L hs hl hx hd).host hu
  rwa [hg,hq] at hh

/-- All phase and work controls start clean. -/
def phaseInput (w : ℕ) (hm : 0 < m) (v : QState (Fin D)) :=
  encodeFlag (∅ : Finset (Fin w))
    (TensorState (Ket (⟨0,hm⟩ : Fin m)) (TensorState (Ket false) v))

/-- The executed parallel schedule has precisely the off-grid
phase-estimation output of the physical product, with both flag
and extra work controls returned to zero. -/
theorem parallel_output (hm : 0 < m) (δ : ℝ) (L : ℕ)
    (hs : Supported op sites gs.flatten) (hd : DisjointGroups sites W₀ gs)
    (v : QState (Fin D)) :
    Run 1 (phaseRows W₀ m op δ gs L).flatten (phaseInput W₀ hm v) =
      encodeFlag ∅ (phaseFlagEmbed m
        (qpeOutput m (productStep δ (labelledLayers op gs) ^ L) v)) := by
  rw [phaseRows,phaseInput,host_action (query_action δ hs hd L)]
  exact congrArg (encodeFlag ∅) (counted_offgrid_qpe_clean_flag m hm _ v).1

/-- The same output as the fully expanded serial implementation
on every data input, embedded with the extra work controls clean. -/
theorem parallel_matches (hm : 0 < m) (δ : ℝ) (L : ℕ)
    (hs : Supported op sites gs.flatten)
    (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian)
    (hd : DisjointGroups sites W₀ gs) (v : QState (Fin D)) :
    Run 1 (phaseRows W₀ m op δ gs L).flatten (phaseInput W₀ hm v) =
      encodeFlag ∅ (Run 1 (fullWord m δ (labelledLayers op gs) L)
        (TensorState (Ket (⟨0,hm⟩ : Fin m)) (TensorState (Ket false) v))) := by
  rw [parallel_output hm δ L hs hd,(full_word_spec hm (labelled_hermitian hl) δ L v).2.2.2]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
