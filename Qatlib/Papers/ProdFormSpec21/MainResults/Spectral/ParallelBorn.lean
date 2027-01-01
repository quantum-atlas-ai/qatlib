/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ParallelExecution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual phase-register measurement on the scheduled word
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


/-- Born probability of a phase label in the expanded register,
summing over the work string, query flag and all data. -/
def phaseProbability (v : QState (ParallelData W₀ m D)) (a : Fin m) :=
  MarginalProbRight v ({a} ×ˢ Finset.univ)

/-- A cleaned control register is invisible in the measured
phase distribution. -/
theorem phase_empty (w : ℕ) (v : QState (PhaseData m D)) (a : Fin m) :
    phaseProbability (encodeFlag (∅ : Finset (Fin w)) v) a = MarginalProbLeft v {a} := by
  rw [phaseProbability,encode_empty,marginalProbRight_tensorState (normalized_ket _)]
  rfl

/-- The individual measured probabilities agree with the already
analysed phase circuit on every data state, including off-grid inputs. -/
theorem parallel_born (hm : 0 < m) (δ : ℝ) (L : ℕ)
    (hs : Supported op sites gs.flatten) (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian)
    (hd : DisjointGroups sites W₀ gs) (v : QState (Fin D)) (a : Fin m) :
    phaseProbability (Run 1 (phaseRows W₀ m op δ gs L).flatten (phaseInput W₀ hm v)) a =
      MarginalProbLeft (Run 1 (fullWord m δ (labelledLayers op gs) L)
        (TensorState (Ket (⟨0,hm⟩ : Fin m)) (TensorState (Ket false) v))) {a} := by
  rw [parallel_matches hm δ L hs hl hd,phase_empty]

/-- An actual charged schedule and a measured bin close to the
true eigenphase, with the original incident-strength condition.
The same integer segment count appears in every guarantee. -/
theorem scheduled_readout (hn : 0 < N) (hg : 0 < gap)
    (hε : 0 < ε) (he : ε ≤ t) (hm : 2 < 2^n)
    (h : Supported op sites gs.flatten)
    (hu : ∀ j, strength op sites j gs.flatten ≤ 1)
    (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian)
    (hr : ∀ a ∈ gs.flatten, (op a).IsSymm)
    (hv : ∀ a ∈ gs.flatten, LocalOn σ (sites a) (op a))
    (hd : DisjointGroups sites W₀ gs)
    (hs : Energies (gs.flatten.map op).sum e u) (hx : EnergyGap u {i} gap) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ) < phaseTarget N 1 t ε gap + 1 ∧
      t/L ≤ Real.sqrt (ε/t)*min 1 gap/(10*N) ∧
      let rows := phaseRows W₀ (2^n) op (t/L) gs L
      Schedule σ op sites (t/L) rows (parallelCost (2^n) W₀ L gs.length)
        (parallelCost (2^n) W₀ L gs.flatten.length) ∧
      ∃ a : Fin (2^n), bhmt11CircleDist ((a.val:ℝ)/(2^n:ℝ)) (turns (-t*u i)) <
          1/(2*(2^n:ℝ))+ε/(2*Real.pi) ∧
        (1-ε/(25*t))*(4/Real.pi^2) ≤ phaseProbability
          (Run 1 rows.flatten (phaseInput W₀ (Nat.two_pow_pos n) (e i).ofLp)) a := by
  obtain ⟨L,hL,hsz,hδ,_,_,_,_,a,ha,hp⟩ := weighted_readout hn hg hε he hm h hu hl hr hs hx
  refine ⟨L,hL,hsz,hδ,phase_schedule (Nat.two_pow_pos n) _ L h hl hv hd,a,ha,?_⟩
  rwa [parallel_born (Nat.two_pow_pos n) _ L h hl hd]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
