/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.WeightedReal
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.FullReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Measured QPE for grouped real terms under a weighted local norm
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
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LocalMachine.LocalTransport


/-- The charged number of layer gates per segment is exactly
the number of chosen groups, including repeated labels. -/
theorem labelled_length (op : τ → Matrix (Fin D) (Fin D) ℂ) (gs : List (List τ)) :
    (labelledLayers op gs).length = gs.length := by
  simp [labelledLayers,grouped]

/-- Off-grid readout under unit incidence strength. For real terms
the cancellation is derived, and the same grouped word is used in
the phase estimate, the Born probability and the charged count. -/
theorem weighted_readout (hn : 0 < N) (hg : 0 < gap)
    (hε : 0 < ε) (he : ε ≤ t) (hm : 2 < 2^n)
    (h : Supported op sites gs.flatten)
    (hu : ∀ j, strength op sites j gs.flatten ≤ 1)
    (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian)
    (hr : ∀ a ∈ gs.flatten, (op a).IsSymm)
    (hs : Energies (gs.flatten.map op).sum e u) (hx : EnergyGap u {i} gap) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ) < phaseTarget N 1 t ε gap + 1 ∧
      t/L ≤ Real.sqrt (ε/t)*min 1 gap/(10*N) ∧
      let word := fullWord (2^n) (t/L) (labelledLayers op gs) L
      IsUnitaryCircuit word ∧ QueryCount word = 0 ∧
      GateCount word = phaseCost (2^n) L gs.length ∧
      (∀ C R : ℝ, (2^n:ℝ)*ε ≤ C → 1 ≤ stepsScale N t ε gap →
        (gs.length:ℝ) ≤ R*Real.sqrt N →
        (GateCount word:ℝ) ≤ (2+11*R)*C*depthScale N t ε gap) ∧
      ∃ a : Fin (2^n), bhmt11CircleDist ((a.val:ℝ)/(2^n:ℝ)) (turns (-t*u i)) <
          1/(2*(2^n:ℝ))+ε/(2*Real.pi) ∧
        (1-ε/(25*t))*(4/Real.pi^2) ≤ MarginalProbLeft
          (Run 1 word (TensorState (Ket (⟨0,by positivity⟩ : Fin (2^n)))
            (TensorState (Ket false) (e i).ofLp))) {a} := by
  have hc := labelled_real_cancels hl hr hs hg hx
  rw [← labelled_sum] at hs
  have hw := compiled_readout hn zero_lt_one hg hε he hm
    (labelled_hermitian hl) (unit_strength h hu) hs hx hc
  simpa only [labelled_length,mul_one,show (10:ℝ)+1=11 by norm_num] using hw

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
