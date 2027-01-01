/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LocalPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relating an executed readout to the matched energy of the unmodified step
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
variable {K₀ C₀ R₀' : ℝ} {ws : List (List τ)}


/-- A matched-energy certificate for a measured bin of an
explicitly executed phase-estimation schedule. Both energy
differences are in the original Hamiltonian units. Circular
distances are in turns. -/
def MeasuredLevel (xs : List (Matrix (Fin D) (Fin D) ℂ)) (t ε gap E : ℝ)
    (L : ℕ) (v : EuclideanSpace ℂ (Fin D)) (out : QState (ParallelData W₀ m D)) :=
  ∃ (F : Matrix (Fin D) (Fin D) ℂ)
    (f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
    (p : Fin D → ℝ) (j : Fin D) (a : Fin m),
    Effective (productStep (t/L) xs) F (t/L) ∧
    productStep (t/L) xs ^ L = HamiltonianEvolution F t ∧ Energies F f p ∧
    |p j-E| ≤ gap/2 ∧ t*|p j-E| < ε ∧
    1-ε/(25*t) ≤ ‖⟪f j,v⟫_ℂ‖^2 ∧
    bhmt11CircleDist ((a.val:ℝ)/m) (turns (-t*p j)) ≤ 1/(2*(m:ℝ)) ∧
    bhmt11CircleDist ((a.val:ℝ)/m) (turns (-t*E)) < 1/(2*(m:ℝ))+ε/(2*Real.pi) ∧
    (1-ε/(25*t))*(4/Real.pi^2) ≤ phaseProbability out a

/-- Exact simulation of the target product by disjoint rounds
transfers every part of the matched-energy and Born result.
In particular, the same controlled product and count occur in
the physical run and in the principal logarithm. -/
theorem measured_level {xs : List (Matrix (Fin D) (Fin D) ℂ)}
    (hn : 0 < N) (hk : 0 < K₀) (hg : 0 < gap)
    (hε : 0 < ε) (he : ε ≤ t) (hm : 2 < 2^n)
    (hl : HermitianLayers xs) (hx : LinearSize xs N K₀)
    (hu : Energies xs.sum e u) (hs : EnergyGap u {i} gap)
    (hc : Cancels xs (e i))
    (hw : Supported op sites ws.flatten) (hd : DisjointGroups sites W₀ ws)
    (hp : ∀ δ, productStep δ (labelledLayers op ws) = productStep δ xs) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ) < phaseTarget N K₀ t ε gap + 1 ∧
      t/L ≤ Real.sqrt (ε/t)*min 1 gap/(10*K₀*N) ∧
      MeasuredLevel xs t ε gap (u i) L (e i)
        (Run 1 (phaseRows W₀ (2^n) op (t/L) ws L).flatten
          (phaseInput W₀ (Nat.two_pow_pos n) (e i).ofLp)) := by
  obtain ⟨L,hL,hz,hδ,F,f,p,j,a,hf,hr,hen,hj,hb,ho,ha,hb',hprob⟩ :=
    corollary_two hn hk hg hε he hm hl hx hu hs hc
  refine ⟨L,hL,hz,hδ,F,f,p,j,a,hf,hr,hen,hj,hb,ho,?_,?_,?_⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using ha
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hb'
  rw [parallel_output (Nat.two_pow_pos n) _ L hw hd,hp,phase_empty,flag_marginal]
  rwa [phase_word_output] at hprob

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
