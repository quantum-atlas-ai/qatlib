/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RegisterCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Born probability and controlled layer charge for one compiled circuit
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


/-- Executed phase estimation with a zero-query implementation,
exact counts and an actual bin of certified Born probability.
The conditional cost clause gives (40) under its required
layer-count and resolution hypotheses. Fourier transforms,
threshold permutations and controlled layer exponentials
are each charged as one gate. -/
theorem compiled_readout {N : ℕ} {K : ℝ} (hn : 0 < N) (hk : 0 < K)
    (hg : 0 < gap) (hε : 0 < ε) (he : ε ≤ t) (hm : 2 < 2^n)
    (hl : HermitianLayers xs) (hx : LinearSize xs N K)
    (hu : Energies xs.sum e u) (hs : EnergyGap u {i} gap)
    (hc : Cancels xs (e i)) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ) < phaseTarget N K t ε gap + 1 ∧
      t/L ≤ Real.sqrt (ε/t)*min 1 gap/(10*K*N) ∧
      let word := fullWord (2^n) (t/L) xs L
      IsUnitaryCircuit word ∧ QueryCount word = 0 ∧
      GateCount word = phaseCost (2^n) L xs.length ∧
      (∀ C R : ℝ, (2^n:ℝ)*ε ≤ C → 1 ≤ stepsScale N t ε gap →
        (xs.length:ℝ) ≤ R*Real.sqrt N →
        (GateCount word:ℝ) ≤ (2+(10*K+1)*R)*C*depthScale N t ε gap) ∧
      ∃ a : Fin (2^n), bhmt11CircleDist ((a.val:ℝ)/(2^n:ℝ)) (turns (-t*u i)) <
          1/(2*(2^n:ℝ))+ε/(2*Real.pi) ∧
        (1-ε/(25*t))*(4/Real.pi^2) ≤ MarginalProbLeft
          (Run 1 word (TensorState (Ket (⟨0,by positivity⟩ : Fin (2^n)))
            (TensorState (Ket false) (e i).ofLp))) {a} := by
  obtain ⟨L,hL,ha,hb,_,_,_,_,a,_,_,_,_,_,_,_,hg',hp⟩ :=
    corollary_two hn hk hg hε he hm hl hx hu hs hc
  obtain ⟨hw,hq,hgates,_⟩ := full_word_spec (Nat.two_pow_pos n) hl (t/L) L (e i).ofLp
  refine ⟨L,hL,ha,hb,hw,hq,hgates,?_,a,hg',?_⟩
  · intro C R hC hscale hR
    rw [hgates]
    exact depth_bound hn hk hε (Nat.two_pow_pos n)
      (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hC) hscale hR ha
  rwa [full_word_readout hl]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
