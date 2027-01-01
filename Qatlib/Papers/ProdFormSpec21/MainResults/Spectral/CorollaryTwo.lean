/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.BiasReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An integer schedule and certified Born readout for Corollary 2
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


/-- Corollary 2 for a genuine off-grid phase-estimation
circuit. A single rounded count satisfies (38) and (39),
controls the bias in (36) and gives a Born-probability
guarantee for an actual bin tracking the true phase.
The energy resolution is in radians and the two bin
distances are in turns. -/
theorem corollary_two {N : ℕ} {K : ℝ} (hn : 0 < N) (hk : 0 < K)
    (hg : 0 < gap) (hε : 0 < ε) (he : ε ≤ t) (hm : 2 < 2^n)
    (hl : HermitianLayers xs) (hx : LinearSize xs N K)
    (hu : Energies xs.sum e u) (hs : EnergyGap u {i} gap)
    (hc : Cancels xs (e i)) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ) < phaseTarget N K t ε gap + 1 ∧
      t/L ≤ Real.sqrt (ε/t)*min 1 gap/(10*K*N) ∧
      ∃ (F : Matrix (Fin D) (Fin D) ℂ)
        (f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
        (p : Fin D → ℝ) (j : Fin D) (a : Fin (2^n)),
        Effective (productStep (t/L) xs) F (t/L) ∧
        productStep (t/L) xs ^ L = HamiltonianEvolution F t ∧ Energies F f p ∧
        |p j-u i| ≤ gap/2 ∧ t*|p j-u i| < ε ∧
        1-ε/(25*t) ≤ ‖⟪f j,e i⟫_ℂ‖^2 ∧
        bhmt11CircleDist ((a.val:ℝ)/(2^n:ℝ)) (turns (-t*p j)) ≤ 1/(2*(2^n:ℝ)) ∧
        bhmt11CircleDist ((a.val:ℝ)/(2^n:ℝ)) (turns (-t*u i)) <
          1/(2*(2^n:ℝ))+ε/(2*Real.pi) ∧
        (1-ε/(25*t))*(4/Real.pi^2) ≤ MarginalProbLeft
          (Run 1 (phaseWord n (productStep (t/L) xs ^ L))
            (TensorState (Ket (⟨0,by positivity⟩ : Fin (2^n))) (e i).ofLp)) {a} := by
  have ht := hε.trans_le he
  obtain ⟨L,hL,hsz,hδ,hfull,hd⟩ := segment_choice hn hk hg ht hε
  obtain ⟨F,f,p,j,hf,hr,hp,hj,hb,ho⟩ :=
    phase_matched hn hk hg hε he hδ hd hfull hl hx hu hs hc
  obtain ⟨a,ha,hb',hprob⟩ := repeated_readout hm ht hr hp (e i) hb ho
  refine ⟨L,hL,hsz,hd,F,f,p,j,a,hf,hr,hp,hj,hb,ho,?_,?_,?_⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using ha
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hb'
  rw [phase_word_output]
  exact hprob

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
