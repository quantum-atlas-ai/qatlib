/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ParallelCost
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ParallelBorn
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LocalPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical first-order QPE depth for bounded-incidence real local terms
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


/-- Construct a first-order ordering for a real local Hamiltonian
and use it in the entire charged QPE execution. The specified
individual gates are local controlled exponentials, CNOTs, the
threshold permutations and the two Fourier transforms. Depth is
the number of legal rounds. Total gate count is reported separately. -/
theorem local_phase_estimation {C : ℝ} (hn : 0 < N) (hg : 0 < gap)
    (hε : 0 < ε) (he : ε ≤ t) (hm : 2 < 2^n)
    (hC : (2^n:ℝ)*ε ≤ C) (hscale : 1 ≤ stepsScale N t ε gap)
    (h : Supported op sites us) (hu : ∀ j, strength op sites j us ≤ 1)
    (hl : ∀ a ∈ us, (op a).IsHermitian) (hr : ∀ a ∈ us, (op a).IsSymm)
    (hv : ∀ a ∈ us, LocalOn σ (sites a) (op a))
    (hs : ∀ a ∈ us, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j us ≤ c₀)
    (hdg : Energies (us.map op).sum e u) (hx : EnergyGap u {i} gap) :
    ∃ (gs : List (List τ)) (L : ℕ), gs.flatten.Perm us ∧
      DisjointGroups sites (slotCount N) gs ∧ 0 < L ∧
      (L:ℝ) < phaseTarget N 1 t ε gap + 1 ∧
      t/L ≤ Real.sqrt (ε/t)*min 1 gap/(10*N) ∧
      let rows := phaseRows (slotCount N) (2^n) op (t/L) gs L
      Schedule σ op sites (t/L) rows (parallelCost (2^n) (slotCount N) L gs.length)
        (parallelCost (2^n) (slotCount N) L us.length) ∧
      (rows.length:ℝ) ≤ (2+11*widthFactor k c₀)*C*depthScale N t ε gap ∧
      ∃ a : Fin (2^n), bhmt11CircleDist ((a.val:ℝ)/(2^n:ℝ)) (turns (-t*u i)) <
          1/(2*(2^n:ℝ))+ε/(2*Real.pi) ∧
        (1-ε/(25*t))*(4/Real.pi^2) ≤ phaseProbability
          (Run 1 rows.flatten (phaseInput (slotCount N) (Nat.two_pow_pos n) (e i).ofLp)) a := by
  obtain ⟨gs,hg',hp,_,hc⟩ := assignment_counts hn hs hd
  have hf (a : τ) (ha : a ∈ gs.flatten) := hp.mem_iff.mp ha
  have hq (j : Fin N) : strength op sites j gs.flatten ≤ 1 := by
    rw [strength_perm _ _ _ hp]
    exact hu j
  have hs' : Energies (gs.flatten.map op).sum e u := by
    rw [(hp.map op).sum_eq]
    exact hdg
  obtain ⟨L,hL,hz,hδ,hw,ha⟩ := scheduled_readout hn hg hε he hm (h.perm hp) hq
    (fun a h => hl a (hf a h)) (fun a h => hr a (hf a h)) (fun a h => hv a (hf a h))
    hg' hs' hx
  rw [hp.length_eq] at hw
  refine ⟨gs,L,hp,hg',hL,hz,hδ,hw,?_,ha⟩
  rw [hw.2.1]
  exact parallel_depth hn hε (Nat.two_pow_pos n)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hC) hscale hc hL hz

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
