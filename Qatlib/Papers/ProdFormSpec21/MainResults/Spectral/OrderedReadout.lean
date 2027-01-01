/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.MeasuredLevel
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RefinementBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complete certificates for exact refinements of a prescribed product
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


/-- A full readout for one prescribed first-order list. The
implementation may schedule smaller disjoint pulses, but every
single-step unitary and the original list of local terms must be
preserved exactly. -/
def OrderedReadout (σ : Fin D ≃ (Fin N → Bool)) (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (sites : τ → Finset (Fin N)) (gs : List (List τ)) (K C R t ε gap E : ℝ) (n : ℕ)
    (v : EuclideanSpace ℂ (Fin D)) :=
  ∃ (ws : List (List τ)) (L : ℕ), ws.flatten.Perm gs.flatten ∧
    DisjointGroups sites (slotCount N) ws ∧
    (∀ δ, productStep δ (labelledLayers op ws) = productStep δ (labelledLayers op gs)) ∧
    0 < L ∧ (L:ℝ) < phaseTarget N K t ε gap + 1 ∧
    t/L ≤ Real.sqrt (ε/t)*min 1 gap/(10*K*N) ∧
    let rows := phaseRows (slotCount N) (2^n) op (t/L) ws L
    Schedule σ op sites (t/L) rows (parallelCost (2^n) (slotCount N) L ws.length)
      (parallelCost (2^n) (slotCount N) L gs.flatten.length) ∧
    (rows.length:ℝ) ≤ (2+(10*K+1)*(R+4))*C*depthScale N t ε gap ∧
    MeasuredLevel (labelledLayers op gs) t ε gap E L v
      (Run 1 rows.flatten (phaseInput (slotCount N) (Nat.two_pow_pos n) v.ofLp))

/-- Compile the original layer list whenever it has an exact
disjoint refinement of the given round count. Every control,
individual local exponential and measurement is included. -/
theorem ordered_readout (hn : 0 < N) (hk : 0 < K₀) (hg : 0 < gap)
    (hε : 0 < ε) (he : ε ≤ t) (hm : 2 < 2^n)
    (hC : (2^n:ℝ)*ε ≤ C₀) (hscale : 1 ≤ stepsScale N t ε gap)
    (h : Supported op sites gs.flatten)
    (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian)
    (hv : ∀ a ∈ gs.flatten, LocalOn σ (sites a) (op a))
    (hx : LinearSize (labelledLayers op gs) N K₀)
    (hu : Energies (gs.flatten.map op).sum e u) (hs : EnergyGap u {i} gap)
    (hc : Cancels (labelledLayers op gs) (e i))
    (hd : DisjointGroups sites (slotCount N) ws) (hp : ws.flatten.Perm gs.flatten)
    (hr : (ws.length:ℝ) ≤ R₀'*Real.sqrt N)
    (hh : ∀ δ, productStep δ (labelledLayers op ws) = productStep δ (labelledLayers op gs)) :
    OrderedReadout σ op sites gs K₀ C₀ R₀' t ε gap (u i) n (e i) := by
  rw [← labelled_sum] at hu
  obtain ⟨L,hL,hz,hδ,hout⟩ := measured_level hn hk hg hε he hm
    (labelled_hermitian hl) hx hu hs hc (h.perm hp) hd hh
  have hw := phase_schedule (Nat.two_pow_pos n) (t/L) L (h.perm hp)
    (fun a ha => hl a (hp.mem_iff.mp ha)) (fun a ha => hv a (hp.mem_iff.mp ha)) hd
  rw [hp.length_eq] at hw
  refine ⟨ws,L,hp,hd,hh,hL,hz,hδ,hw,?_,hout⟩
  rw [hw.2.1]
  exact scheduled_depth hn hk hε (Nat.two_pow_pos n)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hC) hscale hr hL hz

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
