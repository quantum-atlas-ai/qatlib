/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.AlternateLayers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A physical QPE implementation for the alternating decomposition of a chain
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


/-- Changing the order of terms does not change any of the
per-site incidence counts. -/
theorem incidence_perm (sites : τ → Finset (Fin N)) (j : Fin N) (hp : us.Perm vs) :
    incidence sites j us = incidence sites j vs := by
  induction hp with
  | nil => rfl
  | cons a _ ih => rw [incidence,incidence,ih]
  | swap a b l => simp only [incidence];omega
  | trans _ _ ih ih' => exact ih.trans ih'

/-- A nearest-neighbor chain admits the printed depth order by
choosing two alternating commuting layers before the product
formula is fixed. This construction also applies to complex terms.
It preserves the full Hamiltonian and then preserves the chosen
two-layer product exactly during the physical compilation. -/
theorem chain_schedule (hn : 0 < N) (hj : 0 < J₀) (hg : 0 < gap)
    (hε : 0 < ε) (he : ε ≤ t) (hm : 2 < 2^n)
    (hC : (2^n:ℝ)*ε ≤ C₀) (hscale : 1 ≤ stepsScale N t ε gap)
    (h : Supported op sites us)
    (hJ : ∑ j, (strength op sites j us)^2 ≤ J₀^2*N)
    (hl : ∀ a ∈ us, (op a).IsHermitian)
    (hv : ∀ a ∈ us, LocalOn σ (sites a) (op a))
    (ha : ∀ a ∈ us, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j us ≤ c₀)
    (hc : Chain (us.map op)) (hu : Energies (us.map op).sum e u) (hs : EnergyGap u {i} gap) :
    ∃ p q : List τ, [p,q].flatten.Perm us ∧
      (labelledLayers op [p,q]).sum = (us.map op).sum ∧
      OrderedReadout σ op sites [p,q] (max J₀ (J₀^2)) C₀
        (refinementFactor k c₀ 2) t ε gap (u i) n (e i) := by
  obtain ⟨p,q,hp,h₁,h₂,heq⟩ := alternate_layers hc
  have hf (a : τ) (ha : a ∈ [p,q].flatten) := hp.mem_iff.mp ha
  refine ⟨p,q,hp,heq,two_layer_readout hn hj hg hε he hm hC hscale (h.perm hp)
    ?_ (fun a h => hl a (hf a h)) (fun a h => hv a (hf a h))
    (fun a h => ha a (hf a h)) ?_ h₁ h₂ ?_ hs⟩
  · simpa only [strength_perm op sites _ hp] using hJ
  · intro j
    rw [incidence_perm _ _ hp]
    exact hd j
  rwa [(hp.map op).sum_eq]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
