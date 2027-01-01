/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.OrderedReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed-order QPE on specified layers, including the two-layer case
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


/-- Equation (40) for a supplied product with commuting terms
inside each of at most R√N layers. The norm budget comes from
the local terms. Neither reality nor any modification of the
original layer exponentials is required. -/
theorem fixed_layers (hn : 0 < N) (hj : 0 < J₀) (hg : 0 < gap)
    (hε : 0 < ε) (he : ε ≤ t) (hm : 2 < 2^n)
    (hC : (2^n:ℝ)*ε ≤ C₀) (hscale : 1 ≤ stepsScale N t ε gap)
    (h : Supported op sites gs.flatten)
    (hJ : ∑ j, (strength op sites j gs.flatten)^2 ≤ J₀^2*N)
    (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian)
    (hv : ∀ a ∈ gs.flatten, LocalOn σ (sites a) (op a))
    (ha : ∀ a ∈ gs.flatten, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j gs.flatten ≤ c₀)
    (hc : ∀ us ∈ gs, CommutingTerms op us)
    (hr : (gs.length:ℝ) ≤ R₀'*Real.sqrt N)
    (hu : Energies (gs.flatten.map op).sum e u) (hs : EnergyGap u {i} gap)
    (ho : Cancels (labelledLayers op gs) (e i)) :
    OrderedReadout σ op sites gs (max J₀ (J₀^2)) C₀
      (refinementFactor k c₀ R₀') t ε gap (u i) n (e i) := by
  obtain ⟨ws,hw,hp,hb,hh⟩ := physical_refinement hn h ha hd hc hr
  exact ordered_readout hn (lt_max_of_lt_left hj) hg hε he hm hC hscale h hl hv
    (strength_size hj.le h hJ) hu hs ho hw hp hb hh

/-- With two commuting layers the square-root layer assumption
and the cancellation hypothesis follow directly. The actual
circuit controls individual terms without changing the order
of the two layer exponentials. -/
theorem two_layer_readout (hn : 0 < N) (hj : 0 < J₀) (hg : 0 < gap)
    (hε : 0 < ε) (he : ε ≤ t) (hm : 2 < 2^n)
    (hC : (2^n:ℝ)*ε ≤ C₀) (hscale : 1 ≤ stepsScale N t ε gap)
    (h : Supported op sites [us,vs].flatten)
    (hJ : ∑ j, (strength op sites j [us,vs].flatten)^2 ≤ J₀^2*N)
    (hl : ∀ a ∈ [us,vs].flatten, (op a).IsHermitian)
    (hv : ∀ a ∈ [us,vs].flatten, LocalOn σ (sites a) (op a))
    (ha : ∀ a ∈ [us,vs].flatten, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j [us,vs].flatten ≤ c₀)
    (hc : CommutingTerms op us) (hc' : CommutingTerms op vs)
    (hu : Energies ([us,vs].flatten.map op).sum e u) (hs : EnergyGap u {i} gap) :
    OrderedReadout σ op sites [us,vs] (max J₀ (J₀^2)) C₀
      (refinementFactor k c₀ 2) t ε gap (u i) n (e i) := by
  refine fixed_layers hn hj hg hε he hm hC hscale h hJ hl hv ha hd ?_ ?_ hu hs ?_
  · intro l hh
    simp at hh
    rcases hh with rfl|rfl
    · exact hc
    exact hc'
  · norm_num
    exact hn
  rw [← labelled_sum] at hu
  exact chain_cancels (labelled_hermitian hl)
    (by simp [labelledLayers,grouped,Chain]) (hu i)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
