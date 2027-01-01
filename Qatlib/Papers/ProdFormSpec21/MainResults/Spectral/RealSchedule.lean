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
# Charged local circuits for unrestricted real ordering and bounded average strength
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


/-- For any positive root mean square interaction bound, the
real-term case admits a physical first-order ordering with an
explicit depth guarantee. The ordering is chosen before the
time step, and all subsequent refinements preserve its exact
first-order step. -/
theorem real_schedule (hn : 0 < N) (hj : 0 < J₀) (hg : 0 < gap)
    (hε : 0 < ε) (he : ε ≤ t) (hm : 2 < 2^n)
    (hC : (2^n:ℝ)*ε ≤ C₀) (hscale : 1 ≤ stepsScale N t ε gap)
    (h : Supported op sites us)
    (hJ : ∑ j, (strength op sites j us)^2 ≤ J₀^2*N)
    (hl : ∀ a ∈ us, (op a).IsHermitian) (hr : ∀ a ∈ us, (op a).IsSymm)
    (hv : ∀ a ∈ us, LocalOn σ (sites a) (op a))
    (ha : ∀ a ∈ us, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j us ≤ c₀)
    (hu : Energies (us.map op).sum e u) (hs : EnergyGap u {i} gap) :
    ∃ gs, gs.flatten.Perm us ∧ DisjointGroups sites (slotCount N) gs ∧
      OrderedReadout σ op sites gs (max J₀ (J₀^2)) C₀
        ((k+2:ℝ)*c₀) t ε gap (u i) n (e i) := by
  obtain ⟨gs,hg',hp,_,hc⟩ := assignment_counts hn ha hd
  have hf (a : τ) (ha : a ∈ gs.flatten) := hp.mem_iff.mp ha
  have hq : ∑ j, (strength op sites j gs.flatten)^2 ≤ J₀^2*N := by
    simpa only [strength_perm op sites _ hp] using hJ
  have hs' : Energies (gs.flatten.map op).sum e u := by
    rw [(hp.map op).sum_eq]
    exact hu
  have hl' := fun a hb => hl a (hf a hb)
  have hr' := fun a hb => hr a (hf a hb)
  have ho := labelled_real_cancels hl' hr' hs' hg hs
  exact ⟨gs,hp,hg',ordered_readout hn (lt_max_of_lt_left hj) hg hε he hm hC hscale
    (h.perm hp) hl' (fun a hb => hv a (hf a hb)) (strength_size hj.le (h.perm hp) hq)
    hs' hs ho hg' (List.Perm.refl _) hc (fun _ => rfl)⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
