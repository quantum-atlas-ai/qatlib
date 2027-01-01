/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The square-root per-pass factor and an explicit phase-depth bound

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

variable {D N k d w m n L : ℕ} {τ υ : Type*}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {xs ys zs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs hs : List (List τ)}
variable {ps : List (τ × τ)} {bs : List (List (τ × τ))}
variable {t ε gap δ J C : ℝ}

open PhaseCircuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout

variable {σ : Fin D ≃ (Fin N → Bool)} {i : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {u : Fin D → ℝ}

/-- The rounded segment count has the depth of (40) in the regime where one
unrounded segment fits the bound. The comparison is against the prescribed
ordered product on the full Hilbert space. The implementation can use signed
substeps of the original local Hamiltonians. -/
theorem depth (hn : 0 < N) (hj : 0 < J) (hg : 0 < gap)
    (hε : 0 < ε) (he : ε ≤ t) (hm : 2 < 2^n)
    (hC : (2^n:ℝ)*ε ≤ C) (hscale : 1 ≤ stepsScale N t ε gap)
    (h : Supported op sites gs.flatten)
    (hJ : ∑ j, (strength op sites j gs.flatten)^2 ≤ J^2*N)
    (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian)
    (hv : ∀ a ∈ gs.flatten, LocalOn σ (sites a) (op a))
    (ha : ∀ a ∈ gs.flatten, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j gs.flatten ≤ d)
    (hu : Energies (gs.flatten.map op).sum e u) (hs : EnergyGap u {i} gap)
    (ho : Cancels (labelledLayers op gs) (e i)) :
    ∃ (qs : List (List (τ × ℝ))) (L : ℕ),
      0 < L ∧ (L:ℝ) < phaseTarget N (factor k d J) t ε gap + 1 ∧
      let xs := labelledLayers (pulse op) qs
      let rows := phaseRows (slotCount N) (2^n) (pulse op) (t/L) qs L
      ‖productStep (t/L) xs ^ L - productStep (t/L) (labelledLayers op gs) ^ L‖ ≤ 3*ε/50 ∧
      Schedule σ (pulse op) (area sites) (t/L) rows
        (parallelCost (2^n) (slotCount N) L qs.length)
        (parallelCost (2^n) (slotCount N) L qs.flatten.length) ∧
      (rows.length:ℝ) ≤ (2+(10*factor k d J+1)*(rowFactor k d+4))*C*depthScale N t ε gap ∧
      MeasuredLevel xs t ε gap (u i) L (e i)
        (Run 1 rows.flatten (phaseInput (slotCount N) (Nat.two_pow_pos n) (e i).ofLp)) := by
  obtain ⟨qs, L, _, hr, _, hL, hq, _, _, _, hpow, hc, hw⟩ :=
    readout hn hj hg hε he hm h hJ hl hv ha hd hu hs ho
  refine ⟨qs, L, hL, hq, ?_, hc, ?_, hw⟩
  · simpa using hpow 1
  rw [hc.2.1]
  exact scheduled_depth hn (factor_pos k d hj) hε (Nat.two_pow_pos n)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hC) hscale hr hL hq

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
