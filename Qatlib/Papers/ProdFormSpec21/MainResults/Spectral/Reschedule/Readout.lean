/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A measured phase-estimation experiment for any cancelling order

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

/-- For an arbitrary input order satisfying (18), choose a local signed circuit.
The measured-level conclusion and the operator-norm comparison to the original
product hold for the same integer L. The exact costs include the work controls.
The number of rows per term pass is separate from the number of pulses. -/
theorem readout (hn : 0 < N) (hj : 0 < J) (hg : 0 < gap)
    (hε : 0 < ε) (he : ε ≤ t) (hm : 2 < 2^n)
    (h : Supported op sites gs.flatten)
    (hJ : ∑ j, (strength op sites j gs.flatten)^2 ≤ J^2*N)
    (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian)
    (hv : ∀ a ∈ gs.flatten, LocalOn σ (sites a) (op a))
    (ha : ∀ a ∈ gs.flatten, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j gs.flatten ≤ d)
    (hu : Energies (gs.flatten.map op).sum e u) (hs : EnergyGap u {i} gap)
    (ho : Cancels (labelledLayers op gs) (e i)) :
    ∃ (qs : List (List (τ × ℝ))) (L : ℕ),
      DisjointGroups (area sites) (slotCount N) qs ∧
      (qs.length:ℝ) ≤ rowFactor k d * Real.sqrt N ∧
      qs.flatten.length ≤ (2*d + 4*(k*d*d))*N ∧
      0 < L ∧ (L:ℝ) < phaseTarget N (factor k d J) t ε gap + 1 ∧
      t/L ≤ Real.sqrt (ε/t)*min 1 gap/(10*factor k d J*N) ∧
      let xs := labelledLayers (pulse op) qs
      let ys := labelledLayers op gs
      let rows := phaseRows (slotCount N) (2^n) (pulse op) (t/L) qs L
      xs.sum = ys.sum ∧ leading xs = leading ys ∧
      (∀ m : ℕ, ‖(productStep (t/L) xs ^ L)^m -
        (productStep (t/L) ys ^ L)^m‖ ≤ m*(3*ε/50)) ∧
      Schedule σ (pulse op) (area sites) (t/L) rows
        (parallelCost (2^n) (slotCount N) L qs.length)
        (parallelCost (2^n) (slotCount N) L qs.flatten.length) ∧
      MeasuredLevel xs t ε gap (u i) L (e i)
        (Run 1 rows.flatten (phaseInput (slotCount N) (Nat.two_pow_pos n) (e i).ofLp)) := by
  obtain ⟨hs', bs, ht, hp, hdis, hr, hw, _, hsum, hlead⟩ := compile_order hn h ha hd
  let qs := program hs' bs
  have hpos := factor_pos k d hj
  have hphys := physical ht hp hl hv
  have hx : HermitianLayers (labelledLayers (pulse op) qs) :=
    labelled_hermitian (fun a hx => (hphys a hx).1)
  have hsize := program_size hj h (fun a hx => (ha a hx).2) hd ht hp hJ
  have hem : Energies (labelledLayers (pulse op) qs).sum e u := by
    rw [hsum, labelled_sum]
    exact hu
  have hcan : Cancels (labelledLayers (pulse op) qs) (e i) := by
    unfold Cancels at ho ⊢
    rwa [hlead]
  have hsu := program_supported h ht hp
  obtain ⟨L, hL, hq, hδ, hmeas⟩ :=
    measured_level hn hpos hg hε he hm hx hsize hem hs hcan hsu hdis (fun _ => rfl)
  have hc := phase_schedule (Nat.two_pow_pos n) (t/L) L hsu
    (fun z hz => (hphys z hz).1) (fun z hz => (hphys z hz).2) hdis
  exact ⟨qs, L, hdis, hr, hw, hL, hq, hδ, hsum, hlead,
    power_resolution hn hpos hL (hε.trans_le he) hε hx (labelled_hermitian hl)
      hsum hlead hsize (original_size h hj hJ k d) hδ, hc, hmeas⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
