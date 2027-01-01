/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.NetworkTimes
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous transmission and entanglement in the dense regime

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {n k r m : ℕ} {f g : ℕ → unitInterval} {p : unitInterval} {a b c d x t ε : ℝ}

/-- One graph event controls both full trajectories, all admissible
sites, and all times in a fixed square-root window. -/
theorem dense_communication (h : DenseRange f) (T : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      Whp f (fun n G => ∀ t : ℝ, 0 ≤ t → t ≤ T*Real.sqrt n →
        (∀ i j, i ≠ j → ¬ G.Adj i j →
          |transmit G i j (scale n (f n)) t - Real.sin (t/Real.sqrt (2*(n:ℝ)))^4| ≤ e n) ∧
        ∀ l i j, Triple G l i j →
          |bellHit G l i j (scale n (f n)) t - Real.sin (t/Real.sqrt n)^4| ≤ e n) := by
  refine ⟨fun n => communicationError n (f n) T,h.communication T,h.high.adequate.mono ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro G hg t ht hu
  have hv := (communication_window hn (f n) ht hu).1
  constructor
  · intro i j hi he
    apply le_trans _ hv
    simpa only [Fintype.card_fin,allowance] using hg.transmit_curve hi he ht
  intro l i j hf
  apply le_trans _ hv
  simpa only [Fintype.card_fin,allowance] using hg.bell_curve hf ht

/-- At the two specified clocks each actual graph succeeds simultaneously
for every admissible pair and triple, with high probability. -/
theorem dense_peaks (h : DenseRange f) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      Whp f (fun n G =>
        (∀ i j, i ≠ j → ¬ G.Adj i j →
          |transmit G i j (scale n (f n)) (transferTime n) - 1| ≤ e n) ∧
        ∀ l i j, Triple G l i j →
          |bellHit G l i j (scale n (f n)) (searchTime n) - 1| ≤ e n) := by
  refine ⟨fun n => communicationError n (f n) 4,h.communication 4,h.high.adequate.mono ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro G hg
  have hp := hg.peaks
  simp only [Fintype.card_fin] at hp
  constructor
  · intro i j hi he
    exact (hp.1 i j hi he).trans
      (communication_window hn (f n) (by unfold transferTime; positivity) (transfer_time_le n)).1
  intro l i j hf
  exact (hp.2 l i j hf).trans
    (communication_window hn (f n) (by unfold searchTime; positivity) (bell_time_le n)).1

/-- Uniform phase-corrected transmission for every input qubit. The local
phase is determined by the size alone, independently of the graph. -/
theorem dense_qubit (h : DenseRange f) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      Whp f (fun n G => ∀ i j, i ≠ j → ¬ G.Adj i j → ∀ α β : ℂ, ‖α‖^2+‖β‖^2 = 1 →
        ‖receiver j (star (-phase (-1) (transferTime n)))
          (walk (extension (transferMatrix G i j (scale n (f n)))) (transferTime n)
            (encoded i α β)) - encoded j α β‖ ≤ e n) := by
  refine ⟨fun n => communicationError n (f n) 4,h.communication 4,h.high.adequate.mono ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro G hg i j hi he α β hv
  have hh : (transferMatrix G i j (scale n (f n))).IsHermitian :=
    ((scaled_hermitian G _).add (ends_hermitian i j)).neg
  apply qubit_transfer hh i j α β _ hv (by rw [norm_neg,phase_norm])
  have ht : 0 ≤ transferTime n := by unfold transferTime; positivity
  exact ((hg.transfer hi he).arrival ht (by rw [Fintype.card_fin,transfer_clock hn])).trans
    (communication_window hn (f n) ht (transfer_time_le n)).2

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
