/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Frequency.Angle
public import Qatlib.Papers.QCounting98.MainResults.Frequency.Pair
public import Qatlib.Papers.QCounting98.MainResults.Count.Accuracy

@[expose] public section

/-!
# The two actual phase peaks reduce to one on any folded event
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Frequency

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath
open scoped Classical

variable {N P : ℕ}

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Papers.AmpEstBrass00.MainResults.Readout (countLaw same)

/-- Every interior peak has a reflected peak with conjugate amplitudes. -/
theorem mixture (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (hP : 2 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N) (hp : 0 < (sourceMarked F).card)
    (z : Fin P) :
    let φ := phase N (sourceMarked F).card
    (sample V U F).prob z =
      (‖qpeKernel P φ z‖ ^ 2 + ‖qpeKernel P φ (mirror z)‖ ^ 2) / 2 := by
  intro φ
  have hl : 0 < φ := phase_pos hp ht
  have hu : pi * φ < pi / 2 := by
    have hh : φ ≤ 1 / 4 := (phase_range U.pos ht).2.1
    linarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le, Real.pi_pos]
  have he : MeasureProb (preparedAAState (QFTMatrix N) ⟨0, U.pos⟩) (sourceMarked F) =
      Real.sin (pi * φ) ^ 2 := by
    rw [prepared_qft_mark_mass]
    exact (phase_probability U.pos ht).symm
  rw [sample_law, countLaw, same hP,
    prepared_ae_two_phase_distribution P hP _ _ _ _ (pi * φ)
      (mul_pos Real.pi_pos hl) hu he z, neg_div, mul_div_cancel_left₀ _ Real.pi_ne_zero,
    kernel_mirror]

private theorem reflected_mass (φ : ℝ) (E : Fin P → Prop)
    (he : ∀ z, E (mirror z) ↔ E z) :
    ∑ z ∈ univ.filter E, ‖qpeKernel P φ (mirror z)‖ ^ 2 = mass φ E := by
  let e : Fin P ≃ Fin P := ⟨mirror, mirror, mirror_involution P, mirror_involution P⟩
  simp only [mass, sum_filter]
  rw [← e.sum_comp (fun z => if E z then ‖qpeKernel P φ z‖ ^ 2 else 0)]
  exact sum_congr rfl (fun z _ => by simp only [show e z = mirror z from rfl, he z])

/-- For an empty marked set, the same single-peak formula holds with frequency zero.
Thus no endpoint conditioning is used in converting the physical law. -/
theorem symmetric_event (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (hP : 2 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N)
    (E : Fin P → Prop) (he : ∀ z, E (mirror z) ↔ E z) :
    chance (sample V U F) E = mass (phase N (sourceMarked F).card) E := by
  rcases Nat.eq_zero_or_pos (sourceMarked F).card with hz | hp
  · have ha : MeasureProb (preparedAAState (QFTMatrix N) ⟨0, U.pos⟩) (sourceMarked F) = 0 := by
      rw [prepared_qft_mark_mass, hz, Nat.cast_zero, zero_div]
    have hf : phase N (sourceMarked F).card = 0 := by simp [phase, hz]
    rw [hf, sample_eq, countLaw, same hP]
    simp only [mass, chance, aeLaw_zero_mass P hP _ _ _ _ ha]
  simp only [chance, mixture V U F hP ht hp, ← sum_div, sum_add_distrib]
  rw [reflected_mass _ E he]
  unfold mass
  ring

end Qatlib.Papers.QCounting98.MainResults.Frequency
