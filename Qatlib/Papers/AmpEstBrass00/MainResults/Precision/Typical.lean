/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Precision.Peaks
public import Qatlib.Papers.AmpEstBrass00.MainResults.Precision.Clock
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Probability of selecting the clock with the unrounded gap
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Precision

open scoped Classical
open Real (sqrt pi)

open Real (sin)
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open AmplitudeReadoutRefined BHMTTh17
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Papers.AmpEstBrass00.OffGridQPE
variable {M : ℕ}


open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath
open Finset hiding pi

variable {S : Finset (Fin 1024)}

private theorem two_points (p : FinDist (Fin 1408)) :
    p.prob pos + p.prob neg ≤ chance p hit := by
  have hs : ({pos,neg} : Finset (Fin 1408)) ⊆ univ.filter hit := by
    intro j hj
    rw [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,by unfold hit index; decide⟩
    · exact mem_filter.mpr ⟨mem_univ _,by unfold hit index; decide⟩
  have he : ∑ i ∈ ({pos,neg} : Finset (Fin 1408)), p.prob i =
      p.prob pos + p.prob neg := by
    rw [sum_insert (by simp [show pos ≠ neg by decide]),sum_singleton]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => p.nonneg i)

theorem label_mass (ht : S.card = 1) :
    99/100 ≤ chance (counting (by decide) S (by decide : 2 ≤ 1408)) hit := by
  have he : MeasureProb (preparedAAState (QFTMatrix 1024) ⟨0,by decide⟩) S =
      sin theta ^ 2 := by
    rw [prepared_qft_mark_mass,ht,theta_spec.2.2]
    norm_num
  have hh (z : Fin 1408) :=
    prepared_ae_two_phase_distribution 1408 (by decide) (QFTMatrix 1024) ⟨0,by decide⟩ S
      (qftMatrix_unitary (by decide)) theta theta_spec.1 theta_spec.2.1 he z
  apply le_trans _ (two_points _)
  simp only [counting,mass,hh]
  linarith only [positive_peak,negative_peak,sq_nonneg ‖qpeKernel 1408 (theta/pi) neg‖,
    sq_nonneg ‖qpeKernel 1408 (-theta/pi) pos‖]

theorem paired_labels (ht : S.card = 1) :
    (99/100:ℝ)^2 ≤ chance (roughLaw (by decide) S) (fun r => hit r.1 ∧ hit r.2) := by
  have hh {m : ℕ} (hm : m = 1408) (h : 2 ≤ m) :
      99/100 ≤ chance (counting (by decide) S h) hit := by
    subst m
    exact label_mass ht
  have he := hh rough_size (rough_grid (by decide)).1
  rw [sq]
  exact both_lower _ _ (by norm_num) (by norm_num) he he

theorem stage_probability (ht : S.card = 1) :
    (99/100:ℝ)^4 ≤ chance (law (by decide) S (by norm_num [eps] : 0 < eps) admissible.2)
        typical := by
  have hl := paired_labels ht
  have hb := both_lower _ _ (by positivity) (by positivity) hl hl
  have discard {I J : Type} [Fintype I] [Fintype J] (p : FinDist I) (q : FinDist J)
      (E : J → Prop) : chance (p.independentPair q) (fun z => E z.2) = chance q E := by
    have hc : chance p (fun _ => True) = 1 := by simpa [chance] using p.sum_one
    simpa only [true_and,hc,one_mul] using independent_event p q (fun _ => True) E
  rw [show (99/100:ℝ)^4 = (99/100:ℝ)^2 * (99/100:ℝ)^2 by ring]
  let P := doubling (by decide) S
  let Q := pairLaw (by decide) Sᶜ
    (complement_two (by norm_num [eps] : 0 < eps) admissible.2)
  let R := rescueLaw (by decide) S
  let H : Rescue 1024 → Prop :=
    fun w => (hit w.1.1 ∧ hit w.1.2) ∧ (hit w.2.1 ∧ hit w.2.2)
  have hh := discard P (Q.independentPair R) (fun z => H z.2)
  exact hb.trans_eq ((discard Q R H).symm.trans hh.symm)

end Qatlib.Papers.AmpEstBrass00.MainResults.Precision
