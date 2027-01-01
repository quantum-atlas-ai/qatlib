/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Frequency.Mixture
public import Qatlib.Papers.QCounting98.MainResults.Frequency.Last
public import Qatlib.Papers.QCounting98.MainResults.Frequency.Pilot

@[expose] public section

/-!
# The physical folded-frequency and final relative-error laws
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

/-- The nearest folded bins carry at least `8/π²` mass on the actual Count word.
The inequality is strict in label distance, including on exact grid labels. -/
theorem unit_window (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (hP : 4 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N) :
    8 / pi ^ 2 ≤ chance (sample V U F) (fun z =>
      |(P : ℝ) * phase N (sourceMarked F).card - sourceFold P z| < 1) := by
  rw [symmetric_event V U F (by omega) ht _ (fun z => by rw [fold_mirror])]
  obtain ⟨hl, hu, _⟩ := phase_range U.pos ht
  apply whole hP hl hu
  intro z hz hd
  rwa [show sourceFold P z = z.val from min_eq_left (by omega)]

/-- At low frequency, the numerical stop test is biased toward continuing. -/
theorem low (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (hP : 4 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N)
    (hx : (P : ℝ) * phase N (sourceMarked F).card ≤ 147 / 100) :
    101 / 200 ≤ chance (sample V U F) (fun z => sourceFold P z ≤ 1) := by
  rw [symmetric_event V U F (by omega) ht _ (fun z => by rw [fold_mirror])]
  obtain ⟨hl, hu, _⟩ := phase_range U.pos ht
  exact pilot_continue hP hl hu hx

/-- At high frequency, one new pilot suffices to stop with probability at least 4/5. -/
theorem high (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (hP : 4 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N)
    (hx : 2 ≤ (P : ℝ) * phase N (sourceMarked F).card) :
    4 / 5 ≤ chance (sample V U F) (fun z => 1 < sourceFold P z) := by
  rw [symmetric_event V U F (by omega) ht _ (fun z => by rw [fold_mirror])]
  obtain ⟨hl, hu, _⟩ := phase_range U.pos ht
  exact pilot_stop hP hl hu hx

/-- A fresh call with precision exactly `cP` gives the paper's strict relative error
once the low-frequency regime has been left. This uses the actual folded readout. -/
theorem final_call {c : ℕ} (hc : 1 ≤ c) (V : Preparation (c * P)) (U : Preparation N)
    (F : Fin N → Bool) (hP : 4 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N)
    (hx : 147 / 100 ≤ (P : ℝ) * phase N (sourceMarked F).card) :
    753 / 1000 ≤ chance (sample V U F) (fun z =>
      |result N z - (sourceMarked F).card| < ((sourceMarked F).card : ℝ) / c) := by
  have hk : 4 ≤ c * P := hP.trans (Nat.le_mul_of_pos_left P hc)
  rw [symmetric_event V U F (by omega) ht _
    (fun z => by unfold result foldedEstimate; rw [fold_mirror])]
  obtain ⟨hl, hu, _⟩ := phase_range U.pos ht
  have hh := last_peak hc hP hl hu hx
  rw [phase_probability U.pos ht] at hh
  refine hh.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _))
  intro z hz
  have h := (mem_filter.mp hz).2
  have hn : 0 < (N : ℝ) := by exact_mod_cast U.pos
  have ht' : (N : ℝ) * ((sourceMarked F).card / (N : ℝ)) = (sourceMarked F).card :=
    mul_div_cancel₀ _ hn.ne'
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have he := mul_lt_mul_of_pos_left h hn
  rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub, ht', ← mul_div_assoc, ht'] at he
  exact he

end Qatlib.Papers.QCounting98.MainResults.Frequency
