/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Squares.Kernel
public import Qatlib.Papers.QSearchBoyer96.MainResults.Squares.Tuning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Joining both physical peaks in the square-count estimator
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Squares

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout

/-- Return the square of the folded bin. -/
def answer (z : Fin P) := Doubling.fold z ^ 2

/-- Labels giving the exact count. -/
def correct (P t : ℕ) := Finset.univ.filter fun z : Fin P => answer z = t

/-- A positive b with 2b ≤ P supplies a valid target on either side.
It is harmless if the two targets coincide. -/
theorem labels {b : ℕ} (hb : 0 < b) (hu : 2*b ≤ P) :
    ∃ z ∈ correct P (b^2), ∃ w ∈ correct P (b^2), z.val = b ∧ w.val = P-b := by
  refine ⟨⟨b,by omega⟩,?_,⟨P-b,by omega⟩,?_,rfl,rfl⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      congrArg (· ^ (2:ℕ)) (show min b (P-b) = b by omega)⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      congrArg (· ^ (2:ℕ)) (show min (P-b) (P-(P-b)) = b by omega)⟩

/-- Both reflected peaks contribute to the same event of exact recovery.
This uses the actual probability on measured labels. -/
theorem recovery (hN : 0 < N) (S : Finset (Fin N)) (hP : 2 ≤ P)
    {b : ℕ} (hb : 0 < b) (hu : 2*b ≤ P) (hs : S.card = b^2) (ht : S.card < N) :
    1 - (pi * ((P:ℝ)*phase N (b^2) - b))^2/3 ≤
      ∑ z ∈ correct P (b^2), (law hN S hP).prob z := by
  let x := phase N (b^2)
  have hpos : 0 < S.card := by rw [hs];positivity
  obtain ⟨z,hz,w,hw,hz',hw'⟩ := labels hb hu
  have hl := bin (by omega : 0 < P) x z
  rw [hz'] at hl
  have hp := hl.trans (Finset.single_le_sum (f := fun a => ‖qpeKernel P x a‖^2)
    (fun _ _ => sq_nonneg _) hz)
  have hn := (reflected_bin (by omega : 0 < P) x b w hw' (by omega)).trans
    (Finset.single_le_sum (f := fun a => ‖qpeKernel P (-x) a‖^2) (fun _ _ => sq_nonneg _) hw)
  simp_rw [mixture hN S hP hpos ht,hs]
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  unfold x at hp hn
  linarith only [hp,hn]

/-- Zero marked items give the correct count with certainty. -/
theorem empty_count (hN : 0 < N) (S : Finset (Fin N)) (hP : 2 ≤ P) (hs : S.card = 0) :
    1 ≤ ∑ z ∈ correct P 0, (law hN S hP).prob z := by
  have hl := Doubling.no_signal hN S hP
  rw [hs, Doubling.signal_sq,Nat.cast_zero,mul_zero,sub_zero] at hl
  have hz : (⟨0,by omega⟩ : Fin P) ∈ correct P 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [answer,Doubling.zero_bin];decide⟩
  exact hl.trans (Finset.single_le_sum (f := (law hN S hP).prob)
    (fun a _ => (law hN S hP).nonneg a) hz)

end Qatlib.Papers.QSearchBoyer96.MainResults.Squares
