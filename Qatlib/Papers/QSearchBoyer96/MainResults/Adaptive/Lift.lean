/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Boundary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed integer lifts of the two Fourier peaks
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout

/-- A lifted label lies within one period bin and has precisely the
observed squared-sine readout. Both signs of the phase are allowed. -/
def Near (x : ℝ) (z : Fin P) : Prop :=
  ∃ a : ℤ, |x - (a:ℝ)/P| < 1/P ∧
    (Real.sin (pi * ((a:ℝ)/P)))^2 = aeEstimate P z

/-- All physically good labels, without a probability cutoff. -/
def close (P : ℕ) (x : ℝ) := Finset.univ.filter (Near (P := P) x)

/-- Folding a negative frequency keeps the estimate unchanged. -/
theorem mirror {x : ℝ} {z : Fin P} (h : Near x z) : Near (-x) z := by
  obtain ⟨a,ha,he⟩ := h
  refine ⟨-a,?_,?_⟩
  · rw [Int.cast_neg,neg_div,neg_sub_neg,abs_sub_comm]; exact ha
  · rw [Int.cast_neg,neg_div,mul_neg,Real.sin_neg,neg_sq,he]

/-- A wrapped phase window yields a witness in the lifted grid. -/
theorem lift {x : ℝ} {z : Fin P} (hP : 0 < P)
    (h : phaseDistance x (z.val/(P:ℝ)) < 1/P) : Near x z := by
  let c := ⌊x - z.val/(P:ℝ) + 1/2⌋
  let a : ℤ := z.val + c*P
  have he : (a:ℝ)/P = z.val/(P:ℝ) + c := by
    unfold a
    push_cast
    field_simp
  refine ⟨a,?_,?_⟩
  · rw [he,← sub_sub]
    exact h
  rw [he,mul_add,← mul_div_assoc,mul_comm pi (c:ℝ),Real.sin_add_int_mul_pi,mul_pow]
  rw [show ((-1:ℝ)^c)^2 = 1 by
    rw [← sq_abs,abs_zpow,abs_neg,abs_one,one_zpow,one_pow]]
  simp only [one_mul,aeEstimate]

/-- The physical positive phase peak has sufficient mass on the lifted
success event. -/
theorem kernel_pos (hP : 2 ≤ P) (x : ℝ) :
    8/pi^2 ≤ ∑ z ∈ close P x, ‖qpeKernel P x z‖^2 := by
  refine (strict_window hP x).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => sq_nonneg _))
  exact fun z hz => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,lift (by omega) (Finset.mem_filter.mp hz).2⟩

/-- The other eigenphase has the same success guarantee. -/
theorem kernel_neg (hP : 2 ≤ P) (x : ℝ) :
    8/pi^2 ≤ ∑ z ∈ close P x, ‖qpeKernel P (-x) z‖^2 := by
  refine (strict_window hP (-x)).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => sq_nonneg _))
  intro z hz
  have h := mirror (lift (by omega : 0 < P) (Finset.mem_filter.mp hz).2)
  rw [neg_neg] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
