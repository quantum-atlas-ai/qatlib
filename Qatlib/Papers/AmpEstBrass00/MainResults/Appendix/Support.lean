/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.OddGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Support of the counting law at empty and full marking
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout

variable {N M k : ℕ}

/-- An outcome has to satisfy an event of probability one whenever its
own probability is positive. The quantitative inequality also bounds
the deficit of an event from a single excluded label. -/
theorem missed (hN : 0 < N) (S : Finset (Fin N)) (hM : 2 ≤ M)
    (A : Finset (Fin M)) {z : Fin M} (hz : z ∉ A) :
    mass hN S hM z + ∑ i ∈ A, mass hN S hM i ≤ 1 := by
  rw [← sum_insert hz, ← total hN S hM]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nonnegative _ _ _ i)

theorem certain (hN : 0 < N) (S : Finset (Fin N)) (hM : 2 ≤ M)
    (A : Finset (Fin M)) (h : ∑ i ∈ A, mass hN S hM i = 1)
    {z : Fin M} (hz : 0 < mass hN S hM z) : z ∈ A := by
  by_contra hnot
  linarith only [hz,h,missed hN S hM A hnot]

theorem empty_label (hN : 0 < N) (hM : 2 ≤ M) (z : Fin M)
    (hz : 0 < mass hN ∅ hM z) : z.val = 0 := by
  let y : Fin M := ⟨0,by omega⟩
  have h : mass hN ∅ hM y = 1 := by
    unfold mass
    apply (prepared_ae_bhmt_error_and_endpoints M hM (QFTMatrix N)
      (⟨0,hN⟩ : Fin N) ∅ (qftMatrix_unitary hN)).2.1
    rw [prepared_qft_mark_mass]
    simp
  have he : z = y := mem_singleton.mp (certain hN ∅ hM {y} (by simpa using h) hz)
  rw [he]

theorem full_even (hN : 0 < N) (hM : 2 ≤ M) (even : 2 ∣ M)
    (z : Fin M) (hz : 0 < mass hN univ hM z) : aeEstimate M z = 1 := by
  let a := univ.filter (fun j : Fin M => aeEstimate M j = 1)
  have h : ∑ i ∈ a, mass hN univ hM i = 1 := by
    exact (prepared_ae_bhmt_error_and_endpoints M hM (QFTMatrix N)
      (⟨0,hN⟩ : Fin N) univ (qftMatrix_unitary hN)).2.2 (by
        rw [prepared_qft_mark_mass, card_univ, Fintype.card_fin]
        exact div_self (by positivity)) even
  exact (mem_filter.mp (certain hN univ hM a h hz)).2

/-- The real-valued count at one label, before any integer rounding. -/
def estimate (N : ℕ) (z : Fin M) := (N:ℝ) * aeEstimate M z

theorem estimate_zero (N : ℕ) {z : Fin M} (hz : z.val = 0) :
    estimate N z = 0 := by simp [estimate, aeEstimate, hz]

/-- The permitted integer output in step 7 must be zero at a zero
label, independently of how ties elsewhere are broken. -/
theorem force_zero {a : ℤ} (h : |(a:ℝ) - 0| ≤ 2/3) : a = 0 := by
  have hl : (-1 : ℤ) < a := by exact_mod_cast (show (-1:ℝ) < a by linarith [(abs_le.mp h).1])
  have hu : a < (1:ℤ) := by exact_mod_cast (show (a:ℝ) < 1 by linarith [(abs_le.mp h).2])
  omega

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
