/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.FirstStop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Joint law of the executed dyadic prefix and the two complement calls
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
open AmplitudeReadoutRefined

variable {N M k : ℕ}

/-- The distribution of the first three samples in Approx_Count.
The unused suffix of the dyadic loop is marginalized by summation. -/
def preliminary (hN : 0 < N) (S : Finset (Fin N)) (hM : 2 ≤ M)
    (ω : History N) (x y : Fin M) : ℝ :=
  basicApproxCountPrefixWeight hN S ω * mass hN Sᶜ hM x * mass hN Sᶜ hM y

theorem prefix_nonnegative (hN : 0 < N) (S : Finset (Fin N)) (ω : History N) :
    0 ≤ basicApproxCountPrefixWeight hN S ω :=
  prod_nonneg fun l _ => (basicApproxCountLoopLaw hN S l).nonneg _

theorem preliminary_nonnegative (hN : 0 < N) (S : Finset (Fin N)) (hM : 2 ≤ M)
    (ω : History N) (x y : Fin M) : 0 ≤ preliminary hN S hM ω x y :=
  mul_nonneg (mul_nonneg (prefix_nonnegative _ _ _) (nonnegative _ _ _ _))
    (nonnegative _ _ _ _)

theorem preliminary_total (hN : 0 < N) (S : Finset (Fin N)) (hM : 2 ≤ M) :
    ∑ ω : History N, ∑ x : Fin M, ∑ y : Fin M, preliminary hN S hM ω x y = 1 := by
  unfold preliminary
  simp only [← mul_sum, total, mul_one, basicApproxCountPrefixWeight_sum]

theorem factors (hN : 0 < N) (S : Finset (Fin N)) (hM : 2 ≤ M)
    {ω : History N} {x y : Fin M} (hp : 0 < preliminary hN S hM ω x y) :
    0 < basicApproxCountPrefixWeight hN S ω ∧
    0 < mass hN Sᶜ hM x ∧ 0 < mass hN Sᶜ hM y := by
  unfold preliminary at hp
  have p := prefix_nonnegative hN S ω
  have q := nonnegative hN Sᶜ hM x
  have r := nonnegative hN Sᶜ hM y
  exact ⟨lt_of_le_of_ne p (fun h => by rw [← h, zero_mul, zero_mul] at hp; exact lt_irrefl _ hp),
    lt_of_le_of_ne q (fun h => by rw [← h, mul_zero, zero_mul] at hp; exact lt_irrefl _ hp),
    lt_of_le_of_ne r (fun h => by rw [← h, mul_zero] at hp; exact lt_irrefl _ hp)⟩

/-- Step 3 is real-valued in the source. No integer rounding has yet taken place. -/
def rawScale (ε : ℝ) (ω : History N) (x y : Fin M) : ℝ :=
  1 / sqrt ε * (nextApproxCountL1 ω : ℝ) *
    (1 + (nextApproxCountL2 ε N (estimate N x) (estimate N y) : ℝ))

/-- Step 4 skips the second estimate when the first proposal is
already at most the square root of the population. -/
def selectScale (N : ℕ) (proposal fallback : ℝ) : ℝ :=
  if sqrt (N:ℝ) < proposal then min proposal fallback else proposal

theorem full_scale (hN : 0 < N) (hM : 2 ≤ M)
    {ω : History N} {x y : Fin M} (hp : 0 < preliminary hN univ hM ω x y) :
    rawScale (1/4) ω x y = 228 := by
  obtain ⟨p,q,r⟩ := factors _ _ _ hp
  simp only [compl_univ] at q r
  rw [rawScale, first_parameter _ ω p, second_parameter hN _ hM x y q r]
  push_cast
  exact chosen_scale.2

theorem skip (hn : 51984 ≤ N) (hM : 2 ≤ M) {ω : History N} {x y : Fin M}
    (hp : 0 < preliminary (N:=N) (by omega) univ hM ω x y) (fallback : ℝ) :
    selectScale N (rawScale (1/4) ω x y) fallback = 228 := by
  have hs : 228 ≤ sqrt (N:ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num
    exact_mod_cast hn
  rw [full_scale _ _ hp, selectScale, ite_eq_right (not_lt.mpr hs)]

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
