/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Preliminary
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Rounding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Appendix A at full marking and tolerance one quarter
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

/-- The first option is the literal ceiling in step 6. The second rounds
the same real threshold up to the next even integer. -/
def grid (repair : Bool) (m : ℝ) : ℕ :=
  if repair then 2 * ⌈5 * pi * m⌉₊ else ⌈10 * pi * m⌉₊

/-- Resolution of the two calls with the complementary predicate at ε=1/4. -/
def probe : ℕ := complementGrid (1/4)

theorem probe_valid : 2 ≤ probe := complement_two (by norm_num) (by norm_num)

/-- Marginalize all preliminary measurements on the all-marked input.
The fallback value is irrelevant on the support in the regime below. -/
def fullRun (hN : 0 < N) (d : (m : ℕ) → Fin m → ℤ) (repair : Bool)
    (fallback : History N → Fin probe → Fin probe → ℝ) : ℝ :=
  ∑ ω : History N, ∑ x : Fin probe, ∑ y : Fin probe,
    preliminary hN univ probe_valid ω x y *
    fullRead hN d (grid repair (selectScale N (rawScale (1/4) ω x y) (fallback ω x y)))

theorem collapse (hn : 51984 ≤ N) (d : (m : ℕ) → Fin m → ℤ) (repair : Bool)
    (fallback : History N → Fin probe → Fin probe → ℝ) :
    fullRun (N:=N) (by omega) d repair fallback =
      fullRead (N:=N) (by omega) d (grid repair 228) := by
  have hp : 0 < N := by omega
  have norm := preliminary_total hp univ probe_valid
  conv_rhs => rw [← one_mul (fullRead hp d _), ← norm, sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rcases (preliminary_nonnegative hp univ probe_valid ω x y).eq_or_lt with hz|hz
  · rw [← hz, zero_mul, zero_mul]
  rw [skip hn probe_valid hz]

theorem resolutions :
    grid false 228 = 7163 ∧ grid true 228 = 7164 := by
  constructor
  · simpa [grid, nextApproxCountFinalGrid] using odd_grid
  · simpa [grid, nextApproxCountFinalGridEven] using even_grid

/-- On every all-marked instance of at least 51984 inputs, the source
algorithm at tolerance 1/4 misses exact readout with probability at
least 1/7163². All allowed rounding choices have the same obstruction. -/
theorem appendix_counterexample (hn : 51984 ≤ N)
    {d : (m : ℕ) → Fin m → ℤ} (hd : permissible N d)
    (fallback : History N → Fin probe → Fin probe → ℝ) :
    (1 : ℝ) / (3 * N) < 1/4 ∧ (1:ℝ)/4 ≤ 1 ∧
    fullRun (N:=N) (by omega) d false fallback ≤ 1 - 1/(7163:ℝ)^2 ∧
    1 - 1/(7163:ℝ)^2 < 1 := by
  have hp : 0 < N := by omega
  have h : (51984:ℝ) ≤ N := by exact_mod_cast hn
  refine ⟨(div_lt_iff₀ (by positivity : (0:ℝ)<3*N)).mpr (by linarith),
    by norm_num, ?_, by norm_num⟩
  rw [collapse hn, resolutions.1]
  simpa only [Nat.cast_ofNat] using
    odd_deficit hp (M:=7163) (by decide) (by exact ⟨3581,by decide⟩) hd

/-- The even-grid version recovers the endpoint using exactly one
extra slot of the last count on the same preliminary distribution. -/
theorem repaired (hn : 51984 ≤ N)
    {d : (m : ℕ) → Fin m → ℤ} (hd : permissible N d)
    (fallback : History N → Fin probe → Fin probe → ℝ) :
    fullRun (N:=N) (by omega) d true fallback = 1 ∧
    grid true 228 = grid false 228 + 1 := by
  rw [collapse hn, resolutions.2, resolutions.1]
  exact ⟨even_certain (by omega) (by decide) (by decide) hd, rfl⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
