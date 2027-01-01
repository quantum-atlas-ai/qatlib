/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Cancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantitative corrected potential bounds on every physical layer
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}

/-- Remainder uniform over both branches and all weights. -/
def uniformError (n : ℕ) (s : ℝ) := 1/√(N n)+2/(N n*(1-s))

/-- First correction after the leading extensive energy. -/
def expanded (n : ℕ) (s u : ℝ) := N n*valley s u+shift s u

/-- Additional one-sided remainder for edge curvature near the endpoints. -/
def curvature (n : ℕ) (s u : ℝ) := (1-s)/(N n*span u^3)

/-- The loss from the drift term is always at most the inverse square root of size. -/
theorem drift_error (hi : i ≤ n) : drift n i/(2*N n) ≤ 1/√(N n) := by
  have hh := size_pos n
  have he := sqrt_pos.mpr hh
  rw [div_le_div_iff₀ (by positivity : 0 < 2*N n) he]
  have ht := mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (drift_square hi)) he.le
  rw [mul_self_sqrt hh.le] at ht
  linarith only [ht,hh]

/-- Both corrected rows agree with the two-term expansion after the
nonnegative edge deficit is subtracted. -/
theorem site_expansion (hn : 1 ≤ n) (hi : i ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1) (b : Fin 2) :
    |site n i s b-expanded n s (pos n i)-(1-s)*deficit n i| ≤ uniformError n s := by
  have he := abs_le.mp (combined_error hn hi hs b)
  have hh := correction_bound n i hs
  have ht := drift_error hi
  have hu : 0 ≤ 1/(N n*(1-s)) := (hh.1.trans hh.2)
  unfold site expanded valley deficit middle uniformError
  unfold correction at hh
  unfold drive at he
  rw [show 2/(N n*(1-s)) = 2*(1/(N n*(1-s))) by ring]
  exact abs_le.mpr ⟨by linarith only [he.2,hh.2,ht],by linarith only [he.1,hh.1,ht,hu]⟩

/-- Lower comparison everywhere, with a single size-dependent remainder. -/
theorem site_lower (hn : 1 ≤ n) (hi : i ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1) (b : Fin 2) :
    expanded n s (pos n i)-uniformError n s ≤ site n i s b := by
  have hh := mul_nonneg (sub_nonneg.mpr hs.2.le) (deficit_small hn hi).1
  linarith only [hh,(abs_le.mp (site_expansion hn hi hs b)).1]

/-- Upper comparison retaining the explicit endpoint dependence. -/
theorem site_upper (hn : 1 ≤ n) (hi : i ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1) (b : Fin 2) :
    site n i s b ≤ expanded n s (pos n i)+uniformError n s+curvature n s (pos n i) := by
  have hx := size_pos n
  have hr := span_pos (pos_range hi)
  have hh : (1-s)*deficit n i ≤ curvature n s (pos n i) := by
    rw [curvature,le_div_iff₀ (by positivity : 0 < N n*span (pos n i)^3)]
    linarith only [mul_le_mul_of_nonneg_left (deficit_small hn hi).2 (sub_nonneg.mpr hs.2.le)]
  linarith only [hh,(abs_le.mp (site_expansion hn hi hs b)).2]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
