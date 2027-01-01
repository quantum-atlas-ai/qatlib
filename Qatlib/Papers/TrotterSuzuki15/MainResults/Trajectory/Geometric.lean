/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Convergence
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Expansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The geometric majorant from Eqs. (12) and (13)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- Ratio of the geometric majorant in Eq. (13). -/
def ratio (N : ℕ) (d B : ℝ) := 6*N*d*B

/-- The source series coefficient is at most a geometric term when
the measured profile grows at most as B^j y. -/
theorem rate_geometric (N j : ℕ) {d B y : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B) (hy : 0 ≤ y)
    {b : ℕ → ℝ} (h : b j ≤ B^j*y) : rate N d b j ≤ ratio N d B ^ j * y := by
  have hf := factor_nn N j
  calc
    _ ≤ (factor N j * N * d)^j * (B^j*y) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (factor N j * N * d * B)^j * y := by rw [← mul_assoc,← mul_pow]
    _ ≤ _ := by
      unfold ratio
      gcongr
      exact factor_le N j

/-- Explicit geometric tail for the very same series as in Eq. (4).
This also holds in the commuting case B = 0. -/
theorem series_geometric (N q : ℕ) {d B y : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B) (hy : 0 ≤ y)
    {b : ℕ → ℝ} (h : ∀ j, b j ≤ B^j*y) (hb : ∀ j, 0 ≤ b j)
    (hr : ratio N d B < 1) :
    series q N d b ≤ ratio N d B ^ q * (1-ratio N d B)⁻¹ * y := by
  have hr0 : 0 ≤ ratio N d B := by unfold ratio; positivity
  have hg := summable_geometric_of_lt_one hr0 hr
  have hf := (hg.mul_left (ratio N d B ^ q)).mul_right y
  have he (i : ℕ) : rate N d b (q+i) ≤ ratio N d B ^ q * ratio N d B ^ i * y := by
    rw [← pow_add]
    exact rate_geometric N _ hd hB hy (h _)
  have hs := Summable.of_nonneg_of_le (fun i => rate_nn N hd hb (q+i)) he hf
  refine (hs.tsum_le_tsum he hf).trans_eq ?_
  rw [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one hr0 hr]

/-- For ratio at most one half the entire left side of Eq. (4) is
bounded by twice the leading term of the geometric majorant. -/
theorem budget_geometric (N q r : ℕ) {t B y : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) (hy : 0 ≤ y)
    {b : ℕ → ℝ} (h : ∀ j, b j ≤ B^j*y) (hb : ∀ j, 0 ≤ b j)
    (hr : ratio N (t/r) B ≤ 1/2) :
    budget q N r t b ≤ 4*(N:ℝ)^2 * (ratio N (t/r) B)^q * (y*t) := by
  have hd : 0 ≤ t/r := by positivity
  have hp : 0 ≤ ratio N (t/r) B := by unfold ratio; positivity
  have he : (1-ratio N (t/r) B)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  rw [budget_eq]
  calc
    _ ≤ 2*(N:ℝ)^2 * (ratio N (t/r) B ^ q * 2 * y * t) := by
      have hs := series_geometric N q hd hB hy h hb (by linarith)
      gcongr
      exact hs.trans (by gcongr)
    _ = _ := by ring

/-- A geometric upper bound on the actual trajectory error criterion
using rows of Eq. (1) and the full height, with no operator certificate. -/
theorem Relations.budget_le {J : Type} [Fintype J] {hs : List (Matrix I I ℂ)}
    {H : J → Matrix I I ℂ} {γ : J → J → J → ℝ} {v : Space I} {B t y : ℝ}
    (h : Relations hs H γ) (hB : RowBound γ B) (hB0 : 0 ≤ B)
    (hH : Height hs H v t y) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (N q r : ℕ) (hr : ratio N (t/r) B ≤ 1/2) :
    budget q N r t (beta hs v t) ≤ 4*(N:ℝ)^2 * (ratio N (t/r) B)^q * (y*t) :=
  budget_geometric N q r ht hB0 hy
    (fun j => (h.profile hB hB0 hH hy).beta_le j (mul_nonneg (pow_nonneg hB0 j) hy))
    (beta_nn hs v t) hr

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
