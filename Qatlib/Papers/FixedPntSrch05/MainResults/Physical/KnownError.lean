/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.PriorBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Optimal bias when the initial probability is known

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open GeneralAncilla
variable {s L : ℝ}

namespace Bias

/-- Select an exact zero of the amplification factor if it is physically
available. Otherwise the deterministic active coin is best. -/
def best (ε : ℝ) := min 1 (1/(2*(1-ε)))

/-- A known zero of the contraction rate gives exact success in one test. -/
theorem exact_hit (hu : ε ≤ 1/2) :
    1/(2*(1-ε)) ∈ Set.Icc (0:ℝ) 1 ∧
    ∀ q : ℕ, 0 < q → generalError ε (1/(2*(1-ε))) q = 0 := by
  have hp : 0 < 1-ε := by linarith
  have h₁ : 1/(2*(1-ε)) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨⟨by positivity,h₁⟩,fun q hq => ?_⟩
  have hz : 1-2*(1/(2*(1-ε)))*(1-ε) = 0 := by field_simp; ring
  rw [generalError_eq_pow,hz,zero_pow (by omega),mul_zero]

/-- With a nontrivial known error, the selected coin minimizes error for
every fixed cap, including at the transition ε=1/2. -/
theorem optimum (he : 0 < ε) (hu : ε < 1) (hq : 0 < q) :
    best ε ∈ Set.Icc (0:ℝ) 1 ∧
    ∀ r ∈ Set.Icc (0:ℝ) 1, generalError ε (best ε) q ≤ generalError ε r q := by
  rcases le_total ε (1/2) with hl | hl
  · obtain ⟨hr,hz⟩ := exact_hit hl
    rw [best,min_eq_right hr.2]
    refine ⟨hr,fun r _ => ?_⟩
    rw [hz q hq,rate]
    positivity
  · have hp : 0 < 1-ε := by linarith
    have hs : 1 ≤ 1/(2*(1-ε)) := by rw [le_div_iff₀ (by positivity)]; linarith
    rw [best,min_eq_left hs]
    refine ⟨⟨zero_le_one,le_rfl⟩,fun r hr => ?_⟩
    rw [weak he hq,factor,factor]
    apply pow_le_pow_left₀ (by linarith)
    linarith only [mul_le_of_le_one_left hp.le hr.2]

/-- Every nonzero failure probability can be removed in one iteration
exactly when at least half the initial distribution is marked. -/
theorem possible (he : 0 < ε) (hu : ε < 1) :
    (∃ r ∈ Set.Icc (0:ℝ) 1, generalError ε r 1 = 0) ↔ ε ≤ 1/2 := by
  constructor
  · rintro ⟨r,hr,hz⟩
    rw [rate,pow_one] at hz
    have hv : factor ε r = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left he.ne')
    unfold factor at hv
    have hs := mul_le_of_le_one_left (sub_nonneg.mpr hu.le) hr.2
    linarith
  · intro hl
    exact ⟨_,(exact_hit hl).1,(exact_hit hl).2 1 (by decide)⟩

end Bias

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
