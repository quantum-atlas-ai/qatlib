/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.KnownError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Endpoint and monotonicity checks on two-item circuits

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

open Cost

/-- Actual measured failure on the two-item instance. -/
def trial (ε r : ℝ) (q : ℕ) :=
  experiment id r (tilt (1-ε)) false q false

/-- Apply the scalar comparisons to a one-data-qubit circuit. -/
theorem trial_eq (he : ε ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) (q : ℕ) :
    trial ε r q = generalError ε r q := by
  rw [trial,realized he hr,generalError_eq_pow]

/-- Exact equality at the prescribed lower endpoint, for every query cap. -/
theorem equal_at_bound (q : ℕ) :
    atBound (1/5) = 3/4 ∧ trial (1/5) (3/4) q = (1/5:ℝ)^(2*q+1) := by
  have hr : atBound (1/5) = 3/4 := by norm_num [atBound]
  refine ⟨hr,?_⟩
  rw [trial_eq (by constructor <;> norm_num) (by constructor <;> norm_num),← hr]
  exact boundary_tie (by norm_num) (by norm_num) _

/-- The printed equality rule would require an invalid bias for the
perfectly possible bound L=1/2. -/
theorem impossible_bias :
    atBound (1/2) = 3/2 ∧ ¬ ∃ r, 1/2 < r ∧ r ≤ 1 ∧ threshold r = 1/2 := by
  rw [existence (by norm_num)]
  norm_num [atBound]

/-- At a common valid upward bias both inputs are in the intended improvement
region. The larger error nevertheless gives a smaller final error. -/
theorem reversed_inputs :
    threshold (3/4) < 1/4 ∧ (1/4:ℝ) < 1/3 ∧
    trial (1/4) (3/4) 1 = 1/256 ∧ trial (1/3) (3/4) 1 = 0 := by
  rw [trial_eq (by constructor <;> norm_num) (by constructor <;> norm_num),
    trial_eq (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num [generalError_eq_pow,threshold]

/-- At a fixed true input, raising the lower bound and again using the equality
prescription can make the new error larger. -/
theorem tighter_prior :
    (1/5:ℝ) < 1/4 ∧ (1/4:ℝ) < 1/3 ∧
    trial (1/3) (atBound (1/5)) 1 = 0 ∧ trial (1/3) (atBound (1/4)) 1 = 1/243 := by
  rw [trial_eq (by constructor <;> norm_num) (by constructor <;> norm_num [atBound]),
    trial_eq (by constructor <;> norm_num) (by constructor <;> norm_num [atBound])]
  norm_num [generalError_eq_pow,atBound]

end Bias

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
