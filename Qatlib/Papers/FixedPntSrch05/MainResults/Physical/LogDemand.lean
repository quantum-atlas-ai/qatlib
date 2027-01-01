/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.PhaseBridge
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From a worst-case error tolerance to a required exponent

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Real Qatlib.Papers.QuantumSearch05.MainResults
variable {q m n : ℕ} {ε d x : ℝ}

namespace Budget

/-- Required exponent at a positive upper bound below one and a positive tolerance. -/
def demand (ε d : ℝ) := log d / log ε

/-- Reducing a strictly larger initial error requires exponent above one. -/
theorem large (hd : 0 < d) (he : d < ε) (hu : ε < 1) : 1 < demand ε d := by
  have hp := hd.trans he
  rw [demand,lt_div_iff_of_neg (log_neg hp hu),one_mul]
  exact log_lt_log hd he

/-- A weak target permits equality at an integer power. -/
theorem weak (he : 0 < ε) (hu : ε < 1) (hd : 0 < d) (n : ℕ) :
    ε^n ≤ d ↔ demand ε d ≤ (n:ℝ) := by
  rw [demand,div_le_iff_of_neg (log_neg he hu),← log_pow,log_le_log_iff (by positivity) hd]

/-- The strict wording in v1 requires a strict exponent comparison too. -/
theorem strict (he : 0 < ε) (hu : ε < 1) (hd : 0 < d) (n : ℕ) :
    ε^n < d ↔ demand ε d < (n:ℝ) := by
  rw [demand,div_lt_iff_of_neg (log_neg he hu),← log_pow,log_lt_log_iff (by positivity) hd]

/-- The upper endpoint is the worst case among admissible initial errors. -/
theorem worst_case (he : 0 ≤ ε) (d : ℝ) (n : ℕ) :
    (∀ e ∈ Set.Icc (0:ℝ) ε, e^n ≤ d) ↔ ε^n ≤ d :=
  ⟨fun h => h ε ⟨he,le_rfl⟩,fun h _ he' => (pow_le_pow_left₀ he'.1 he'.2 n).trans h⟩

/-- The same endpoint controls every strictly smaller guarantee. -/
theorem worst_strict (he : 0 ≤ ε) (d : ℝ) (n : ℕ) :
    (∀ e ∈ Set.Icc (0:ℝ) ε, e^n < d) ↔ ε^n < d :=
  ⟨fun h => h ε ⟨he,le_rfl⟩,fun h _ he' => (pow_le_pow_left₀ he'.1 he'.2 n).trans_lt h⟩

/-- Every real demand is realized by an admissible threshold. -/
theorem realize (he : 0 < ε) (hu : ε < 1) (x : ℝ) : demand ε (ε^x) = x := by
  rw [demand,log_rpow he,mul_div_cancel_right₀ _ (log_neg he hu).ne]

end Budget

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
