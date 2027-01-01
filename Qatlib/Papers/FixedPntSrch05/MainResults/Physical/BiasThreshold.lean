/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.BiasRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The bias threshold with the exact directions of improvement and ties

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

/-- The printed comparison threshold. -/
def threshold (r : ℝ) := (2*r-1)/(2*r+1)

/-- Difference of the two squared contraction rates as a signed product. -/
theorem gap (ε r : ℝ) :
    ε^2 - factor ε r ^ 2 = (2*r-1)*(1-ε)*((2*r+1)*ε-(2*r-1)) := by
  unfold factor
  ring

/-- A strict improvement for any positive budget is equivalent to being
strictly above the comparison threshold in the interior. -/
theorem improves (hr : 1/2 < r) (he : 0 < ε) (hu : ε < 1) (hq : 0 < q) :
    generalError ε r q < ε^(2*q+1) ↔ threshold r < ε := by
  refine ⟨?_,fun hh => ?_⟩
  · rw [← standard,strict he hq,show factor ε (1/2) = ε by unfold factor; ring,
      ← sub_pos,gap,threshold,div_lt_iff₀ (by linarith)]
    have hp : 0 < (2*r-1)*(1-ε) := mul_pos (by linarith) (by linarith)
    intro hh
    linarith only [pos_of_mul_pos_right hh hp.le]
  · rw [generalError_eq_pow]
    exact error_lt_pow_of_threshold ε r hr hh he hu q hq

/-- To the left of the threshold the same biased coin does strictly worse. -/
theorem worsens (hr : 1/2 < r) (he : 0 < ε) (hu : ε < 1) (hq : 0 < q) :
    ε^(2*q+1) < generalError ε r q ↔ ε < threshold r := by
  rw [← standard,strict he hq,show factor ε (1/2) = ε by unfold factor; ring,
    ← sub_neg,gap,threshold,lt_div_iff₀ (by linarith)]
  have hp : 0 < (2*r-1)*(1-ε) := mul_pos (by linarith) (by linarith)
  constructor
  · intro hh
    linarith only [neg_of_mul_neg_right hh hp.le]
  · intro hh
    exact mul_neg_of_pos_of_neg hp (by linarith only [hh])

/-- The threshold itself is an exact tie. -/
theorem equal (hr : 1/2 < r) (he : 0 < ε) (hu : ε < 1) (hq : 0 < q) :
    generalError ε r q = ε^(2*q+1) ↔ ε = threshold r := by
  rw [le_antisymm_iff,← not_lt,← not_lt,worsens hr he hu hq,improves hr he hu hq]
  exact ⟨fun h => le_antisymm (not_lt.mp h.2) (not_lt.mp h.1),
    fun h => ⟨not_lt.mpr h.ge,not_lt.mpr h.le⟩⟩

/-- The three intersections of the curves in Figure 1, including both
probability endpoints. -/
theorem figure_one (he : ε ∈ Set.Icc (0:ℝ) 1) :
    ε*(2*ε-1)^2 = ε^3 ↔ ε = 0 ∨ ε = 1/3 ∨ ε = 1 := by
  rcases he.1.eq_or_lt with h | h
  · subst ε
    norm_num
  rcases he.2.eq_or_lt with he' | he'
  · subst ε
    norm_num
  have ht := equal (r:=1) (by norm_num) h he' (q:=1) (by decide)
  norm_num [simple,threshold] at ht
  simpa [h.ne',he'.ne] using ht

end Bias

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
