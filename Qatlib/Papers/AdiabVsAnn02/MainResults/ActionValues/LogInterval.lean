/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Directed logarithm estimates used by the finite certificates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

open Finset

/-- Odd-power truncation, with the summation length recorded in the certificate. -/
def truncation (n : ℕ) (t : ℝ) := ∑ i ∈ range n, t^(2*i+1)/(2*i+1)

/-- The argument is bracketed using positive rational values of
the inverse Möbius transformation. The lower side discards a positive
tail, and the other side uses a geometric bound on that tail. -/
theorem Encloses.logarithm {x l u a b c d : ℝ} (hx : Encloses x l u) (n : ℕ)
    (ha : a ∈ Set.Ico (0:ℝ) 1) (hb : b ∈ Set.Ico (0:ℝ) 1)
    (hl : (1+a)/(1-a) ≤ l) (hu : u ≤ (1+b)/(1-b))
    (hc : c ≤ 2*truncation n a)
    (hd : 2*(truncation n b+b^(2*n+1)/(1-b^2)) ≤ d) :
    Encloses (log x) c d := by
  have hp := div_pos (add_pos_of_pos_of_nonneg zero_lt_one ha.1) (sub_pos.mpr ha.2)
  have hl' := log_le_log hp (hl.trans hx.1)
  have hu' := log_le_log (hp.trans_le (hl.trans hx.1)) (hx.2.trans hu)
  have ha' := sum_range_le_log_div ha.1 ha.2 n
  have hb' := log_div_le_sum_range_add hb.1 hb.2 n
  unfold truncation at hc hd
  constructor
  · linarith only [hc,hl',ha']
  · linarith only [hd,hu',hb']

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
