/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Law

@[expose] public section

/-!
# Success frequencies grouped by the logical output
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

open scoped Classical

variable [Fintype X] {w : X → ℝ} {N : ℝ} {F : ℕ → ℝ}

/-- Amplifying a one-quarter acceptance event multiplies its
probabilities by four. Grouping the resulting samples recovers the
desired occupancy weights divided by N. -/
theorem amplified (hr : 0 < r) (hw : ∀ x, 0 ≤ w x)
    (hb : Budget h (prior (r * ∑ a, w a) F) N) (x : Small z r h) :
    (∑ s : Trial X r h, if pass z s ∧ output z s.2 = x then
      4 * trial (slot r z w) (prior (r * ∑ a, w a) F) N s else 0) =
      (F (support x).card * ∏ i ∈ support x, w (x.val i)) / N := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [pass,hb.live]
  exact weighted_div hw hr F x N

end Qatlib.Papers.LindbladSim16.MainResults.Draw
