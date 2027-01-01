/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Smooth
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A forward-difference schedule for Section 5

Only exact scalar values are assumed here. One common baseline is
used for all coordinates. The proof also bounds the effect of each
scalar evaluation having a known absolute error.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

namespace Search

variable {p : ℕ}

/-- The unshifted call and each of the 2p individual shifts. -/
def probe (x : Point p) (t : ℝ) : Option (Coord p) → Point p
  | none => x
  | some i => x + t • (Pi.single i 1 : Point p)

/-- Different positions of the schedule query different angle vectors. -/
theorem probe_injective (x : Point p) {t : ℝ} (ht : t ≠ 0) :
    Function.Injective (probe x t) := by
  have shifts (i : Coord p) : probe x t (some i) ≠ probe x t none := by
    intro h
    exact ht (by simpa [probe] using congrFun h i)
  intro a b he
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some i => exact False.elim (shifts i he.symm)
  | some i =>
    cases b with
    | none => exact False.elim (shifts i he)
    | some j =>
      by_cases h : i = j
      · exact congrArg some h
      · exact False.elim (ht (by simpa [probe,h] using congrFun he i))

/-- Counting the queried points, including the shared baseline once. -/
theorem query_count (x : Point p) {t : ℝ} (ht : t ≠ 0) :
    (Set.range (probe x t)).ncard = 2*p+1 := by
  rw [Set.ncard_range_of_injective (probe_injective x ht),Nat.card_eq_fintype_card]
  simp [Coord,two_mul]

/-- Tabulate one scalar for each call at arity k+1. -/
def table (k : ℕ) (x : Point p) (t : ℝ) := value k ∘ probe x t

/-- Read all the difference quotients using only the table. -/
def forward (t : ℝ) (v : Option (Coord p) → ℝ) : Point p :=
  fun i => (v (some i) - v none) / t

/-- Absolute scalar errors can be propagated without differentiating them. -/
theorem forward_error (k : ℕ) (x : Point p) {t ε : ℝ} (ht : t ≠ 0)
    (v : Option (Coord p) → ℝ) (hv : ∀ j, |v j - table k x t j| ≤ ε)
    (i : Coord p) : |forward t v i - forward t (table k x t) i| ≤ 2*ε/|t| := by
  unfold forward
  rw [← sub_div,abs_div,div_le_div_iff_of_pos_right (abs_pos.mpr ht)]
  have h₀ := abs_le.mp (hv none)
  have h₁ := abs_le.mp (hv (some i))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Search

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
