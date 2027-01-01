/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.ComponentError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A telescoping upper bound for the infinite residual
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- A telescoping upper bound for squared residuals, constant
until the first unresolved channel. -/
def allowance (m n : ℕ) : ℝ := 4/((max m n:ℕ):ℝ)^11

/-- A single weight squared fits under the difference of two
successive inverse eleventh powers. -/
theorem telescope (hx : 0 < x) :
    (2/(x+1)^6)^2 ≤ 4/x^11 - 4/(x+1)^11 := by
  have ha : x ≤ x+1 := le_add_of_nonneg_right zero_le_one
  calc
    _ = 4/((x+1)*(x+1)^11) := by field_simp;norm_num
    _ ≤ 4/(x*(x+1)^11) := by gcongr
    _ = 4/(x*(x+1)^10) - 4/(x+1)^11 := by field_simp;ring
    _ ≤ _ := by
      refine sub_le_sub ?_ le_rfl
      rw [show x^11 = x*x^10 by ring]
      gcongr

/-- The squared error in every component of the actual
recursive circuit satisfies this telescoping estimate. -/
theorem allowance_step (k : ℕ) (hm : 0 < m) (n : ℕ) :
    ‖residual (resolved k m) 1 n‖^2 ≤ allowance m n - allowance m (n+1) := by
  rcases lt_or_ge n m with h|h
  · rw [residual_vanish k h,allowance,allowance,max_eq_left h.le,
      max_eq_left (by omega : n+1 ≤ m),sub_self]
    norm_num
  have hp : 0 < (n:ℝ) := by exact_mod_cast hm.trans_le h
  have hh := residual_le _ (resolved_legal k m) (norm_one (α := ℂ)) n
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  rw [allowance,allowance,max_eq_right h,max_eq_right (by omega : m ≤ n+1),
    Nat.cast_add,Nat.cast_one]
  exact telescope hp

/-- Every partial sum of squared residuals is covered by
the initial allowance minus the remaining one. -/
theorem allowance_sum (k : ℕ) (hm : 0 < m) (j : ℕ) :
    (∑ n ∈ Finset.range j, ‖residual (resolved k m) 1 n‖^2) ≤
      4/(m:ℝ)^11 - allowance m j := by
  induction j with
  | zero => simp [allowance]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih,allowance_step k hm j]

/-- A fully quantitative upper bound on the squared error at
the exact schedule length 32 · 5^k · m^4. -/
theorem upper_tail (k : ℕ) (hm : 0 < m) :
    ‖residual (resolved k m) 1‖^2 ≤ 4/(m:ℝ)^11 := by
  apply le_of_tendsto' (squares _).tendsto_sum_nat
  intro j
  have hp : 0 ≤ allowance m j := by unfold allowance; positivity
  exact (allowance_sum k hm j).trans (sub_le_self _ hp)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
