/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.LowerTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit integer parameter for both error and cost estimates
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

/-- Positive integer powers exceed any specified real threshold. -/
theorem power_exists (K : ℝ) (hk : 0 < k) : ∃ m : ℕ, K < (m:ℝ)^k := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max K 1)
  exact ⟨m,((le_max_left _ _).trans_lt hm).trans_le
    (le_self_pow₀ ((le_max_right _ _).trans hm.le) hk.ne')⟩

/-- The least integer whose kth power strictly exceeds K. -/
def nextInteger (k : ℕ) (K : ℝ) (hk : 0 < k) := Nat.find (power_exists K hk)

/-- Exact integer choice with a factor-two window in the root.
This avoids dropping any ceiling terms. -/
theorem chosen_bound (hk : 0 < k) (hK : 1 ≤ x) :
    let m := nextInteger k x hk
    0 < m ∧ x < (m:ℝ)^k ∧ (m:ℝ)^k ≤ 2^k*x := by
  let m := nextInteger k x hk
  have hm : x < (m:ℝ)^k := Nat.find_spec (power_exists x hk)
  have h₂ : 1 < m := by
    by_contra! he
    have hn : (m:ℝ) ≤ 1 := by exact_mod_cast he
    exact hm.not_ge ((pow_le_one₀ (by positivity) hn).trans hK)
  have hp : ((m-1:ℕ):ℝ)^k ≤ x :=
    le_of_not_gt (Nat.find_min (power_exists x hk) (show m-1 < m by omega))
  have ha : (m:ℝ) ≤ 2*((m-1:ℕ):ℝ) := by exact_mod_cast (show m ≤ 2*(m-1) by omega)
  refine ⟨show 0 < m by omega,hm,?_⟩
  exact (pow_le_pow_left₀ (by positivity) ha k).trans
    ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left hp (by positivity)))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
