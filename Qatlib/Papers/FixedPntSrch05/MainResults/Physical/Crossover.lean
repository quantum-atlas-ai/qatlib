/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CostComparison
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Existence and uniqueness of the average-cost crossover

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
variable {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

open Set

/-- The average-cost difference is continuous across both endpoints. -/
theorem continuous (n : ℕ) : Continuous (fun ε => advantage ε n) := by
  simp only [difference,series]
  fun_prop

/-- For every budget of at least two, the sign polynomial is strictly
increasing on the nonnegative axis. -/
theorem increases (n : ℕ) : StrictMonoOn (fun ε => advantage ε (n+1)) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hl := monotone hx hxy.le (2*(n+1))
  have hp := pow_lt_pow_left₀ hxy hx (show 2*(n+1) ≠ 0 by omega)
  have ht := mul_lt_mul_of_pos_right hp (by linarith : 0 < 1+x)
  have hs := mul_le_mul_of_nonneg_left (add_le_add_right hxy.le 1)
    (pow_nonneg hy (2*(n+1)))
  simp only [difference]
  linarith only [hl,ht,hs]

/-- At half initial error the advantage is positive, however large the finite budget. -/
theorem at_half (n : ℕ) : advantage (1/2) n = (1/2:ℝ)^(2*n) := by
  have hp := polynomial (1/2) n
  rw [Nat.mul_succ,pow_add] at hp
  linarith

/-- The equality point is strictly between 0 and 1/2. -/
theorem crossing (n : ℕ) :
    ∃ a ∈ Ioo (0:ℝ) (1/2), advantage a (n+1) = 0 := by
  have hz : advantage 0 (n+1) < 0 := by
    rw [difference,Nat.mul_succ,immediately,zero_pow (by omega)]
    norm_num
  have hp : 0 < advantage (1/2) (n+1) := by rw [at_half]; positivity
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
    (continuous (n+1)).continuousOn (show 0 ∈ Icc _ _ from ⟨hz.le,hp.le⟩)
  exact ⟨x,⟨lt_of_le_of_ne hx.1 (by intro h; subst x; exact hz.ne he),
    lt_of_le_of_ne hx.2 (by intro h; subst x; exact hp.ne' he)⟩,he⟩

/-- The paper's ε_a at query budget n+2. -/
def crossover (n : ℕ) := (crossing n).choose

/-- Location and defining equality of the chosen crossover. -/
theorem location (n : ℕ) :
    crossover n ∈ Ioo (0:ℝ) (1/2) ∧ advantage (crossover n) (n+1) = 0 :=
  (crossing n).choose_spec

/-- No other physical error rate has equal expected cost. -/
theorem unique (h : 0 ≤ ε) (n : ℕ) :
    balanced ε (n+1) = rival ε (n+1) ↔ ε = crossover n := by
  have he := (location n).2
  constructor
  · intro h₁
    apply (increases n).injOn h (le_of_lt (location n).1.1)
    simp [advantage,h₁] at he ⊢
    linarith
  · rintro rfl
    unfold advantage at he
    linarith

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
