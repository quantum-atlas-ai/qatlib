/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Strip
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Arbitrarily large layers in the sign-reversing region

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

open Annealing

/-- Three times the larger minimizing fraction is just over two.
A recurrent near-integer multiple therefore yields a grid point in
the required strip. The argument also covers rational minimizers. -/
theorem grid_return (N : ℕ) :
    ∃ n ≥ N, ∃ i : ℕ, 0 < (n:ℝ)*point true-i ∧ (n:ℝ)*point true-i < 0.04 := by
  let b := point true
  obtain ⟨k,hk,_,hv⟩ := Real.exists_nat_abs_mul_sub_round_le (((N:ℝ)+1)*b)
    (show 0 < (200:ℕ) by decide)
  let m := k*(N+1)
  let l : ℤ := round ((k:ℝ)*(((N:ℝ)+1)*b))
  have hm : N+1 ≤ m := Nat.le_mul_of_pos_left _ hk
  have he : |(m:ℝ)*b-l| ≤ 0.005 := by
    rw [show (m:ℝ)*b = (k:ℝ)*(((N:ℝ)+1)*b) by unfold m;push_cast;ring]
    exact hv.trans (by norm_num)
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have h₀ : 0.675 < b := point_bounds.2.1
  have h₁ : b < 0.676 := point_bounds.2.2
  have hp : (0:ℤ) ≤ l := by
    have hh : 1 ≤ (m:ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hc : (0:ℝ) ≤ l := by nlinarith only [hu,hh,h₀]
    exact_mod_cast hc
  refine ⟨m+3,by omega,l.toNat+2,?_⟩
  have hh : (l.toNat:ℝ) = l := by exact_mod_cast Int.toNat_of_nonneg hp
  push_cast
  rw [hh]
  change 0 < ((m:ℝ)+3)*b-((l:ℝ)+2) ∧ ((m:ℝ)+3)*b-((l:ℝ)+2) < 0.04
  constructor <;> linarith only [hl,hu,h₀,h₁]

/-- The sign reversal occurs at admissible, strictly interior layers
of arbitrarily large systems. -/
theorem reversals (N : ℕ) :
    ∃ n ≥ N, ∃ i : ℕ, 0 < i ∧ i < n ∧ slope transition (fraction n i) < 0 ∧
      rightProb transition n i < leftProb transition n i := by
  obtain ⟨n,hn,i,hp,hq⟩ := grid_return (N+1)
  have hh : 0 < n := by omega
  have hx : 0 < (n:ℝ) := by positivity
  have he : (1:ℝ) ≤ n := by exact_mod_cast hh
  have hu : 1/2 < fraction n i := by
    rw [fraction,lt_div_iff₀ hx]
    linarith only [hq,he,mul_lt_mul_of_pos_left point_bounds.2.1 hx]
  have hv : fraction n i < point true := by
    rw [fraction,div_lt_iff₀ hx]
    linarith only [hp]
  have hi : 0 < i := by
    by_contra! hl
    have : i = 0 := by omega
    norm_num [fraction,this] at hu
  have ht : i < n := by
    have hg : fraction n i < 1 := by linarith only [hv,point_bounds.2.2]
    rw [fraction,div_lt_one hx] at hg
    exact_mod_cast hg
  refine ⟨n,by omega,i,hi,ht,strip hh hi hu hv ?_⟩
  rw [fraction,mul_sub,mul_div_cancel₀ _ hx.ne']
  exact hq

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
