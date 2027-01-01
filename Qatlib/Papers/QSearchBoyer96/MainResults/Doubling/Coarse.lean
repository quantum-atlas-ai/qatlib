/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Geometric
public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Success
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# One geometric prefix and a bounded number of transition grids
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw


variable (hN : 0 < N) (S : Finset (Fin N)) (k : ℕ) (c : ℝ)

/-- Union bound on wrong stops over a block of grids. -/
theorem transition (hc : 4 ≤ c) (hk : 4*c ≤ k) (u d : ℕ) :
    ∑ i ∈ Finset.range d, mistake hN S k (u+i) c ≤ d * penalty k := by
  calc
    _ ≤ ∑ _i ∈ Finset.range d, penalty k :=
      Finset.sum_le_sum (fun i _ => mistake_le hN S k (u+i) c hc hk)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- The entire coarse prefix costs at most the squared signal at its end,
even if it grows without bound as the input density goes to zero. -/
theorem coarse_sum (hk : 0 < k) (u : ℕ) :
    ∑ i ∈ Finset.range u, mistake hN S k i c ≤ signal N S.card (adaptiveGrid u)^2 :=
  (Finset.sum_le_sum (fun i _ => mistake_early hN S k i c hk)).trans (signal_sum _ _ _)

/-- The window budget is bounded by 1/k for all k ≥ 2. -/
theorem penalty_le (hk : 2 ≤ k) : penalty k ≤ 1/(k:ℝ) := by
  have hl : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- With k=2^r there are at most 3r+5 grids left after the signal grows
above 1/k. This count is independent of N and t. -/
theorem coarse {r j : ℕ} (hr : k = 2^r) (hj : 3*r+4 ≤ j)
    (hx : signal N t (adaptiveGrid j) < 16*(k:ℝ)^2) :
    signal N t (adaptiveGrid (j-(3*r+4))) ≤ 1/(k:ℝ) := by
  have hkp : 0 < (k:ℝ) := by rw [hr];positivity
  have he : (2:ℝ)^(3*r+4) = 16*(k:ℝ)^3 := by
    rw [hr,Nat.cast_pow,Nat.cast_ofNat,mul_comm 3 r,pow_add,pow_mul]
    ring
  have h := grow N t (j-(3*r+4)) (3*r+4)
  rw [Nat.sub_add_cancel hj,he] at h
  rw [h] at hx
  rw [le_div_iff₀ hkp]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16*(k:ℝ)^2)
  linarith only [hx]

/-- Coarse and transition bounds meet without an input-dependent
logarithmic loss. -/
theorem mistakes (hc : 4 ≤ c) (hk : 4*c ≤ k) {r j : ℕ}
    (hr : k = 2^r) (hx : signal N S.card (adaptiveGrid j) < 16*(k:ℝ)^2) :
    ∑ i ∈ Finset.range (j+1), mistake hN S k i c ≤ (3*r+6:ℝ)/k := by
  let u := j-(3*r+4)
  let d := j+1-u
  have hu : u+d = j+1 := by unfold d u; omega
  have hd : d ≤ 3*r+5 := by unfold d u;omega
  have hl : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith)
  have hp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hv : 0 < k := by omega
  have ha : ∑ i ∈ Finset.range u, mistake hN S k i c ≤ 1/(k:ℝ) := by
    by_cases h : 3*r+4 ≤ j
    · refine (coarse_sum hN S k c hv u).trans ?_
      have hi := coarse k hr h hx
      refine (pow_le_pow_left₀ (signal_nonneg _ _ _) hi 2).trans ?_
      rw [sq]
      exact mul_le_of_le_one_right (by positivity)
        ((one_div_le_one_div_of_le zero_lt_one hp).trans_eq (by norm_num))
    · have : u = 0 := by unfold u;omega
      rw [this,Finset.range_zero,Finset.sum_empty]
      positivity
  have hb : ∑ i ∈ Finset.range d, mistake hN S k (u+i) c ≤ (3*r+5:ℝ)*(1/k) :=
    (transition hN S k c hc hk u d).trans (mul_le_mul (by exact_mod_cast hd)
      (penalty_le k hl) (penalty_nonneg hl) (by positivity))
  rw [← hu,Finset.sum_range_add]
  refine (add_le_add ha hb).trans_eq ?_
  ring

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
