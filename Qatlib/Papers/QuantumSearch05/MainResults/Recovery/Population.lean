/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Minimax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# When the independent-pick benchmark is a good approximation

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Finset
namespace ClassicalPick
variable {I : Type} [Fintype I] [DecidableEq I]
open Filter
open scoped Topology

/-- The uniform additive cost of using two independent draws in a finite population. -/
theorem finite_difference (hn : 2 ≤ Fintype.card I) (U : Finset I) :
    |independent U-fresh U| ≤ 1/(4*((Fintype.card I:ℝ)-1)) := by
  let x := (U.card:ℝ)/Fintype.card I
  have hh : (1:ℝ) < Fintype.card I := by exact_mod_cast (show 1 < Fintype.card I from hn)
  have hp := sub_pos.mpr hh
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : x ≤ 1 := (div_le_one (zero_lt_one.trans hh)).mpr
    (by exact_mod_cast Finset.card_le_univ U)
  rw [correction hn]
  change |x*(1-x)/((Fintype.card I:ℝ)-1)| ≤ _
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hx (sub_nonneg.mpr hy)) hp.le),
    ← div_div]
  apply div_le_div_of_nonneg_right _ hp.le
  linarith only [sq_nonneg (x-1/2)]

/-- The full minimax risk and the paper's square law have the same limit
for every converging sequence of unmarked fractions. -/
theorem limit {U : (n : ℕ) → Finset (Fin n)} {x : ℝ}
    (h : Tendsto (fun n : ℕ => ((U n).card:ℝ)/n) atTop (𝓝 x)) :
    Tendsto (fun n => fresh (U n)) atTop (𝓝 (x^2)) := by
  have hd : Tendsto (fun n : ℕ => (n:ℝ)-1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (b+1))] with n hn
    linarith only [hn]
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (hd.const_mul_atTop (by norm_num : (0:ℝ) < 4))
  have h₁ := (h.pow 2).sub ht
  have h₂ := (h.pow 2).add ht
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hh := finite_difference (I := Fin n) (by rw [Fintype.card_fin];exact hn) (U n)
    rw [independent,all_misses,← div_pow,Fintype.card_fin] at hh
    linarith only [(abs_le.mp hh).2]
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hh := finite_difference (I := Fin n) (by rw [Fintype.card_fin];exact hn) (U n)
  rw [independent,all_misses,← div_pow,Fintype.card_fin] at hh
  linarith only [(abs_le.mp hh).1]

end ClassicalPick

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
