/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Annulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A logarithmic contribution from each four-dimensional momentum layer

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


theorem log_step {x : ℝ} (h : 0 < x) : Real.log (x+1) - Real.log x ≤ 1/x := by
  rw [← Real.log_div (by positivity) h.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

/-- Explicit coefficient in the logarithmic lower bound. -/
def logFactor : ℝ := 256 * Real.pi ^ 4

theorem logFactor_pos : 0 < logFactor := by unfold logFactor; positivity

theorem layer_term {s : ℕ} (hs : s < n) (h : 0 < s) {m : V n 4} (hm : m ∈ layer n 4 s) :
    ((n : ℝ)^4 / logFactor) / (s : ℝ)^4 ≤ (energy m)⁻¹ ^ 2 := by
  have he := box_energy hs (mem_sdiff.mp hm).1
  have hl := rest_pos (layer_rest hs h hm)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hp : (0 : ℝ) < s := Nat.cast_pos.mpr h
  simp only [Nat.succ_sub_one,Nat.cast_ofNat] at he
  apply le_trans _ (pow_le_pow_left₀ (inv_nonneg.mpr (hl.trans_le he).le)
    (inv_anti₀ hl he) 2)
  unfold logFactor
  exact le_of_eq (by field_simp; ring)

theorem layer_contribution {s : ℕ} (hs : s < n) (h : 0 < s) :
    (n : ℝ)^4 / logFactor * (Real.log ((s : ℝ)+1) - Real.log s) ≤
      ∑ m ∈ layer n 4 s, (energy m)⁻¹ ^ 2 := by
  have hp : (0 : ℝ) < s := Nat.cast_pos.mpr h
  have hc := logFactor_pos
  have hu := sum_le_sum (s := layer n 4 s) (fun _ hm => layer_term hs h hm)
  rw [sum_const,nsmul_eq_mul] at hu
  refine (mul_le_mul_of_nonneg_left (log_step hp) (by positivity)).trans ?_
  refine le_trans ?_ hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (layer_four hs) (by positivity))
  exact le_of_eq (by field_simp)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
