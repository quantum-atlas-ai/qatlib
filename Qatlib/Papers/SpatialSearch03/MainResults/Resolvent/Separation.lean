/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A volume and moment criterion for the entire detuning band

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix Claims
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

variable {γ B D g A : ℝ}

theorem pole_condition [NeZero d] (hb : 0 ≤ B)
    (hs : (B+1) * (n : ℝ)^2 ≤ width n d) (m : V n d) (hm : m ∈ rest n d) :
    4 * (B+1) ≤ energy m * width n d := by
  have hn := NeZero.pos n
  have hp := (mem_erase.mp hm).1
  have h1 := dispersion_ge_maxNorm_sq hn m
  have h2 : 1 ≤ (maxNorm n m : ℝ) := by exact_mod_cast maxNorm_pos_of_ne_zero hp
  have h3 := (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 16 / (n : ℝ)^2)
    (one_le_pow₀ h2 (n := 2))).trans h1
  refine le_trans ?_ (mul_le_mul h3 hs (by positivity) (energy_nonneg m))
  have hn' : 0 < (n : ℝ) := by positivity
  calc
    _ ≤ 16 * (B+1) := by linarith
    _ = _ := by field_simp

theorem Ambient.guarantee [NeZero d] (p : Ambient n d g D) (ha : 0 ≤ A)
    (hsize : (A*D)^2 * g ≤ (n : ℝ)^d)
    (hsep : D * (A*D+1)^2 * (n : ℝ)^4 ≤ (n : ℝ)^d * g)
    (h : Near n d γ g A) : Guarantee n d γ g (A*D) D := by
  have q := p.profile h hsize
  have hg : 0 < γ := pos_of_mul_pos_right (zero_lt_one.trans_le q.rate_lo) q.Dpos.le
  have hb := mul_nonneg ha q.Dpos.le
  have hs : 0 < width n d := pos_of_mul_pos_right (q.clock_pos.trans_le q.low_clock) q.Dpos.le
  have ht : Tuned n d γ (A*D) := by
    refine ⟨hg,hb,hs,?_,pole_condition hb (p.wide hsep)⟩
    rw [mul_assoc]
    exact le_trans h (mul_le_mul_of_nonneg_left q.low_clock ha)
  exact ht.guarantee q

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
