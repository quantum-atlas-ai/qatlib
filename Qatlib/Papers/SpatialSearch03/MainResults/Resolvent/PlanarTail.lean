/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.HarmonicTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The reciprocal budget at large planar momenta

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]


variable {γ t : ℝ} {r : ℕ} {w : V n 2}

theorem outside_bound (hs : r < n) (hg : 1024 ≤ γ) (h : (n:ℝ) ≤ γ * ((r:ℝ)+1)) :
    ∑ m ∈ outside n r, (energy m)⁻¹ ≤ (n:ℝ)^2 * γ / 4 := by
  have ha : ∀ m ∈ outside n r, r+1 ≤ maxNorm n m ∧ maxNorm n m ≤ n := fun m hm =>
    ⟨lt_of_not_ge (mem_filter.mp hm).2,maxNorm_le_n m⟩
  have hb := restricted_sum (by omega : 1 ≤ r+1) ha
  have hc := boundary_layer (by decide : 2 ≤ 2) (NeZero.pos n)
    (S := outside n r) (fun m _ => maxNorm_le_n m)
  norm_num at hc
  have hh : ∑ s ∈ Icc (r+1) n, (3:ℝ) * 3^2 * ((s:ℝ)^2 / (s:ℝ)^3) =
      27 * (∑ s ∈ Icc (r+1) n, (s:ℝ)⁻¹) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro s he
    have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp he).1; omega)
    field_simp
    ring
  rw [hh] at hb
  apply hb.trans
  have hx := harmonic_tail hs hg h
  have hl : 27 * (∑ s ∈ Icc (r+1) n, (s:ℝ)⁻¹) +
      (outside n r).card * gfun (n+1) ≤ 4 * γ := by linarith
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ))]

theorem planar_radius (n : ℕ) [NeZero n] (hg : 1024 ≤ γ) :
    ∃ r : ℕ, r < n ∧ (r:ℝ) * γ ≤ n ∧ (n:ℝ) ≤ γ * ((r:ℝ)+1) := by
  have hp : 0 < γ := by linarith
  have hn := (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n)
  let s := (n:ℝ)/γ
  have hl := (le_div_iff₀ hp).mp (Nat.floor_le (by unfold s; positivity : 0 ≤ s))
  have hu := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one s)
  refine ⟨⌊s⌋₊,?_,hl,by linarith⟩
  have hh : (⌊s⌋₊ : ℝ) < n := by nlinarith [Nat.cast_nonneg (α:=ℝ) ⌊s⌋₊]
  exact_mod_cast hh

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
