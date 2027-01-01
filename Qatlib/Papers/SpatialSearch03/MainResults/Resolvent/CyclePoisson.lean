/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CycleSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The finite Poisson kernel on a periodic row

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

variable [NeZero n] {r : ℝ}

/-- One half of the finite Poisson sum. -/
def cycleGeom (r : ℝ) (j : ZMod n) : ℂ :=
  ∑ k ∈ range n, ((r:ℂ) * ZMod.stdAddChar j)^k

theorem cycleGeom_mul (r : ℝ) (j : ZMod n) :
    cycleGeom r j * (1 - (r:ℂ)*ZMod.stdAddChar j) = 1 - (r:ℂ)^n := by
  rw [cycleGeom,geom_sum_mul_neg,mul_pow,cycle_character_period,mul_one]

theorem cycleGeom_total (n : ℕ) [NeZero n] (r : ℝ) :
    ∑ j : ZMod n, cycleGeom r j = n := by
  unfold cycleGeom
  rw [sum_comm,sum_eq_single 0]
  · simp
  · intro k hk hk'
    simp_rw [mul_pow,← mul_sum,cycle_character_sum (mem_range.mp hk),ite_eq_right hk',mul_zero]
  · simp [NeZero.pos n]

theorem cycle_factor (r : ℝ) (j : ZMod n) :
    (((1-r)^2 + r * cycleEnergy j : ℝ) : ℂ) =
      (1 - (r:ℂ) * ZMod.stdAddChar j) * (1 - (r:ℂ) * ZMod.stdAddChar (-j)) := by
  push_cast
  rw [cycleEnergy_cast,AddChar.map_neg_eq_conj]
  linear_combination -(r:ℂ)^2 * cycle_character_unit j

theorem cycle_product (r z w A B C : ℂ)
    (hu : z*w = 1) (ha : A*(1-r*z) = C) (hb : B*(1-r*w) = C) :
    (1-r*z)*(1-r*w)*(A+B-C) = C*(1-r^2) := by
  linear_combination (1-r*w)*ha + (1-r*z)*hb - C*r^2*hu

theorem cycle_kernel (hr : 0 < r) (hr' : r < 1) (j : ZMod n) :
    ((1-(r:ℂ)^n)*(1-(r:ℂ)^2)) * ((((1-r)^2 + r * cycleEnergy j : ℝ) : ℂ))⁻¹ =
      cycleGeom r j + cycleGeom r (-j) - (1-(r:ℂ)^n) := by
  have hn : 0 ≤ cycleEnergy j := by rw [cycleEnergy_sin];positivity
  have hp : 0 < (1-r)^2 + r * cycleEnergy j :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (mul_nonneg hr.le hn)
  rw [← div_eq_mul_inv,div_eq_iff (Complex.ofReal_ne_zero.mpr hp.ne'),cycle_factor,mul_comm
    (cycleGeom r j + cycleGeom r (-j) - (1-(r:ℂ)^n))]
  refine (cycle_product _ _ _ _ _ _ ?_ (cycleGeom_mul r j) (cycleGeom_mul r (-j))).symm
  rw [AddChar.map_neg_eq_conj,cycle_character_unit]

/-- Closed form, with no omitted mode when r lies strictly between zero and one. -/
theorem cycle_poisson (n : ℕ) [NeZero n] (hr : 0 < r) (hr' : r < 1) :
    (1-r^n)*(1-r^2) * ∑ j : ZMod n, ((1-r)^2 + r * cycleEnergy j)⁻¹ =
      n * (1 + r^n) := by
  have h := sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun j (_ : j ∈ (univ : Finset (ZMod n))) => cycle_kernel hr hr' j)
  have he : ∑ j : ZMod n, cycleGeom r (-j) = ∑ j : ZMod n, cycleGeom r j :=
    Equiv.sum_comp (Equiv.neg _) _
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,he,cycleGeom_total,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_sum]
  simp only [Complex.ofReal_inv]
  rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_pow,
    Complex.ofReal_pow,Complex.ofReal_one,h]
  push_cast
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
