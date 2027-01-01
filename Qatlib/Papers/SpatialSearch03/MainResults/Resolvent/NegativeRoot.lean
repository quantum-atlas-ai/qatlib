/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ResponseOrder
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ModeAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Existence and uniqueness of the negative root of equation (105)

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

open Real

theorem shiftTerm_far {q b : ℝ} (hb : 0 < b) (hq : 0 ≤ q) (h : q ≤ b) :
    shiftTerm (-b) q⁻¹ ≤ -(1/2) * q⁻¹ := by
  rcases eq_or_lt_of_le hq with rfl|hp
  · simp [shiftTerm_zero]
  rw [shiftTerm_formula,sub_neg_eq_add]
  field_simp
  linarith

/-- In a cube of side comparable to the square root of the magnitude of
the negative argument, a fixed fraction of the first reciprocal sum remains. -/
theorem shift_sum_far (hd : 2 ≤ d) (hu : d ≤ 3) (k : ℕ)
    {b : ℝ} (hb : 1 ≤ b) (h : 3 * ((2^k:ℕ):ℝ)^2 ≤ b) :
    ∑' m : Frequency d, shiftTerm (-b) (frequencySq m)⁻¹ ≤ -(k:ℝ)/24 := by
  have hp := zero_lt_one.trans_le hb
  refine (shift_sum_upper hu (neg_neg_of_pos hp) (integerCube d (2^k))).trans ?_
  calc
    _ ≤ ∑ m ∈ integerCube d (2^k), -(1/2) * (frequencySq m)⁻¹ := by
      refine sum_le_sum fun m hm => shiftTerm_far hp (frequencySq_nonneg m) ?_
      exact (frequencySq_upper hm).trans ((mul_le_mul_of_nonneg_right
        (show (d:ℝ) ≤ 3 by exact_mod_cast hu) (sq_nonneg _)).trans h)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [dyadic_reciprocals hd hu k]

theorem limitResponse_below (hd : 2 ≤ d) (hu : d ≤ 3) (a : ℝ) :
    ∃ x : ℝ, x < 0 ∧ limitResponse d x < a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (24 * (1 - a * (4*π^2)))
  let b := max 1 (3 * ((2^k:ℕ):ℝ)^2)
  have hb : 1 ≤ b := le_max_left _ _
  have he := shift_sum_far hd hu k hb (le_max_right _ _)
  have hi := inv_le_one_of_one_le₀ hb
  refine ⟨-b,neg_neg_of_pos (zero_lt_one.trans_le hb),?_⟩
  rw [limitResponse,modeResponse,div_lt_iff₀ (by positivity),one_div,inv_neg]
  linarith

/-- The conclusion on page 10 about the unique negative solution of
G_d(x) = a holds for every real detuning in both dimensions. -/
theorem negative_response_root (hd : 2 ≤ d) (hu : d ≤ 3) (a : ℝ) :
    ∃! x : ℝ, x < 0 ∧ limitResponse d x = a := by
  obtain ⟨x,hx,h1⟩ := limitResponse_below hd hu a
  obtain ⟨y,hy,h2⟩ := limitResponse_above hu a
  have h : x < y := ((limitResponse_strict hu).lt_iff_lt hx hy).mp (h1.trans h2)
  have hc : ContinuousOn (limitResponse d) (Set.Icc x y) :=
    fun z hz => (limitResponse_continuous hu (hz.2.trans_lt hy)).continuousWithinAt
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc h.le hc
    (show a ∈ Set.Icc (limitResponse d x) (limitResponse d y) from ⟨h1.le,h2.le⟩)
  have hn := hz.2.trans_lt hy
  refine ⟨z,⟨hn,he⟩,?_⟩
  intro w hw
  exact (limitResponse_strict hu).injOn hw.1 hn (hw.2.trans he.symm)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
