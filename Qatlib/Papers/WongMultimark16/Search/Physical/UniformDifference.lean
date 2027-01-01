/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Indicator
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite bounds for replacing a uniform state by one of its large classes

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y : EuclideanSpace ℂ V}
variable {a b c E t γ δ ε : ℝ} {H : Matrix V V ℂ}

omit [DecidableEq V] in
/-- Normalizing a nonnegative scalar multiple costs at most twice the
distance to any given unit state. -/
theorem renormalize (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ha : 0 ≤ a) :
    ‖x-y‖ ≤ 2*‖x-(a:ℂ) • y‖ := by
  have he := abs_norm_sub_norm_le x ((a:ℂ) • y)
  rw [hx,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,hy,mul_one,
    abs_sub_comm] at he
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((a:ℂ) • y) _).trans (add_le_add le_rfl ?_)
  rw [show (a:ℂ) • y-y = ((a-1:ℝ):ℂ) • y by push_cast; module,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,hy,mul_one]
  exact he

/-- Uniform state on a nonempty subset, retaining the exact
square-root dependence on the omitted fraction. -/
theorem uniform_distance {S : Finset V} (hs : F ⊆ S) (hf : 0 < F.card) :
    ‖uniform S - uniform F‖ ≤ 2*(ρ S.card * Real.sqrt (S.card-F.card : ℕ)) := by
  have hp := lt_of_lt_of_le hf (Finset.card_le_card hs)
  have hw : 0 ≤ ρ S.card * Real.sqrt F.card :=
    mul_nonneg (rho_pos hp).le (Real.sqrt_nonneg _)
  have he : ((ρ S.card * Real.sqrt F.card:ℝ):ℂ) • uniform F = (ρ S.card:ℂ) • indicator F := by
    rw [uniform,← mul_smul,← Complex.ofReal_mul,mul_assoc,
      show Real.sqrt F.card * ρ F.card = 1 from mul_inv_cancel₀ (by positivity),mul_one]
  have hd : indicator S - indicator F = indicator (S \ F) := by
    ext1 v
    simp only [PiLp.sub_apply,ind_at,Finset.mem_sdiff]
    by_cases h : v ∈ F
    · simp [h,hs h]
    simp [h]
  refine (renormalize (uniform_norm hp) (uniform_norm hf) hw).trans_eq ?_
  rw [he,uniform,← smul_sub,hd,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rho_pos hp),ind_norm,Finset.card_sdiff_of_subset hs]

/-- Closeness in terms of a missing count bounded above. -/
theorem subset_distance {S : Finset V} {q : ℕ} (hs : F ⊆ S) (hf : 0 < F.card)
    (hq : S.card-F.card ≤ q) :
    ‖uniform S - uniform F‖ ≤ 2*(ρ S.card * Real.sqrt q) := by
  have hr := rho_pos (lt_of_lt_of_le hf (Finset.card_le_card hs))
  exact (uniform_distance hs hf).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hq)) hr.le)
    (by norm_num))

end Qatlib.Papers.WongMultimark16.Search.Physical
