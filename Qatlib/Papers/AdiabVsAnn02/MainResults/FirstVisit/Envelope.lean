/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Flow
public import Qatlib.Papers.AdiabVsAnn02.MainResults.LayerBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Upper bounds on the evolving density at high temperatures

Take a Gibbs weight relative to energy n+1, multiplied by the uniform
starting density. This family is monotone under cooling and invariant
under every single-site update at its own temperature.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- Uniform density times a Gibbs factor normalized at energy n+1. -/
def cover (x : ℝ) (z : State n) :=
  start n z * Real.exp ((-Real.log x) * (n+1-energy z))

/-- The reference level dominates both cost branches. -/
theorem energy_range (z : State n) : energy z ∈ Set.Icc 0 (n+1:ℝ) := by
  rcases z with ⟨b,z⟩
  have h : (hammingWeight z:ℝ) ≤ n := by exact_mod_cast weight_le z
  cases b
  · simp [energy,bushCost]
  · simp only [energy,bushCost_true,Set.mem_Icc]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (hammingWeight z)]

/-- The cover is nonnegative everywhere. -/
theorem cover_nonneg (x : ℝ) (z : State n) : 0 ≤ cover x z :=
  mul_nonneg (start_nonneg z) (Real.exp_pos _).le

/-- At infinite temperature the cover equals the uniform input. -/
theorem cover_one (n : ℕ) : cover (n := n) 1 = start n := by
  funext z
  simp [cover]

/-- The upper envelope increases as the unit uphill rate decreases. -/
theorem cover_mono {x y : ℝ} (hy : 0 < y) (h : y ≤ x) (z : State n) :
    cover x z ≤ cover y z := by
  apply mul_le_mul_of_nonneg_left _ (start_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (Real.log_le_log hy h)) (sub_nonneg.mpr (energy_range z).2))

/-- Pointwise comparison with counting measure for all sufficiently
high temperatures. -/
theorem cover_bound {x : ℝ} (hx : 63/64 ≤ x) (z : State n) :
    cover x z ≤ (64/63:ℝ)^(n+1) * start n z := by
  refine (cover_mono (by norm_num) hx z).trans ?_
  rw [cover,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (start_nonneg z)
  have hl : 0 ≤ -Real.log (63/64) :=
    neg_nonneg.mpr (Real.log_nonpos (by norm_num) (by norm_num))
  calc
    _ ≤ Real.exp ((-Real.log (63/64))*((n:ℝ)+1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_self _ (energy_range z).1) hl)
    _ = _ := by
      rw [mul_comm,← Nat.cast_one (R := ℝ),← Nat.cast_add,Real.exp_nat_mul,Real.exp_neg,
        Real.exp_log (by norm_num)]
      norm_num

/-- Detailed balance on a single actual bit edge implies invariance
of the entire upper envelope, including rejections. -/
theorem cover_push (c : Trial n) (hc : 0 < c.bath.rate) :
    push c (cover c.bath.rate) = cover c.bath.rate := by
  rcases c with ⟨i,b⟩
  cases b with
  | frozen => exact (lt_irrefl (0:ℝ) hc).elim
  | finite β hβ =>
    funext z
    have h := Barrier.balance hβ (energy (proposal i z)) (energy z) ((n:ℝ)+1)
    simp only [push,cover,start,Bath.rate,Real.log_exp,neg_neg,mul_assoc]
    rw [h]
    ring

/-- Domination by the Gibbs envelope propagates through hotter
steps even if the current distribution is far from equilibrium. -/
theorem dominated {x : ℝ} {p : State n → ℝ} (hp : ∀ z, p z ≤ cover x z)
    (c : Trial n) (hc : 0 < c.bath.rate) (hr : c.bath.rate ≤ x) (z : State n) :
    push c p z ≤ cover c.bath.rate z := by
  have h (y) := (hp y).trans (cover_mono hc hr y)
  exact (push_le c h z).trans_eq (congrFun (cover_push c hc) z)

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
