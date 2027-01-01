/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGibbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Approximate tracking at the temperature-one checkpoint

In the setting of Section 6, allow any error in the law reached by the
annealer. The total variation error is paid just once, independently
of how many later updates use that initial law.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Bush

open Finset Filter
open scoped Topology
variable {n : ℕ}

/-- Exact Gibbs law at temperature one. -/
def reference (z : State n) : ℝ :=
  weight (Real.exp (-1)) z / ∑ y : State n, weight (Real.exp (-1)) y

/-- The reference law has total mass one. -/
theorem reference_mass (n : ℕ) : ∑ z : State n, reference z = 1 := by
  unfold reference
  rw [← sum_div,partition,div_self (by positivity)]

/-- Distance of the actual checkpoint law to equilibrium in total variation. -/
def distance (p : State n → ℝ) := (∑ z, |p z - reference z|) / 2

/-- Success in the remainder of a run from an arbitrary checkpoint law. -/
def from_law (p : State n → ℝ) (l : List (Trial n)) :=
  ∑ z, p z * success l z.1 z.2

/-- The exact reference probability uses the normalization from Eq. (38). -/
theorem reference_success (l : List (Trial n)) :
    from_law reference l = equilibrium (Real.exp (-1)) l := by
  unfold from_law reference equilibrium
  rw [sum_div]
  exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

/-- A first-visit probability changes by at most the initial total variation. -/
theorem perturb {p : State n → ℝ} (hp : ∑ z, p z = 1) (l : List (Trial n)) :
    from_law p l ≤ from_law reference l + distance p := by
  have h (z : State n) :
      2 * (p z * success l z.1 z.2 - reference z * success l z.1 z.2) ≤
        |p z - reference z| + (p z - reference z) := by
    have hu := success_bounds l z.1 z.2
    rcases le_total 0 (p z - reference z) with h|h
    · rw [abs_of_nonneg h]
      linarith [mul_le_of_le_one_right h hu.2]
    · rw [abs_of_nonpos h]
      linarith [mul_nonpos_of_nonpos_of_nonneg h hu.1]
  have he := sum_le_sum (s := univ) fun z _ => h z
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,hp,reference_mass] at he
  unfold from_law distance
  linarith

/-- Conditional form of the bush obstruction. The estimate is uniform
in every sequence of proposals after the temperature-one checkpoint.
The additive error accommodates approximate tracking. -/
theorem tracking {p : State n → ℝ} (hp : ∑ z, p z = 1)
    (l : List (Trial n)) (hl : ∀ c ∈ l, c.bath.rate ≤ Real.exp (-1)) :
    from_law p l ≤
      (3*l.length + Real.exp 1) * (9/10:ℝ)^n + distance p := by
  have hr : (337/384:ℝ)^n ≤ (9/10:ℝ)^n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have ht : (3/4:ℝ)^n ≤ (9/10:ℝ)^n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  refine (perturb hp l).trans (add_le_add ?_ le_rfl)
  rw [reference_success]
  refine (at_one l hl).trans ?_
  unfold risk
  linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) l.length),
    mul_le_mul_of_nonneg_left ht (Real.exp_pos 1).le]

/-- With vanishing tracking error at the checkpoint, any polynomial
number of subsequent updates has vanishing success probability. -/
theorem polynomial_failure (p : ∀ n, State n → ℝ) (l : ∀ n, List (Trial n)) (a k : ℕ)
    (h₀ : ∀ n z, 0 ≤ p n z) (hp : ∀ n, ∑ z, p n z = 1)
    (ht : Tendsto (fun n => distance (p n)) atTop (𝓝 0))
    (hc : ∀ n, ∀ c ∈ l n, c.bath.rate ≤ Real.exp (-1))
    (hl : ∀ n, (l n).length ≤ a*n^k) :
    Tendsto (fun n => from_law (p n) (l n)) atTop (𝓝 0) := by
  have hd := tendsto_pow_const_mul_const_pow_of_lt_one k (r := (9/10:ℝ))
    (by norm_num) (by norm_num)
  have he : Tendsto (fun n : ℕ => (9/10:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu := ((hd.const_mul (3*a:ℝ)).add (he.const_mul (Real.exp 1))).add ht
  simp only [mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro n
    exact sum_nonneg fun z _ => mul_nonneg (h₀ n z) (success_bounds _ _ _).1
  · intro n
    have h : ((l n).length:ℝ) ≤ a*(n:ℝ)^k := by exact_mod_cast hl n
    refine (tracking (hp n) (l n) (hc n)).trans (add_le_add ?_ le_rfl)
    calc
      _ ≤ (3 * ((a:ℝ)*n^k) + Real.exp 1) * (9/10:ℝ)^n := by gcongr
      _ = _ := by ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Bush
