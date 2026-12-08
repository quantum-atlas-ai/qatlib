/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.HarmonicMasks
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.PrimalWitness
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

/-!
# The Høyer–Neerbek–Shi objective in the cyclic ordered-search problem

The feasible weights of [ChildsLee2008], Section 5.1, give the nonnegative source adversary
value a lower bound of twice the harmonic number of `⌊n/2⌋` divided by π. Its finite
logarithmic estimate retains the floor correction at odd sizes.
-/

set_option autoImplicit false

open Filter Asymptotics
open scoped Topology Asymptotics
open Qatlib.Papers.AdversarySrch07.MainResults (ospAdvNonneg)
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound (objective)

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- The harmonic weights are a feasible point of the nonnegative primal at every list size. -/
theorem harmonic_primal_feasible (n : ℕ) : PrimalFeasible n (harmonicWeight n) := by
  refine ⟨fun i _ _ => ?_, harmonic_toeplitz_contraction n⟩
  unfold harmonicWeight
  split <;> positivity

/-- The objective of the actual feasible point, expressed with Mathlib's harmonic number. -/
theorem harmonic_objective_value {n : ℕ} (hn : 0 < n) :
    objective n (harmonicWeight n) = (2 / Real.pi) * (harmonic (n / 2) : ℝ) := by
  rw [harmonic_weight_objective n hn]
  simp [harmonic, one_div]

/-- The true nonnegative adversary supremum dominates the HNS harmonic objective. -/
theorem harmonic_le_source_adversary {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal ((2 / Real.pi) * (harmonic (n / 2) : ℝ)) ≤ ospAdvNonneg n := by
  rw [← harmonic_objective_value hn]
  exact primal_objective_le_osp_adv_nonneg n hn _ (harmonic_primal_feasible n)

/-- The half-size harmonic sum dominates `log n - log 2`, including the singleton case. -/
theorem log_sub_le_half_harmonic {n : ℕ} (hn : 0 < n) :
    Real.log n - Real.log 2 ≤ (harmonic (n / 2) : ℝ) := by
  rw [← Real.log_div (by positivity : (n : ℝ) ≠ 0) (by norm_num)]
  have hscale : (n : ℝ) / 2 ≤ ((n / 2 + 1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    exact_mod_cast (show n ≤ (n / 2 + 1) * 2 by omega)
  exact (Real.log_le_log (by positivity) hscale).trans (log_add_one_le_harmonic _)

/-- The Section 5.1 adversary construction supplies an explicit logarithmic lower bound. -/
theorem log_le_source_adversary {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal ((2 / Real.pi) * (Real.log n - Real.log 2)) ≤ ospAdvNonneg n :=
  (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (log_sub_le_half_harmonic hn)
    (by positivity))).trans (harmonic_le_source_adversary hn)

/-- The objective of the HNS construction is asymptotic to `(2/π) log n`. -/
theorem harmonic_objective_asymptotic :
    (fun n : ℕ => objective n (harmonicWeight n)) ~[atTop] (fun n : ℕ => (2 / Real.pi) * Real.log n) := by
  have growth : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have bounded : (fun n : ℕ => (harmonic (n / 2) : ℝ) - Real.log n) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound (1 + |Real.log 2|)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have low := log_sub_le_half_harmonic (show 0 < n by omega)
    have positiveHalf : 0 < n / 2 := by omega
    have logle : Real.log ((n / 2 : ℕ) : ℝ) ≤ Real.log n := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.div_le_self n 2
    have upper := harmonic_le_one_add_log (n / 2)
    simp only [Real.norm_eq_abs, abs_one, mul_one, abs_le]
    constructor <;> linarith [le_abs_self (Real.log 2), abs_nonneg (Real.log 2)]
  have small : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n : ℕ => Real.log n) :=
    Asymptotics.isLittleO_const_left.mpr (Or.inr (tendsto_atTop_mono (fun n => le_abs_self (Real.log n)) growth))
  have equivalent : (fun n : ℕ => (harmonic (n / 2) : ℝ)) ~[atTop] (fun n : ℕ => Real.log n) :=
    bounded.trans_isLittleO small
  have scaled := (IsEquivalent.refl (u := fun _ : ℕ => (2 / Real.pi)) (l := atTop)).mul equivalent
  apply IsEquivalent.trans _ scaled
  apply Filter.EventuallyEq.isEquivalent
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact harmonic_objective_value (by omega)

end Qatlib.Papers.AdversarySrch07.AdversarySdp
