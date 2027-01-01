/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Rows
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Energy
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy decomposition for arbitrary root strength

All vector estimates refer to the physical two-chain matrix, before any
spectral shift. The root field contributes the squared difference between
the branches and both ordinary-bit terms are nonnegative.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

/-- The two branch energies and the root-field penalty. -/
theorem driver_mean (d : ℝ) (v : Site n → ℝ) :
    mean v (bushH0Lam n d) =
      strength n d / 2 * (∑ i, (v (0,i)-v (1,i))^2) +
        mean (branch v 0) (unitDriver n) + mean (branch v 1) (unitDriver n) := by
  rw [mean,Fintype.sum_prod_type,Fin.sum_univ_two,mean,mean]
  simp only [driver_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show (0 : Fin 2).rev = 1 from rfl,show (1 : Fin 2).rev = 0 from rfl]
  simp only [branch]
  ring

/-- Problem energy as a cost on the two root sectors. -/
theorem cost_mean (v : Site n → ℝ) :
    mean v (bushHP n) = ∑ z, (v z)^2 * price z := mean_diag _ _

/-- A homogeneous version of the ordinary driver bounds. -/
theorem leaf_range (v : Fin (n+1) → ℝ) :
    mean v (unitDriver n) ∈ Set.Icc 0 ((n:ℝ)*Inertia.mass v) := by
  by_cases h : v = 0
  · subst v
    simp [mean,Inertia.mass]
  obtain ⟨c,hc,hn⟩ := Inertia.normalize h
  have he := QuantumSpike.driver_range _ hn
  rw [Inertia.scale_mean] at he
  have hv : c^2 * Inertia.mass v = 1 := by
    simpa only [Inertia.mass,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum] using hn
  refine ⟨nonneg_of_mul_nonneg_right he.1 (by positivity),?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  rw [mul_left_comm,hv,mul_one]
  exact he.2

/-- Every nonnegative root strength gives a nonnegative driver. -/
theorem driver_nonneg (hd : 0 ≤ d) (v : Site n → ℝ) :
    0 ≤ mean v (bushH0Lam n d) := by
  rw [driver_mean]
  refine add_nonneg (add_nonneg ?_ (leaf_range _).1) (leaf_range _).1
  exact mul_nonneg (by unfold strength; positivity) (sum_nonneg fun _ _ => sq_nonneg _)

/-- All expectation values are nonnegative along the physical path. -/
theorem energy_nonneg (hd : 0 ≤ d) (hs : s ∈ Set.Icc (0:ℝ) 1) (v : Site n → ℝ) :
    0 ≤ mean v (bushHLam n d s) := by
  rw [bushHLam,mean_add,mean_smul,mean_smul,cost_mean]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (driver_nonneg hd v))
    (mul_nonneg hs.1 (sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (price_nonneg z)))

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
