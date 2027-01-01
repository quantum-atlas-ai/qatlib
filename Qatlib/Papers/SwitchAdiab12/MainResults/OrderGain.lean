/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.CoefficientBound

@[expose] public section

/-!
# Two sources of spare Gevrey order

The transition (n+1,k) to (n,k+1) in [ElgartHagedorn2012SwitchAdiab,
(II.2a)] leaves two units of Gevrey order. When a derivative hits H it
uses only half as much Gevrey regularity as a derivative on an adiabatic
coefficient.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Majorant

open Finset Weights

private theorem grow {α : ℝ} (hα : 1 ≤ α) (a b : ℕ) :
    growth α a * (↑(a + b : ℕ) : ℝ) ^ b ≤ growth α (a + b) := by
  by_cases hb : a + b = 0
  · simp [show a = 0 by omega, show b = 0 by omega]
  have hd : 1 ≤ (↑(a + b : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ a + b by omega)
  have ha : 0 ≤ α := by linarith
  unfold growth
  rw [Real.rpow_mul_natCast (by positivity), Real.rpow_mul_natCast (by positivity),
    pow_add]
  have h := Real.self_le_rpow_of_one_le hd hα
  gcongr
  exact_mod_cast Nat.le_add_right a b

private theorem square (α : ℝ) (d : ℕ) :
    growth (2 * α) d = growth α d * growth α d := by
  rw [two_mul, growth_add]

private theorem two_gain {α : ℝ} (hα : 1 ≤ α) (a : ℕ) :
    growth (2 * α) a * (↑(a + 2 : ℕ) : ℝ) ^ 4 ≤ growth (2 * α) (a + 2) := by
  rw [square, square]
  have h := grow hα a 2
  convert mul_self_le_mul_self (mul_nonneg (growth_pos α a).le (sq_nonneg _)) h using 1
  ring

/-- If l derivatives hit H, its order-α weight and the order-2α weight
of the remaining derivatives leave a factor (k+3n)⁻ˡ after the binomial count. -/
theorem hamiltonian_gain {α : ℝ} (hα : 1 ≤ α) (n k l : ℕ) (hl : l ≤ k) :
    (k.choose l : ℝ) * growth α l * growth (2 * α) (k - l + 3 * n) *
      (↑(k + 3 * n : ℕ) : ℝ) ^ l ≤ growth (2 * α) (k + 3 * n) := by
  let j := k - l + 3 * n
  have he : l + j = k + 3 * n := by dsimp [j]; omega
  have hc : (k.choose l : ℝ) ≤ ((l + j).choose l : ℝ) := by
    have h := ConvCor.chooseGrow l (k - l) 0 (3 * n)
    rw [Nat.add_sub_of_le hl, Nat.add_zero] at h
    exact_mod_cast h
  have hq : (4 : ℝ) ^ (-(α - 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hp : (k.choose l : ℝ) * growth α l * growth α j ≤ growth α (k + 3 * n) := by
    rw [← he]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (growth_pos _ _).le) (growth_pos _ _).le)
      ((pair α hα l j).trans ?_)
    exact mul_le_of_le_one_left (growth_pos _ _).le (pow_le_one₀ (by positivity) hq)
  have ht := grow hα j l
  rw [Nat.add_comm j l, he] at ht
  rw [square, square]
  convert mul_le_mul hp ht
    (mul_nonneg (growth_pos _ _).le (by positivity)) (growth_pos _ _).le using 1
  dsimp only [j]
  ring

private theorem scale_step {ρ g : ℝ} (hρ : 0 < ρ) (n k : ℕ) :
    g⁻¹ * scale ρ g n (k + 1) = 121 / ρ ^ 2 * scale ρ g (n + 1) k := by
  unfold scale
  rw [show k + 3 * (n + 1) = k + 1 + 3 * n + 2 by omega,
    show 2 * (n + 1) + k = 2 * n + (k + 1) + 1 by omega,
    pow_add ρ _ 2, pow_succ g⁻¹, pow_succ ((121 : ℝ)⁻¹)]
  field_simp
  ring

/-- After division by the gap, the predecessor derivative costs at most 121/(4d⁴)
of the majorant at combined order d = k+3(n+1), provided ρ is at least two. -/
theorem predecessor {α ρ g : ℝ} (hα : 1 ≤ α) (hρ : 2 ≤ ρ) (hg : 0 < g)
    (n k : ℕ) :
    g⁻¹ * bound α ρ g n (k + 1) ≤
      121 / (4 * (↑(k + 3 * (n + 1) : ℕ) : ℝ) ^ 4) * bound α ρ g (n + 1) k := by
  have hp : 0 < ρ := by linarith
  have h := two_gain hα (k + 1 + 3 * n)
  rw [show k + 1 + 3 * n + 2 = k + 3 * (n + 1) by omega] at h
  let d : ℝ := ↑(k + 3 * (n + 1) : ℕ)
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : 121 / ρ ^ 2 ≤ (121 / 4 : ℝ) := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  unfold bound
  rw [← mul_assoc, scale_step hp]
  have hs := scale_pos hp hg (n+1) k
  have he : growth (2 * α) (k + 1 + 3 * n) ≤ growth (2 * α) (k + 3 * (n + 1)) / d ^ 4 :=
    (le_div_iff₀ (by positivity : 0 < d ^ 4)).mpr h
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right ht hs.le) he
    (growth_pos _ _).le (by positivity)) ?_
  change _ ≤ 121 / (4 * d ^ 4) * _
  rw [show (121 / (4 * d ^ 4) : ℝ) = 121 / 4 / d ^ 4 by ring]
  exact le_of_eq (by ring)

end Qatlib.Papers.SwitchAdiab12.MainResults.Majorant
