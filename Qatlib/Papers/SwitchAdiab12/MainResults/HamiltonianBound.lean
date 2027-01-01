/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.OrderGain

@[expose] public section

/-!
# Terms differentiated on the Hamiltonian

The off-diagonal blocks in [ElgartHagedorn2012SwitchAdiab, (II.2a)]
require one division by the gap. When at least one derivative falls on H,
its Gevrey estimate supplies enough powers to absorb this division.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Majorant

open Finset Weights

/-- The Gevrey envelope with radius ρ/2 for the Hamiltonian itself. This is
used only at strictly positive orders. -/
def input (α ρ : ℝ) (k : ℕ) : ℝ := (ρ / 2) ^ k * growth α k

/-- For C at least one, the Hamiltonian estimate C Rᵏ k^(αk) fits the
single-radius input envelope with ρ = 2CR at every positive order. -/
theorem input_le (α : ℝ) {C R : ℝ} (hC : 1 ≤ C) (hR : 0 ≤ R)
    (k : ℕ) (hk : 1 ≤ k) :
    C * R ^ k * (k : ℝ) ^ (α * k) ≤ input α (2 * C * R) k := by
  rw [input, show 2 * C * R / 2 = C * R by ring, mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_self_pow₀ hC (by omega : k ≠ 0)) (pow_nonneg hR k)) (growth_pos α k).le

/-- The sum of commutator contributions from all positive derivatives on H,
including the factor two for the two products and the inverse gap. -/
def cost (α ρ g : ℝ) (n k : ℕ) : ℝ :=
  g⁻¹ * ∑ j ∈ range k, (k.choose (j + 1) : ℝ) *
    (2 * input α ρ (j + 1) * bound α ρ g n (k - (j + 1)))

private theorem scale_cost {ρ g : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hg1 : g ≤ 1)
    (n k l : ℕ) (hl : l ≤ k) (hl1 : 1 ≤ l) :
    g⁻¹ * (ρ / 2) ^ l * scale ρ g n (k - l) ≤ (1 / 2 : ℝ) ^ l * scale ρ g n k := by
  have hi : 1 ≤ g⁻¹ := (one_le_inv₀ hg).mpr hg1
  have ht := le_self_pow₀ hi (by omega : l ≠ 0)
  calc
    _ ≤ (g⁻¹) ^ l * (ρ / 2) ^ l * scale ρ g n (k - l) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity))
        (scale_pos hρ hg _ _).le
    _ = (1 / 2 : ℝ) ^ l * (scale ρ g 0 l * scale ρ g n (k - l)) := by
      simp only [scale, mul_zero, Nat.add_zero, zero_add, pow_zero, mul_one, div_pow, one_pow]
      ring
    _ = _ := by rw [scale_mul, zero_add, Nat.add_sub_of_le hl]

private theorem term_cost {α ρ g : ℝ} (hα : 1 ≤ α) (hρ : 0 < ρ) (hg : 0 < g)
    (hg1 : g ≤ 1) (n k l : ℕ) (hl : l ≤ k) (hl1 : 1 ≤ l) :
    g⁻¹ * ((k.choose l : ℝ) * (2 * input α ρ l * bound α ρ g n (k - l))) ≤
      2 * ((2 * (↑(k + 3 * n : ℕ) : ℝ))⁻¹) ^ l * bound α ρ g n k := by
  let d : ℝ := ↑(k + 3 * n : ℕ)
  have hd : 0 < d := by unfold d; exact_mod_cast (show 0 < k + 3 * n by omega)
  have hh := (le_div_iff₀ (by positivity : 0 < d ^ l)).mpr
    (hamiltonian_gain hα n k l hl)
  have hs := scale_cost hρ hg hg1 n k l hl hl1
  have hn : 0 ≤ (k.choose l : ℝ) * growth α l * growth (2 * α) (k - l + 3 * n) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (growth_pos _ _).le) (growth_pos _ _).le
  have ht := mul_le_mul hs hh hn
    (mul_nonneg (by positivity) (scale_pos hρ hg _ _).le)
  unfold input bound
  convert mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2) using 1
  · ring
  · dsimp only [d]
    rw [inv_pow, mul_pow, div_pow]
    ring

/-- The total normalized cost is at most twice a geometric sum of k terms with
ratio 1/(2d), where d = k + 3n. The finite length matters at the first two orders. -/
theorem finite_cost {α ρ g : ℝ} (hα : 1 ≤ α) (hρ : 0 < ρ) (hg : 0 < g)
    (hg1 : g ≤ 1) (n k : ℕ) :
    cost α ρ g n k ≤ (2 * ∑ j ∈ range k,
      ((2 * (↑(k + 3 * n : ℕ) : ℝ))⁻¹) ^ (j + 1)) * bound α ρ g n k := by
  unfold cost
  rw [mul_sum, mul_sum, sum_mul]
  exact sum_le_sum fun j hj => term_cost hα hρ hg hg1 n k (j + 1)
    (mem_range.mp hj) (by omega)

/-- For positive combined order d the Hamiltonian derivative contribution
is at most 2/(2d−1) times the majorant. -/
theorem cost_le {α ρ g : ℝ} (hα : 1 ≤ α) (hρ : 0 < ρ) (hg : 0 < g)
    (hg1 : g ≤ 1) (n k : ℕ) (hne : 0 < n + k) :
    cost α ρ g n k ≤ 2 / (2 * (↑(k + 3 * n : ℕ) : ℝ) - 1) * bound α ρ g n k := by
  let d : ℝ := ↑(k + 3 * n : ℕ)
  have hd : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ k + 3 * n by omega)
  have ht : 1 < 2 * d := by linarith
  have hi : (2 * d)⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  refine (finite_cost hα hρ hg hg1 n k).trans
    (mul_le_mul_of_nonneg_right ?_ (bound_pos α hρ hg _ _).le)
  change 2 * (∑ j ∈ range k, ((2 * d)⁻¹) ^ (j + 1)) ≤ 2 / (2 * d - 1)
  simp only [pow_succ, ← sum_mul]
  have hp : 0 < 2 * d := by linarith
  have hh := geometric _ (inv_nonneg.mpr hp.le) hi k
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hp.le)) (by norm_num : (0 : ℝ) ≤ 2)) ?_
  apply le_of_eq
  have hne₁ : 2 * d - 1 ≠ 0 := by linarith
  field_simp

end Qatlib.Papers.SwitchAdiab12.MainResults.Majorant
