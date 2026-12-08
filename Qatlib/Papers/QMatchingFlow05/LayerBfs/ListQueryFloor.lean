/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Explicit query lower bound for the padded list family

The overlap-progress inequality for the padded adjacency lists implies a query count
proportional to the number of layers times its square root. The source's inverse-vertex
error guarantee is small enough for this estimate once the family has at least
seventeen vertices.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.QMatchingFlow05.LayerBfs

/-- A nonnegative query count satisfying the progress inequality at error at most
one sixteenth is at least one sixteenth times \`k * Real.sqrt k\`. -/
theorem list_query_floor {k ε q : ℝ} (hk : 0 < k) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 16)
    (hq : 0 ≤ q)
    (hprogress : (1 - 2 * Real.sqrt (ε * (1 - ε)) - 2 * ε) * k ≤
      2 * q * Real.sqrt (2 * k) / k) :
    (1 / 16) * k * Real.sqrt k ≤ q := by
  have herrorProduct : ε * (1 - ε) ≤ (1 : ℝ) / 16 := by
    calc
      ε * (1 - ε) ≤ ε * 1 := mul_le_mul_of_nonneg_left (sub_le_self 1 hε₀) hε₀
      _ = ε := mul_one ε
      _ ≤ 1 / 16 := hε₁
  have herrorSqrt : Real.sqrt (ε * (1 - ε)) ≤ (1 : ℝ) / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    nlinarith only [herrorProduct]
  have hgap : (1 : ℝ) / 4 ≤ 1 - 2 * Real.sqrt (ε * (1 - ε)) - 2 * ε := by
    linarith
  have hsqrt : Real.sqrt (2 * k) ≤ 2 * Real.sqrt k := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hk.le]
    nlinarith only [hk]
  have hcost : (1 / 4 : ℝ) * k ≤ 4 * q * Real.sqrt k / k := by
    calc
      (1 / 4 : ℝ) * k ≤ (1 - 2 * Real.sqrt (ε * (1 - ε)) - 2 * ε) * k :=
        mul_le_mul_of_nonneg_right hgap hk.le
      _ ≤ 2 * q * Real.sqrt (2 * k) / k := hprogress
      _ ≤ 4 * q * Real.sqrt k / k := by
        apply (div_le_div_iff_of_pos_right hk).2
        calc
          2 * q * Real.sqrt (2 * k) ≤ 2 * q * (2 * Real.sqrt k) :=
            mul_le_mul_of_nonneg_left hsqrt (by positivity)
          _ = 4 * q * Real.sqrt k := by ring
  apply (le_of_mul_le_mul_right · (Real.sqrt_pos.mpr hk))
  calc
    (1 / 16 : ℝ) * k * Real.sqrt k * Real.sqrt k = (1 / 16) * k * k := by
      rw [mul_assoc ((1 / 16 : ℝ) * k), ← pow_two, Real.sq_sqrt hk.le]
    _ ≤ q * Real.sqrt k := by
      have hmul := (le_div_iff₀ hk).mp hcost
      linarith only [hmul]

/-- For at least seven layers, the inverse of the actual vertex count lies in the
error range required by the query lower bound. -/
theorem list_vertex_error_threshold {k : ℕ} (hk : 7 ≤ k) :
    0 ≤ (1 : ℝ) / ((2 * k + 3 : ℕ) : ℝ) ∧
      (1 : ℝ) / ((2 * k + 3 : ℕ) : ℝ) ≤ 1 / 16 := by
  have hn : 17 ≤ 2 * k + 3 := by omega
  have hn' : (17 : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) := by exact_mod_cast hn
  exact ⟨div_nonneg zero_le_one (by linarith),
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

end Qatlib.Papers.QMatchingFlow05.LayerBfs
