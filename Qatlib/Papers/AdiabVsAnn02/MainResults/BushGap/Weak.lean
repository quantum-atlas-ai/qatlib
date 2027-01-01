/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Lower
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-sided weak-field asymptotics in the quantifiers of Section 6

The fixed-multiplier estimate applies to every positive λ below one.
The common estimate up to a fixed cap D also covers the distinct, size-
dependent equal-field example λ = 1/(n+1).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Filter Real

/-- A single pair of geometric bounds works throughout the multiplier
interval from equal physical fields up to any fixed D below one. -/
theorem uniform_weak {D : ℝ} (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, ∃ R ∈ Set.Ioo (0:ℝ) 1,
      ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc (1/((n:ℝ)+1)) D,
        r^n ≤ bushLamGap n d ∧ bushLamGap n d ≤ R^n := by
  obtain ⟨R,hR,hr⟩ := weak_upper hD
  obtain ⟨ε,hε,hm⟩ := eventual_margin hD
  have hb : 1 < base := by linarith [two_le_base]
  refine ⟨base⁻¹,⟨inv_pos.mpr (zero_lt_one.trans hb),inv_lt_one_of_one_lt₀ hb⟩,R,hR,?_⟩
  filter_upwards [hr,hm,eventually_ge_atTop 1] with n hr' hm' hn
  intro d hd
  have hp : 0 < d := (show 0 < 1/((n:ℝ)+1) by positivity).trans_le hd.1
  refine ⟨lower hn ⟨(div_le_iff₀ (by positivity)).mp hd.1,?_⟩,hr' d ⟨hp,hd.2⟩⟩
  exact (hm' _ hd.2).trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (sub_le_self _ (mul_nonneg (by norm_num) hε.1.le)))

/-- For each fixed multiplier in the physical weak-field regime
the true ordered minimum is exponentially small in n. -/
theorem fixed_weak (hd : d ∈ Set.Ioo (0:ℝ) 1) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, ∃ R ∈ Set.Ioo (0:ℝ) 1,
      ∀ᶠ n : ℕ in atTop, r^n ≤ bushLamGap n d ∧ bushLamGap n d ≤ R^n := by
  obtain ⟨r,hr,R,hR,h⟩ := uniform_weak hd
  refine ⟨r,hr,R,hR,?_⟩
  filter_upwards [h,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/d))] with n h' hn
  refine h' _ ⟨(div_le_iff₀ (by positivity)).mpr ?_,le_rfl⟩
  linarith [(div_le_iff₀ hd.1).mp hn,hd.1]

/-- The size-dependent choice in the example really places a
unit-strength term on the root as well as each ordinary bit. -/
theorem equal_strength (n : ℕ) : strength n (1/((n:ℝ)+1)) = 1 :=
  div_mul_cancel₀ _ (by positivity)

/-- For the specific equal-field example, exponential smallness
holds from both directions for the physical two-chain matrix. -/
theorem equal_fields :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, ∃ R ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ n : ℕ in atTop,
      r^n ≤ bushLamGap n (1/((n:ℝ)+1)) ∧ bushLamGap n (1/((n:ℝ)+1)) ≤ R^n := by
  obtain ⟨r,hr,R,hR,h⟩ := uniform_weak (D := 1/2) (by constructor <;> norm_num)
  refine ⟨r,hr,R,hR,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n h' hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact h' _ ⟨le_rfl,(one_div_le_one_div (by positivity) (by norm_num)).mpr (by linarith)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
