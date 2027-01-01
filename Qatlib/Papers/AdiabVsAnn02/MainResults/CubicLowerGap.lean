/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CubicPair
public import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform lower bound for the physical cubic gap

The estimate before the last endpoint involves only a polynomial
and an exponential depending on q and n. Continuity of the sorted
levels gives the same inequality at s = 1. The bound therefore
holds at the finite minimum as well.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Real
variable {q n : ℕ} {s : ℝ}

/-- A conservative base for the lower gap estimate. -/
def lowerBase (q : ℕ) := 16*(200*ratioCost q)*(ratioCost q*exp 1)^2

/-- This base depends only on q and exceeds one. -/
theorem base_gt_one (q : ℕ) : 1 < lowerBase q := by
  have hp := ratioCost_one q
  have he : 1 ≤ ratioCost q * exp 1 :=
    one_le_mul_of_one_le_of_one_le hp (one_le_exp_iff.mpr zero_le_one)
  have hb : 1 < 16*(200*ratioCost q) := by linarith
  exact hb.trans_le (le_mul_of_one_le_right (zero_lt_one.trans hb).le (one_le_pow₀ he))

private theorem polynomial_cost (n : ℕ) : ((n:ℝ)+1)*n^3 ≤ (16:ℝ)^n := by
  have hu : (n:ℝ)+1 ≤ 2^n := by
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  have hv : (n:ℝ) ≤ 2^n := by linarith
  calc
    _ ≤ (2:ℝ)^n * (2^n)^3 := by gcongr
    _ = ((2:ℝ)^n)^4 := by ring
    _ = _ := by rw [← pow_mul,mul_comm n, pow_mul]; norm_num

private theorem lower_interior (hq : 3 ≤ q) (hn : 4 ≤ n)
    (hs : s ∈ Set.Ico (0:ℝ) 1) : (lowerBase q^n)⁻¹ ≤ symGapAt q n s := by
  have hp := ratioCost_one q
  have hv := zero_lt_one.trans_le hp
  have hc : 200*ratioCost q ≤ (200*ratioCost q)^n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 200*ratioCost q)
      (show 1 ≤ n by omega)
  have hb : (((n:ℝ)+1)*n^3)*(200*ratioCost q)*((ratioCost q*exp 1)^n)^2 ≤
      lowerBase q^n := by
    rw [lowerBase,mul_pow (16*(200*ratioCost q)) _ n,mul_pow (16:ℝ) _ n,
      ← pow_mul (ratioCost q*exp 1) n 2,← pow_mul (ratioCost q*exp 1) 2 n,mul_comm n 2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (polynomial_cost n) hc (by positivity) (by positivity)) (by positivity)
  have hbase : 0 < lowerBase q := zero_lt_one.trans (base_gt_one _)
  apply (inv_le_iff_one_le_mul₀' (pow_pos hbase n)).mpr
  have hg := symmetric_positive_at hq (by omega : 3 ≤ n) hs.2.le
  exact (product_gap hn hq hs).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hb hg.le))

/-- The true ordered gap of every finite cubic Hamiltonian along the
closed interpolation has a uniform exponential lower estimate. -/
theorem gap_at_least (hq : 3 ≤ q) (hn : 4 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (lowerBase q^n)⁻¹ ≤ symGapAt q n s := by
  have h : Set.Ico (0:ℝ) 1 ⊆ {t | (lowerBase q^n)⁻¹ ≤ symGapAt q n t} :=
    fun _ ht => lower_interior hq hn ht
  have hh := closure_minimal h (isClosed_le continuous_const (symmetric_continuous q n))
  rw [closure_Ico zero_ne_one] at hh
  exact hh hs

/-- Lower bound in exponential form at the attained minimum. -/
theorem exponential_lower (hq : 3 ≤ q) (hn : 4 ≤ n) :
    exp (-(n:ℝ)*log (lowerBase q)) ≤ symGap q n := by
  obtain ⟨s,hs,he⟩ := symmetric_attains q n
  rw [neg_mul,exp_neg,exp_nat_mul,exp_log (zero_lt_one.trans (base_gt_one q))]
  exact (gap_at_least hq hn hs).trans_eq he

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
