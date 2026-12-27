/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Qatlib.Papers.HamLCUSim12.Multiproduct.Lemma5CoeffBound.Lemma5
public import Qatlib.Papers.HamLCUSim12.Multiproduct.Lemma12IntegerNodesCorrectedHami

@[expose] public section

/-!
# The maximum in the multiproduct coefficient bound

Equation (21) of [ChildsWiebe2012] uses a maximum over a half-open interval.
The ratio extends continuously to the closed interval with value 1/4 at its
right endpoint. Testing 5/6 gives a strictly larger value. The maximum is
therefore attained on the original interval, and the existing upper certificate
bounds it from above. This permits using the actual maximum both in Eq. (20)
and in checking the rounding prescription in Lemma 12.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], arXiv:1202.5822v1, pp. 6 and 13.
-/

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.Multiproduct

/-- The function maximized in Eq. (21), restricted there to `0 ≤ x < 1`. -/
def etaRatio (x : ℝ) : ℝ := x ^ 2 / ((1 + x) ^ (1 + x) * (1 - x) ^ (1 - x))

/-- The supremum of the ratio on the half-open interval. -/
def etaMaximum : ℝ := sSup (etaRatio '' Set.Ico 0 1)

private theorem sample_lower : 305 / 1000 < etaRatio (5 / 6) := by
  have ht : etaRatio (5 / 6) ^ 6 = (25 : ℝ) ^ 6 / 11 ^ 11 := by
    unfold etaRatio
    rw [div_pow, mul_pow,
      ← Real.rpow_mul_natCast (by norm_num : 0 ≤ 1 + (5 : ℝ) / 6),
      ← Real.rpow_mul_natCast (by norm_num : 0 ≤ 1 - (5 : ℝ) / 6),
      show (1 + (5 : ℝ) / 6) * (↑(6 : ℕ) : ℝ) = (↑(11 : ℕ) : ℝ) by norm_num,
      show (1 - (5 : ℝ) / 6) * (↑(6 : ℕ) : ℝ) = (↑(1 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  by_contra! h
  have hp : 0 ≤ etaRatio (5 / 6) := by unfold etaRatio; positivity
  have h6 := pow_le_pow_left₀ hp h 6
  rw [ht] at h6
  norm_num at h6

/-- The maximum is attained despite the excluded right endpoint in Eq. (21). -/
theorem etaMaximum_attained : IsGreatest (etaRatio '' Set.Ico 0 1) etaMaximum := by
  let f := fun x : ℝ => x ^ 2 /
    Real.exp ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x))
  have hc : Continuous f := by
    have hl := Real.continuous_mul_log.comp (continuous_const.add continuous_id' :
      Continuous fun x : ℝ => 1 + x)
    have hr := Real.continuous_mul_log.comp (continuous_const.sub continuous_id' :
      Continuous fun x : ℝ => 1 - x)
    exact (continuous_id'.pow 2).div (Real.continuous_exp.comp (hl.add hr))
      (fun x => (Real.exp_pos _).ne')
  have he (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) : f x = etaRatio x := by
    rw [etaRatio, Real.rpow_def_of_pos (by linarith [hx.1] : 0 < 1 + x),
      Real.rpow_def_of_pos (by linarith [hx.2] : 0 < 1 - x), ← Real.exp_add]
    dsimp only [f]
    ring_nf
  have h₁ : f 1 = 1 / 4 := by
    have ht : Real.exp (2 * Real.log 2) = 4 := by
      rw [two_mul, Real.exp_add, Real.exp_log (by norm_num)]
      norm_num
    norm_num [f, ht]
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr
    (by norm_num : (0 : ℝ) ≤ 1)) hc.continuousOn
  have hx' : x ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨hx.1, hx.2.lt_of_ne ?_⟩
    intro h
    have hi : f (5 / 6) ≤ f x := hmax (show (5 / 6 : ℝ) ∈ Set.Icc 0 1 by norm_num [Set.mem_Icc])
    rw [h, h₁, he _ (by norm_num [Set.mem_Ico])] at hi
    linarith only [hi, sample_lower]
  have hg : IsGreatest (etaRatio '' Set.Ico 0 1) (etaRatio x) := by
    refine ⟨⟨x, hx', rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← he x hx', ← he y hy]
    exact hmax (Set.Ico_subset_Icc_self hy)
  rwa [etaMaximum, hg.csSup_eq]

/-- An interval enclosure for the actual maximum in Eq. (21) and its upper-bound property. -/
theorem etaMaximum_bounds :
    305 / 1000 < etaMaximum ∧ etaMaximum < 312 / 1000 ∧ EtaMaxProperty etaMaximum := by
  obtain ⟨hmem, hub⟩ := etaMaximum_attained
  refine ⟨sample_lower.trans_le (hub ⟨5 / 6, by norm_num [Set.mem_Ico], rfl⟩), ?_, ?_⟩
  · obtain ⟨x, hx, he⟩ := hmem
    rw [← he]
    exact (multiproduct_eta_max_311 x hx.1 hx.2).trans_lt (by norm_num)
  · exact fun x hx hx' => hub ⟨x, ⟨hx, hx'⟩, rfl⟩

/-- Lemma 5 at the attaining value of Eq. (21). The estimate is for the first
k coefficients, with the terminal node separated by the stated exponential bound. -/
theorem lemma5_at_maximum (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (hγ : 0 < γ)
    (hsep : 2 * (k : ℝ) ^ 2 ≤ Real.exp (2 * γ * ((k + 1 : ℕ) : ℝ)))
    (q : Fin (k + 1)) (hq : (q : ℕ) < k) :
    |mCoeff k (Real.exp (γ * ((k + 1 : ℕ) : ℝ))) q| ≤
      Real.sqrt 2 * (k : ℝ) ^ ((3 : ℝ) / 2) *
        Real.exp (2 * (k : ℝ) * (1 + Real.log etaMaximum / 2 - γ)) :=
  multiproductCoeffBound k hk γ etaMaximum hγ (by linarith [etaMaximum_bounds.1])
    etaMaximum_bounds.2.2 multiproductFactorialLowerBound hsep q hq

/-- The k = 2 prescription in Lemma 12 rounds `exp(k γ_req)` to 19. Substituting
its exponent into Eq. (16) gives a nonintegral number of steps. This obstructs
the stated rounding rule, independently of the moment cancellation issue. -/
theorem lemma12_terminal_not_integral :
    let n := Int.ceil (Real.exp (2 * gammaReq etaMaximum 2))
    let γ := Real.log (n : ℝ) / 2
    n = 19 ∧ ¬ ∃ z : ℤ, Real.exp (γ * (2 + 1)) = (z : ℝ) := by
  obtain ⟨h, hh⟩ := rounded_power_two etaMaximum etaMaximum_bounds.1 etaMaximum_bounds.2.1
  dsimp only
  refine ⟨h, ?_⟩
  rw [h]
  push_cast
  rw [show Real.log 19 / 2 * (2 + 1) = Real.log 19 * (3 / 2) by ring,
    Real.exp_mul, Real.exp_log (by norm_num)]
  exact hh

end Qatlib.Papers.HamLCUSim12.Multiproduct
