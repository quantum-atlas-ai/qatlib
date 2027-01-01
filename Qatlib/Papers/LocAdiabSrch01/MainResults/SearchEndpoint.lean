/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchCorrection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The original accuracy parameter at sufficiently small speed

For the explicit schedule in Eq. (17) of [RolandCerf2002], the
small-speed regime here is uniform over all `N ≥ 2` and all marks.
In particular, the two-item case attains the leading coefficient of
one in the amplitude estimate. The sixth-order term in the endpoint
probability estimate is needed at that size. The cutoff below is a
sufficient one and no optimality of the cutoff is asserted.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search.Endpoint

variable {r u ε : ℝ}

private theorem monomial (hr : 0 ≤ r) (hr' : r ≤ 1/65536)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (j k : ℕ) :
    0 ≤ r^(j+1)*u^k ∧ r^(j+1)*u^k ≤ r := by
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_comm (r^j), mul_assoc]
  have ha : r^j ≤ 1 := pow_le_one₀ hr (by linarith)
  have hb : u^k ≤ 1 := pow_le_one₀ hu hu'
  exact mul_le_of_le_one_right hr ((mul_le_of_le_one_right (pow_nonneg hr j) hb).trans ha)

private theorem coefficients (hr : 0 ≤ r) (hr' : r ≤ 1/65536)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    99/100 ≤ axialWeight r u ∧ axialWeight r u ≤ 2 ∧
      |phaseWeight r u| ≤ 101/100 ∧ |sideWeight r u| ≤ 2 := by
  have hm := monomial hr hr' hu hu'
  obtain ⟨h₁, e₁⟩ := hm 0 1
  obtain ⟨h₂, e₂⟩ := hm 1 1
  obtain ⟨h₃, e₃⟩ := hm 2 1
  obtain ⟨h₄, e₄⟩ := hm 1 2
  obtain ⟨h₅, e₅⟩ := hm 2 2
  obtain ⟨h₆, e₆⟩ := hm 2 3
  have hr₂ : r^2 ≤ r := by nlinarith
  simp only [Nat.reduceAdd, pow_one] at h₁ e₁ h₂ e₂ h₃ e₃ h₄ e₄ h₅ e₅ h₆ e₆
  unfold axialWeight phaseWeight sideWeight
  rw [abs_le, abs_le]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [sq_nonneg r]

private theorem binary_margin (hr : 0 ≤ r) (hr' : r ≤ 1/65536) :
    transverseWeightSq r (1/2) + axialWeight r (1/2) * (25000*r^4) ≤
      (axialWeight r (1/2) ^ 2 + transverseWeightSq r (1/2)) * (r/2) := by
  have ha := (coefficients hr hr' (u := 1/2) (by norm_num) (by norm_num)).2.1
  have hb : transverseWeightSq r (1/2) =
      r/2 - 13/8*r^3 + 97/128*r^4 + 4809/2048*r^5 + 169/4096*r^6 := by
    unfold transverseWeightSq phaseWeight sideWeight
    ring
  have he : axialWeight r (1/2)^2 + transverseWeightSq r (1/2) =
      1 + 365/1024*r^4 + 2353/1024*r^5 + 11285/16384*r^6 := by
    rw [hb, axialWeight]
    ring
  have hi : 1 ≤ axialWeight r (1/2)^2 + transverseWeightSq r (1/2) := by
    rw [he]
    linarith [pow_nonneg hr 4, pow_nonneg hr 5, pow_nonneg hr 6]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ r/2))
  have h₄ : r^4 ≤ r^3 / 65536 := by
    linarith only [mul_le_mul_of_nonneg_left hr' (pow_nonneg hr 3)]
  have h₅ : r^5 ≤ r^4 := pow_le_pow_of_le_one hr (by linarith) (by decide)
  have h₆ : r^6 ≤ r^4 := pow_le_pow_of_le_one hr (by linarith) (by decide)
  rw [hb]
  linarith only [h₄, h₅, h₆, pow_nonneg hr 3,
    mul_le_mul_of_nonneg_right ha (pow_nonneg hr 4)]

private theorem larger_margin (hr : 0 ≤ r) (hr' : r ≤ 1/65536)
    (hu : 0 ≤ u) (hu' : u ≤ 1/3) (he : r = 4*ε^2*(1-u)) :
    transverseWeightSq r u + axialWeight r u * (25000*r^4) ≤
      (axialWeight r u ^ 2 + transverseWeightSq r u) * ε^2 := by
  obtain ⟨ha, hb, hc, hd⟩ := coefficients hr hr' hu (by linarith)
  have h₁ : r*u ≤ 8/9*ε^2 := by
    have h : 4*(1-u)*u ≤ 8/9 := by nlinarith
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ε)]
  have h₂ : r ≤ 4*ε^2 := he.le.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have h₃ : 0 ≤ transverseWeightSq r u := by
    unfold transverseWeightSq
    have : 0 ≤ 1-u := by linarith
    positivity
  have h₄ : 98/100 ≤ axialWeight r u ^ 2 + transverseWeightSq r u := by nlinarith
  have h₅ : transverseWeightSq r u ≤ (103/100)*(8/9*ε^2) := by
    rw [transverseWeightSq, mul_comm (103/100)]
    have hu₁ : 0 ≤ 1-u := by linarith
    refine mul_le_mul h₁ ?_ (by positivity) (by positivity)
    have h₆ := sq_le_sq.mpr (hc.trans_eq (abs_of_pos (by norm_num)).symm)
    have h₇ := sq_le_sq.mpr (hd.trans_eq (abs_of_pos (by norm_num)).symm)
    have h₈ : r*(1-u)*sideWeight r u ^ 2 ≤ (1/65536)*2^2 :=
      mul_le_mul ((mul_le_of_le_one_right hr (by linarith : 1-u ≤ 1)).trans hr')
        h₇ (sq_nonneg _) (by norm_num)
    linarith only [h₆, h₈]
  have h₉ : r^4 ≤ r*(1/65536)^3 := by
    rw [show r^4 = r*r^3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' 3) hr
  linarith only [h₂, h₅, h₉, sq_nonneg ε, mul_le_mul_of_nonneg_right hb (pow_nonneg hr 4),
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg ε)]

open Qatlib.Foundations.PureStateMath
open GapSchedule
open scoped Matrix.Norms.L2Operator

/-- The original local speed of Eq. (17) yields failure at most `ε²`
at the unmodified finite runtime of Eq. (18), uniformly from two items
upwards. The explicit sufficient speed restriction formalizes a regime
of `ε ≪ 1`. -/
theorem sharp_readout {N : ℕ} (hN : 1 < N) (m : Fin N)
    (hε : 0 < ε) (hsmall : ε ≤ 1/512) :
    1 - ε^2 ≤ BornProb (run m (clock ε N) (localAdiabaticTime ε N)) m := by
  let u := 1/(N:ℝ)
  let r := rotationScale ε N ^ 2
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_one hp).mpr hn.le
  have he : r = 4*ε^2*(1-u) := scale_sq hn ε
  have hr : 0 ≤ r := sq_nonneg _
  have hr' : r ≤ 1/65536 := by
    have h := (mul_le_of_le_one_right (sq_nonneg ε) (by linarith : 1-u ≤ 1))
    linarith only [h, he, pow_le_pow_left₀ hε.le hsmall 2]
  obtain ⟨ha, _, _, _⟩ := coefficients hr hr' hu hu'
  have ha' : 0 < axialWeight r u := by linarith only [ha]
  have hb : 0 ≤ transverseWeightSq r u := by
    unfold transverseWeightSq
    have : 0 ≤ 1-u := by linarith
    positivity
  have hl : transverseWeightSq r u + axialWeight r u * (25000*r^4) ≤
      (axialWeight r u ^ 2 + transverseWeightSq r u) * ε^2 := by
    by_cases h₂ : N = 2
    · have hu₂ : u = 1/2 := by simp [u, h₂]
      rw [hu₂] at he ⊢
      rw [show ε^2 = r/2 by linarith only [he]]
      exact binary_margin hr hr'
    · have h₃ : (3:ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
      exact larger_margin hr hr' hu (one_div_le_one_div_of_le (by norm_num) h₃) he
  have htotal := (endpoint_estimate hN m hε ha'.le).trans hl
  have hpos : 0 < axialWeight r u ^ 2 + transverseWeightSq r u := by positivity
  have hbound := le_of_mul_le_mul_left htotal hpos
  linarith only [hbound]

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search.Endpoint
