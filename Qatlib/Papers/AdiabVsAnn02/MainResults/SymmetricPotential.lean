/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpinEdges
public import Qatlib.Papers.AdiabVsAnn02.MainResults.DriverScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The effective potential of the actual symmetric Hamiltonian

With the binomial coefficient in Eq. (18), the two reduced Hamiltonians
of Section 4 of arXiv:quant-ph/0201031v1 have the same finite-size scale.
This gives an exact formula for the error in Eq. (24).
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent

open Finset Matrix Real

/-- A real quadratic form is unchanged under transposition. -/
theorem mean_transpose {ι : Type} [Fintype ι] (v : ι → ℝ) (A : Matrix ι ι ℝ) :
    mean v Aᵀ = mean v A := by
  simp only [mean,mulVec,dotProduct,transpose_apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Exact transverse expectation in Eq. (22a). -/
theorem spin_mean (n : ℕ) (θ : ℝ) :
    mean (state n θ) (spinSx n) = (n:ℝ)/2 * sin θ := by
  rw [spin_split,mean_add,mean_transpose,upper_mean]
  have he := sin_two_mul (θ/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at he
  rw [he]
  ring

/-- One unit of transverse field per ordinary bit. -/
theorem unit_mean (n : ℕ) (θ : ℝ) :
    mean (state n θ) (unitDriver n) = (n:ℝ)/2 * (1-sin θ) := by
  have hu : mean (state n θ) 1 = 1 := by
    simpa only [mean,one_mulVec,← sq] using normalized n θ
  rw [unitDriver,sub_eq_add_neg,← neg_one_smul ℝ (spinSx n),mean_add,
    mean_smul,mean_smul,hu,spin_mean]
  ring

/-- The exact coherent energy of Eq. (20). The same number of distinct
triples appears in both the driver and the diagonal energy. -/
theorem symmetric_mean (q n : ℕ) (θ s : ℝ) :
    mean (state n θ) (symH q n s) =
      (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)/8 * effectivePotential q θ s := by
  rw [symH,mean_add,mean_smul,mean_smul,spinH0,mean_smul,unit_mean,problem_mean,
    prob_cos, Nat.cast_choose_two ℝ,effectivePotential]
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h]
  · rw [Nat.cast_sub h,Nat.cast_one]
    ring

/-- The scaled energy in Eq. (24) has an exact finite-size multiplier.
This statement is uniform over the full path and real state angles. -/
theorem scaled_mean (q : ℕ) {n : ℕ} (hn : 0 < n) (θ s : ℝ) :
    (2/(n:ℝ))^3 * mean (state n θ) (symH q n s) =
      (1-1/(n:ℝ))*(1-2/(n:ℝ)) * effectivePotential q θ s := by
  rw [symmetric_mean]
  have h : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem cap (q : ℕ) (θ : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    effectivePotential q θ s ≤ 4*(q:ℝ)+10 := by
  let p := prob θ
  have hp : 0 ≤ p := sq_nonneg _
  have hz : 0 ≤ 1-p := by rw [show p=prob θ from rfl,comp_prob]; exact sq_nonneg _
  have ha : p ≤ 1 := by linarith
  have hb : 1-p ≤ 1 := by linarith
  have hg : gSym q p ≤ 4*(q:ℝ)+6 := by
    unfold gSym
    calc
      _ ≤ 4*(q:ℝ)*1*1^2 + 4*(1:ℝ)^2*1 + 4/3*(1:ℝ)^3 := by gcongr
      _ ≤ _ := by linarith
  have ht : 2*(1-s)*(1-sin θ) ≤ 2*1*(2:ℝ) := by
    have hu := hs.1
    have hv := hs.2
    have hw : 1-sin θ ≤ 2 := by linarith [neg_one_le_sin θ]
    have hx : 0 ≤ 1-sin θ := sub_nonneg.mpr (sin_le_one θ)
    gcongr
    linarith
  rw [effectivePotential,← prob_cos]
  exact (add_le_add ht ((mul_le_of_le_one_left (gSym_nonneg _ (by positivity) _ hp ha)
    hs.2).trans hg)).trans (by linarith)

/-- The approximation in Eq. (24) with an explicit O(1/n) error
independent of the angle and interpolation point. -/
theorem potential_error (q : ℕ) {n : ℕ} (hn : 0 < n) (θ : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |effectivePotential q θ s - (2/(n:ℝ))^3 * mean (state n θ) (symH q n s)| ≤
      (3/(n:ℝ)) * (4*(q:ℝ)+10) := by
  have h := effectivePotential_nonneg q θ s (by positivity) hs.1 hs.2
    (sin_le_one θ) (neg_one_le_cos θ) (cos_le_one θ)
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ 1-((1-1/(n:ℝ))*(1-2/(n:ℝ))) := by field_simp; linarith
  have hy : 1-((1-1/(n:ℝ))*(1-2/(n:ℝ))) ≤ 3/(n:ℝ) := by field_simp; linarith
  rw [scaled_mean q hn,← one_sub_mul,abs_of_nonneg (mul_nonneg hx h)]
  exact mul_le_mul hy (cap q θ hs) h (by positivity)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent
