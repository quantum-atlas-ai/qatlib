/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Charges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite lower bound from a controlled row of the pinned trial
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
variable {X Y : Shape} {x y₀ : Site n → ℝ}

/-- Positivity of the gap at the actual preterminal parameter. -/
theorem gap_positive (h : Band n s X) : 0 < bushGapAt n s :=
  (BushGap.positive n zero_lt_one (Set.Ico_subset_Icc_self h.path.time)).trans_eq (gap_eq _ _)

/-- A bound on the trial mass at the chosen physical row. -/
theorem Pin.mass (h : Pin n s X Y j) (hi : i ≤ j) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hc : Charges n s X i j c₀ d M) :
    d*Y c₀ i^2 ≤ 8*length i j*M*bushGapAt n s := by
  have hv := gap_positive h.band
  have hh : d*X c₀ i^2*(quotient X Y c₀ i-quotient X Y 1 i)^2 ≤ M*(4*bushGapAt n s) := by
    by_cases he : c₀ = 0
    · subst c₀
      apply (mul_le_mul_of_nonneg_right (hc.1 rfl) (sq_nonneg _)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.root (hi.trans h.end_le)) hM
    have he' : c₀ = 1 := by fin_cases c₀ <;> first | rfl | contradiction
    rw [he',sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    positivity
  have ht : d*Y c₀ i^2 = d*X c₀ i^2*quotient X Y c₀ i^2 := by
    have he := h.band.pos c₀ i
    rw [quotient]
    field_simp
  rw [ht,length]
  have hp := mul_nonneg hd (sq_nonneg (X c₀ i))
  linarith only [hh,h.segment hi hd hM hc,
    mul_nonneg hp (sq_nonneg (quotient X Y c₀ i-2*quotient X Y 1 i))]

/-- From the finite interval witness and weighted path costs to the
desired lower gap estimate on any proposed energy scale. -/
theorem Witness.lower (h : Witness n s (d/1000) X Y p i j c₀)
    (hd : 0 < d) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hc : Charges n s X i j c₀ (d*length p j^2) M)
    (he : energy n s X+d/1000-site n i s c₀ ≤ t*d) :
    d/1000 ≤ (2+16*t*M)*bushGapAt n s := by
  have hp : (p:ℝ) ≤ i := by exact_mod_cast h.left
  have hi : (i:ℝ) ≤ j := by exact_mod_cast h.right
  have hl : 0 < length p j := by unfold length;linarith only [hp,hi]
  have hu := h.pin.mass h.right (mul_nonneg hd.le (sq_nonneg _)) hM hc
  have hg := gap_positive h.pin.band
  have hf : length i j ≤ length p j := by unfold length;linarith only [hp]
  have hh : d*length p j*Y c₀ i^2 ≤ 8*M*bushGapAt n s := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [hu,mul_le_mul_of_nonneg_right hf (mul_nonneg hM hg.le)]
  linarith only [h.bound,mul_le_mul_of_nonneg_left hh ht,
    mul_le_mul_of_nonneg_right he (mul_nonneg hl.le (sq_nonneg (Y c₀ i)))]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
