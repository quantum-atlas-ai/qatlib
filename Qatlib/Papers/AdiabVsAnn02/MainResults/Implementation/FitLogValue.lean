/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitSeries
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitInteger
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strictly arithmetic logarithm certificates for scaled positive rationals

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Finset Real
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

variable {N H M J B L U : ℕ} {ξ η : ℝ}

open ActionValues

/-- Numerator comparison for a proposed lower endpoint. -/
def logLow (i j N L : ℕ) :=
  decide (L*oddDen j N ≤ 2*precision*oddNum i j N)

/-- Numerator comparison including a bound on the positive tail. -/
def logHigh (i j N U : ℕ) :=
  decide (2*precision*(oddNum i j N*j+2*odds N*i^(2*N+1)) ≤ U*(oddDen j N*j))

private theorem lower_eval (hj : 0 < j) (hi : 2*i ≤ j) (h : logLow i j N L = true) :
    (L:ℝ) ≤ (precision:ℝ)*log ((1+(i:ℝ)/j)/(1-(i:ℝ)/j)) := by
  have he : (L:ℝ)*oddDen j N ≤ 2*precision*(oddNum i j N:ℝ) := by
    have hh : L*oddDen j N ≤ 2*precision*oddNum i j N := of_decide_eq_true h
    exact_mod_cast hh
  have hx : (i:ℝ)/j < 1 := (div_lt_one (by positivity)).mpr
    (by exact_mod_cast (show i < j by omega))
  have ht := sum_range_le_log_div (by positivity : 0 ≤ (i:ℝ)/j) hx N
  change truncation N ((i:ℝ)/j) ≤ _ at ht
  rw [← homogenize i hj] at he
  apply le_of_mul_le_mul_right _ (den_pos hj N)
  apply he.trans
  have hh := mul_le_mul_of_nonneg_right ht (mul_nonneg precision_pos.le (den_pos hj N).le)
  linarith only [hh]

private theorem upper_eval (hj : 0 < j) (hi : 2*i ≤ j) (h : logHigh i j N U = true) :
    (precision:ℝ)*log ((1+(i:ℝ)/j)/(1-(i:ℝ)/j)) ≤ (U:ℝ) := by
  have he : 2*(precision:ℝ)*(oddNum i j N*j+2*odds N*(i:ℝ)^(2*N+1)) ≤
      (U:ℝ)*(oddDen j N*(j:ℝ)) := by
    have hh : 2*precision*(oddNum i j N*j+2*odds N*i^(2*N+1)) ≤
        U*(oddDen j N*j) := of_decide_eq_true h
    exact_mod_cast hh
  have hx : (i:ℝ)/j ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast hi
  have ht := log_residue (by positivity : 0 ≤ (i:ℝ)/j) hx N
  have hu : ((i:ℝ)/j)^(2*N+1)*(oddDen j N*j:ℝ) =
      (odds N:ℝ)*i^(2*N+1) := by
    unfold oddDen
    push_cast
    rw [div_pow,pow_succ (j:ℝ)]
    field_simp
  rw [← homogenize i hj] at he
  have hp := mul_pos (den_pos hj N) (show 0 < (j:ℝ) by positivity)
  apply le_of_mul_le_mul_right _ hp
  apply le_trans _ he
  have hh := mul_le_mul_of_nonneg_right ht (mul_nonneg precision_pos.le hp.le)
  linear_combination hh + 4*(precision:ℝ)*hu

/-- Exact check of one interval for a positive number scaled between one
and three. The two log arguments can be distinct. -/
def rangeCheck (a b c L U : ℕ) :=
  decide (0 < b) && decide (b ≤ a) && decide (a ≤ c) && decide (c ≤ 3*b) &&
    logLow (a-b) (a+b) 18 L && logHigh (c-b) (c+b) 18 U

private theorem mobius {a b : ℕ} (hb : 0 < b) (ha : b ≤ a) :
    (1+((a-b:ℕ):ℝ)/(a+b))/(1-((a-b:ℕ):ℝ)/(a+b)) = (a:ℝ)/b := by
  rw [Nat.cast_sub ha]
  have hp : 0 < (a:ℝ)+b := by positivity
  have ht : 1-((a:ℝ)-b)/(a+b) = (2*b:ℝ)/(a+b) := by field_simp; ring
  rw [ht]
  field_simp
  ring

/-- The natural-number checks bound the real logarithm of every
number in the indicated interval after multiplication by the scale. -/
theorem range_valid (h : rangeCheck i j k L U = true)
    (hx : x ∈ Set.Icc ((i:ℝ)/j) ((k:ℝ)/j)) :
    (Box.mk L U).Has ((precision:ℝ)*log x) := by
  simp only [rangeCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hb,ha⟩,hc⟩,hd⟩,hl⟩,hu⟩ := h
  have h₁ := lower_eval (by omega : 0 < i+j) (by omega : 2*(i-j) ≤ i+j) hl
  have h₂ := upper_eval (by omega : 0 < k+j) (by omega : 2*(k-j) ≤ k+j) hu
  rw [Nat.cast_add,mobius hb ha] at h₁
  rw [Nat.cast_add,mobius hb (ha.trans hc)] at h₂
  have hp : 0 < (i:ℝ)/j := div_pos (Nat.cast_pos.mpr (hb.trans_le ha)) (by positivity)
  simp only [Box.Has,Int.cast_natCast]
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left (log_le_log hp hx.1) precision_pos.le),
    (mul_le_mul_of_nonneg_left (log_le_log (hp.trans_le hx.1) hx.2) precision_pos.le).trans h₂⟩

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
