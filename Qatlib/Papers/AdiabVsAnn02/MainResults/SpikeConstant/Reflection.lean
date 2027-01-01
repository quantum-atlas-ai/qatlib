/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeBinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A reflection inequality at resonant bias

The two weights m+i and m−1−i are equally distant from m−1/2.
The binomial probabilities at bias 1/4 are ordered in favor of the
upper weight. This comparison controls the missing linear component
in the resolvent estimate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike

/-- Interior probability parameter at resonance. -/
theorem quarter : (1/4:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num

private theorem adjacent {n i : ℕ} (hi : i < n) :
    3*((i:ℝ)+1) * mass n (1/4) (i+1) = (n-(i:ℝ)) * mass n (1/4) i := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ]
    linarith only [occupied n i (1/4),vacant (Nat.le_of_lt_succ hi) (1/4)]

private theorem start {m : ℕ} (hm : 0 < m) :
    mass (4*m) (1/4) (m-1) ≤ mass (4*m) (1/4) m := by
  have h := adjacent (show m-1 < 4*m by omega)
  rw [Nat.sub_add_cancel hm,Nat.cast_sub hm,Nat.cast_one] at h
  push_cast at h
  have hp := mass_pos quarter (show m-1 ≤ 4*m by omega)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3*m by positivity)
  linarith only [hp,h]

private theorem amplify {m i a b c d : ℝ}
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hh : i+1 ≤ m)
    (h : a ≤ b) (ha : 0 ≤ a)
    (hl : (3*m+i+2)*c = 3*(m-1-i)*a)
    (hu : 3*(m+i+1)*d = (3*m-i)*b) : c ≤ d := by
  have ht : 9*(m-1-i)*(m+i+1) ≤ (3*m-i)*(3*m+i+2) := by
    nlinarith only [hm,hi,sq_nonneg i]
  have h₁ := mul_le_mul_of_nonneg_right ht ha
  have h₂ := mul_le_mul_of_nonneg_left h
    (mul_nonneg (show 0 ≤ 3*m-i by linarith only [hh,hi]) (by positivity : 0 ≤ 3*m+i+2))
  apply le_of_mul_le_mul_left _ (show 0 < 3*(m+i+1)*(3*m+i+2) by positivity)
  linarith only [h₁,h₂,congrArg (fun q => 3*(m+i+1)*q) hl,
    congrArg (fun q => (3*m+i+2)*q) hu]

/-- Reflection about the half-integer one half below the mean increases
the probability of each layer on the lower side. -/
theorem reflected {m i : ℕ} (hi : i < m) :
    mass (4*m) (1/4) (m-1-i) ≤ mass (4*m) (1/4) (m+i) := by
  induction i with
  | zero => exact start hi
  | succ i ih =>
    have h₁ := adjacent (show m-1-(i+1) < 4*m by omega)
    have h₂ := adjacent (show m+i < 4*m by omega)
    rw [show m-1-(i+1)+1=m-1-i by omega,Nat.cast_sub (show i+1 ≤ m-1 by omega),
      Nat.cast_sub (show 1 ≤ m by omega)] at h₁
    push_cast at h₁ h₂
    rw [← Nat.add_assoc]
    apply amplify (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) i)
      (by exact_mod_cast hi.le) (ih (by omega)) (mass_pos quarter (by omega)).le
    · linarith only [h₁]
    · linarith only [h₂]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
