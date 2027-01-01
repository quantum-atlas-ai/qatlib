/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Cost
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Concentration of the initial Hamming weight

The product input is concentrated around n/2. Its spin sum has
second moment n. A direct finite sum over the labels outside a
fixed relative window gives a tail of order 1/n.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow

open Qatlib.Papers.AdiabVsAnn02.MainResults (hammingWeight bitToNat)
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Hyper (spin)

variable {n : ℕ}

/-- Twice the signed deviation from the input center n/2. -/
def deviation (x : Fin n → Bool) := (n:ℝ) - 2*hammingWeight x

/-- Labels whose normalized weight deviates from one half by at least ε/2. -/
def outside (n : ℕ) (ε : ℝ) :=
  Finset.univ.filter fun x : Fin n → Bool => ε*n ≤ |deviation x|

/-- The signed deviation equals the sum of the individual spins. -/
theorem deviation_eq (x : Fin n → Bool) : deviation x = ∑ i, spin (x i) := by
  have he (b : Bool) : spin b = 1 - 2 * (bitToNat b : ℝ) := by
    cases b <;> norm_num [bitToNat,spin]
  simp only [deviation,hammingWeight,Nat.cast_sum,he,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp

/-- The exact second moment of this deviation in the uniform state. -/
theorem input_moment (n : ℕ) :
    ∑ x : Fin n → Bool, ‖plus (Fin n) x‖ ^ 2 * deviation x ^ 2 = n := by
  simp only [deviation_eq]
  simpa only [average,Finset.card_univ,Fintype.card_fin] using
    second_moment (Finset.univ : Finset (Fin n))

/-- Initial mass outside the central window. -/
theorem input_tail (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∑ x ∈ outside n ε, ‖plus (Fin n) x‖^2 ≤ 1/(ε^2*n) := by
  have he : 1/(ε^2*n) = (n:ℝ)/(ε*n)^2 := by field_simp
  rw [he,le_div_iff₀ (by positivity),Finset.sum_mul]
  refine le_trans ?_ (input_moment n).le
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun x : Fin n → Bool => ‖plus (Fin n) x‖ ^ 2 * deviation x ^ 2)
    (Finset.subset_univ (outside n ε)) (fun _ _ _ => by positivity)
  apply le_trans _ hs
  exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr ((abs_of_nonneg (show 0 ≤ ε*n by positivity)).le.trans (Finset.mem_filter.mp hx).2))
    (sq_nonneg _)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow
