/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Leaves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Central leaf configurations for unrestricted cooling

To test the unqualified last sentence on p. 12, consider arbitrary prescribed
cooling without an equilibrium hypothesis. The root transition probabilities
near the middle of the leaf cube are between two powers of the bath rate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- Tail threshold parameter. The relative width is of order 1/s. -/
def width (s : ℕ) := 4 * (s+1)

/-- Integer unit for the two nearby exponents in the acceptance bounds. -/
def block (s n : ℕ) := n / (2*s+2)

/-- Both zeros and ones are below the upper tail threshold. -/
def central (s : ℕ) (z : Bits n) : Prop :=
  2 * width s * hammingWeight z < (width s + 1)*n ∧
  2 * width s * (n-hammingWeight z) < (width s + 1)*n

/-- For large n, rounding the block size down loses at most one block. -/
theorem block_range {s : ℕ} (hn : (2*s+2)^2 ≤ n) :
    (2*s+2) * block s n ≤ n ∧ n ≤ (2*s+3) * block s n := by
  have hd : 0 < 2*s+2 := by omega
  have hk : 2*s+2 ≤ block s n :=
    (Nat.le_div_iff_mul_le hd).mpr (by simpa only [pow_two] using hn)
  refine ⟨Nat.mul_div_le _ _,?_⟩
  have he := Nat.mod_add_div n (2*s+2)
  have hr := Nat.mod_lt n hd
  rw [show 2*s+3 = (2*s+2)+1 by omega,add_mul,one_mul]
  unfold block at *
  omega

/-- The smaller of the two exponents still grows linearly with n. -/
theorem block_linear {s : ℕ} (hs : 1 ≤ s) (hn : (2*s+2)^2 ≤ n) :
    n ≤ 5 * (s * block s n) := by
  rw [← mul_assoc]
  exact (block_range hn).2.trans (Nat.mul_le_mul_right _ (by omega))

private theorem central_upper {s w : ℕ} (hn : (2*s+2)^2 ≤ n)
    (h : 2 * width s * w < (width s + 1)*n) : 2*w < n + block s n := by
  have he : n ≤ width s * block s n :=
    (block_range hn).2.trans (Nat.mul_le_mul_right _ (by unfold width; omega))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (width s))
  rw [mul_left_comm,← mul_assoc,mul_add]
  rw [add_mul,one_mul] at h
  exact h.trans_le (add_le_add le_rfl he)

/-- In the central band the number of missing leaves exceeds the
root penalty, and the two exponents sandwich the actual uphill cost. -/
theorem central_range {s : ℕ} (hn : (2*s+2)^2 ≤ n) {z : Bits n} (hz : central s z) :
    s * block s n + 1 ≤ n-hammingWeight z ∧
      n-hammingWeight z ≤ (s+2) * block s n := by
  have h₀ := weight_le z
  have h₁ := central_upper hn hz.1
  have h₂ := central_upper hn hz.2
  have h₃ := (block_range hn).1
  have h₄ := (block_range hn).2
  rw [add_mul,mul_assoc] at h₃ h₄
  rw [add_mul]
  omega

/-- In this band an on root always flips off. -/
theorem down_central {s : ℕ} (hn : (2*s+2)^2 ≤ n) {z : Bits n} (hz : central s z)
    (b : Bath) : b.accept (energy (false,z) - energy (true,z)) = 1 := by
  apply b.down
  have he : (hammingWeight z:ℝ) + 1 ≤ n := by
    exact_mod_cast (show hammingWeight z + 1 ≤ n from by
      have := (central_range hn hz).1
      omega)
  simp only [energy,bushCost_false,bushCost_true]
  linarith

/-- On the off branch the count of missing leaves controls activation
of the root from both sides. -/
theorem up_central {s : ℕ} (hn : (2*s+2)^2 ≤ n) {z : Bits n} (hz : central s z)
    (b : Bath) : b.accept (energy (true,z) - energy (false,z)) ∈
      Set.Icc ((b.rate ^ block s n) ^ (s+2)) ((b.rate ^ block s n) ^ s) := by
  obtain ⟨hl,hu⟩ := central_range hn hz
  have he : energy (true,z) - energy (false,z) = ((n-hammingWeight z-1:ℕ):ℝ) := by
    simp only [energy,bushCost_true,bushCost_false]
    rw [Nat.cast_sub (by omega : 1 ≤ n-hammingWeight z),Nat.cast_sub (weight_le z),Nat.cast_one]
  rw [he,Bath.up,← pow_mul,← pow_mul,mul_comm (block s n) (s+2),mul_comm (block s n) s]
  exact ⟨pow_le_pow_of_le_one b.rate_bounds.1 b.rate_bounds.2 (by omega),
    pow_le_pow_of_le_one b.rate_bounds.1 b.rate_bounds.2 (by omega)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
