/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieEvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# True and reference Boltzmann weights

The true finite energy is never larger than the descending line.
The excess mass can be bounded by a low-weight count when hot
and by the Boltzmann factors of a rising line when cold.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

open Finset Real
variable {n : ℕ}

/-- A Boltzmann weight for a cost with minimum zero. At zero
temperature the ground set has unit unnormalized weights. -/
def thermal : Bath → ℝ → ℝ
  | .finite β _, E => exp (-β*E)
  | .frozen, E => if E=0 then 1 else 0

/-- The linear reference weight on the original bit string. -/
def base (b : Bath) (z : Bits n) := b.rate^hammingWeight (reverseBits z)

/-- The additional Boltzmann mass produced by the modification near
the left endpoint. -/
def excess (b : Bath) (z : Bits n) := thermal b (energy z)-base b z

/-- The actual energies are nonnegative. -/
theorem energy_nonneg (hn : 0 < n) (z : Bits n) : 0 ≤ energy z := by
  rcases cost_cases hn (hammingWeight z) with h|h
  · rw [energy,h]
    exact sub_nonneg.mpr (by exact_mod_cast weight_le z)
  · unfold energy
    exact le_trans (by positivity) h.2

private theorem decreasing (b : Bath) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    thermal b y ≤ thermal b x := by
  cases b with
  | finite β hβ =>
    rw [thermal,thermal]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hβ))
  | frozen =>
    rw [thermal,thermal]
    split
    · rename_i he
      rw [ite_eq_left (by linarith : x=0)]
    · split <;> norm_num

private theorem natural (b : Bath) (k : ℕ) : thermal b k = b.rate^k := by
  cases b with
  | finite β _ => rw [thermal,Bath.rate,mul_comm,exp_nat_mul]
  | frozen =>
    cases k with
    | zero => simp [thermal,Bath.rate]
    | succ k =>
      simp [thermal,Bath.rate]
      exact (by positivity : (0:ℝ) < k+1).ne'

private theorem base_eq (b : Bath) (z : Bits n) :
    base b z = thermal b ((n:ℝ)-hammingWeight z) := by
  rw [base,← natural,reverse_weight]

/-- The modification only increases the unnormalized weights. -/
theorem excess_nonneg (hn : 0 < n) (b : Bath) (z : Bits n) : 0 ≤ excess b z := by
  rw [excess,base_eq]
  exact sub_nonneg.mpr (decreasing _ (energy_nonneg hn z) (min_le_left _ _))

/-- At sufficiently high temperatures we only need the number of
strings where the weight could change. -/
theorem excess_tilt (hn : 0 < n) (b : Bath) (z : Bits n) :
    excess b z ≤ tilt n (hammingWeight z) := by
  rcases cost_cases hn (hammingWeight z) with h|h
  · rw [excess,energy,h,base_eq,sub_self]
    exact (tilt_pos _ _).le
  · apply le_trans _ (tilt_low (by omega))
    have he := decreasing b (le_refl 0) (energy_nonneg hn z)
    rw [show thermal b 0 = 1 by cases b <;> simp [thermal]] at he
    exact (sub_le_self _ (pow_nonneg b.rate_bounds.1 _)).trans he

/-- The actual energy in the exceptional strip, when changed, is
at least one plus seven times the number of ones. -/
theorem excess_power (hn : 0 < n) (b : Bath) (z : Bits n) :
    excess b z ≤ b.rate*(b.rate^7)^hammingWeight z := by
  have hb := b.rate_bounds.1
  rcases cost_cases hn (hammingWeight z) with h|h
  · rw [excess,energy,h,base_eq,sub_self]
    positivity
  · have he : ((1+7*hammingWeight z:ℕ):ℝ) ≤ energy z := by
      unfold energy
      push_cast
      exact h.2
    have hu := decreasing b (Nat.cast_nonneg _) he
    rw [natural,pow_add,pow_one,pow_mul] at hu
    exact (sub_le_self _ (pow_nonneg b.rate_bounds.1 _)).trans hu

/-- Sum over all strings, with the weight referring to ones. -/
theorem power_sum (n : ℕ) (r : ℝ) :
    ∑ z : Bits n, r^hammingWeight z = (1+r)^n := by
  have h (z : Bits n) : r^hammingWeight z = ∏ i, r^bitToNat (z i) :=
    (prod_pow_eq_pow_sum _ _ _).symm
  simp only [h]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun b => r^bitToNat b)]
  simp [bitToNat,add_comm]

/-- The exact linear partition function. -/
theorem base_sum (n : ℕ) (b : Bath) :
    ∑ z : Bits n, base b z = (1+b.rate)^n :=
  (Equiv.sum_comp (reversePerm n) (fun z => b.rate^hammingWeight z)).trans
    (power_sum n b.rate)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
