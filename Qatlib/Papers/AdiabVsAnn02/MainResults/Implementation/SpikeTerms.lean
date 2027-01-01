/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeCold
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Step
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full interaction order and the false minimum of the spike in Eq. (32)

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Finset Annealing
variable {n m : ℕ}

namespace SpikeTerms

/-- The full parity coefficient before normalization by the size of the cube. -/
def parity (f : Bits n → ℝ) := ∑ z, (-1:ℝ)^hammingWeight z*f z

private theorem reversed (i : Fin n) (z : Bits n) :
    (-1:ℝ)^hammingWeight (Annealing.flip i z) = -(-1:ℝ)^hammingWeight z := by
  have ht := flip_weight i z
  cases h : z i <;> simp [h,bitToNat] at ht
  · rw [ht,pow_succ,mul_neg_one]
  rw [← ht,pow_succ,mul_neg_one,neg_neg]

/-- If one bit is absent, its two values cancel in the parity coefficient. -/
theorem missing {f : Bits n → ℝ} (i : Fin n) (h : ∀ z, f (Annealing.flip i z) = f z) :
    parity f = 0 := by
  have e : parity f = -parity f := by
    unfold parity
    rw [← sum_neg_distrib]
    refine (Equiv.sum_comp (flipPerm i) (fun z => (-1:ℝ)^hammingWeight z*f z)).symm.trans ?_
    apply sum_congr rfl
    intro z _
    change (-1:ℝ)^hammingWeight (Annealing.flip i z)*f (Annealing.flip i z) = _
    rw [h,reversed,neg_mul]
  linarith only [e]

private theorem linear (hm : 0 < m) :
    parity (fun z : Bits (4*m) => (hammingWeight z:ℝ)) = 0 := by
  unfold parity
  simp_rw [← Barrier.active,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  obtain ⟨j,hj⟩ : ∃ j : Fin (4*m), i ≠ j := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,fun e => by simpa [h] using congrArg Fin.val e⟩
    exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e)⟩
  exact missing (f := fun z => (bitToNat (z i):ℝ)) j (by intro z; rw [flip_else hj])

/-- The spike contributes its height times the size of the quarter-weight layer,
with the sign prescribed by its parity. -/
theorem coefficient (hm : 0 < m) :
    parity (Spike.energy (m := m)) = (-1:ℝ)^m*(3*m)*Barrier.size (4*m) m := by
  nth_rw 1 [← sub_zero (parity _),← linear hm]
  unfold parity Barrier.size
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases h : hammingWeight z = m
  · rw [Spike.energy,Barrier.mark,ite_eq_left h,h,spikeCost_four_mul]
    simp only [h]
    push_cast
    ring
  rw [Spike.energy,Barrier.mark,ite_eq_right h,spikeCost_off _ _ (by omega)]
  ring

/-- Every finite exact decomposition of Eq. (32) into real functions of the
bits contains a term depending essentially on every bit, even if the supports
and the number of terms may depend on the instance. -/
theorem full_support (hm : 0 < m) {ι : Type*} (s : Finset ι) (f : ι → Bits (4*m) → ℝ)
    (h : ∀ z, Spike.energy z = ∑ t ∈ s, f t z) :
    ∃ t ∈ s, ∀ i, ∃ z, f t (Annealing.flip i z) ≠ f t z := by
  by_contra! hn
  have he : parity (Spike.energy (m := m)) = 0 := by
    unfold parity
    simp_rw [h,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro t ht
    obtain ⟨i,hi⟩ := hn t ht
    exact missing i hi
  rw [coefficient hm] at he
  have ht := Barrier.size_pos (show m ≤ 4*m by omega)
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num)) (by positivity)) ht.ne') he

/-- Every string immediately above the spike is a strict local minimum
under single-bit flips, with energy strictly above the all-zero string. -/
theorem false_minimum (hm : 0 < m) :
    (∃ z : Bits (4*m), hammingWeight z = m+1) ∧
    ∀ z : Bits (4*m), hammingWeight z = m+1 →
      Spike.energy (m := m) (fun _ => false) < Spike.energy z ∧
      ∀ i, Spike.energy z < Spike.energy (Annealing.flip i z) := by
  refine ⟨Thermal.exists_string (by omega),?_⟩
  intro z hz
  have he : Spike.energy z = ((m+1:ℕ):ℝ) := by
    rw [Spike.energy,hz,spikeCost_four_mul_succ]
  constructor
  · have ho : Spike.energy (m := m) (fun _ => false) = 0 :=
      (Spike.goal_iff hm _).mp (by simp [Spike.goal,hammingWeight,bitToNat])
    rw [he,ho]
    positivity
  intro i
  have hw := flip_weight i z
  rw [he,Spike.energy]
  cases h : z i <;> simp [h,bitToNat,hz] at hw
  · rw [spikeCost_off _ _ (by omega)]
    exact_mod_cast (by omega : m+1 < hammingWeight (Annealing.flip i z))
  rw [show hammingWeight (Annealing.flip i z) = m by omega,spikeCost_four_mul]
  exact_mod_cast (by omega : m+1 < 4*m)

end SpikeTerms

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
