/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sum of one-bit drivers in the weight basis

The proof first sums actual bit flips, then identifies the spin
matrix previously used in the reduced spectral proof.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.WeightSector

open Annealing Barrier Finset Matrix Real
variable {n : ℕ}

/-- Sum of all single-coordinate Pauli X actions in the bit basis. -/
def transverse (n : ℕ) : Matrix (Bits n) (Bits n) ℝ :=
  Matrix.of fun z y => ∑ i : Fin n, if y=Annealing.flip i z then 1 else 0

/-- Unit-strength driver on the full bit space. -/
def driver (n : ℕ) : Matrix (Bits n) (Bits n) ℝ :=
  ((n:ℝ)/2) • (1 : Matrix (Bits n) (Bits n) ℝ)-(1/2:ℝ) • transverse n

/-- Each coordinate flip gives one term, including all multiplicities. -/
theorem transverse_apply (v : Bits n → ℝ) (z : Bits n) :
    (transverse n *ᵥ v) z = ∑ i, v (Annealing.flip i z) := by
  simp only [mulVec,dotProduct,transverse,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (Annealing.flip i z) (mem_univ _)]
  · simp
  · intro y _ hy
    simp [hy]

/-- The sum of the physical flips acts by the two adjacent layer
counts on a function of weight. -/
theorem layer_action (f : ℕ → ℝ) (z : Bits n) :
    ∑ i, f (hammingWeight (Annealing.flip i z)) =
      (hammingWeight z:ℝ)*f (hammingWeight z-1)+
      ((n:ℝ)-hammingWeight z)*f (hammingWeight z+1) := by
  have h (i : Fin n) : f (hammingWeight (Annealing.flip i z)) =
      (bitToNat (z i):ℝ)*f (hammingWeight z-1)+
      (1-(bitToNat (z i):ℝ))*f (hammingWeight z+1) := by
    have h := flip_weight i z
    cases hi : z i with
    | false =>
      simp [bitToNat,hi] at h
      simp [bitToNat,h]
    | true =>
      simp [bitToNat,hi] at h
      simp [bitToNat,show hammingWeight (Annealing.flip i z) = hammingWeight z-1 by omega]
  simp only [h,sum_add_distrib,← sum_mul,active,inactive]

private theorem reduced_action (n : ℕ) (f : ℕ → ℝ) :
    unitDriver n *ᵥ QuantumSpike.dress n (1/2) f =
      QuantumSpike.dress n (1/2) (QuantumSpike.generator n (1/2) f) := by
  have he := QuantumSpike.transform zero_lt_one (Set.left_mem_Ico.mpr zero_lt_one) n f
  have hu : QuantumSpike.scale 1 0 = 1 := by norm_num [QuantumSpike.scale]
  have hb : QuantumSpike.bias 1 0 = 1/2 := by rw [QuantumSpike.bias,hu]; norm_num
  have hz : QuantumSpike.offset n 1 0 = 0 := by rw [QuantumSpike.offset,hu,hb]; ring
  have h (w : ℕ) : QuantumSpike.operator n 1 0 f w = QuantumSpike.generator n (1/2) f w := by
    simp [QuantumSpike.operator,hu,hb,hz,QuantumSpike.wall]
  rw [show spikeField n 1 0 = unitDriver n by simp [spikeField],hb,funext h] at he
  exact he

/-- The physical driver preserves the normalized weight embedding
and has the stated reduced spin matrix there. -/
theorem driver_action (v : Fin (n+1) → ℝ) :
    driver n *ᵥ (basis n *ᵥ v) = basis n *ᵥ (unitDriver n *ᵥ v) := by
  obtain ⟨f,rfl⟩ := QuantumSpike.represent
    (show (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 by constructor <;> norm_num) v
  funext z
  rw [driver,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,reduced_action]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,transverse_apply,uniform_dress,← mul_sum,
    layer_action,QuantumSpike.generator]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.WeightSector
