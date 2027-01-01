/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The uniform input really is a ground state of the full initial field
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open LinearEvolution WeightSector Annealing
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open BushGap (ket ket_unit)
open scoped Matrix.Norms.L2Operator

private theorem correlation (x : Bits n → ℝ) (hx : ∑ z, x z^2 = 1) (i : Fin n) :
    |∑ z, x z*x (Annealing.flip i z)| ≤ 1 := by
  have h : ∑ z, x (Annealing.flip i z)^2 = 1 :=
    (Equiv.sum_comp (flipPerm i) (fun z => x z^2)).trans hx
  have hh (z : Bits n) : |x z*x (Annealing.flip i z)| ≤
      ((x z)^2+(x (Annealing.flip i z))^2)/2 := by
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg (x z+x (Annealing.flip i z))]
    · linarith only [sq_nonneg (x z-x (Annealing.flip i z))]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => hh z)).trans_eq ?_
  rw [← sum_div,sum_add_distrib,h,hx]
  norm_num

private theorem field_range (x : Bits n → ℝ) (hx : ∑ z, x z^2 = 1) :
    mean x (driver n) ∈ Set.Icc (0:ℝ) n := by
  have hu : |mean x (transverse n)| ≤ n := by
    simp only [mean,transverse_apply,mul_sum]
    rw [sum_comm]
    refine ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => correlation x hx i)).trans_eq ?_
    simp
  have hi : mean x 1 = 1 := by simpa only [mean,one_mulVec,sq] using hx
  rw [driver,sub_eq_add_neg,← neg_one_smul ℝ ((1/2:ℝ) • transverse n),mean_add,
    mean_smul,mean_smul,mean_smul,hi]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]

private theorem initial_energy (q n : ℕ) : groundEnergy (Hamiltonian q n 0) = 0 := by
  let d : ℝ := Nat.choose (n-1) 2
  have hd : 0 ≤ d := by unfold d; positivity
  have hm : matrix q n 0 = d • driver n := by simp [matrix,full,d]
  have hh := symmetric q n 0
  rw [hm] at hh
  rw [Hamiltonian,hm]
  apply energy_zero hh (b := d*n) _ (v := fun _ => (1:ℝ))
  · exact fun he => one_ne_zero (congrFun he (fun _ => false))
  · rw [smul_mulVec]
    have hz : driver n *ᵥ (fun _ => (1:ℝ)) = 0 := by
      funext z
      rw [driver,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
      simp [transverse_apply]
      ring
    rw [hz,smul_zero]
  · intro x hx
    rw [mean_smul]
    exact ⟨mul_nonneg hd (field_range x hx).1,
      mul_le_mul_of_nonneg_left (field_range x hx).2 hd⟩

/-- Zero initial energy and the exact initial eigenvector of the full matrix. -/
theorem starts (q n : ℕ) : InGround q n 0 (uniform n) := by
  rw [InGround,initial_energy,Complex.ofReal_zero,zero_smul,← initial_eq]
  have ha := DFunLike.congr_fun (intertwine q n 0) (QuantumSpike.initial n)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at ha
  rw [ha,generator,symH]
  simp [spinH0,lift_scale,QuantumSpike.initial_zero]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
