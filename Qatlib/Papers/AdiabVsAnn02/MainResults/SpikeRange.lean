/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeFieldLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Range of both endpoint energies and the initial ground state

The uniform driver and the spike problem both have energy at most
n in their natural units. The chosen initial amplitudes have the
squared magnitudes of the uniform bit distribution.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Finset Coherent Set Matrix
variable {n : ℕ}

private theorem half : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num

private theorem form_upper (n : ℕ) (f : ℕ → ℝ) :
    form n (1/2) f ≤ n*average n (1/2) (fun w => (f w)^2) := by
  cases n with
  | zero => simp [form]
  | succ n =>
    rw [form,condition n (1/2) (fun w => f w^2),Nat.add_sub_cancel,Nat.cast_succ]
    have hh : average n (1/2) (fun w => (f (w+1)-f w)^2) ≤
        2*average n (1/2) (fun w => f w^2)+2*average n (1/2) (fun w => f (w+1)^2) := by
      simp only [average,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      have hp := mass_pos half (Nat.le_of_lt_succ (mem_range.mp hi))
      linarith only [mul_nonneg hp.le (sq_nonneg (f i+f (i+1)))]
    linarith only [mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (n:ℝ)+1 by positivity)]

/-- The unit transverse driver is positive, with all normalized
energies at most n. -/
theorem driver_range (v : Fin (n+1) → ℝ) (hv : ∑ i, v i^2 = 1) :
    mean v (unitDriver n) ∈ Icc (0:ℝ) n := by
  obtain ⟨f,rfl⟩ := represent half v
  rw [norm half] at hv
  have hh := energy zero_lt_one (left_mem_Ico.mpr zero_lt_one) n f
  have he : spikeField n 1 0 = unitDriver n := by simp [spikeField]
  have hu : scale 1 0 = 1 := by norm_num [scale]
  have hb : bias 1 0 = 1/2 := by rw [bias,hu]; norm_num
  have hz : offset n 1 0 = 0 := by rw [offset,hu,hb]; ring
  have hw : wall n 0 (n/4) = 0 := by simp [wall]
  rw [he,hu,hb,hz,hw] at hh
  have hm := poincare half n f
  have hn := form_upper n f
  rw [hv] at hn
  constructor
  · linarith only [hh,hm,mean_square half n f]
  · linarith only [hh,hn]

/-- The full spike cost has normalized energies in the same
interval as the unit driver. -/
theorem problem_range (v : Fin (n+1) → ℝ) (hv : ∑ i, v i^2 = 1) :
    mean v (spikeHP n) ∈ Icc (0:ℝ) n := by
  have h (i : Fin (n+1)) : spikeCost n i.val ∈ Icc (0:ℝ) n := by
    unfold spikeCost
    split
    · exact ⟨Nat.cast_nonneg _,le_rfl⟩
    · exact ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.le_of_lt_succ i.isLt⟩
  rw [spikeHP,mean_diag]
  refine ⟨sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (h i).1,?_⟩
  apply (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (h i).2
    (sq_nonneg (v i)))).trans_eq
  rw [← sum_mul,hv,one_mul]

/-- The positive square roots of the fair binomial law form
a normalized zero mode of the actual unit driver. -/
theorem initial_mode (n : ℕ) :
    (∑ i, base n (1/2) i^2) = 1 ∧ unitDriver n *ᵥ base n (1/2) = 0 := by
  constructor
  · rw [base,norm half]
    simpa only [average,one_pow,mul_one] using total n (1/2)
  · have hh := transform zero_lt_one (left_mem_Ico.mpr zero_lt_one) n (fun _ => 1)
    have hu : scale 1 0 = 1 := by norm_num [scale]
    have hb : bias 1 0 = 1/2 := by rw [bias,hu]; norm_num
    have hz : offset n 1 0 = 0 := by rw [offset,hu,hb]; ring
    rw [show spikeField n 1 0 = unitDriver n by simp [spikeField],hb] at hh
    rw [base,hh]
    funext i
    simp [dress,operator,generator,wall,hz]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
