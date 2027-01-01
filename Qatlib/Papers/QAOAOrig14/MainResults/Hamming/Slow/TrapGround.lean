/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two actual trial bounds on the auxiliary ground energy
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


/-- Variational upper bound on the true complex ground energy using
any normalized real trial vector. -/
theorem ground_compare {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (ha : A.IsHermitian)
    (v : ι → ℝ) (hv : ∑ i, v i^2 = 1) : groundEnergy (lift A) ≤ mean v A := by
  have he (i : ι) : groundEnergy (lift A) ≤ ha.eigenvalues i := by
    apply (ground_isLeast (lift_self ha)).2
    rw [lift_spectrum,ha.spectrum_real_eq_range_eigenvalues]
    exact ⟨i,rfl⟩
  rw [coefficients_energy ha]
  refine le_trans (le_of_eq ?_) (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (he i) (sq_nonneg (coefficients ha v i)))
  rw [← sum_mul,coefficients_norm,hv,one_mul]

private theorem half_mean (n : ℕ) (s : ℝ) :
    mean (QuantumSpike.base n (1/2)) (well n s) =
      s*(trial 3 n + QuantumSpike.average n (1/2) (penalty n)) := by
  let v := QuantumSpike.base n (1/2)
  have h : mean v (spinH0 n) = 0 := by
    rw [spinH0,mean_smul,mean,(show unitDriver n *ᵥ v = 0 from (QuantumSpike.initial_mode n).2)]
    simp
  have hp : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hb : QuantumSpike.average n (1/2) (cost13 3 n) = trial 3 n :=
    cost_average n 3 (1/2)
  change mean v (well n s) = _
  rw [well,mean_add,mean_smul,mean_smul,h,mul_zero,zero_add,rightCost,mean_diag]
  simp only [mul_add,sum_add_distrib]
  rw [← hb,← coherent hp n (cost13 3 n),← coherent hp n (penalty n)]
  unfold v
  simp only [mul_comm]

/-- The auxiliary ground energy is at most one unit above
the energy of the original uniform trial throughout the path. -/
theorem well_ground (hr : Ready n δ) (hs : s ∈ Icc (0:ℝ) 1) :
    groundEnergy (aux n s) ≤ s*trial 3 n + 1 := by
  have he := ground_compare (well_self n s) _ (QuantumSpike.initial_mode n).1
  rw [half_mean] at he
  have hp : (1/2:ℝ) ∈ Ico (1/2:ℝ) 1 := by constructor <;> norm_num
  have hu := (penalty_mean hp n).trans hr.2.2
  unfold aux
  linarith only [he,mul_le_mul_of_nonneg_left hu hs.1,hs.2]

/-- At the right endpoint the all-ones layer is a valid trial
for the auxiliary problem. Its finite cost equals the one at n−1. -/
theorem right_trial (hn : 1 ≤ n) :
    cost13 3 n n = (n:ℝ)*pairs n/6 ∧
    cost13 3 n (n-1) = cost13 3 n n ∧ penalty n n = 0 := by
  rw [penalty,ite_eq_right (by omega : ¬ 7*n ≤ 3*n)]
  simp only [cost13,pairs,Nat.cast_sub hn,Nat.cast_one]
  constructor
  · ring
  · exact ⟨by ring,trivial⟩

/-- Uniform upper bound from the rightmost basis vector, with its
actual finite endpoint energy. -/
theorem near_terminal (hn : 4 ≤ n) (hs : s ∈ Icc (0:ℝ) 1) :
    groundEnergy (aux n s) ≤ ((1-s)+1/6)*(n:ℝ)^3 := by
  let j := Fin.last n
  let v : Fin (n+1) → ℝ := Pi.single j 1
  have hv : ∑ i, (v i)^2 = 1 := by simp [v,Pi.single_apply]
  have he := ground_compare (well_self n s) v hv
  have hr := right_trial (by omega : 1 ≤ n)
  have hf : mean v (rightCost n) = (n:ℝ)*pairs n/6 := by
    simp [rightCost,mean_diag,v,Pi.single_apply,j,hr.1,hr.2.2]
  have hh : pairs n ≤ (n:ℝ)^2 := by
    unfold pairs
    linarith [show (4:ℝ) ≤ n by exact_mod_cast hn]
  rw [well,mean_add,mean_smul,mean_smul,hf] at he
  unfold aux well
  linarith only [he,
    mul_le_mul_of_nonneg_left (start_range hn v hv).2 (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ s*n from mul_nonneg hs.1 (Nat.cast_nonneg _)),
    mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ (n:ℝ)^3 by positivity)]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
