/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Trials
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Endpoint distributions across a cut above the central weight

At the starting point both root branches have the same uniform bit law,
which is invariant under complementing the ordinary bits. At the terminal
point all probability is at the final on-branch vertex.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

/-- Uniform bit amplitudes in the reduced two-chain basis. -/
def uniform (n : ℕ) (z : Site n) := Real.sqrt (1/2) * state n (Real.pi/2) z.2

/-- Uniform input is normalized on the two actual branches. -/
theorem uniform_unit (n : ℕ) : ∑ z, uniform n z ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [uniform,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),← mul_sum,
    normalized,mul_one,Fin.sum_univ_two]
  norm_num

/-- The symmetric uniform input minimizes the full initial driver. -/
theorem uniform_ground (n : ℕ) (hd : 0 ≤ d) : Ground (bushHLam n d 0) (uniform n) := by
  rw [show bushHLam n d 0 = bushH0Lam n d by simp [bushHLam]]
  refine ⟨uniform_unit n,fun x _ => ?_⟩
  have hu (a : Fin 2) :
      branch (uniform n) a = Real.sqrt (1/2) • state n (Real.pi/2) := rfl
  refine le_trans ?_ (driver_nonneg hd x)
  rw [driver_mean,hu,hu,Inertia.scale_mean,unit_mean]
  simp [uniform,Real.sin_pi_div_two]

/-- Complementing every ordinary bit leaves the initial amplitudes invariant. -/
theorem uniform_flip (a : Fin 2) (i : Fin (n+1)) :
    uniform n (a,i.rev) = uniform n (a,i) := by
  have hi := Fin.rev_add_cast i
  have hr : i.rev.val = n-i.val := by omega
  have hu : i.val ≤ n := by omega
  simp only [uniform,state,amplitude,hr,Nat.choose_symm hu,Nat.sub_sub_self hu,
    show Real.pi/2/2 = Real.pi/4 by ring,Real.sin_pi_div_four,Real.cos_pi_div_four]
  ring

/-- Mass weakly to the left of a fixed weight minus the right mass. -/
def diff (k : ℕ) (v : Site n → ℝ) :=
  ∑ z, if z.2.val ≤ k then (v z)^2 else -((v z)^2)

/-- The input has at least half its mass on the left for every cut
at or above the middle layer. -/
theorem uniform_side {k : ℕ} (hk : n ≤ 2*k) : 0 ≤ diff k (uniform n) := by
  rw [diff,Fintype.sum_prod_type]
  refine sum_nonneg fun a _ => ?_
  let F (i : Fin (n+1)) := if i.val ≤ k then (uniform n (a,i))^2 else -((uniform n (a,i))^2)
  have h (i : Fin (n+1)) : 0 ≤ F i + F i.rev := by
    have he := Fin.rev_add_cast i
    simp only [F,uniform_flip]
    split <;> split
    · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    · simp
    · simp
    · omega
  have hh := sum_nonneg (s := univ) fun i _ => h i
  have hr : (∑ i : Fin (n+1), F i.rev) = ∑ i, F i := Equiv.sum_comp Fin.revPerm F
  rw [sum_add_distrib,hr] at hh
  change 0 ≤ ∑ i, F i
  linarith

/-- The terminal state lies strictly to the right of every interior cut. -/
theorem finish_side {k : ℕ} (hk : k < n) : diff k (finish n) = -1 := by
  rw [diff,sum_eq_single_of_mem (target n) (mem_univ _)]
  · simp [target,finish,not_le.mpr hk]
  · intro z _ hz
    simp [finish,hz]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
