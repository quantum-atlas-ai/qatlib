/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Rapid
public import Qatlib.Papers.AdiabVsAnn02.MainResults.CubicBounds
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Ket
public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightDynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A norm bound for the actual cubic Hamiltonian of Eq. (20)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open LinearEvolution
open scoped Matrix.Norms.L2Operator

/-- Upper bound for the unscaled symmetric Hamiltonian on the path. -/
def sizeBound (q n : ℕ) := ((q:ℝ)+2)*(n:ℝ)^3

private theorem driver_bound (q : ℕ) (hn : 4 ≤ n) (x : Fin (n+1) → ℝ)
    (hx : ∑ i, (x i)^2 = 1) : mean x (spinH0 n) ∈ Set.Icc 0 (sizeBound q n) := by
  have h := QuantumSpike.driver_range x hx
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hc : (Nat.choose (n-1) 2:ℝ) ≤ (n:ℝ)^2 := by
    rw [Nat.cast_choose_two ℝ,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    nlinarith
  rw [spinH0,mean_smul]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) h.1,?_⟩
  have hu := mul_le_mul hc h.2 h.1 (sq_nonneg _)
  unfold sizeBound
  linarith only [hu,show 0 ≤ (q:ℝ)*(n:ℝ)^3 by positivity,show 0 ≤ (n:ℝ)^3 by positivity]

private theorem diagonal_bound (hq : 3 ≤ q) (hn : 4 ≤ n) (x : Fin (n+1) → ℝ)
    (hx : ∑ i, (x i)^2 = 1) : mean x (symHP q n) ∈ Set.Icc 0 (sizeBound q n) := by
  have h (i : Fin (n+1)) : cost13 q n i ∈ Set.Icc 0 (sizeBound q n) := by
    have hi := Nat.le_of_lt_succ i.isLt
    refine ⟨(show 0 ≤ (n:ℝ)^2*i.val/24 by positivity).trans (cubic_lower hn hq hi),?_⟩
    apply (cubic_upper q hi).trans
    have hu : (i.val:ℝ) ≤ n := by exact_mod_cast hi
    unfold sizeBound
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)
  rw [symHP,mean_diag]
  refine ⟨sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (h i).1,?_⟩
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i).2 (sq_nonneg (x i))).trans_eq ?_
  rw [← sum_mul,hx,one_mul]

/-- Operator norm estimate on all complex states, with no restriction
on the eigenvector compared to the trajectory. -/
theorem path_norm (hq : 3 ≤ q) (hn : 4 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖lift (symH q n s)‖ ≤ sizeBound q n := by
  apply norm_bound (symH_isHermitian q n s) (by unfold sizeBound; positivity)
  intro x hx
  have h₁ := driver_bound q hn x hx
  have h₂ := diagonal_bound hq hn x hx
  rw [symH,mean_add,mean_smul,mean_smul]
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) h₁.1)
    (mul_nonneg hs.1 h₂.1),?_⟩
  linarith only [mul_le_mul_of_nonneg_left h₁.2 (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left h₂.2 hs.1]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
