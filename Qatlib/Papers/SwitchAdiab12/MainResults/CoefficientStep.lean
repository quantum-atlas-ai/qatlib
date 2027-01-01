/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.DiagonalBound
public import Qatlib.Papers.SwitchAdiab12.MainResults.HamiltonianBound

@[expose] public section

/-!
# Closing the Gevrey induction with fixed constants

The estimates for the differentiated forms of (II.2a) and (II.2b) in
[ElgartHagedorn2012SwitchAdiab] fit into one majorant. The three smallest
orders are handled before using the uniform geometric sum.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Majorant

open Finset Weights

private theorem zero_cost {α ρ g : ℝ} (hα : 1 ≤ α) (hρ : 0 < ρ)
    (hg : 0 < g) (hg1 : g ≤ 1) (k : ℕ) (hk : 2 ≤ k) :
    cost α ρ g 0 k ≤ 5 / 8 * bound α ρ g 0 k := by
  rcases hk.eq_or_lt with rfl | hk
  · have h := finite_cost hα hρ hg hg1 0 2
    norm_num [sum_range_succ] at h
    exact h
  · refine (cost_le hα hρ hg hg1 0 k (by omega)).trans
      (mul_le_mul_of_nonneg_right ?_ (bound_pos α hρ hg _ _).le)
    have hi : 3 ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
    simp only [mul_zero, Nat.add_zero]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

/-- For the spectral projection, the differentiated projection and commutator
equations close the estimate at every positive derivative order k. -/
theorem projection_step {α ρ g : ℝ} (hα : 1 ≤ α) (hρ : 0 < ρ)
    (hg : 0 < g) (hg1 : g ≤ 1) (k : ℕ) (hk : 1 ≤ k) :
    diagonal (bound α ρ g) 0 k + cost α ρ g 0 k ≤ bound α ρ g 0 k := by
  rcases hk.eq_or_lt with rfl | hk
  · have h := finite_cost hα hρ hg hg1 0 1
    norm_num [sum_range_succ] at h
    simpa [diagonal, sum_range_succ] using h
  · linarith [diagonal_le hα hρ hg 0 k (by omega), zero_cost hα hρ hg hg1 k hk]

private theorem prev_le {α ρ g : ℝ} (hα : 1 ≤ α) (hρ : 2 ≤ ρ) (hg : 0 < g)
    (n k : ℕ) (d : ℝ) (hd : 0 < d) (h : d ≤ (↑(k + 3 * (n + 1) : ℕ) : ℝ)) :
    g⁻¹ * bound α ρ g n (k + 1) ≤ 121 / (4 * d ^ 4) * bound α ρ g (n + 1) k := by
  refine (predecessor hα hρ hg n k).trans
    (mul_le_mul_of_nonneg_right ?_ (bound_pos α (by linarith) hg _ _).le)
  gcongr

/-- For every positive coefficient order n+1, the diagonal products, differentiated
Hamiltonian, and predecessor derivative together fit the majorant at all k.
The radius is at least two and the gap belongs to (0,1]. -/
theorem coefficient_step {α ρ g : ℝ} (hα : 1 ≤ α) (hρ : 2 ≤ ρ) (hg : 0 < g)
    (hg1 : g ≤ 1) (n k : ℕ) :
    diagonal (bound α ρ g) (n + 1) k + cost α ρ g (n + 1) k +
        g⁻¹ * bound α ρ g n (k + 1) ≤ bound α ρ g (n + 1) k := by
  have hp : 0 < ρ := by linarith
  have h₁ := diagonal_le hα hp hg (n + 1) k (by omega)
  have h₂ := bound_pos α hp hg (n + 1) k
  by_cases hk : k = 0
  · subst k
    have h₃ := prev_le hα hρ hg n 0 3 (by norm_num)
      (by exact_mod_cast (show 3 ≤ 0 + 3 * (n + 1) by omega))
    rw [show cost α ρ g (n + 1) 0 = 0 by simp [cost]]
    linarith
  · have hd : 4 ≤ (↑(k + 3 * (n + 1) : ℕ) : ℝ) :=
      by exact_mod_cast (show 4 ≤ k + 3 * (n + 1) by omega)
    have h₃ := prev_le hα hρ hg n k 4 (by norm_num) hd
    have h₄ : cost α ρ g (n + 1) k ≤ 3 / 8 * bound α ρ g (n + 1) k := by
      refine (cost_le hα hp hg hg1 (n + 1) k (by omega)).trans
        (mul_le_mul_of_nonneg_right ?_ h₂.le)
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith

end Qatlib.Papers.SwitchAdiab12.MainResults.Majorant
