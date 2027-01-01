/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Ratios
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Variance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential lower estimate before the terminal regime

The ordinary spin factors along the off chain multiply to n factorial.
The existing chain growth estimate therefore costs only a constant to
the n-th power. At most one further root link is needed for any site.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Real

/-- Global ratio allowance for a forward segment and a final root edge. -/
def growth (n : ℕ) := 10*(n:ℝ)*(10*exp 1)^n

/-- The allowance covers a zero-length path. -/
theorem one_growth (hn : 1 ≤ n) : 1 ≤ growth n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he := one_le_exp_iff.mpr zero_le_one
  exact one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by linarith : (1:ℝ) ≤ 10*exp 1))

/-- Compare the ground amplitude at an arbitrary vertex to one on
the off chain at any smaller or equal weight. -/
theorem along (hn : 1 ≤ n) {x : Site n → ℝ} (hx : ∀ z, 0 < x z)
    (hl : ∀ i : Fin n, edge n i.val * x (1,i.succ) ≤ 10*n*x (1,i.castSucc))
    (hr : ∀ i, x (0,i) ≤ 10*n*x (1,i)) (z : Site n) (j : Fin (n+1)) (hj : j ≤ z.2) :
    x z ≤ growth n * x (1,j) := by
  have hc := chain_growth (x := branch x 1) (by norm_num : (1:ℝ) ≤ 10)
    (fun i => hx (1,i)) hl j z.2 hj
  have he : x z ≤ 10*n*x (1,z.2) := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    rcases z with ⟨a,i⟩
    fin_cases a
    · exact hr i
    · exact le_mul_of_one_le_left (hx _).le (by linarith)
  rw [growth,mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hc (by positivity))

/-- The selected directed edges suffice for a product lower bound
on the gap of the unscaled Hamiltonian. -/
theorem interior_product (hn : 1 ≤ n) (hd : 0 < d) (hu : strength n d ∈ Set.Icc (1:ℝ) n)
    (hs : s ∈ Set.Ico (0:ℝ) 1) (ht : 1/8 ≤ drive s*n) :
    1 ≤ 2*((n:ℝ)+1)^3 * ((growth n)^2 * (80*n^2) * (2*bushLamGapAt n d s)) := by
  obtain ⟨x,y,hx,hg,he,hy,ho,hgap⟩ := pair n hd hs
  have hE := energy_nonneg hd.le ⟨hs.1,hs.2.le⟩ x
  have hl := leaf_bounds hd hs.2 ht hu.2 hx he hE
  have hr := root_bounds hd hs.2 ht hu hx he hE
  have hw := along hn hx (fun i => (hl i).1) (fun i => (hr i).1)
  have h₀ : 0 ≤ mean y (bushHLam n d s) - mean x (bushHLam n d s) :=
    sub_nonneg.mpr (hg.2 _ hy)
  have ha := bushHLam_isHermitian n d s
  have hf := off_sign n hd.le hs.2.le
  rw [← hgap]
  refine variance hx hg.1 hy ho (by positivity) ?_ ?_
  · intro z i hi
    exact increment ha hf hx he hy (by positivity) (hl i).2 (hw z _ hi)
  · intro j
    exact increment ha hf hx he hy (by positivity) (hr j).2
      (le_mul_of_one_le_left (hx (0,j)).le (one_growth hn))

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
