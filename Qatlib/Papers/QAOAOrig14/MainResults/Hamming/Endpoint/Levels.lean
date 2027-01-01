/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Remote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact double endpoint and a uniform level separation outside it
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

/-- The unperturbed value at the physical right endpoint. -/
def baseCost (n : ℕ) := cost13 3 n n

/-- The confined cost at a single weight. -/
def site (n w : ℕ) := cost13 3 n w+penalty n w

/-- The penultimate layer. -/
def penult (n : ℕ) : Fin (n+1) := ⟨n-1,by omega⟩

/-- The only layer outside the minimizing pair coupled directly to it. -/
def bridge (n : ℕ) : Fin (n+1) := ⟨n-2,by omega⟩

/-- A site is in the terminal pair precisely when its distance from n is at most one. -/
def paired (n w : ℕ) : Prop := w=n ∨ w=n-1

/-- At both weights, including n−1, the penalty vanishes and the costs agree. -/
theorem paired_eq (hn : 10000 ≤ n) (hw : paired n w) : site n w = baseCost n := by
  obtain ⟨_,he,hf⟩ := right_trial (by omega : 1 ≤ n)
  rcases hw with rfl|rfl
  · rw [site,baseCost,hf,add_zero]
  have hp : penalty n (n-1) = 0 := ite_eq_right (by omega : ¬7*(n-1) ≤ 3*n)
  rw [site,baseCost,he,hp,add_zero]

/-- The gap to every other *diagonal* layer is at least one.
This bound is independent of the closing gap within the pair. -/
theorem site_split (hn : 10000 ≤ n) (hw : w ≤ n) (hp : ¬paired n w) :
    baseCost n+1 ≤ site n w := by
  have h : (10000:ℝ) ≤ n := by exact_mod_cast hn
  unfold baseCost site
  by_cases ht : 5*w ≤ 4*n
  · linarith only [(cost_last hn).2,remote_cost hn ht,pow_le_pow_left₀ (by norm_num) h 3]
  unfold paired at hp
  have ha : (w:ℝ)+2 ≤ n := by exact_mod_cast (show w+2 ≤ n by omega)
  have hb : 4*(n:ℝ) ≤ 5*w := by exact_mod_cast (show 4*n ≤ 5*w by omega)
  have h₁ : 2 ≤ (n:ℝ)-w := by linarith
  have h₂ : 1 ≤ (n:ℝ)-w-1 := by linarith
  have h₃ : 3 ≤ 7*(w:ℝ)-n+2 := by linarith
  have hd := mul_le_mul (mul_le_mul h₁ h₂ (by norm_num) (by linarith))
    h₃ (by norm_num) (mul_nonneg (by linarith) (by linarith))
  linarith only [hd,terminal_factor n w,(penalty_bounds n w).1]

/-- Pointwise lower bound for the entire diagonal operator. -/
theorem site_min (hn : 10000 ≤ n) (hw : w ≤ n) : baseCost n ≤ site n w := by
  by_cases h : paired n w
  · exact (paired_eq hn h).ge
  exact (le_add_of_nonneg_right zero_le_one).trans (site_split hn hw h)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
