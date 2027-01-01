/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.EndRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 3 with simultaneous probability and the terminal point included

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}
namespace EndBand

variable {x y z : Bits n} {q r d μ : ℝ}


open scoped Topology

/-- Pointwise lower bounds required simultaneously throughout a closed interval. -/
def uniformMargin (q : ℝ) (π : Equiv.Perm (Bits n)) :=
  ∀ s ∈ Icc (9/10:ℝ) 1, 67/80 ≤ margin q s ∧ margin q s ≤ gap π s

/-- The precise page-16 threshold with the original entropy root and coefficient. -/
theorem uniform_probability (hn : 162 ≤ n) (h : Cut q) :
    1-(n:ℝ)^2*(2:ℝ)^(-(1/50:ℝ)*n) ≤
    chance (fun π : Equiv.Perm (Bits n) => uniformMargin q π) := by
  have hu := fault_bound h hn
  have hh := chance_not (fun π : Equiv.Perm (Bits n) => defective q π)
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  refine le_trans (b := chance (fun π : Equiv.Perm (Bits n) => ¬defective q π)) ?_ ?_
  · rw [hh]
    unfold decay at hu
    linarith
  · exact chance_mono fun _ he _ ht => page_sixteen (by omega) h he ht

/-- Theorem 3 for the scrambled Hamming model. Neither the good event
nor its probability bound depends on the interpolation parameter. -/
theorem theorem_three :
    Tendsto (fun n => chance (fun π : Equiv.Perm (Bits n) =>
      ∀ s ∈ Icc (9/10:ℝ) 1, 4/5 < gap π s)) atTop (𝓝 1) := by
  obtain ⟨q,h⟩ := cut_exists
  apply high_probability (B := fun n (π : Equiv.Perm (Bits n)) => defective q π) (fault_rare h)
  filter_upwards [eventually_ge_atTop 25] with n hn
  intro π he s ht
  obtain ⟨h1,h2⟩ := page_sixteen hn h he ht
  linarith

end EndBand

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
