/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unbiased random rounding between adjacent grid points

The two-point distribution is written using continuous functions.
Its values on the endpoints and at every integer need no separate
probabilistic convention.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {N : ℕ} {x y : ℝ}

/-- Weight of the integer point j in the linear interpolation at x. -/
def tent (x : ℝ) (j : Fin (N+1)) := max 0 (1 - |x - j.val|)

/-- Only adjacent integers can have positive weight. -/
theorem near {j : Fin (N+1)} (h : 0 < tent x j) : |x - j.val| < 1 := by
  unfold tent at h
  exact sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))

/-- Every individual interpolation probability lies between zero and one. -/
theorem valid (x : ℝ) (j : Fin (N+1)) : tent x j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩

/-- The interpolation probabilities are one-Lipschitz. -/
theorem stable (x y : ℝ) (j : Fin (N+1)) : |tent x j - tent y j| ≤ |x-y| := by
  have h := abs_sub_abs_le_abs_sub (x-(j.val:ℝ)) (y-j.val)
  have h' := abs_sub_abs_le_abs_sub (y-(j.val:ℝ)) (x-j.val)
  rw [sub_sub_sub_cancel_right] at h h'
  rw [abs_sub_comm y x] at h'
  have hp := abs_nonneg (x-y)
  rw [abs_le,tent,tent]
  constructor
  · exact le_sub_iff_add_le.mpr (by
      rw [add_comm,← sub_eq_add_neg,sub_le_iff_le_add]
      exact max_le (by linarith [le_max_left (0:ℝ) (1-|x-j.val|)])
        (by linarith [le_max_right (0:ℝ) (1-|x-j.val|)]))
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (0:ℝ) (1-|y-j.val|)])
      (by linarith [le_max_right (0:ℝ) (1-|y-j.val|)])

/-- Every position on a nonempty grid belongs to a closed cell. -/
theorem cell (hN : 0 < N) (hx : x ∈ Set.Icc (0:ℝ) N) :
    ∃ i : Fin N, (i.val:ℝ) ≤ x ∧ x ≤ i.val + 1 := by
  by_cases h : x < N
  · have hi : ⌊x⌋₊ < N := (Nat.floor_lt hx.1).mpr h
    exact ⟨⟨_,hi⟩,Nat.floor_le hx.1,(Nat.lt_floor_add_one x).le⟩
  · have he : x = N := hx.2.antisymm (le_of_not_gt h)
    refine ⟨⟨N-1,by omega⟩,?_⟩
    simp only [he,Nat.cast_sub hN,Nat.cast_one]
    constructor <;> linarith

/-- Evaluate a finite sum against the interpolation weights. -/
theorem interpolate (i : Fin N) (hl : (i.val:ℝ) ≤ x) (hu : x ≤ i.val + 1)
    (f : Fin (N+1) → ℝ) :
    ∑ j, tent x j * f j = (1 - (x-i.val)) * f i.castSucc + (x-i.val) * f i.succ := by
  let S : Finset (Fin (N+1)) := {i.castSucc,i.succ}
  have hn : i.castSucc ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hz (j : Fin (N+1)) (_ : j ∈ Finset.univ) (hj : j ∉ S) : tent x j * f j = 0 := by
    have hn₁ : j.val ≠ i.val := fun h => hj (by simp [S,Fin.ext (show j.val = i.castSucc.val from h)])
    have hn₂ : j.val ≠ i.val + 1 := fun h =>
      hj (by simp [S,Fin.ext (show j.val = i.succ.val from h)])
    have ha : 1 ≤ |x-(j.val:ℝ)| := by
      rcases lt_or_gt_of_ne hn₁ with h|h
      · have ht : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
        exact le_trans (by linarith) (le_abs_self _)
      · have ht : (i.val:ℝ)+2 ≤ j.val := by exact_mod_cast (show i.val+2 ≤ j.val by omega)
        exact le_trans (by linarith) (neg_le_abs _)
    rw [tent,max_eq_left (sub_nonpos.mpr ha),zero_mul]
  have he : tent x i.castSucc = 1 - (x-i.val) := by
    rw [tent,Fin.val_castSucc,abs_of_nonneg (sub_nonneg.mpr hl),max_eq_right (by linarith)]
  have hf : tent x i.succ = x-i.val := by
    rw [tent,Fin.val_succ,Nat.cast_add,Nat.cast_one,abs_of_nonpos (by linarith),
      max_eq_right (by linarith)]
    ring
  rw [← Finset.sum_subset (Finset.subset_univ S) hz]
  unfold S
  rw [Finset.sum_pair hn,he,hf]

/-- The normalized rounding law on N+1 possible outcomes. -/
def kernel (hN : 0 < N) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) N) : FinDist (Fin (N+1)) where
  prob := tent x
  nonneg j := (valid x j).1
  sum_one := by
    obtain ⟨i,hl,hu⟩ := cell hN hx
    have he := interpolate i hl hu (fun _ => 1)
    simp only [mul_one] at he
    linarith

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid
