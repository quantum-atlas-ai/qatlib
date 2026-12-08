/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound.OptimalAdversary

/-!
# The harmonic ordered-search weights

[ChildsLee2008], §5.1, p. 6, truncates the reciprocal-distance weights at
half the input size. Evaluating the actual Toeplitz objective gives the
harmonic sum for both parities and for a single item.
-/

public section
set_option autoImplicit false
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- Reciprocal-distance coefficients up to half the problem size, zero beyond. -/
@[expose] noncomputable def harmonicWeight (n i : ℕ) : ℝ :=
  if 0 < i ∧ i ≤ n / 2 then 1 / (Real.pi * i) else 0

/-- The Høyer–Neerbek–Shi objective of §5.1 is exactly twice the truncated
harmonic sum divided by π at every positive problem size. -/
theorem harmonic_weight_objective (n : ℕ) (hn : 0 < n) :
    objective n (harmonicWeight n) =
      (2 / Real.pi) * ∑ i ∈ Finset.range (n / 2), 1 / ((i : ℝ) + 1) := by
  have top : ¬ n ≤ n / 2 := by omega
  have hsum : (∑ i ∈ Finset.range (n-1), harmonicWeight n (i+1)) =
      ∑ i ∈ Finset.range (n / 2), harmonicWeight n (i+1) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (show n / 2 ≤ n-1 by omega))
    intro i _ hi
    have h : ¬ i + 1 ≤ n / 2 := by simpa [Finset.mem_range] using hi
    simp [harmonicWeight, h]
  rw [objective, hsum, show harmonicWeight n n = 0 by simp [harmonicWeight, top],
    zero_add, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i + 1 ≤ n / 2 := Finset.mem_range.mp hi
  simp [harmonicWeight, h, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]


/-- Reflecting the column index of an upper-triangular Toeplitz entry gives the
anti-diagonal cutoff and the reciprocal kernel of the half Hilbert matrix. -/
theorem harmonic_upper_corner {n : ℕ} (i j : Fin n) (hij : i ≤ j) :
    toeplitz n (harmonicWeight n) i j =
      if i.val + j.rev.val < n / 2 then 1 / (Real.pi * ((i.val : ℝ) + j.rev.val + 1))
      else 0 := by
  have habs : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = j.val - i.val := by
    rw [← Int.natAbs_neg, neg_sub, ← Nat.cast_sub (show i.val ≤ j.val from hij)]
    rfl
  have hd : n - (j.val - i.val) = i.val + j.rev.val + 1 := by
    rw [Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    change i.val ≤ j.val at hij
    omega
  unfold toeplitz harmonicWeight
  rw [habs, hd]
  simp

/-- The remaining triangle of the source Toeplitz matrix is the transpose of
the upper one, so the same corner formula applies after swapping the indices. -/
theorem harmonic_toeplitz_symmetric (n : ℕ) (i j : Fin n) :
    toeplitz n (harmonicWeight n) i j = toeplitz n (harmonicWeight n) j i := by
  unfold toeplitz
  rw [← Int.natAbs_neg ((i.val : ℤ) - (j.val : ℤ)), neg_sub]

end Qatlib.Papers.AdversarySrch07.AdversarySdp
