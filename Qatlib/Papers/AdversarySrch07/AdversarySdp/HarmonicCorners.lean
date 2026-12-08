/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.HarmonicWeights
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.HalfHilbert
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

/-!
# The two Hankel corners of the harmonic Toeplitz matrix

The first and last `⌊n/2⌋` coordinates carry the two off-diagonal blocks in
[ChildsLee2008], Section 5.1. Reversing the labels in the last group gives the
same half Hilbert matrix in both corners. The middle group has size `n % 2`.
-/

set_option autoImplicit false
noncomputable section
open scoped Matrix Kronecker
open Matrix Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- The two orientations enumerate the ends of the source index interval. -/
def endAddress (n : ℕ) (p : Fin (n / 2) × Bool) : Fin n :=
  let k : Fin n := ⟨p.1.val, by have := p.1.isLt; omega⟩
  if p.2 then k.rev else k

/-- Place the two oriented ends first and the optional middle coordinate last. -/
def cornerAddress (n : ℕ) : (Fin (n / 2) × Bool) ⊕ Fin (n % 2) → Fin n
  | .inl p => endAddress n p
  | .inr t => ⟨n / 2 + t.val, by have := t.isLt; omega⟩

/-- Distinct oriented end or middle labels represent distinct source positions. -/
theorem corner_injective (n : ℕ) : Function.Injective (cornerAddress n) := by
  intro a b hab
  have h := congrArg Fin.val hab
  rcases a with ⟨i,bi⟩ | i <;> rcases b with ⟨j,bj⟩ | j
  all_goals have hi := i.isLt; have hj := j.isLt
  all_goals try cases bi
  all_goals try cases bj
  all_goals simp_all [cornerAddress, endAddress, Fin.val_rev, Fin.ext_iff]
  all_goals omega

/-- Every source position is an oriented end label or the middle of an odd interval. -/
theorem corner_surjective (n : ℕ) : Function.Surjective (cornerAddress n) := by
  intro x
  by_cases lo : x.val < n / 2
  · exact ⟨.inl (⟨x.val, lo⟩, false), rfl⟩
  by_cases hi : x.rev.val < n / 2
  · refine ⟨.inl (⟨x.rev.val, hi⟩, true), ?_⟩
    change x.rev.rev = x
    exact Fin.rev_rev x
  · have hx := x.isLt
    rw [Fin.val_rev] at hi
    refine ⟨.inr ⟨x.val - n / 2, by omega⟩, Fin.ext ?_⟩
    change n / 2 + (x.val - n / 2) = x.val
    omega

/-- The source permutation separates both corners and has one spare index exactly at odd sizes. -/
def cornerEquiv (n : ℕ) : (Fin (n / 2) × Bool) ⊕ Fin (n % 2) ≃ Fin n :=
  Equiv.ofBijective (cornerAddress n) ⟨corner_injective n, corner_surjective n⟩

/-- Entries vanish when both orientations lie outside the truncated support. -/
private theorem zero_of_separation {n : ℕ} (i j : Fin n)
    (hij : n / 2 ≤ i.val + j.rev.val) (hji : n / 2 ≤ j.val + i.rev.val) :
    toeplitz n (harmonicWeight n) i j = 0 := by
  rcases le_total i j with h | h
  · rw [harmonic_upper_corner i j h, ite_eq_right (not_lt.mpr hij)]
  · rw [harmonic_toeplitz_symmetric n i j, harmonic_upper_corner j i h, ite_eq_right (not_lt.mpr hji)]

/-- Two coordinates at the same end of the interval have zero Toeplitz entry. -/
private theorem same_end_zero (n : ℕ) (i j : Fin (n / 2)) (b : Bool) :
    toeplitz n (harmonicWeight n) (endAddress n (i,b)) (endAddress n (j,b)) = 0 := by
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> apply zero_of_separation <;> simp [endAddress, Fin.val_rev] <;> omega

/-- Every entry of a middle row vanishes; an odd size contributes precisely one such row. -/
theorem harmonic_middle_row_zero (n : ℕ) (t : Fin (n % 2)) (j : Fin n) :
    toeplitz n (harmonicWeight n) (cornerAddress n (.inr t)) j = 0 := by
  have ht := t.isLt
  have hj := j.isLt
  apply zero_of_separation <;> simp [cornerAddress, Fin.val_rev] <;> omega

/-- Opposite oriented ends recover the normalized upper Hankel corner entry by entry. -/
private theorem upper_end_entry (n : ℕ) (i j : Fin (n / 2)) :
    (toeplitz n (harmonicWeight n) (endAddress n (i,false)) (endAddress n (j,true)) : ℂ) =
      (Real.pi⁻¹ • halfHilbert (n / 2)) i j := by
  have hi := i.isLt
  have hj := j.isLt
  have hle : endAddress n (i,false) ≤ endAddress n (j,true) := by
    change i.val ≤ n - (j.val + 1)
    omega
  rw [harmonic_upper_corner _ _ hle]
  simp only [endAddress, Bool.false_eq_true, ite_false, ite_true, Fin.rev_rev]
  by_cases h : i.val + j.val < n / 2
  · have cut : j.val < n / 2 - i.val := by omega
    simp [h, halfHilbert, cut, Complex.real_smul, one_div, _root_.mul_inv_rev, mul_comm]
  · have cut : ¬ j.val < n / 2 - i.val := by omega
    simp [h, halfHilbert, cut]

/-- Exchanging the indices preserves the triangular support and denominator. -/
private theorem half_hilbert_symmetric {m : ℕ} (i j : Fin m) :
    halfHilbert m j i = halfHilbert m i j := by
  by_cases h : i.val + j.val < m
  · simp [halfHilbert, show j.val < m - i.val by omega, show i.val < m-j.val by omega,
          add_comm (i.val : ℂ) (j.val : ℂ)]
  · simp [halfHilbert, show ¬ j.val < m - i.val by omega, show ¬ i.val < m-j.val by omega]

/-- The restriction to the two oriented ends consists of two normalized Hankel blocks. -/
theorem harmonic_end_entry (n : ℕ) (p q : Fin (n / 2) × Bool) :
    (toeplitz n (harmonicWeight n) (endAddress n p) (endAddress n q) : ℂ) =
      if p.2 = q.2 then 0 else (Real.pi⁻¹ • halfHilbert (n / 2)) p.1 q.1 := by
  obtain ⟨i,b⟩ := p
  obtain ⟨j,c⟩ := q
  cases b <;> cases c
  · simp [same_end_zero]
  · exact upper_end_entry n i j
  · rw [harmonic_toeplitz_symmetric]
    simpa [Matrix.smul_apply, half_hilbert_symmetric j i] using upper_end_entry n j i
  · simp [same_end_zero]

/-- After permuting the source coordinates, the complexified Toeplitz matrix is the normalized
half Hilbert matrix tensored with the exchange of its two ends, extended by a zero block. -/
theorem harmonic_toeplitz_blocks (n : ℕ) :
    ((toeplitz n (harmonicWeight n)).map Complex.ofRealHom).submatrix
      (cornerEquiv n) (cornerEquiv n) =
    Matrix.fromBlocks ((Real.pi⁻¹ • halfHilbert (n / 2)) ⊗ₖ (Equiv.swap false true).permMatrix ℂ)
      0 0 (0 : Matrix (Fin (n % 2)) (Fin (n % 2)) ℂ) := by
  ext a b
  rcases a with p | t <;> rcases b with q | s
  · change (toeplitz n (harmonicWeight n) (endAddress n p) (endAddress n q) : ℂ) = _
    rw [harmonic_end_entry]
    rcases p with ⟨i,b⟩; rcases q with ⟨j,c⟩
    cases b <;> cases c <;> simp [Matrix.fromBlocks, Equiv.Perm.permMatrix]
  · change (toeplitz n (harmonicWeight n) _ (cornerAddress n (.inr s)) : ℂ) = 0
    rw [harmonic_toeplitz_symmetric, harmonic_middle_row_zero]; rfl
  · change (toeplitz n (harmonicWeight n) (cornerAddress n (.inr t)) _ : ℂ) = 0
    rw [harmonic_middle_row_zero]; rfl
  · change (toeplitz n (harmonicWeight n) (cornerAddress n (.inr t)) _ : ℂ) = 0
    rw [harmonic_middle_row_zero]; rfl

end Qatlib.Papers.AdversarySrch07.AdversarySdp
