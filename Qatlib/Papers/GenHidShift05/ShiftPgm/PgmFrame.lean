/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GenHidShift05.MainResults.MatrixSumMoments
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Norms of the source's conditional measurement rows

[ChildsVanDam2007HiddenShift], fixed preprint p. 7, Eqs. (20)–(24).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace Qatlib.Papers.GenHidShift05

variable {B : Type} [Fintype B] {N : ℕ} [NeZero N]

/-- Number of addresses with a prescribed finite sum label. -/
def pgmFibreCount (f : B → ZMod N) (w : ZMod N) : ℕ :=
  Nat.card {b : B // f b = w}

/-- The physical normalized fibre in Eq. (7), with zero for the empty fibre. -/
def pgmFibreKet (f : B → ZMod N) (w : ZMod N) (b : B) : ℂ :=
  if f b = w then ↑((Real.sqrt (pgmFibreCount f w : ℝ))⁻¹) else 0

/-- A conditional vector with the positive source character and a specified normalization count. -/
def pgmScaledKet (d : ℕ) (f : B → ZMod N) (j : ZMod N) (b : B) : ℂ :=
  (↑((Real.sqrt (d:ℝ))⁻¹) : ℂ) * ∑ w : ZMod N,
    ZMod.stdAddChar (w*j) * pgmFibreKet f w b

omit [Fintype B] in
/-- Each address participates in just one matrix-sum fibre. -/
theorem pgm_scaled_entry (d : ℕ) (f : B → ZMod N) (j : ZMod N) (b : B) :
    pgmScaledKet d f j b = (↑((Real.sqrt (d:ℝ))⁻¹) : ℂ) *
      (ZMod.stdAddChar (f b*j) * pgmFibreKet f (f b) b) := by
  unfold pgmScaledKet
  congr 1
  exact Finset.sum_eq_single (f b)
    (fun w _ hw => by simp [pgmFibreKet, Ne.symm hw])
    (by simp)

/-- The squared coordinate norm of an inverse real square root is the inverse count. -/
theorem pgm_inv_root_sq (n : ℕ) :
    ‖(↑((Real.sqrt (n:ℝ))⁻¹) : ℂ)‖^2 = (n:ℝ)⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

omit [NeZero N] in
/-- Each nonempty solution fibre has unit squared mass, and an empty fibre has zero mass. -/
theorem pgm_fibre_sq_mass (f : B → ZMod N) (w : ZMod N) :
    (∑ b, ‖pgmFibreKet f w b‖^2) = if pgmFibreCount f w = 0 then 0 else 1 := by
  have hcast : (∑ b, (if f b = w then 1 else (0:ℝ))) = (pgmFibreCount f w:ℝ) := by
    unfold pgmFibreCount
    rw [Qatlib.Papers.GenHidShift05.MainResults.card_fiber_eq_sum_indicator]
    push_cast
    exact Finset.sum_congr rfl (fun b _ => by split <;> simp)
  calc
    _ = ∑ b, (if f b = w then 1 else (0:ℝ))*(pgmFibreCount f w:ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : f b = w
      · rw [pgmFibreKet, ite_eq_left h, pgm_inv_root_sq, ite_eq_left h, one_mul]
      · simp [pgmFibreKet, h]
    _ = (pgmFibreCount f w:ℝ)*(pgmFibreCount f w:ℝ)⁻¹ := by rw [← Finset.sum_mul, hcast]
    _ = _ := by by_cases h : pgmFibreCount f w = 0 <;> simp [h]

/-- The actual Fourier character and the disjoint fibres give the conditional-row norm. -/
theorem pgm_scaled_sq_mass (d : ℕ) (f : B → ZMod N) (j : ZMod N) :
    (∑ b, ‖pgmScaledKet d f j b‖^2) =
      (d:ℝ)⁻¹ * (∑ w : ZMod N, if pgmFibreCount f w = 0 then 0 else 1) := by
  have hh (b : B) : (∑ w : ZMod N, ‖pgmFibreKet f w b‖^2) =
      ‖pgmFibreKet f (f b) b‖^2 := by
    exact Finset.sum_eq_single (f b)
      (fun w _ hw => by simp [pgmFibreKet, Ne.symm hw])
      (by simp)
  calc
    _ = ∑ b, (d:ℝ)⁻¹*(∑ w : ZMod N, ‖pgmFibreKet f w b‖^2) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [pgm_scaled_entry, hh, norm_mul, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe,
        one_mul, mul_pow, pgm_inv_root_sq]
    _ = _ := by simp_rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ (α := B)),
      pgm_fibre_sq_mass]


/-- The ket corresponding to the bra in Eq. (24), which also gives Eq. (13). -/
def pgmFrameKet (f : B → ZMod N) (j : ZMod N) : B → ℂ :=
  pgmScaledKet N f j

/-- The literal Eq. (23) instead places the kth power of the modulus under the radical. -/
def pgmPrintedKet (k : ℕ) (f : B → ZMod N) (j : ZMod N) : B → ℂ :=
  pgmScaledKet (N^k) f j

/-- Equation (24) gives squared row norm equal to the active residue count divided by N. -/
theorem pgm_frame_sq_mass (f : B → ZMod N) (j : ZMod N) :
    (∑ b, ‖pgmFrameKet f j b‖^2) =
      (N:ℝ)⁻¹ * (∑ w : ZMod N, if pgmFibreCount f w = 0 then 0 else 1) :=
  pgm_scaled_sq_mass N f j

/-- The literal Eq. (23) divides the same active residue count by N to the kth power. -/
theorem pgm_printed_sq_mass (k : ℕ) (f : B → ZMod N) (j : ZMod N) :
    (∑ b, ‖pgmPrintedKet k f j b‖^2) =
      ((N^k:ℕ):ℝ)⁻¹ * (∑ w : ZMod N, if pgmFibreCount f w = 0 then 0 else 1) :=
  pgm_scaled_sq_mass (N^k) f j


open Qatlib.Papers.GenHidShift05.MainResults

omit [NeZero N] in
/-- In the actual zero-frequency box, only residue zero has solutions. -/
theorem pgm_zero_counts (M k : ℕ) (w : ZMod N) :
    pgmFibreCount (boxDot N M k 0) w = if w = 0 then M^k else 0 := by
  unfold pgmFibreCount
  rw [card_fiber_eq_sum_indicator]
  by_cases hw : w = 0
  · subst w
    simp [boxDot]
  · simp [boxDot, Ne.symm hw, hw]

/-- The zero-frequency box has exactly one active fibre when M is positive. -/
theorem pgm_zero_active_count (M k : ℕ) (hM : 0 < M) :
    (∑ w : ZMod N, if pgmFibreCount (boxDot N M k 0) w = 0 then (0:ℝ) else 1) = 1 := by
  have hpow : M^k ≠ 0 := pow_ne_zero _ hM.ne'
  simp only [pgm_zero_counts]
  rw [Finset.sum_eq_single (0:ZMod N)]
  · rw [ite_eq_left rfl, ite_eq_right hpow]
  · intro w _ hw
    simp [hw]
  · simp

/-- Every Eq. (24) row in the zero-frequency block has squared norm 1/N. -/
theorem pgm_zero_row_mass (M k : ℕ) (hM : 0 < M) (j : ZMod N) :
    (∑ b, ‖pgmFrameKet (boxDot N M k 0) j b‖^2) = (N:ℝ)⁻¹ := by
  rw [pgm_frame_sq_mass, pgm_zero_active_count M k hM, mul_one]

/-- For multiple copies the same block disproves equality of the printed Eq. (23)
rows and the conjugates of the Eq. (24) rows. -/
theorem pgm_printed_scale_disagrees (M k : ℕ) (hM : 0 < M) (hN : 1 < N) (hk : 1 < k)
    (j : ZMod N) :
    (∑ b, ‖pgmPrintedKet k (boxDot N M k 0) j b‖^2) = ((N^k:ℕ):ℝ)⁻¹ ∧
      (∑ b, ‖pgmPrintedKet k (boxDot N M k 0) j b‖^2) <
        (∑ b, ‖pgmFrameKet (boxDot N M k 0) j b‖^2) := by
  rw [pgm_printed_sq_mass, pgm_zero_active_count M k hM, mul_one, pgm_zero_row_mass M k hM]
  have hR : (1:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hp : (N:ℝ) < ((N^k:ℕ):ℝ) := by
    push_cast
    simpa only [pow_one] using pow_lt_pow_right₀ hR hk
  refine ⟨rfl, ?_⟩
  simpa only [one_div] using one_div_lt_one_div_of_lt (zero_lt_one.trans hR) hp

/-- The matrix of bras displayed as V immediately after Eq. (20). -/
def pgmAnalysis (f : B → ZMod N) : Matrix (ZMod N) B ℂ :=
  fun j b => star (pgmFrameKet f j b)

/-- The diagonal of a row Gram matrix records the squared norm of that row. -/
theorem pgm_gram_diag {R C : Type} [Fintype C] (A : Matrix R C ℂ) (j : R) :
    (A*Aᴴ) j j = (↑(∑ b : C, ‖A j b‖^2) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.sq_norm]
  exact Complex.mul_conj (A j b)

/-- In any unitary completion, the missing row mass must lie in the extra columns.
For N greater than one this prevents a zero X block in the stated zero-frequency case. -/
theorem pgm_zero_completion_mass (M k : ℕ) (hM : 0 < M) (hN : 1 < N)
    {C : Type} [Fintype C] (X : Matrix (ZMod N) C ℂ) (j : ZMod N)
    (hrow : (pgmAnalysis (boxDot N M k 0)*(pgmAnalysis (boxDot N M k 0))ᴴ + X*Xᴴ) j j = 1) :
    (∑ c, ‖X j c‖^2) = 1 - (N:ℝ)⁻¹ ∧ 0 < ∑ c, ‖X j c‖^2 := by
  simp only [Matrix.add_apply, pgm_gram_diag] at hrow
  have hr := congrArg Complex.re hrow
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hr
  have hu : (∑ b : Fin k → Fin M, ‖pgmAnalysis (boxDot N M k 0) j b‖^2) = (N:ℝ)⁻¹ := by
    simpa [pgmAnalysis, Complex.star_def] using pgm_zero_row_mass M k hM j
  rw [hu] at hr
  have he : (∑ c, ‖X j c‖^2) = 1-(N:ℝ)⁻¹ := by linarith only [hr]
  have hR : (1:ℝ) < (N:ℝ) := by exact_mod_cast hN
  refine ⟨he, ?_⟩
  rw [he]
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hR)

/-- Row masses of the conditional POVM and the nonzero completion block forced in the
source's actual zero-frequency matrix-sum block. -/
def SourceFrameRows : Prop :=
  (∀ (N : ℕ) (_ : NeZero N) (B : Type) (_ : Fintype B) (f : B → ZMod N) (j : ZMod N),
    (∑ b, ‖pgmFrameKet f j b‖^2) =
      (N:ℝ)⁻¹ * (∑ w : ZMod N, if pgmFibreCount f w = 0 then 0 else 1)) ∧
  (∀ (N M k : ℕ) (_ : NeZero N), 0 < M → 1 < N →
    ∀ (C : Type) (_ : Fintype C) (X : Matrix (ZMod N) C ℂ) (j : ZMod N),
      (pgmAnalysis (boxDot N M k 0)*(pgmAnalysis (boxDot N M k 0))ᴴ + X*Xᴴ) j j = 1 →
      (∑ c, ‖X j c‖^2) = 1-(N:ℝ)⁻¹ ∧ 0 < ∑ c, ‖X j c‖^2)

/-- The actual framed zero-frequency block disproves the printed unit-row premise. -/
theorem source_frame_rows : SourceFrameRows := by
  refine ⟨?_,?_⟩
  · intro N _ B _ f j
    exact pgm_frame_sq_mass f j
  · intro N M k _ hM hN C _ X j hrow
    exact pgm_zero_completion_mass M k hM hN X j hrow

/-- The literal normalized length in Eq. (23) differs from that required by Eqs. (13)
and (24) in the actual zero-frequency block with more than one copy. -/
def PrintedFrameScale : Prop :=
  ∀ (N M k : ℕ) (_ : NeZero N), 0 < M → 1 < N → 1 < k → ∀ j : ZMod N,
    (∑ b, ‖pgmPrintedKet k (boxDot N M k 0) j b‖^2) = ((N^k:ℕ):ℝ)⁻¹ ∧
      (∑ b, ‖pgmPrintedKet k (boxDot N M k 0) j b‖^2) <
        (∑ b, ‖pgmFrameKet (boxDot N M k 0) j b‖^2)

/-- The physical matrix-sum fibres witness the literal coefficient discrepancy. -/
theorem printed_frame_scale : PrintedFrameScale := by
  intro N M k _ hM hN hk j
  exact pgm_printed_scale_disagrees M k hM hN hk j

end Qatlib.Papers.GenHidShift05
