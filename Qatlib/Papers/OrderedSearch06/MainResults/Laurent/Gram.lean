/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Real
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The printed diagonal-sum constraints for arbitrary complex Laurent data
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Laurent

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

variable {n : ℕ}

open Matrix
open scoped ComplexOrder

/-- Matching the displayed diagonals fixes the entire Laurent expression.
No values outside the window are required of the caller. -/
theorem eval_gram {q : ℤ → ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hc : ∀ i : ℤ, i.natAbs < n → genTrace A i = q i) (z : ℂ) :
    paperLaurent n q z = matrixLaurent A z := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hc i (by simp only [Finset.mem_Icc] at hi; omega)]

/-- Lemma 1, starting with an arbitrary complex coefficient at each
positive and negative index rather than assuming Hermitian symmetry. -/
theorem gram_iff (n : ℕ) (q : ℤ → ℂ) :
    PaperNonnegative n q ↔ ∃ A : Matrix (Fin n) (Fin n) ℂ,
      A.PosSemidef ∧ ∀ i : ℤ, i.natAbs < n → genTrace A i = q i := by
  constructor
  · intro h
    obtain ⟨A,hA,hc⟩ := (lemma1_laurentNonnegative_iff_psdGram n _).mp (pack_nonnegative h)
    exact ⟨A,hA,fun i hi => (hc i).trans (recover h.1 i hi)⟩
  · rintro ⟨A,hA,hc⟩
    have h (z : ℂ) (hz : ‖z‖ = 1) := matrixLaurent_real_nonneg_of_posSemidef A hA hz
    constructor
    · intro z hz
      rw [eval_gram hc]
      exact (h z hz).1
    · intro z hz
      rw [eval_gram hc]
      exact (h z hz).2

/-- A reciprocal identity on the circle forces equality of the two
coefficients at every pair of opposite indices in the window. -/
theorem even_coeff {q : ℤ → ℂ}
    (hs : ∀ z : ℂ, ‖z‖ = 1 → paperLaurent n q z = paperLaurent n q z⁻¹)
    (j : ℤ) (hj : j.natAbs < n) : q (-j) = q j := by
  refine identify (n := n) (fun k => q (-k)) q ?_ j hj
  intro z hz
  rw [hs z hz]
  unfold paperLaurent
  refine Finset.sum_bij' (fun i _ => -i) (fun i _ => -i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · exact fun i _ => neg_neg i
  · exact fun i _ => neg_neg i
  · intro i _
    rw [_root_.inv_zpow',neg_neg]

/-- Lemma 2 preserves the Laurent coefficients by the stated averaging
operation. This applies to every Hermitian positive semidefinite witness. -/
theorem average {q : ℤ → ℂ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hc : ∀ i : ℤ, i.natAbs < n → genTrace A i = q i)
    (hs : ∀ z : ℂ, ‖z‖ = 1 → paperLaurent n q z = paperLaurent n q z⁻¹) :
    let B := (2 : ℂ)⁻¹ • (A + Aᵀ)
    B.PosSemidef ∧ IsRealSymmetric B ∧ ∀ i : ℤ, i.natAbs < n → genTrace B i = q i := by
  dsimp only
  have hhalf : (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by norm_num
  refine ⟨(hA.add hA.transpose).smul ?_, ⟨?_,?_⟩,?_⟩
  · rw [hhalf, Complex.zero_le_real]
    norm_num
  · rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  · intro i j
    have h := congrFun (congrFun hA.isHermitian j) i
    simp only [Matrix.conjTranspose_apply] at h
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.transpose_apply]
    rw [← h,Complex.star_def,Complex.add_conj,hhalf,← Complex.ofReal_mul]
    simp
  · intro i hi
    rw [genTrace_smul,genTrace_add,genTrace_transpose,hc i hi,hc (-i) (by simpa),
      even_coeff hs i hi]
    ring

end Qatlib.Papers.OrderedSearch06.MainResults.Laurent
