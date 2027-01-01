/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Positivity
public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Equivalence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Necessary alternating equations for three and four comparisons
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation


open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℂ}

/-- The bias carried from the initial Fejér sequence. -/
def slope (n j : ℕ) : ℝ := ((n:ℝ) - 2*j) / n

/-- The final diagonal data have no nonconstant modes. -/
theorem terminal [NeZero n] (h : SolvesPaperSDP n k A) (hj : j ∈ Ico 1 n) :
    coeff (A k) j = 0 := by
  have hp : j ≠ 0 := by have := mem_Ico.mp hj; omega
  simp [coeff, Laurent.final_coeff h,Laurent.unitCoeffs,hp]

/-- Mirroring preserves the nonconstant mode range. -/
theorem mirror (hj : j ∈ Ico 1 n) : n-j ∈ Ico 1 n := by
  simp only [mem_Ico] at hj ⊢
  omega

/-- The difference of the two initial coefficients is the fixed bias. -/
theorem first_bias (h : SolvesPaperSDP n k A) (hj : j ∈ Ico 1 n) :
    coeff (A 0) j - coeff (A 0) (n-j) = slope n j := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  have he (i : ℕ) (hi : i < n) : coeff (A 0) i = ((n:ℝ)-i)/n := by
    have hl : |(i:ℤ)| < n := by rw [abs_of_nonneg (by omega : (0:ℤ) ≤ i)]; omega
    rw [coeff,Laurent.initial_coeff h,paperHermite,ite_eq_left hl,abs_of_nonneg (by omega)]
    simp only [Int.cast_natCast,← Complex.ofReal_sub,← Complex.ofReal_div,Complex.ofReal_re]
  rw [he j h₂,he (n-j) (by omega), Nat.cast_sub h₂.le,slope]
  ring

/-- Every step preserves the indicated sum or difference at opposite
nonconstant offsets. This only uses the real symmetry of the solution. -/
theorem relation (h : SolvesPaperSDP n k A) (t : ℕ) (ht : t ∈ Icc 1 k)
    (hj : j ∈ Ico 1 n) :
    coeff (A t) j + (-1:ℝ)^t * coeff (A t) (n-j) =
      coeff (A (t-1)) j + (-1:ℝ)^t * coeff (A (t-1)) (n-j) := by
  have hm := mem_Ico.mp hj
  have he := h.2.2.2.2.2 t ht j (by simp only [mem_Ioo]; omega)
  have ea : (j:ℤ)-n = -((n-j:ℕ):ℤ) := by omega
  rw [ea,genTrace_neg_eq_of_transpose_eq _ (h.2.1 t).1,
    genTrace_neg_eq_of_transpose_eq _ (h.2.1 (t-1)).1] at he
  have hpow : (-1:ℂ)^t = Complex.ofReal ((-1:ℝ)^t) := by simp
  rw [hpow] at he
  simpa only [coeff,Complex.add_re,Complex.re_ofReal_mul] using congrArg Complex.re he

/-- For three queries the third row is already terminal. For four queries
it is skew off the constant coefficient. Both cases have the same pair
of affine relations at the first two stages. -/
theorem decomposition [NeZero n] (h : SolvesPaperSDP n k A) (hk : k = 3 ∨ k = 4)
    (hj : j ∈ Ico 1 n) :
    coeff (A 1) j - coeff (A 1) (n-j) = slope n j ∧
    2 * coeff (A 2) j = coeff (A 1) j + coeff (A 1) (n-j) + 2 * coeff (A 3) j ∧
    coeff (A 3) j + coeff (A 3) (n-j) = 0 := by
  have h₁ := relation h 1 (by rw [mem_Icc];omega) hj
  have h₂ := relation h 2 (by rw [mem_Icc];omega) hj
  have h₃ := relation h 3 (by rw [mem_Icc];omega) hj
  norm_num at h₁ h₂ h₃
  have ha : coeff (A 3) j + coeff (A 3) (n-j) = 0 := by
    rcases hk with rfl | rfl
    · rw [terminal h hj,terminal h (mirror hj),add_zero]
    · have h₄ := relation h 4 (by decide) hj
      rw [terminal h hj,terminal h (mirror hj)] at h₄
      norm_num at h₄
      linarith
  exact ⟨by linarith only [first_bias h hj,h₁],by linarith only [h₂,h₃,ha],ha⟩

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
