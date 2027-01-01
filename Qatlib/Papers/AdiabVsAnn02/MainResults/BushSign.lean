/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.EnergyScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sign of the field multiplier in Eq. (49)

The gap of the bush Hamiltonian in arXiv:quant-ph/0201031v1 is unchanged
when the multiplier changes sign. Thus the comparison between greater
and lesser field strengths requires care with the parameter range.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults

open Matrix Filter
open scoped Topology

/-- A change of sign on one of the two root sectors. -/
def rootSign (n : ℕ) : Matrix (Fin 2 × Fin (n+1)) (Fin 2 × Fin (n+1)) ℝ :=
  diagonal (fun p => if p.1 = 0 then 1 else -1)

/-- The sign change is its own inverse. -/
theorem rootSign_square (n : ℕ) : rootSign n * rootSign n = 1 := by
  rw [rootSign,diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp
    split <;> norm_num
  · simp [diagonal_apply_ne _ h,one_apply_ne h]

/-- Negating the field translates the whole spectrum by the same
amount after a unitary change of basis on the distinguished bit. -/
theorem bush_sign_matrix (n : ℕ) (d s : ℝ) :
    bushHLam n (-d) s = rootSign n *
      (bushHLam n d s + (-(1-s)*d*((n:ℝ)+1)) • 1) * rootSign n := by
  ext ⟨i,u⟩ ⟨j,v⟩
  fin_cases i <;> fin_cases j <;> by_cases h : u = v <;>
    simp [rootSign,bushHLam,bushH0Lam,bushHP,bushBitA,one_apply,h] <;> ring

/-- The ordered lowest two eigenvalues differ by the same amount
at positive and negative choices of a given field strength. -/
theorem bush_sign_gap (n : ℕ) (d s : ℝ) :
    bushLamGapAt n (-d) s = bushLamGapAt n d s := by
  have h := affine_gap (bushHLam_isHermitian n d s) (bushHLam_isHermitian n (-d) s)
    (c := -(1-s)*d*((n:ℝ)+1)) (t := 1) zero_le_one (by
      rw [one_smul,bush_sign_matrix,charpoly_mul_comm,← mul_assoc,rootSign_square,one_mul])
  rw [one_mul] at h
  exact h

/-- The minimum-gap statistic of the paper is even in the multiplier. -/
theorem bush_sign_minimum (n : ℕ) (d : ℝ) : bushLamGap n (-d) = bushLamGap n d := by
  have h : bushLamGapAt n (-d) = bushLamGapAt n d := funext (bush_sign_gap n d)
  rw [bushLamGap,bushLamGap,h]

/-- The two claims after Eq. (49) cannot hold simultaneously over
all real field multipliers. The first is weakened to an eventual
positive lower bound and the second to convergence to zero. This
comparison makes no assertion about the positive-field regimes. -/
theorem unrestricted_split_impossible :
    ¬ ((∀ d : ℝ, 1 < d → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ bushLamGap n d) ∧
       (∀ d : ℝ, d < 1 → Tendsto (fun n => bushLamGap n d) atTop (𝓝 0))) := by
  rintro ⟨high,low⟩
  obtain ⟨c,hc,h⟩ := high 2 (by norm_num)
  obtain ⟨n,hn,ht⟩ := (h.and ((low (-2) (by norm_num)).eventually (gt_mem_nhds hc))).exists
  exact hn.not_gt (show bushLamGap n 2 < c from (bush_sign_minimum n 2) ▸ ht)

end Qatlib.Papers.AdiabVsAnn02.MainResults
