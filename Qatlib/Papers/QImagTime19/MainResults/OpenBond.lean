/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.OpenSweep

/-!
# A central bond of size four in one homogeneous open-chain sweep

The bond bound after Eq. (43) of arXiv:1901.07653v3 needs an ordering
or boundary qualification. The input is a product of four zero states.
All links use the same Hermitian term. Visiting 12 and 34 before 23
requires an open bond of size four. A ring can have two bonds across
the same partition, and a single left-to-right sweep is a different
schedule. Neither is ruled out by this example.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.OpenBond

open Matrix ChainCut BellFilter OpenSweep LocalSupport
open scoped Matrix.Norms.L2Operator

/-- Matrix entries of the unnormalized middle flattening, multiplied by 216. -/
def scaled : Matrix Pair Pair ℂ := of fun x y =>
  match x, y with
  | (false,false), (false,false) => 343
  | (false,false), (true,true) => 42
  | (true,true), (false,false) => 42
  | (true,true), (true,true) => 7
  | (false,true), (true,false) => 49
  | (true,false), (false,true) => 1
  | _, _ => 0

/-- A rational left inverse for the unnormalized middle flattening. -/
def inverse : Matrix Pair Pair ℂ := of fun x y =>
  216/637 * match x, y with
  | (false,false), (false,false) => 7
  | (false,false), (true,true) => -42
  | (true,true), (false,false) => -42
  | (true,true), (true,true) => 343
  | (false,true), (true,false) => 637
  | (true,false), (false,true) => 13
  | _, _ => 0

/-- The four-by-four matrix is obtained from the actual three filters. -/
theorem entries :
    amplitude (Equiv.refl _) raw = (1/216 : ℂ) • scaled := by
  rw [flattening]
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [cross, gate, bell, ends, scaled, vecMulVec_apply, Matrix.one_apply]

/-- The matrix has independent columns. -/
theorem certificate : inverse * amplitude (Equiv.refl _) raw = 1 := by
  rw [entries]
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, scaled, inverse, Matrix.one_apply]

/-- Normalizing the state preserves the full rank at the central cut. -/
theorem middle_rank : (amplitude (Equiv.refl _) output).rank = 4 := by
  have hn : ‖raw‖ ≠ 0 := by
    intro he
    have hr := norm_eq_zero.mp he
    have hu := normalized
    simp [output, normalize, hr] at hu
  have he : amplitude (Equiv.refl _) output =
      (‖raw‖ : ℂ)⁻¹ • amplitude (Equiv.refl _) raw := by
    ext x y
    rfl
  have hi : ((‖raw‖ : ℂ) • inverse) * amplitude (Equiv.refl _) output = 1 := by
    rw [he, Matrix.smul_mul, Matrix.mul_smul, certificate,
      smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hn)]
  have h := Matrix.rank_mul_le_right ((‖raw‖ : ℂ) • inverse) (amplitude (Equiv.refl _) output)
  rw [hi, Matrix.rank_one] at h
  simpa [Pair] using le_antisymm (Matrix.rank_le_card_width _) h

/-- Four bond labels suffice, attaining the bound for a single crossing. -/
theorem four_labels : Bond (amplitude (Equiv.refl _) output) 4 :=
  ⟨Pair, inferInstance, by simp [Pair], 1, _, (Matrix.one_mul _).symm⟩

/-- No open-boundary factorization through two labels exists for this one
sweep. Both conventions for normalizing the output are covered. -/
theorem one_round :
    (∀ j, (terms j).IsHermitian ∧ ‖terms j‖ ≤ 1) ∧
    0 < time ∧ 2 * time ≤ 1 ∧ ‖initial‖ = 1 ∧ ‖output‖ = 1 ∧
    trotterSeq terms time initial 3 = output ∧
    ¬Bond (amplitude (Equiv.refl _) output) (2 ^ 1) := by
  refine ⟨admissible, small.1, small.2, input.2, normalized, sequence, fun h => ?_⟩
  have hh := h.rank_le
  rw [middle_rank] at hh
  norm_num at hh

end Qatlib.Papers.QImagTime19.MainResults.OpenBond
