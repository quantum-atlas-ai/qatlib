/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

@[expose] public section

/-!
# Perturbation of a finite post-query branch expansion

Lemma 12.14 of the fixed preprint bounds the error of replacing a family of
branch operators. Pad the branch strings to length T and sum over complete
address, flag, and branch histories. The triangle inequality gives the
bound from the per-branch error and the supplied norms of the surrounding
maps. This formalizes the norm estimate for a supplied branch expansion.

[Fixed preprint](https://arxiv.org/abs/2511.09551v2)
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.QMAvsQCMA25.MainResults

/-- Padded histories with an address, flag, and branch bit at each query. -/
abbrev BranchHistory (n T : ℕ) :=
  (Fin T → Fin n → Bool) × (Fin T → Bool) × (Fin T → Bool)

/-- There are exactly `2 ^ ((n + 2) * T)` padded histories. -/
theorem card_branch_history (n T : ℕ) :
    Fintype.card (BranchHistory n T) = 2 ^ ((n + 2) * T) := by
  simp only [BranchHistory, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, ← pow_mul, ← pow_add]
  congr 1
  ring

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Assemble a state from its branch operators and the surrounding linear maps. -/
noncomputable def assembleBranchState {n T : ℕ}
    (F : BranchHistory n T → E →L[ℂ] H) (B : BranchHistory n T → E →L[ℂ] E) (ψ : E) : H :=
  ∑ x, F x (B x ψ)

/-- A uniform error on branch operators gives the explicit state-norm bound of Lemma 12.14. -/
theorem branch_perturbation_le {n T : ℕ} (hn : 3 ≤ n)
    (F : BranchHistory n T → E →L[ℂ] H) (B C : BranchHistory n T → E →L[ℂ] E)
    (ψ : E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ x, ‖F x‖ ≤ (2 : ℝ) ^ T)
    (hB : ∀ x, ‖(B x - C x) ψ‖ ≤ δ) :
    ‖assembleBranchState F B ψ - assembleBranchState F C ψ‖ ≤ (2 : ℝ) ^ (2 * n * T) * δ := by
  have hexp : (n + 2) * T + T ≤ 2 * n * T := by
    rw [← Nat.add_one_mul]
    exact Nat.mul_le_mul_right T (by omega)
  calc
    _ = ‖∑ x, F x ((B x - C x) ψ)‖ := by
      simp only [assembleBranchState, sub_apply, map_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ x : BranchHistory n T, ‖F x ((B x - C x) ψ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : BranchHistory n T, (2 : ℝ) ^ T * δ := by
      apply Finset.sum_le_sum
      intro x _
      exact ((F x).le_opNorm _).trans
        (mul_le_mul (hF x) (hB x) (norm_nonneg _) (by positivity))
    _ = (2 : ℝ) ^ ((n + 2) * T + T) * δ := by
      simp only [Finset.sum_const, Finset.card_univ, card_branch_history,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hexp) hδ

end Qatlib.Papers.QMAvsQCMA25.MainResults
