/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Success probability for a padded time register

The state in [Krovi2022], Equation (4.22), separates the preterminal time slots
from the slots carrying identical copies of the terminal state. The Hilbert
direct sum has the Euclidean norm across time slots. With equal numbers of slots
in the two groups, a uniform trajectory estimate and a terminal relative error
at most one half imply the probability bound of Theorem 5.

The estimates on the trajectory are supplied as hypotheses. This module does not
derive them for the affine Taylor update or implement the linear-system solver.

[Source preprint, version 5](https://arxiv.org/abs/2202.01054v5).
-/

namespace Qatlib.Papers.LinNonlinDE22.MainResults

variable {E : Type*} [NormedAddCommGroup E] {m : ℕ}

/-- The unnormalized time-register state, with `m` preterminal slots and `m` terminal copies. -/
def paddedTimeState (early : Fin m → E) (terminal : E) :
    PiLp 2 (fun _ : Fin m ⊕ Fin m => E) :=
  WithLp.toLp 2 (Sum.elim early (fun _ => terminal))

/-- The Born weight of the terminal slots, normalized by the total squared Euclidean norm.
The numerator is the squared norm of the projection onto the terminal slots. -/
noncomputable def paddedSuccessProbability (early : Fin m → E) (terminal : E) : ℝ :=
  ‖paddedTimeState (fun _ : Fin m => (0 : E)) terminal‖ ^ 2 /
    ‖paddedTimeState early terminal‖ ^ 2

/-- The squared Euclidean norm splits into the preterminal weight and the weight of the copies. -/
private theorem padded_time_state_norm_sq (early : Fin m → E) (terminal : E) :
    ‖paddedTimeState early terminal‖ ^ 2 = (∑ i, ‖early i‖ ^ 2) + (m : ℝ) * ‖terminal‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fintype.sum_sum_type, paddedTimeState]

/-- For a nonzero exact terminal state, the padded time-register measurement succeeds with
probability at least `1/(18 g²)` as in [Krovi2022], Theorem 5, where `g = M / ‖xT‖`.
The common bound `M` controls the exact samples and terminal state, and the supplied
relative error bound uses the same `δ ≤ 1/2` at every sample. -/
theorem padded_success_probability_ge (hm : 0 < m) (x y : Fin m → E) (xT yT : E)
    {M δ : ℝ} (hxT : 0 < ‖xT‖) (hTM : ‖xT‖ ≤ M) (hδ : δ ≤ 1 / 2)
    (hM : ∀ i, ‖x i‖ ≤ M) (herror : ∀ i, ‖x i - y i‖ ≤ δ * ‖x i‖)
    (hterminal : ‖xT - yT‖ ≤ δ * ‖xT‖) :
    1 / (18 * (M / ‖xT‖) ^ 2) ≤ paddedSuccessProbability y yT := by
  have hMpos : 0 < M := hxT.trans_le hTM
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm
  have upper (a b : E) (ha : ‖a‖ ≤ M) (hab : ‖a - b‖ ≤ δ * ‖a‖) :
      ‖b‖ ≤ (3 / 2) * M := by
    calc
      ‖b‖ = ‖a - (a - b)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + (1 / 2) * ‖a‖ := add_le_add le_rfl
        (hab.trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _)))
      _ ≤ (3 / 2) * M := by linarith
  have hlower : ‖xT‖ / 2 ≤ ‖yT‖ := by
    have h := norm_sub_norm_le xT yT
    have h' := hterminal.trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg xT))
    linarith
  have hnum : (m : ℝ) * (‖xT‖ / 2) ^ 2 ≤ (m : ℝ) * ‖yT‖ ^ 2 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlower 2) hmreal.le
  have hearly : (∑ i, ‖y i‖ ^ 2) ≤ (m : ℝ) * ((3 / 2) * M) ^ 2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (upper (x i) (y i) (hM i) (herror i)) 2)
  have hden : (∑ i, ‖y i‖ ^ 2) + (m : ℝ) * ‖yT‖ ^ 2 ≤
      2 * (m : ℝ) * ((3 / 2) * M) ^ 2 := by
    have hlast := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (upper xT yT hTM hterminal) 2) hmreal.le
    linarith
  have hyT : 0 < ‖yT‖ := (half_pos hxT).trans_le hlower
  have hsum : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold paddedSuccessProbability
  rw [padded_time_state_norm_sq, padded_time_state_norm_sq]
  simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, zero_add]
  calc
    _ = ((m : ℝ) * (‖xT‖ / 2) ^ 2) / (2 * (m : ℝ) * ((3 / 2) * M) ^ 2) := by
      field_simp [ne_of_gt hmreal, ne_of_gt hxT, ne_of_gt hMpos]
      ring
    _ ≤ _ := div_le_div₀ (by positivity) hnum (by positivity) hden

end Qatlib.Papers.LinNonlinDE22.MainResults
