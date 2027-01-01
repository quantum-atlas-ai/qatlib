/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Dyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A shared-spacing inequality for nested Fourier registers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

variable {x : ℝ} {a b : ℤ}

/-- For nested grids the separation of two good labels is at most
one coarse spacing, even if both measurements have almost unit error
on their own grids. Labels are lifted to integers to allow wrapping. -/
theorem spacing (hP : 0 < P) (hQ : 0 < Q) (h : P ∣ Q)
    (ha : |x - (a:ℝ)/P| < 1/P) (hb : |x - (b:ℝ)/Q| < 1/Q) :
    |(b:ℝ)/Q - (a:ℝ)/P| ≤ 1/P := by
  obtain ⟨r,rfl⟩ := h
  have hp : 0 < (P:ℝ) := by positivity
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_left hQ
  have hh : |(b:ℝ)/(P*r:ℕ) - (a:ℝ)/P| < 1/(P*r:ℕ) + 1/P := by
    exact (abs_sub_le _ x _).trans_lt (add_lt_add (by rwa [abs_sub_comm]) ha)
  have he : |(b:ℝ)/(P*r:ℕ) - (a:ℝ)/P| =
      (↑|b - (r:ℤ)*a| : ℝ) / (P*r:ℕ) := by
    rw [Int.cast_abs,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      show (b:ℝ)/(P*r:ℕ) - (a:ℝ)/P =
        ((b:ℝ)-(r:ℝ)*a)/(P*r:ℕ) by push_cast;field_simp,
      abs_div,abs_of_pos (show 0 < ((P*r:ℕ):ℝ) by positivity)]
  rw [he] at hh ⊢
  have hit : (↑|b - (r:ℤ)*a| : ℝ) < (r:ℝ)+1 := by
    refine lt_of_lt_of_eq ((div_lt_iff₀ (by positivity)).mp hh) ?_
    push_cast
    field_simp
    ring
  have hlo : |b - (r:ℤ)*a| < (r:ℤ)+1 := by exact_mod_cast hit
  have hu : (↑|b - (r:ℤ)*a| : ℝ) ≤ (r:ℝ) := by exact_mod_cast (Int.lt_add_one_iff.mp hlo)
  exact (div_le_div_of_nonneg_right hu (by positivity)).trans_eq (by push_cast; field_simp)

/-- The two grids for the paper's measured choice are automatically nested. -/
theorem nested {u v : ℝ}
    (ha : |x - (a:ℝ)/dyadic u| < 1/(dyadic u:ℝ))
    (hb : |x - (b:ℝ)/dyadic v| < 1/(dyadic v:ℝ)) :
    |(b:ℝ)/dyadic v - (a:ℝ)/dyadic u| ≤
      max (1/(dyadic u:ℝ)) (1/(dyadic v:ℝ)) := by
  have hp : 0 < dyadic u := lt_of_lt_of_le (by decide) (two_le u)
  have hq : 0 < dyadic v := lt_of_lt_of_le (by decide) (two_le v)
  have he : dyadic u ∣ dyadic v ∨ dyadic v ∣ dyadic u := by
    obtain ⟨j,hj⟩ := shape u
    obtain ⟨k,hk⟩ := shape v
    rw [hj,hk]
    exact (le_total j k).imp (pow_dvd_pow 2) (pow_dvd_pow 2)
  rcases he with h|h
  · exact (spacing hp hq h ha hb).trans (le_max_left _ _)
  · rw [abs_sub_comm]
    exact (spacing hq hp h hb ha).trans (le_max_right _ _)

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
