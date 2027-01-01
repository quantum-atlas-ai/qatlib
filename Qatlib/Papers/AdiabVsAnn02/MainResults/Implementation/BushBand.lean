/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushLinks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A four-step local bound on the full translated quartic

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

/-- A local majorant of the three nodal entries controls the next entry.
The translation and the two couplings have total scalar weight below one. -/
theorem position_local (n i : ℕ) (f : ℕ → ℝ) (hr : 1 ≤ R) (hi : mark i ≤ R^2)
    (h₀ : |f (i-1)| ≤ L) (h₁ : |f i| ≤ L) (h₂ : |f (i+1)| ≤ L) :
    |positionOp n f i| ≤ R*L := by
  have hp := zero_le_one.trans hr
  have hl := (abs_nonneg _).trans h₁
  have hx : √(mark i) ≤ R := (sqrt_le_iff.mpr ⟨hp,hi⟩)
  have he : |bond n i*f (i-1)| ≤ R*L := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ bond n i from sqrt_nonneg _)]
    exact mul_le_mul ((bond_le (Nat.cast_nonneg i) n).trans
      ((sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)).trans hx)) h₀ (abs_nonneg _) hp
  have hf : |bond n (mark i)*f (i+1)| ≤ R*L := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ bond n (mark i) from sqrt_nonneg _)]
    exact mul_le_mul ((bond_le (mark_pos i).le n).trans hx) h₂ (abs_nonneg _) hp
  rw [position_row]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos width_pos,abs_of_pos (by norm_num [pivot] : 0 < pivot)]
  have hh := (abs_add_le _ _).trans (add_le_add he hf)
  have ht := h₁.trans (le_mul_of_one_le_left hl hr)
  unfold width pivot
  linarith only [hh,ht,mul_nonneg hp hl]

/-- Propagation across k bonds increases the radius of dependence by at most k. -/
theorem power_local (n k i : ℕ) (f : ℕ → ℝ) (hr : 1 ≤ R) (hi : mark i+k ≤ R^2)
    (h : ∀ j, i ≤ j+k → j ≤ i+k → |f j| ≤ L) :
    |power n k f i| ≤ R^k*L := by
  induction k generalizing i with
  | zero => simpa [power] using h i le_rfl le_rfl
  | succ k ih =>
    have hw (j : ℕ) (hj : i ≤ j+1) (hg : j ≤ i+1) :
        |power n k f j| ≤ R^k*L := by
      refine ih j ?_ fun l hl hm => h l (by omega) (by omega)
      have hh : (j:ℝ) ≤ i+1 := by exact_mod_cast hg
      unfold mark at hi ⊢
      rw [Nat.cast_succ] at hi
      linarith only [hh,hi]
    rw [power,pow_succ',mul_assoc]
    apply position_local _ _ _ hr (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hi)
    all_goals apply hw <;> omega

/-- Up to the fourth power, the local majorant costs only two powers of occupation. -/
theorem power_four (n k i : ℕ) (f : ℕ → ℝ) (hk : k ≤ 4)
    (h : ∀ j, i ≤ j+4 → j ≤ i+4 → |f j| ≤ L) :
    |power n k f i| ≤ 25*mark i^2*L := by
  let R := √(5*mark i)
  have hp : 1 ≤ R := one_le_sqrt.mpr (by linarith only [mark_ge i])
  have he : R^2 = 5*mark i := sq_sqrt (mul_nonneg (by norm_num) (mark_pos i).le)
  have hi : mark i+k ≤ R^2 := by
    have hn : (k:ℝ) ≤ 4 := by exact_mod_cast hk
    linarith only [mark_ge i,he,hn]
  have hc : R^4 = 25*mark i^2 := by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,he];ring
  refine (power_local n k i f hp hi (fun j hj hl => h j (by omega) (by omega))).trans ?_
  rw [← hc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp hk)
    ((abs_nonneg _).trans (h i (by omega) (by omega)))

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
