/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Returning to the paper's indexing by the number of ordinary spins
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- Replacing the total number of spins by the number of ordinary spins
costs a factor of at most two at the inverse cube-root scale. -/
theorem ordinary_scale (hn : 1 ≤ n) :
    core n ≤ (n:ℝ)^(-(1/3:ℝ)) ∧ (n:ℝ)^(-(1/3:ℝ)) ≤ 2*core n := by
  have hp : (0:ℝ) < n := by positivity
  have he : (n:ℝ)*((n:ℝ)^(-(1/3:ℝ)))^3 = 1 := by
    rw [rpow_neg hp.le,show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,inv_pow,
      rpow_inv_natCast_pow hp.le (by decide),mul_inv_cancel₀ hp.ne']
  have hv := core_cube n
  unfold N at hv
  have hh := pow_pos (core_pos n) 3
  constructor
  · apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (rpow_nonneg hp.le _)
    apply le_of_mul_le_mul_left _ hp
    linarith only [he,hv,hh]
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (mul_nonneg (by norm_num) (core_pos _).le)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_pow]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [he,hv,hh,le_mul_of_one_le_left hh.le hn']

/-- Squaring the inverse cube root yields the parameter scale. -/
theorem ordinary_square (n : ℕ) :
    ((n:ℝ)^(-(1/3:ℝ)))^2 = (n:ℝ)^(-(2/3:ℝ)) := by
  rw [← rpow_natCast,← rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- Both the actual minimum and the fixed split gap have order inverse
cube root in the number of ordinary spins. -/
theorem inverse_cube_root : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c*(n:ℝ)^(-(1/3:ℝ)) ≤ bushGap n ∧ bushGap n ≤ bushGapAt n critical ∧
      bushGapAt n critical ≤ C*(n:ℝ)^(-(1/3:ℝ)) := by
  obtain ⟨K,hK,hl⟩ := minimum_lower
  obtain ⟨C,hC,hu⟩ := critical_upper
  refine ⟨1/(2*K),C,by positivity,hC,?_⟩
  filter_upwards [hl,hu,eventually_ge_atTop 1] with n hn ht hv
  obtain ⟨ha,hb⟩ := ordinary_scale hv
  refine ⟨?_,(attained n).2,ht.trans (mul_le_mul_of_nonneg_left ha hC.le)⟩
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  linarith only [hb,hn]

/-- The entire set of minimizing times lies within the claimed
inverse two-thirds scale around the bifurcation. -/
theorem location : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ s ∈ Set.Icc (0:ℝ) 1, bushGapAt n s = bushGap n →
      |s-critical| ≤ C*(n:ℝ)^(-(2/3:ℝ)) := by
  obtain ⟨C,hC,he⟩ := minimizers
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with n hn hv
  intro s hs hh
  rw [← ordinary_square]
  exact (hn s hs hh).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (core_pos n).le (ordinary_scale hv).1 2) hC.le)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
