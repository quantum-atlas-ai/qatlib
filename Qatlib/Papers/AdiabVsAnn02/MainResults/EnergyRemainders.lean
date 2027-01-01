/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FiniteEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Corrected free-energy remainder bounds

In arXiv:quant-ph/0201031v1 both Eqs. (30) and (39) omit the logarithm
from the multiplicity approximation. We give uniform finite estimates
and disprove the smaller absolute remainders at the middle layer. The
leading thermodynamic potentials are unaffected by this correction.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Multiplicity

open Real Filter
variable {n w : ℕ} {a τ : ℝ}

/-- Uniform replacement for the remainder of Eq. (30). -/
theorem symmetric_bound (q : ℕ) (hn : 0 < n) (hw : w ≤ n) (ha : 0 ≤ a) :
    |symmetricError q n w a| ≤
      (n:ℝ)^2 * (((q:ℝ)+2)/2 + a/8 * log ((n:ℝ)+1)) := by
  have he := correction_bounds q hw
  have hd := defect_bounds hw
  have hl := mul_nonneg (by positivity : 0 ≤ a*(n:ℝ)^2/8) hd.1
  have hu := mul_le_mul_of_nonneg_left hd.2 (by positivity : 0 ≤ a*(n:ℝ)^2/8)
  rw [symmetric_exact q hn,abs_le]
  constructor
  · linarith [he.2]
  · linarith [he.1,show 0 ≤ ((n:ℝ)^2)*((q:ℝ)+2)/2 by positivity]

/-- Uniform logarithmic estimate for Eq. (39), for both values of the root. -/
theorem bush_bound (hn : 0 < n) (hw : w ≤ n) (ht : 0 ≤ τ) (b : Bool) :
    bushError n w τ b ∈ Set.Icc (0:ℝ) (1 + τ * log ((n:ℝ)+1)) := by
  rw [bush_exact hn]
  have hd := defect_bounds hw
  exact ⟨add_nonneg (by split <;> norm_num) (mul_nonneg ht hd.1),
    add_le_add (by split <;> norm_num) (mul_le_mul_of_nonneg_left hd.2 ht)⟩

/-- For every positive fixed temperature parameter a, dividing the
symmetric error by n² still leaves a divergent sequence. -/
theorem symmetric_diverges (q : ℕ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => symmetricError q (2*m) m a / ((2*m:ℕ):ℝ)^2) atTop atTop := by
  have h := tendsto_atTop_add_const_right _ (-(((q:ℝ)+2)/2))
    (middle_diverges.const_mul_atTop (by positivity : 0 < a/8))
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hp : 0 < 2*m := by omega
  rw [symmetric_exact q hp]
  apply (le_div_iff₀ (by positivity : 0 < ((2*m:ℕ):ℝ)^2)).mpr
  linarith [(correction_bounds q (show m ≤ 2*m by omega)).2]

/-- The absolute errors for both bush branches diverge along even
lengths at every fixed positive temperature. -/
theorem bush_diverges (ht : 0 < τ) (b : Bool) :
    Tendsto (fun m : ℕ => bushError (2*m) m τ b) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (middle_diverges.const_mul_atTop ht)
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [bush_exact (by omega : 0 < 2*m)]
  exact le_add_of_nonneg_left (by split <;> norm_num)

/-- No proposed uniform constants and cutoffs can make the printed
absolute remainders hold. The same physical layer witnesses all three
failures simultaneously, with a and τ held fixed. -/
theorem simultaneous (q : ℕ) (ha : 0 < a) (ht : 0 < τ) (B : ℝ) (K : ℕ) :
    ∃ m : ℕ, K < 2*m ∧ B * ((2*m:ℕ):ℝ)^2 < symmetricError q (2*m) m a ∧
      B < bushError (2*m) m τ false ∧ B < bushError (2*m) m τ true := by
  have h₁ := (symmetric_diverges q ha).eventually (eventually_gt_atTop B)
  have h₂ := (bush_diverges ht false).eventually (eventually_gt_atTop B)
  have h₃ := (bush_diverges ht true).eventually (eventually_gt_atTop B)
  obtain ⟨m,hm,hs,hf,ho⟩ := ((eventually_gt_atTop K).and (h₁.and (h₂.and h₃))).exists
  have hp : 0 < 2*m := by omega
  exact ⟨m,by omega,(lt_div_iff₀ (by positivity : 0 < ((2*m:ℕ):ℝ)^2)).mp hs,hf,ho⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Multiplicity
