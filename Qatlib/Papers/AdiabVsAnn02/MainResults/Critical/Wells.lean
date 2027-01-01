/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.SplitForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact physical minima in both phases
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open Bifurcation
variable {x : ℝ}

/-- Positivity of the reduced two-well coefficient. -/
theorem splitK_pos (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 < y) : 0 < splitK s x y := by
  unfold splitK;positivity

/-- The unsplit location realizes the leading minimum exactly. -/
theorem Single.minimum (h : Single s z) :
    valley s (home z) = bottom s (symmetricValue z) := by
  have hu := Set.Ioo_subset_Icc_self (home_open h.pos)
  have he := h.form hu
  rw [dev_home h.pos.le,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (conjugate_pos h.time hu h.value).ne')

/-- Nonnegativity everywhere above the unsplit minimum. -/
theorem Single.lower (h : Single s z) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    bottom s (symmetricValue z) ≤ valley s u := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (conjugate_pos h.time hu h.value)
  rw [h.form hu]
  have hp := second_nonneg ⟨h.pos.le,h.top⟩ (sqrt_nonneg u) (sqrt_nonneg (1-u))
  have hk := fourth_pos h.pos
  have hd := h.stable
  positivity

/-- Both exchanged positions realize the same leading energy. -/
theorem Twin.minima (h : Twin s x y) :
    valley s (home x) = bottom s (splitValue x y) ∧
      valley s (home y) = bottom s (splitValue x y) := by
  have hu := Set.Ioo_subset_Icc_self (home_open h.pos)
  have hv := Set.Ioo_subset_Icc_self (home_open (h.pos.trans_le h.order))
  have he := h.form hu
  have hf := h.form hv
  rw [dev_home h.pos.le,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] at he
  rw [dev_home (h.pos.le.trans h.order),zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hf
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (conjugate_pos h.time hu h.value).ne'),
    sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (conjugate_pos h.time hv h.value).ne')⟩

/-- Nonnegativity everywhere above the common leading minimum. -/
theorem Twin.lower (h : Twin s x y) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    bottom s (splitValue x y) ≤ valley s u := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (conjugate_pos h.time hu h.value)
  rw [h.form hu]
  have hs : 0 < s := by linarith only [critical_bracket.1,h.start]
  have hk := splitK_pos hs h.pos.le (h.pos.trans_le h.order)
  have hc := sub_pos.mpr h.stop
  positivity

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
