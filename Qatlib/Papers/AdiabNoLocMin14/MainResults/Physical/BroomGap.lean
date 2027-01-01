/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.BroomVariance
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.BroomPeaks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An inverse-cubic gap on a size-growing single-basin family

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ} {r E s a : ℝ}

namespace Broom

open SimpleGraph

/-- The variational estimate at the chosen value of the rescaled potential. -/
theorem small (hk : 1 ≤ k) :
    separation (graph k) (field (k-1)) ≤ 12/(((k:ℝ)+1)*(k+2)) := by
  let _ : Nontrivial (Sites k) := ⟨rod 0,leaf ⟨0,hk⟩,by simp [rod,leaf]⟩
  obtain ⟨c,hc⟩ := center hk
  have he := gap_form (connected k) (base_eq hk) (base_pos hk) hc
  rw [test_energy hk] at he
  have hp := gap_pos (connected k) (field (k-1))
  have hm := (mul_le_mul_of_nonneg_left (test_mass k c) hp.le).trans he
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)*(k+1)*(k+2)/12 by positivity)
  refine hm.trans_eq ?_
  field_simp

/-- Parameter where the higher degree suppresses the kinetic coefficient. -/
def witness (k : ℕ) : ℝ := 1-1/k

/-- This parameter is physical and strictly before the terminal point. -/
theorem witness_mem (hk : 1 ≤ k) : witness k ∈ Ico (0:ℝ) 1 := by
  have hn : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simpa using hn)),
    sub_lt_self _ (by positivity)⟩

/-- Multiplying by 1/k in physical units supplies the extra power of k. -/
theorem upper (hk : 1 ≤ k) :
    pathGap (graph k) cost (witness k) ≤ 12/((k:ℝ)*(k+1)*(k+2)) := by
  let _ : Nontrivial (Sites k) := ⟨rod 0,leaf ⟨0,hk⟩,by simp [rod,leaf]⟩
  have he : witness k/(1-witness k) = (k:ℝ)-1 := by
    rw [witness,sub_sub_cancel]
    field_simp
  have hs : rescaled (cost : Sites k → ℝ) (witness k) = field (k-1) := by
    funext i
    rw [rescaled,he,field]
  rw [rescaled_gap _ _ (witness_mem hk).2,hs,witness,sub_sub_cancel]
  exact (mul_le_mul_of_nonneg_left (small hk) (by positivity : 0 ≤ 1/(k:ℝ))).trans_eq
    (by field_simp)

end Broom

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
