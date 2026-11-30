/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DihHSPSieve03.SourceReduction.PowerTwoRecovery

set_option warningAsError true

open scoped ENNReal
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Papers.DihHSPSieve03.SourceReduction

/-- A hidden reflection modulo two is recovered exactly after the finite parity pass. The
reference query and the two candidate queries account for the three calls. -/
theorem power_two_slope_base_regression
    (f : DihedralReg (2 ^ 1) → ZMod 2)
    (hf : DihedralReflectionHides (2 ^ 1) f (1 : ZMod (2 ^ 1))) :
    slopeRecovery 1 1 f (some 1) = 1 ∧
      slopeRecovery 1 1 f (some 0) = 0 ∧ slopeQueryLimit 1 1 = 3 := by
  have hb := scan_parity_correct 1 f 1 hf
  have hbit : slopeParity (1 : ZMod (2 ^ 1)) = true := by decide
  rw [hbit] at hb
  have hlift :
      Qatlib.Concepts.HspRecovery.ReductionCore.parityLift 0 true 0 =
        (1 : ZMod (2 ^ 1)) := by
    apply ZMod.val_injective
    rw [Qatlib.Concepts.HspRecovery.ReductionCore.parityLift_val]
    decide
  have hrun : slopeRecovery 1 1 f = PMF.pure (some 1) := by
    simp only [slopeRecovery, retryParity, parityPass, show (1 : ℕ) ≤ 1024 by decide,
      ite_true, hb, PMF.pure_bind, PMF.pure_map, Option.map_some, hlift]
  rw [hrun]
  exact ⟨PMF.pure_apply_self _, PMF.pure_apply_of_ne _ _ (by decide), by
    norm_num [slopeQueryLimit, parityQueryLimit]⟩

/-- The ordinary module consumer can use the full-slope success estimate at any register
width. -/
theorem power_two_slope_failure_regression
    (r n : ℕ) (f : DihedralReg (2 ^ n) → ZMod 2) (s : ZMod (2 ^ n))
    (hf : DihedralReflectionHides (2 ^ n) f s) :
    let p := meteredSlopeRecovery r n f
    p.map Prod.fst none ≤ (n : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ r ∧
      ∀ x ∈ p.support, x.2 ≤ slopeQueryLimit r n := by
  dsimp
  rw [metered_slope_output]
  exact ⟨(slope_recovery_law r n f s hf).2, metered_slope_query_bound r n f⟩
