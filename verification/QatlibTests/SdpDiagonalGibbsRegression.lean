/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QSDPSpeedup16.MainResults.DiagonalGibbsAudit

set_option warningAsError true
set_option autoImplicit false

open Qatlib.Papers.QSDPSpeedup16.MainResults
open Qatlib.Concepts.ChannelTheory.Naimark.UnitaryReadout
open Qatlib.Concepts.SdpDuality.ConeSeparation

example (a : Fin 1 → Fin 2 → ℝ) (c : Fin 2 → ℝ) (y : ℕ → Fin 1 → ℝ) (x : Fin 2) :
    (povmLaw (basisPOVM (Fin 2)) (diagonalRoundState a c y 1 1 0)
      (diagonal_round_density a c y 1 1 (by decide) 0)).prob x = 1 / 2 := by
  rw [diagonal_gibbs_shot_probability a c y 1 1 (by decide) 0 x]
  norm_num [diagonalGibbsExponent]

example : (diagonalAuditShots 3 4).length = 12 := diagonal_audit_shot_count 3 4

#print axioms diagonal_gibbs_shot_probability
#print axioms diagonal_audit_round_contracts
#print axioms diagonal_audit_failure_le
