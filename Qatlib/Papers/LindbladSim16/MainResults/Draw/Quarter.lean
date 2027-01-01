/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Jumps

@[expose] public section

/-!
# Exact one-quarter acceptance for the purifier proposal
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (Groups)
open Qatlib.Papers.LindbladSim16.MainResults.Mass
  (freeMass normalization activeMass jump background)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (compressed compressed_pos identity_branch bypass)
open scoped Classical

variable (L : Lists D m q) {t : ℝ}

set_option synthInstance.maxSize 4096

theorem row_total (ht : 0 ≤ t) (r h : ℕ) :
    (∑ j : Small (none : Option (Fin m)) r h,
      activeMass L t j ^ 2 / normalization (background L t) (t*L.v) r h) = 1 := by
  have he : activeMass (r:=r) (h:=h) L t = (compressed (L.rows t) (bypass m q) r h).mass :=
    funext fun j => (Mass.active_mass L ht j).symm
  rw [←Finset.sum_div,he,←Mass.row_weight L ht]
  exact div_self (compressed_pos (L.rows t) (bypass m q) (identity_branch L t) r h).ne'

/-- The same exact probability at all cutoffs and rates, including
an empty alphabet of nonzero jumps. -/
theorem jump_quarter (ht : 0 ≤ t) (hr : 0 < r) (hs : r*(t*L.scale) ≤ Real.log 2) (h : ℕ) :
    (∑ s : Trial (Option (Fin m)) r h, if pass none s then jumpTrial L t r h s else 0) =
      1/4 :=
  accepted_total (jump_groups L ht hr hs h) (row_total L ht r h)

end Qatlib.Papers.LindbladSim16.MainResults.Draw
