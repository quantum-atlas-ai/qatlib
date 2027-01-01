/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Conditional.Group

@[expose] public section

/-!
# Exact conditional quarter event on every reachable jump record
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Conditional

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

open Qatlib.Papers.LindbladSim16.MainResults.Draw
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (labels)
open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (address)
open Qatlib.Papers.LindbladSim16.MainResults.Mass (jointMass indicator)

variable {s : Sample (Option (Fin m)) r h}

theorem indicator_total (ht : 0 ≤ t) (j : Small (none : Option (Fin m)) r h)
    (hj : 0 < activeMass L t j) :
    (∑ a : Small (bypass m q) r h, indicator L t j (j,a)) = 1 := by
  let C := compressed (L.rows t) (bypass m q) r h
  have hm : 0 < C.mass j := (Mass.active_mass L ht j).symm ▸ hj
  calc
    _ = ∑ a, ‖C.coeff j a‖ / C.mass j := by
      refine Finset.sum_congr rfl fun a _ => ?_
      erw [←Mass.indicator_eq L ht j (j,a),Completion.indicatorProb,ite_eq_left rfl,ite_eq_left hm]
    _ = _ := by rw [←Finset.sum_div]; exact div_self hm.ne'

theorem quarter (ht : 0 ≤ t) (hr : 0 < r) (hl : r*(t*L.scale) ≤ Real.log 2)
    (hs : keep none s) (hm : 0 < activeMass L t (output none s)) :
    (∑ x, if good (output none s) (zeroLabel m q) x then proposal L t s x else 0) =
      1/4 :=
  accepted_total (groups L ht hr hl hs hm) (indicator_total L ht _ hm)

/-- A jump record of positive probability passes the validity check
and its decoded row has strictly positive mass. -/
theorem reachable (ht : 0 ≤ t) (hr : 0 < r) (hl : r*(t*L.scale) ≤ Real.log 2)
    {p : Trial (Option (Fin m)) r h → ℝ}
    (hn : ∀ x, 0 ≤ p x) (hp : p = accepted (jumpTrial L t r h) (pass none))
    {x : Trial (Option (Fin m)) r h} (hx : p x ≠ 0) :
    keep none x.2 ∧ 0 < activeMass L t (output none x.2) := by
  have hg := jump_groups L ht hr hl h
  rw [←hp] at hg
  have he := positive_label hg hn x hx
  have hm := (compressed (L.rows t) (bypass m q) r h).mass_nonneg (output none x.2)
  rw [Mass.active_mass L ht (output none x.2)] at hm
  constructor
  · by_contra hne
    exact hx (by rw [hp,accepted,ite_eq_right (fun h => hne h.2)])
  · exact hm.lt_of_ne (fun h₀ => by simp [←h₀] at he)

end Qatlib.Papers.LindbladSim16.MainResults.Conditional
