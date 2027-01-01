/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Conditional.Weights

@[expose] public section

/-!
# Conditional sample frequencies equal the true indicator probabilities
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

private theorem cancel {d f p j : ℝ} (hm : 0 < j*f) :
    d/f * p = j*p*d / (j*f) := by
  have hf := right_ne_zero_of_mul hm.ne'
  rw [eq_div_iff hm.ne']
  field_simp

theorem quotient (a : Small (bypass m q) r h) (hm : 0 < activeMass L t (address a)) :
    ((∏ i ∈ support (extras a), ‖(L.rows t).coeff none ((extras a).val i)‖) /
      freeMass (background L t) (r-(support (address a)).card) (h-(support (address a)).card)) *
      (∏ i ∈ support (address a), categorical (zeroLabel m q)
        (coefficients L t ((address a).val i)) (a.val i).2) =
      jointMass L t a / activeMass L t (address a) := by
  rw [←factors L t a]
  exact cancel hm

/-- The marks and the drift proposals are prepared independently. -/
def proposal (t : ℝ) (s : Sample (Option (Fin m)) r h) (x : Input (Label m q) r h) :=
  driftTrial L t r h s.1 x.1 * marks (zeroLabel m q) (coefficients L t) s x.2

/-- Every record with nonzero purifier probability uses the prescribed
conditional distribution, irrespective of order and padding. -/
theorem groups (ht : 0 ≤ t) (hr : 0 < r) (hl : r*(t*L.scale) ≤ Real.log 2)
    (hs : keep none s) (hm : 0 < activeMass L t (output none s)) :
    Groups (accepted (proposal L t s) (good (output none s) (zeroLabel m q)))
      (fun a => indicator L t (output none s) (output none s,a))
      (joint none (zeroLabel m q) s) := by
  apply accepted_groups
  intro a
  have hv : Valid none (used s) := hs
  have hc : (support (output none s)).card = s.1 := hv.card _
  have he := joint_event hs a (driftTrial L t r h s.1) (coefficients L t)
  rw [drift_group L ht hr hl] at he
  refine he.trans ?_
  rw [←hc]
  by_cases hj : output none s = address a
  · erw [ite_eq_left hj,indicator,ite_eq_left rfl,ite_eq_left hm]
    erw [ite_eq_left (show labels a.val = (output none s).val from
      congrArg Subtype.val hj.symm),hj]
    exact quotient L a (hj ▸ hm)
  · have hx : labels a.val ≠ (output none s).val := fun he => hj (Subtype.ext he.symm)
    erw [ite_eq_right hj,indicator,ite_eq_left rfl,ite_eq_left hm,ite_eq_right hx,zero_div]

end Qatlib.Papers.LindbladSim16.MainResults.Conditional
