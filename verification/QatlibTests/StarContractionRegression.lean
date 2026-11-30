/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.StarCut22.FixedCenters
import Mathlib.Data.Fintype.Fin

open Qatlib.Concepts.StarQuotient.Contraction
open Qatlib.Papers.StarCut22.FixedCenters

private def selectCenter (v : Fin 3) : Fin 3 := if v = 1 then 0 else v

private def stars : Assignment (⊤ : SimpleGraph (Fin 3)) where
  centers := {0, 2}
  representative := selectCenter
  fix_center v hv := by
    have h : v ≠ 1 := by
      intro he
      subst v
      exact (by decide : (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3))) hv
    simp [selectCenter, h]
  assign_outside v hv := by
    have h : v = 1 := (by decide : ∀ v : Fin 3, v ∉ ({0, 2} : Finset (Fin 3)) → v = 1) v hv
    subst v
    left
    simp [selectCenter]

private def side (v : Fin 3) : Bool := v == 2

private theorem survives : stars.Survives side :=
  (by decide : ∀ v : Fin 3, side (selectCenter v) = side v)

example : (stars.project 1).val = 0 := rfl

example : cutValue (stars.project ∘ (fun e : Bool => if e then 1 else 0))
    (stars.project ∘ (fun _ : Bool => 2)) (fun _ => 1) (side ∘ Subtype.val) = 2 := by
  rw [stars.cutValue_survives (fun e : Bool => if e then 1 else 0) (fun _ => 2) (fun _ => 1)
    side survives]
  decide
