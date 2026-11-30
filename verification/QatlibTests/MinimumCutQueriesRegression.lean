/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumMincut21.CutReduction
import Mathlib.Data.Fintype.Fin

open Qatlib.Foundations.MincutOracles.QueryModels
open Qatlib.Papers.QuantumMincut21.CutReduction

private def bits : Fin 2 → Fin 3 → Bool := fun _ _ => true

example : (matrixResponse (0 : Fin 2) 2 (.inl 0) (.inr (2 : Fin 3))).read bits = (0, 0) := rfl

example : (matrixResponse (0 : Fin 2) 2 (.inr (2 : Fin 3)) (.inl 1)).read bits = (1, 1) := rfl

example : gadgetCut (0 : Fin 2) 2 bits (fun v => decide (v = 0)) (fun _ => false) = 2 :=
  gadgetCut_root 0 2 bits

private def sampleArray : NeighborArray Bool ℕ where
  degree _ := 1
  neighbor v _ := !v
  weight _ _ := 7

example : sampleArray.masked id ⟨true, ⟨0, by decide⟩⟩ = 7 := rfl

example : (matrixBasis (fun _ : Bool => fun _ : Fin 2 => true) (false, fun _ => false)).2 0 = true :=
  rfl
