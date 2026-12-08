module

import Qatlib.Concepts.QuantumNewton.InfNormReadout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Concepts.QuantumNewton

example (scale : ℝ) (x reported : Fin 2 → ℝ) :
    readoutUpdate [0, 0] x reported scale 1 = x 1 := by
  simp [readoutUpdate, sampledDirection]

example (inputs : Fin 3 → Finset (Fin 2))
    (h : ∀ i, (dependentRows inputs i).card ≤ 2) :
    (touchedRows inputs [0, 0, 1]).card ≤ 3 * 2 :=
  touched_rows_card_le inputs [0, 0, 1] 2 h

private noncomputable def reported (i : Fin 2) : ℝ := if i = 0 then 1 / 2 else 0

example : ‖readoutUpdate [0] (fun _ => 0) reported 1 - (fun _ => 2)‖ = 2 := by
  let direction : Fin 2 → ℝ := fun _ => 1
  have herror : ‖sampledDirection [0] reported - direction‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
    intro i
    fin_cases i <;> norm_num [sampledDirection, reported, direction, Real.norm_eq_abs, Pi.sub_apply]
  have hdir : ‖direction‖ = 1 := by simp [direction]
  have hbound := readout_update_sup_error [0] (fun _ => 0) reported direction 2 1 1 herror
  apply le_antisymm
  · convert hbound using 1
    all_goals norm_num [direction, hdir]
  · have hcoord := norm_le_pi_norm
      (readoutUpdate [0] (fun _ => 0) reported 1 - (fun _ => 2)) 1
    norm_num [readoutUpdate, sampledDirection, Pi.sub_apply, Real.norm_eq_abs] at hcoord
    exact hcoord

example : readoutUpdate [0] (fun _ => 0) reported 1 (0 : Fin 2) = 1 / 2 := by
  norm_num [readoutUpdate, sampledDirection, reported]
